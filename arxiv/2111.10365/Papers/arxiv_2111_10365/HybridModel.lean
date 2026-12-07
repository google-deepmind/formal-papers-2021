module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Qua Nguyen, Taejoon Kim, "Joint Delay
   and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO", arXiv:2111.10365
   (v1), https://arxiv.org/abs/2111.10365. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10365.Channel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import TauCeti.Analysis.Matrix.Frobenius
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# TTD-Based Hybrid Precoding Architecture, Sign Invariance, and Frobenius Objective

This module formalizes the true-time delay (TTD) hybrid precoding architecture, the normalized
delay formulation and sign invariance of the array gain, the optimal fully-digital reference
precoder, and the reformulation of the Frobenius-norm precoder approximation problem from
Sections III, IV-A, IV-B, and equations (6)--(7) of Dang Qua Nguyen and Taejoon Kim, *Joint
Delay and Phase Precoding Under True-Time Delay Constraints for THz Massive MIMO*
(`arXiv:2111.10365v4`), under standard Lean axioms.

## Main declarations

* `blkDiagCols`, `blkDiagCols_apply`, `blkDiagCols_apply_divMod`: column-block-diagonal matrix
  builder mapping `P` vectors of length `Q` into a `(P * Q) × P` matrix via `Matrix.blockDiagonal`
  and `finProdFinEquiv`.
* `psSubmatrix`, `psPrecoder`, `ttdPrecoder`: phase-shifter (PS) submatrix $\mathbf{G}_l$,
  normalized PS precoding matrix $\mathbf{F}_1$, and frequency-dependent TTD matrix
  $\mathbf{F}_{2k}$.
* `psPrecoder_entry_norm_of_ne_zero`, `ttdPrecoder_entry_norm_of_ne_zero`,
  `psPrecoder_mul_ttdPrecoder_apply`, `psPrecoder_mul_ttdPrecoder_mem_constModulusMatrices`:
  entrywise constant-modulus constraints (6c)--(6e) and explicit factorization of
  $\mathbf{F}_1 \mathbf{F}_{2k}$.
* `receivedSignal`, `receivedSignal_hybrid`: baseband received signal model $\mathbf{y}_k$ (3).
* `normDelay`, `normDelayMax`, `pathPhaseCoeff`, `hybridPrecoderCol`,
  `arrayGain_hybridPrecoderCol_eq`: normalized delay variables $\vartheta_m^{(l)}$,
  $\vartheta_{\max}$, subarray phase offsets $\gamma_{n,m}^{(l)}$, hybrid precoder column
  $\mathbf{g}_k^{(l)}$, and the double-sum array gain formula (4).
* `hybridArrayGainFromNormDelay`, `avgHybridArrayGainFromNormDelay`,
  `hybridArrayGainFromNormDelay_signInvariant`, `avgHybridArrayGainFromNormDelay_signInvariant`,
  `isMaxOn_hybridArrayGain_signInvariant`, `isMaxOn_avgHybridArrayGain_signInvariant`,
  `arrayGain_hybridPrecoderCol_signInvariant`: sign invariance of instantaneous and average array
  gains and preservation of box-constrained maximizers under $(\psi_c, x, \vartheta) \mapsto
  (-\psi_c, -x, \vartheta_{\max} - \vartheta)$.
* `fullyDigitalOptPrecoder`, `fullyDigitalOptPrecoder_col_eq_ulaSteering`,
  `fullyDigitalOptPrecoder_mem_constModulusMatrices`: optimal fully-digital precoder
  $\mathbf{F}_k^\star$ from (5).
* `arrayGain_le_one_of_constModulus`, `arrayGain_eq_one_iff_exists_phase_mul_ulaSteering`,
  `cauchySchwarz_iff_counterexample`: Cauchy--Schwarz upper bound, repaired equality
  characterization up to a global phase factor $e^{j\theta}$, and explicit counterexample to the
  unqualified equality claim.
* `frobeniusApproxObj`, `frobeniusApproxObj_eq_phaseExpSum`: equivalence between the average
  squared Frobenius approximation objective (6a) and the phase-domain exponential objective (7).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2111.10365v4`):
* Section III: `blkDiagCols`, `psSubmatrix`,
  `psPrecoder`, `ttdPrecoder`, `receivedSignal`, `receivedSignal_hybrid`.
* Section IV-A: `normDelay`, `normDelayMax`, `pathPhaseCoeff`,
  `hybridPrecoderCol`, `arrayGain_hybridPrecoderCol_eq`, `hybridArrayGainFromNormDelay`,
  `avgHybridArrayGainFromNormDelay`, `hybridArrayGainFromNormDelay_signInvariant`,
  `avgHybridArrayGainFromNormDelay_signInvariant`, `isMaxOn_hybridArrayGain_signInvariant`,
  `isMaxOn_avgHybridArrayGain_signInvariant`, `arrayGain_hybridPrecoderCol_signInvariant`.
* Section IV-B: `fullyDigitalOptPrecoder`, `arrayGain_le_one_of_constModulus`,
  `arrayGain_eq_one_iff_exists_phase_mul_ulaSteering`, `cauchySchwarz_iff_counterexample`.
* Section V: `psPrecoder_entry_norm_of_ne_zero`,
  `ttdPrecoder_entry_norm_of_ne_zero`, `psPrecoder_mul_ttdPrecoder_mem_constModulusMatrices`,
  `frobeniusApproxObj`, `frobeniusApproxObj_eq_phaseExpSum`.

## Formalization Notes

* In Section IV-B of `arXiv:2111.10365v4`, the Cauchy--Schwarz bound on the array gain
  $g(\mathbf{f}_k^{(l)}, \psi_{k,l}) = |\mathbf{f}^H(N_t, \psi_{k,l})\mathbf{f}_k^{(l)}| \le
  \|\mathbf{f}(N_t, \psi_{k,l})\|_2 \|\mathbf{f}_k^{(l)}\|_2 = 1$ asserts that equality holds
  if and only if $\mathbf{f}_k^{(l)} = \mathbf{f}(N_t, \psi_{k,l})$. Because the array gain takes
  the complex modulus of the inner product, equality holds if and only if
  $\mathbf{f}_k^{(l)} = e^{j\theta}\mathbf{f}(N_t, \psi_{k,l})$ for some global phase
  $\theta \in \mathbb{R}$ (`arrayGain_eq_one_iff_exists_phase_mul_ulaSteering`). In particular,
  $\mathbf{v} = -\mathbf{f}(4, 0) \in \mathcal{F}_{4,1}$ satisfies $g(\mathbf{v}, 0) = 1$ while
  $\mathbf{v} \neq \mathbf{f}(4, 0)$ (`cauchySchwarz_iff_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2111_10365

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

private lemma norm_exp_real_mul_I (x : ℝ) :
    ‖Complex.exp (Complex.I * x)‖ = 1 := by
  have hmul : Complex.I * (x : ℂ) = ((x : ℝ) : ℂ) * Complex.I := mul_comm _ _
  rw [hmul, Complex.norm_exp_ofReal_mul_I]

/-! ### Block-Diagonal Column Matrices -/

section BlockDiagCols

/-- Column-block-diagonal matrix of size `(P * Q) × P` whose `p`-th column places `v p : Fin Q → ℂ`
in rows indexed by `finProdFinEquiv (p, q)` and vanishes on all other blocks. -/
def blkDiagCols {P Q : ℕ} (v : Fin P → Fin Q → ℂ) : Matrix (Fin (P * Q)) (Fin P) ℂ :=
  Matrix.reindex ((Equiv.prodComm (Fin Q) (Fin P)).trans finProdFinEquiv)
    (Equiv.uniqueProd (Fin P) (Fin 1))
    (Matrix.blockDiagonal fun p : Fin P ↦ Matrix.replicateCol (Fin 1) (v p))

/-- Definitional unfolding lemma for `blkDiagCols`. -/
theorem blkDiagCols_def {P Q : ℕ} (v : Fin P → Fin Q → ℂ) :
    blkDiagCols v =
      Matrix.reindex ((Equiv.prodComm (Fin Q) (Fin P)).trans finProdFinEquiv)
        (Equiv.uniqueProd (Fin P) (Fin 1))
        (Matrix.blockDiagonal fun p : Fin P ↦ Matrix.replicateCol (Fin 1) (v p)) :=
  rfl

/-- Entrywise evaluation of `blkDiagCols` at a product index `finProdFinEquiv (p, q)`. -/
@[simp]
theorem blkDiagCols_apply {P Q : ℕ} (v : Fin P → Fin Q → ℂ) (p : Fin P) (q : Fin Q)
    (p' : Fin P) :
    blkDiagCols v (finProdFinEquiv (p, q)) p' = if p = p' then v p q else 0 := by
  simp only [blkDiagCols_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_trans_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
    finProdFinEquiv.symm_apply_apply, Prod.swap_prod_mk, Equiv.uniqueProd_symm_apply,
    Matrix.blockDiagonal_apply, Matrix.replicateCol_apply]

/-- Entrywise evaluation of `blkDiagCols` in terms of `Fin.divNat` and `Fin.modNat`. -/
theorem blkDiagCols_apply_divMod {P Q : ℕ} (v : Fin P → Fin Q → ℂ) (r : Fin (P * Q))
    (p' : Fin P) :
    blkDiagCols v r p' = if r.divNat = p' then v r.divNat r.modNat else 0 := by
  have hr : finProdFinEquiv (r.divNat, r.modNat) = r := finProdFinEquiv.apply_symm_apply r
  conv_lhs => rw [← hr]
  exact blkDiagCols_apply v r.divNat r.modNat p'

end BlockDiagCols

/-! ### TTD-Based Hybrid Precoding Architecture -/

section Architecture

/-- Phase-shifter (PS) submatrix $\mathbf{G}_l$ of size `(M * N) × M` associated with one RF chain
having `M` TTD elements and `N` PSs per TTD, with phase parameters `x : Fin M → Fin N → ℝ`. -/
noncomputable def psSubmatrix {M N : ℕ} (x : Fin M → Fin N → ℝ) :
    Matrix (Fin (M * N)) (Fin M) ℂ :=
  blkDiagCols fun m n ↦ Complex.exp (Complex.I * Real.pi * x m n)

/-- Definitional unfolding lemma for `psSubmatrix`. -/
theorem psSubmatrix_def {M N : ℕ} (x : Fin M → Fin N → ℝ) :
    psSubmatrix x = blkDiagCols fun m n ↦ Complex.exp (Complex.I * Real.pi * x m n) :=
  rfl

/-- Entrywise evaluation of `psSubmatrix` at `finProdFinEquiv (m, n)`. -/
@[simp]
theorem psSubmatrix_apply {M N : ℕ} (x : Fin M → Fin N → ℝ) (m : Fin M) (n : Fin N)
    (m' : Fin M) :
    psSubmatrix x (finProdFinEquiv (m, n)) m' =
      if m = m' then Complex.exp (Complex.I * Real.pi * x m n) else 0 := by
  rw [psSubmatrix_def, blkDiagCols_apply]

/-- Entrywise evaluation of `psSubmatrix` in terms of `Fin.divNat` and `Fin.modNat`. -/
theorem psSubmatrix_apply_divMod {M N : ℕ} (x : Fin M → Fin N → ℝ) (r : Fin (M * N))
    (m' : Fin M) :
    psSubmatrix x r m' =
      if r.divNat = m' then Complex.exp (Complex.I * Real.pi * x r.divNat r.modNat) else 0 := by
  rw [psSubmatrix_def, blkDiagCols_apply_divMod]

/-- Normalized phase-shifter (PS) precoding matrix $\mathbf{F}_1$ of size `(M * N) × (nRF * M)`
obtained by horizontally concatenating the scaled submatrices `psSubmatrix (x l)`. -/
noncomputable def psPrecoder (M N nRF : ℕ) (x : Fin nRF → Fin M → Fin N → ℝ) :
    Matrix (Fin (M * N)) (Fin (nRF * M)) ℂ :=
  ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) •
    Matrix.of fun r c ↦ psSubmatrix (x c.divNat) r c.modNat

/-- Definitional unfolding lemma for `psPrecoder`. -/
theorem psPrecoder_def (M N nRF : ℕ) (x : Fin nRF → Fin M → Fin N → ℝ) :
    psPrecoder M N nRF x =
      ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) •
        Matrix.of fun r c ↦ psSubmatrix (x c.divNat) r c.modNat :=
  rfl

/-- Entrywise evaluation of `psPrecoder` at product indices `finProdFinEquiv (m, n)` and
`finProdFinEquiv (l, m')`. -/
@[simp]
theorem psPrecoder_apply (M N nRF : ℕ) (x : Fin nRF → Fin M → Fin N → ℝ)
    (m : Fin M) (n : Fin N) (l : Fin nRF) (m' : Fin M) :
    psPrecoder M N nRF x (finProdFinEquiv (m, n)) (finProdFinEquiv (l, m')) =
      if m = m' then
        ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * x l m n)
      else 0 := by
  have hc : finProdFinEquiv.symm (finProdFinEquiv (l, m')) = (l, m') :=
    finProdFinEquiv.symm_apply_apply (l, m')
  have hdiv : (finProdFinEquiv (l, m')).divNat = l := congrArg Prod.fst hc
  have hmod : (finProdFinEquiv (l, m')).modNat = m' := congrArg Prod.snd hc
  simp only [psPrecoder_def, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hdiv, hmod,
    psSubmatrix_apply]
  split_ifs <;> simp

/-- Entrywise evaluation of `psPrecoder` in terms of `Fin.divNat` and `Fin.modNat`. -/
theorem psPrecoder_apply_divMod (M N nRF : ℕ) (x : Fin nRF → Fin M → Fin N → ℝ)
    (i : Fin (M * N)) (j : Fin (nRF * M)) :
    psPrecoder M N nRF x i j =
      if i.divNat = j.modNat then
        ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * x j.divNat i.divNat i.modNat)
      else 0 := by
  have hi : finProdFinEquiv (i.divNat, i.modNat) = i := finProdFinEquiv.apply_symm_apply i
  have hj : finProdFinEquiv (j.divNat, j.modNat) = j := finProdFinEquiv.apply_symm_apply j
  conv_lhs => rw [← hi, ← hj]
  exact psPrecoder_apply M N nRF x i.divNat i.modNat j.divNat j.modNat

/-- Every nonzero entry of the PS precoder `psPrecoder M N nRF x` has modulus
`1 / Real.sqrt (M * N)`. -/
theorem psPrecoder_entry_norm_of_ne_zero (M N nRF : ℕ) (x : Fin nRF → Fin M → Fin N → ℝ)
    (i : Fin (M * N)) (j : Fin (nRF * M)) (h : psPrecoder M N nRF x i j ≠ 0) :
    ‖psPrecoder M N nRF x i j‖ = 1 / Real.sqrt (M * N) := by
  rw [psPrecoder_apply_divMod] at h ⊢
  by_cases hij : i.divNat = j.modNat
  · rw [ite_eq_left hij]
    have hexp :
        Complex.I * (Real.pi : ℂ) * (x j.divNat i.divNat i.modNat : ℂ) =
          Complex.I * ((Real.pi * x j.divNat i.divNat i.modNat : ℝ) : ℂ) := by
      push_cast
      ring
    rw [norm_mul, hexp, norm_exp_real_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _)), Nat.cast_mul]
  · exact absurd (ite_eq_right hij) h

/-- Every entry of `psPrecoder M N nRF x` with nonzero modulus has modulus
`1 / Real.sqrt (M * N)`. -/
theorem psPrecoder_entry_norm_of_norm_ne_zero (M N nRF : ℕ) (x : Fin nRF → Fin M → Fin N → ℝ)
    (i : Fin (M * N)) (j : Fin (nRF * M)) (h : ‖psPrecoder M N nRF x i j‖ ≠ 0) :
    ‖psPrecoder M N nRF x i j‖ = 1 / Real.sqrt (M * N) :=
  psPrecoder_entry_norm_of_ne_zero M N nRF x i j (norm_ne_zero_iff.mp h)

/-- True-time delay (TTD) precoding matrix $\mathbf{F}_{2k}$ of size `(nRF * M) × nRF` at the
`k`-th subcarrier, applying phase rotation $-2\pi f_k t_m^{(l)}$ on the `l`-th RF chain's `m`-th
TTD element. -/
noncomputable def ttdPrecoder (fc B : ℝ) (K M nRF : ℕ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) : Matrix (Fin (nRF * M)) (Fin nRF) ℂ :=
  blkDiagCols fun l m ↦
    Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t l m)

/-- Definitional unfolding lemma for `ttdPrecoder`. -/
theorem ttdPrecoder_def (fc B : ℝ) (K M nRF : ℕ) (t : Fin nRF → Fin M → ℝ) (k : Fin K) :
    ttdPrecoder fc B K M nRF t k =
      blkDiagCols fun l m ↦
        Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t l m) :=
  rfl

/-- Entrywise evaluation of `ttdPrecoder` at `finProdFinEquiv (l, m)`. -/
@[simp]
theorem ttdPrecoder_apply (fc B : ℝ) (K M nRF : ℕ) (t : Fin nRF → Fin M → ℝ) (k : Fin K)
    (l : Fin nRF) (m : Fin M) (l' : Fin nRF) :
    ttdPrecoder fc B K M nRF t k (finProdFinEquiv (l, m)) l' =
      if l = l' then
        Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t l m)
      else 0 := by
  rw [ttdPrecoder_def, blkDiagCols_apply]

/-- Entrywise evaluation of `ttdPrecoder` in terms of `Fin.divNat` and `Fin.modNat`. -/
theorem ttdPrecoder_apply_divMod (fc B : ℝ) (K M nRF : ℕ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (p : Fin (nRF * M)) (q : Fin nRF) :
    ttdPrecoder fc B K M nRF t k p q =
      if p.divNat = q then
        Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t p.divNat p.modNat)
      else 0 := by
  rw [ttdPrecoder_def, blkDiagCols_apply_divMod]

/-- Every nonzero entry of the TTD precoder `ttdPrecoder fc B K M nRF t k` has unit modulus. -/
theorem ttdPrecoder_entry_norm_of_ne_zero (fc B : ℝ) (K M nRF : ℕ)
    (t : Fin nRF → Fin M → ℝ) (k : Fin K) (p : Fin (nRF * M)) (q : Fin nRF)
    (h : ttdPrecoder fc B K M nRF t k p q ≠ 0) :
    ‖ttdPrecoder fc B K M nRF t k p q‖ = 1 := by
  rw [ttdPrecoder_apply_divMod] at h ⊢
  by_cases hpq : p.divNat = q
  · rw [ite_eq_left hpq]
    have hexp :
        -Complex.I * 2 * (Real.pi : ℂ) * (subcarrierFreq fc B K k : ℂ) *
            (t p.divNat p.modNat : ℂ) =
          Complex.I *
            ((-(2 * Real.pi * subcarrierFreq fc B K k * t p.divNat p.modNat) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hexp, norm_exp_real_mul_I]
  · exact absurd (ite_eq_right hpq) h

/-- Every entry of `ttdPrecoder fc B K M nRF t k` with nonzero modulus has unit modulus. -/
theorem ttdPrecoder_entry_norm_of_norm_ne_zero (fc B : ℝ) (K M nRF : ℕ)
    (t : Fin nRF → Fin M → ℝ) (k : Fin K) (p : Fin (nRF * M)) (q : Fin nRF)
    (h : ‖ttdPrecoder fc B K M nRF t k p q‖ ≠ 0) :
    ‖ttdPrecoder fc B K M nRF t k p q‖ = 1 :=
  ttdPrecoder_entry_norm_of_ne_zero fc B K M nRF t k p q (norm_ne_zero_iff.mp h)

/-- Closed-form entry `(finProdFinEquiv (m, n), l)` of the hybrid precoder product
`psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k`. -/
theorem psPrecoder_mul_ttdPrecoder_apply (fc B : ℝ) (K M N nRF : ℕ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) (k : Fin K)
    (m : Fin M) (n : Fin N) (l : Fin nRF) :
    (psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k) (finProdFinEquiv (m, n)) l =
      ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * Real.pi * x l m n) *
        Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t l m) := by
  rw [Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hinner : ∀ l' : Fin nRF,
      (∑ m' : Fin M,
        psPrecoder M N nRF x (finProdFinEquiv (m, n)) (finProdFinEquiv (l', m')) *
          ttdPrecoder fc B K M nRF t k (finProdFinEquiv (l', m')) l) =
        if l' = l then
          ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * Real.pi * x l m n) *
            Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t l m)
        else 0 := by
    intro l'
    rw [Finset.sum_eq_single m]
    · rw [psPrecoder_apply, ite_eq_left rfl, ttdPrecoder_apply]
      split_ifs with hl
      · subst hl
        ring
      · simp
    · intro m' _ hm'
      simp only [psPrecoder_apply, ite_eq_right hm'.symm, zero_mul]
    · intro hm
      exact absurd (Finset.mem_univ m) hm
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entry `(r, l)` of the hybrid precoder product `psPrecoder * ttdPrecoder` in terms of
`r.divNat` and `r.modNat`. -/
theorem psPrecoder_mul_ttdPrecoder_apply_divMod (fc B : ℝ) (K M N nRF : ℕ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) (k : Fin K)
    (r : Fin (M * N)) (l : Fin nRF) :
    (psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k) r l =
      ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * Real.pi * x l r.divNat r.modNat) *
        Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t l r.divNat) := by
  have hr : finProdFinEquiv (r.divNat, r.modNat) = r := finProdFinEquiv.apply_symm_apply r
  conv_lhs => rw [← hr]
  exact psPrecoder_mul_ttdPrecoder_apply fc B K M N nRF x t k r.divNat r.modNat l

/-- The hybrid precoder product `psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k` always
belongs to the constant-modulus matrix set `constModulusMatrices (M * N) nRF`. -/
theorem psPrecoder_mul_ttdPrecoder_mem_constModulusMatrices (fc B : ℝ) (K M N nRF : ℕ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) (k : Fin K) :
    psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k ∈
      constModulusMatrices (M * N) nRF := by
  rw [mem_constModulusMatrices_iff]
  intro r l
  rw [psPrecoder_mul_ttdPrecoder_apply_divMod]
  have hexp1 : Complex.I * (Real.pi : ℂ) * (x l r.divNat r.modNat : ℂ) =
      Complex.I * ((Real.pi * x l r.divNat r.modNat : ℝ) : ℂ) := by
    push_cast
    ring
  have hexp2 : -Complex.I * 2 * (Real.pi : ℂ) * (subcarrierFreq fc B K k : ℂ) *
      (t l r.divNat : ℂ) =
      Complex.I * ((-(2 * Real.pi * subcarrierFreq fc B K k * t l r.divNat) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [norm_mul, norm_mul, hexp1, hexp2, norm_exp_real_mul_I, norm_exp_real_mul_I,
    mul_one, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))]

/-- Downlink received signal vector $\mathbf{y}_k = \mathbf{H}_k^H \mathbf{F}_1 \mathbf{F}_{2k}
\mathbf{W}_k \mathbf{s}_k + \mathbf{n}_k$. -/
def receivedSignal {Nt Nr p nRF Ns : ℕ}
    (H : Matrix (Fin Nt) (Fin Nr) ℂ) (F1 : Matrix (Fin Nt) (Fin p) ℂ)
    (F2 : Matrix (Fin p) (Fin nRF) ℂ) (W : Matrix (Fin nRF) (Fin Ns) ℂ)
    (s : Fin Ns → ℂ) (n : Fin Nr → ℂ) : Fin Nr → ℂ :=
  Hᴴ *ᵥ (F1 *ᵥ (F2 *ᵥ (W *ᵥ s))) + n

/-- Definitional unfolding lemma for `receivedSignal`. -/
theorem receivedSignal_def {Nt Nr p nRF Ns : ℕ}
    (H : Matrix (Fin Nt) (Fin Nr) ℂ) (F1 : Matrix (Fin Nt) (Fin p) ℂ)
    (F2 : Matrix (Fin p) (Fin nRF) ℂ) (W : Matrix (Fin nRF) (Fin Ns) ℂ)
    (s : Fin Ns → ℂ) (n : Fin Nr → ℂ) :
    receivedSignal H F1 F2 W s n = Hᴴ *ᵥ (F1 *ᵥ (F2 *ᵥ (W *ᵥ s))) + n :=
  rfl

/-- Associative grouping of the hybrid precoder product inside `receivedSignal` for the TTD-PS
architecture. -/
theorem receivedSignal_hybrid {Nr M N nRF Ns K : ℕ}
    (H : Matrix (Fin (M * N)) (Fin Nr) ℂ) (fc B : ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (W : Matrix (Fin nRF) (Fin Ns) ℂ) (s : Fin Ns → ℂ) (n : Fin Nr → ℂ) :
    receivedSignal H (psPrecoder M N nRF x) (ttdPrecoder fc B K M nRF t k) W s n =
      Hᴴ *ᵥ ((psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k) *ᵥ (W *ᵥ s)) + n := by
  rw [receivedSignal_def]
  congr 2
  exact Matrix.mulVec_mulVec (W *ᵥ s) (psPrecoder M N nRF x) (ttdPrecoder fc B K M nRF t k)

end Architecture

/-! ### Normalized Delay and Sign Invariance of Array Gain -/

section SignInvariance

/-- Normalized time delay $\vartheta = 2 f_c t$ with respect to carrier frequency `fc`. -/
def normDelay (fc t : ℝ) : ℝ :=
  2 * fc * t

/-- Definitional unfolding lemma for `normDelay`. -/
theorem normDelay_def (fc t : ℝ) : normDelay fc t = 2 * fc * t :=
  rfl

/-- Maximum normalized time delay $\vartheta_{\max} = 2 f_c t_{\max}$. -/
def normDelayMax (fc tmax : ℝ) : ℝ :=
  2 * fc * tmax

/-- Definitional unfolding lemma for `normDelayMax`. -/
theorem normDelayMax_def (fc tmax : ℝ) : normDelayMax fc tmax = 2 * fc * tmax :=
  rfl

/-- Equivalence between physical delay bounds $t \in [0, t_{\max}]$ and normalized delay bounds
$\vartheta \in [0, \vartheta_{\max}]$ when $f_c > 0$. -/
theorem normDelay_mem_Icc_iff {fc : ℝ} (hfc : 0 < fc) (t tmax : ℝ) :
    t ∈ Set.Icc 0 tmax ↔ normDelay fc t ∈ Set.Icc 0 (normDelayMax fc tmax) := by
  have h2fc : 0 < 2 * fc := by positivity
  simp only [Set.mem_Icc, normDelay_def, normDelayMax_def]
  constructor
  · rintro ⟨ht0, htm⟩
    exact ⟨mul_nonneg h2fc.le ht0, mul_le_mul_of_nonneg_left htm h2fc.le⟩
  · rintro ⟨h0, hm⟩
    exact ⟨nonneg_of_mul_nonneg_right h0 h2fc, le_of_mul_le_mul_left hm h2fc⟩

/-- Complementation identity $\vartheta_{\max} - 2 f_c t = 2 f_c (t_{\max} - t)$. -/
theorem normDelayMax_sub_normDelay (fc tmax t : ℝ) :
    normDelayMax fc tmax - normDelay fc t = normDelay fc (tmax - t) := by
  simp only [normDelayMax_def, normDelay_def]
  ring

/-- Subarray path phase coefficient $\gamma_{n,m} = (m N + n) \psi_c$ (0-indexed on `Fin M` and
`Fin N`). -/
def pathPhaseCoeff (M N : ℕ) (ψc : ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  (((m : ℕ) * N + (n : ℕ) : ℕ) : ℝ) * ψc

/-- Definitional unfolding lemma for `pathPhaseCoeff`. -/
theorem pathPhaseCoeff_def (M N : ℕ) (ψc : ℝ) (m : Fin M) (n : Fin N) :
    pathPhaseCoeff M N ψc m n = (((m : ℕ) * N + (n : ℕ) : ℕ) : ℝ) * ψc :=
  rfl

/-- Negating the central spatial direction negates `pathPhaseCoeff`. -/
@[simp]
theorem pathPhaseCoeff_neg (M N : ℕ) (ψc : ℝ) (m : Fin M) (n : Fin N) :
    pathPhaseCoeff M N (-ψc) m n = -pathPhaseCoeff M N ψc m n := by
  simp only [pathPhaseCoeff_def, mul_neg]

/-- The `l`-th column $\mathbf{g}_k^{(l)}$ of the hybrid precoder product
`psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k`. -/
noncomputable def hybridPrecoderCol (fc B : ℝ) (K M N nRF : ℕ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (l : Fin nRF) : Fin (M * N) → ℂ :=
  fun r ↦ (psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k) r l

/-- Definitional unfolding lemma for `hybridPrecoderCol`. -/
theorem hybridPrecoderCol_def (fc B : ℝ) (K M N nRF : ℕ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (l : Fin nRF) :
    hybridPrecoderCol fc B K M N nRF x t k l =
      fun r ↦ (psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k) r l :=
  rfl

/-- Entrywise formula for `hybridPrecoderCol` at `finProdFinEquiv (m, n)`. -/
@[simp]
theorem hybridPrecoderCol_apply (fc B : ℝ) (K M N nRF : ℕ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (l : Fin nRF) (m : Fin M) (n : Fin N) :
    hybridPrecoderCol fc B K M N nRF x t k l (finProdFinEquiv (m, n)) =
      ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * Real.pi * x l m n) *
        Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t l m) :=
  psPrecoder_mul_ttdPrecoder_apply fc B K M N nRF x t k m n l

/-- Entrywise constant-modulus norm of `hybridPrecoderCol`. -/
theorem hybridPrecoderCol_norm (fc B : ℝ) (K M N nRF : ℕ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (l : Fin nRF) (r : Fin (M * N)) :
    ‖hybridPrecoderCol fc B K M N nRF x t k l r‖ = 1 / Real.sqrt ((M * N : ℕ) : ℝ) :=
  psPrecoder_mul_ttdPrecoder_mem_constModulusMatrices fc B K M N nRF x t k r l

/-- Exact double-sum formula for the array gain achieved by `hybridPrecoderCol` at spatial
direction `subcarrierRatio fc B K k * ψc` when `0 < M`, `0 < N`, and `fc ≠ 0`. -/
theorem arrayGain_hybridPrecoderCol_eq {fc : ℝ} (B : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : fc ≠ 0)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (l : Fin nRF) (ψc : ℝ) :
    arrayGain (hybridPrecoderCol fc B K M N nRF x t k l)
        (subcarrierRatio fc B K k * ψc) =
      (1 / ((M * N : ℕ) : ℝ)) *
        ‖∑ m : Fin M, ∑ n : Fin N, Complex.exp (Complex.I * Real.pi *
          (subcarrierRatio fc B K k * pathPhaseCoeff M N ψc m n + x l m n -
            subcarrierRatio fc B K k * normDelay fc (t l m)))‖ := by
  have hMNpos : 0 < M * N := Nat.mul_pos hM hN
  have hMN_nonneg : (0 : ℝ) ≤ 1 / ((M * N : ℕ) : ℝ) :=
    (one_div_pos.mpr (Nat.cast_pos.mpr hMNpos)).le
  have hsqrt_sq : (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ) * (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ) =
      ((M * N : ℕ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg (M * N))
  have hterm : ∀ m : Fin M, ∀ n : Fin N,
      star (ulaSteering (M * N) (subcarrierRatio fc B K k * ψc) (finProdFinEquiv (m, n))) *
          hybridPrecoderCol fc B K M N nRF x t k l (finProdFinEquiv (m, n)) =
        (1 / ((M * N : ℕ) : ℂ)) * Complex.exp (Complex.I * (Real.pi : ℂ) *
          ((subcarrierRatio fc B K k : ℂ) * (pathPhaseCoeff M N ψc m n : ℂ) + (x l m n : ℂ) -
            (subcarrierRatio fc B K k : ℂ) * (normDelay fc (t l m) : ℂ))) := by
    intro m n
    rw [ulaSteering_apply, hybridPrecoderCol_apply]
    change starRingEnd ℂ
        ((1 / (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (Real.pi : ℂ) *
            ((finProdFinEquiv (m, n) : ℕ) : ℂ) * ((subcarrierRatio fc B K k * ψc : ℝ) : ℂ))) *
        (((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * Real.pi * (x l m n : ℂ)) *
          Complex.exp (-Complex.I * 2 * Real.pi * (subcarrierFreq fc B K k : ℂ) *
            (t l m : ℂ))) = _
    rw [map_mul, map_div₀, map_one, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (-Complex.I * (Real.pi : ℂ) *
            ((finProdFinEquiv (m, n) : ℕ) : ℂ) * ((subcarrierRatio fc B K k * ψc : ℝ) : ℂ)) =
          Complex.I * (Real.pi : ℂ) *
            ((finProdFinEquiv (m, n) : ℕ) : ℂ) * ((subcarrierRatio fc B K k * ψc : ℝ) : ℂ) := by
      simp [Complex.conj_I]
    rw [hconj]
    have hprod_idx : (finProdFinEquiv (m, n) : ℕ) = (m : ℕ) * N + (n : ℕ) := by
      change (n : ℕ) + N * (m : ℕ) = (m : ℕ) * N + (n : ℕ)
      ring
    have hinv_sq : (1 / (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)) *
        ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) = 1 / ((M * N : ℕ) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_one, div_mul_div_comm, one_mul, hsqrt_sq]
    have hfreq_delay :
        2 * subcarrierFreq fc B K k * t l m =
          subcarrierRatio fc B K k * normDelay fc (t l m) := by
      rw [subcarrierRatio_def, normDelay_def]
      field_simp
    have hexp_arg :
        Complex.I * (Real.pi : ℂ) * ((finProdFinEquiv (m, n) : ℕ) : ℂ) *
            ((subcarrierRatio fc B K k * ψc : ℝ) : ℂ) +
          (Complex.I * (Real.pi : ℂ) * (x l m n : ℂ) +
            -Complex.I * 2 * (Real.pi : ℂ) * (subcarrierFreq fc B K k : ℂ) * (t l m : ℂ)) =
          Complex.I * (Real.pi : ℂ) *
            ((subcarrierRatio fc B K k : ℂ) * (pathPhaseCoeff M N ψc m n : ℂ) + (x l m n : ℂ) -
              (subcarrierRatio fc B K k : ℂ) * (normDelay fc (t l m) : ℂ)) := by
      rw [hprod_idx, pathPhaseCoeff_def]
      have hfd : (2 * subcarrierFreq fc B K k * t l m : ℂ) =
          (subcarrierRatio fc B K k * normDelay fc (t l m) : ℂ) := by
        exact_mod_cast hfreq_delay
      push_cast
      linear_combination (Complex.I * (Real.pi : ℂ)) * (-hfd)
    calc
      (1 / (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (Real.pi : ℂ) *
              ((finProdFinEquiv (m, n) : ℕ) : ℂ) * ((subcarrierRatio fc B K k * ψc : ℝ) : ℂ)) *
          (((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (x l m n : ℂ)) *
            Complex.exp (-Complex.I * 2 * (Real.pi : ℂ) *
              (subcarrierFreq fc B K k : ℂ) * (t l m : ℂ)))
        = ((1 / (Real.sqrt ((M * N : ℕ) : ℝ) : ℂ)) *
              ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (Real.pi : ℂ) *
                ((finProdFinEquiv (m, n) : ℕ) : ℂ) *
                ((subcarrierRatio fc B K k * ψc : ℝ) : ℂ)) *
              (Complex.exp (Complex.I * (Real.pi : ℂ) * (x l m n : ℂ)) *
                Complex.exp (-Complex.I * 2 * (Real.pi : ℂ) *
                  (subcarrierFreq fc B K k : ℂ) * (t l m : ℂ)))) := by ring
      _ = (1 / ((M * N : ℕ) : ℂ)) * Complex.exp (Complex.I * (Real.pi : ℂ) *
            ((subcarrierRatio fc B K k : ℂ) * (pathPhaseCoeff M N ψc m n : ℂ) + (x l m n : ℂ) -
              (subcarrierRatio fc B K k : ℂ) * (normDelay fc (t l m) : ℂ))) := by
          rw [hinv_sq, ← Complex.exp_add, ← Complex.exp_add, hexp_arg]
  rw [arrayGain_def, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp_rw [hterm, ← Finset.mul_sum, norm_mul]
  have hnorm_inv : ‖(1 / ((M * N : ℕ) : ℂ))‖ = 1 / ((M * N : ℕ) : ℝ) := by
    have hcast : (1 / ((M * N : ℕ) : ℂ)) = ((1 / ((M * N : ℕ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hMN_nonneg]
  rw [hnorm_inv]

/-- Hybrid array gain as a function of the normalized subcarrier ratio `ζ`, central spatial
direction `ψc`, phase-shifter array `x : Fin M → Fin N → ℝ`, and normalized delays
`ϑ : Fin M → ℝ`. -/
noncomputable def hybridArrayGainFromNormDelay (ζ ψc : ℝ) (M N : ℕ)
    (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) : ℝ :=
  (1 / ((M * N : ℕ) : ℝ)) *
    ‖∑ m : Fin M, ∑ n : Fin N, Complex.exp (Complex.I * Real.pi *
      (ζ * pathPhaseCoeff M N ψc m n + x m n - ζ * ϑ m))‖

/-- Definitional unfolding lemma for `hybridArrayGainFromNormDelay`. -/
theorem hybridArrayGainFromNormDelay_def (ζ ψc : ℝ) (M N : ℕ)
    (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) :
    hybridArrayGainFromNormDelay ζ ψc M N x ϑ =
      (1 / ((M * N : ℕ) : ℝ)) *
        ‖∑ m : Fin M, ∑ n : Fin N, Complex.exp (Complex.I * Real.pi *
          (ζ * pathPhaseCoeff M N ψc m n + x m n - ζ * ϑ m))‖ :=
  rfl

/-- Rewriting `arrayGain (hybridPrecoderCol ...)` via `hybridArrayGainFromNormDelay`. -/
theorem arrayGain_hybridPrecoderCol_eq_fromNormDelay {fc : ℝ} (B : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : fc ≠ 0)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (l : Fin nRF) (ψc : ℝ) :
    arrayGain (hybridPrecoderCol fc B K M N nRF x t k l)
        (subcarrierRatio fc B K k * ψc) =
      hybridArrayGainFromNormDelay (subcarrierRatio fc B K k) ψc M N (x l)
        (fun m ↦ normDelay fc (t l m)) :=
  arrayGain_hybridPrecoderCol_eq B hM hN hfc x t k l ψc

/-- Sign invariance of the hybrid array gain under
`(ψc, x, ϑ) ↦ (-ψc, -x, fun m ↦ ϑmax - ϑ m)`. -/
theorem hybridArrayGainFromNormDelay_signInvariant (ζ ψc ϑmax : ℝ) (M N : ℕ)
    (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) :
    hybridArrayGainFromNormDelay ζ (-ψc) M N (-x) (fun m ↦ ϑmax - ϑ m) =
      hybridArrayGainFromNormDelay ζ ψc M N x ϑ := by
  simp only [hybridArrayGainFromNormDelay_def]
  congr 1
  have hterm : ∀ m : Fin M, ∀ n : Fin N,
      Complex.exp (Complex.I * (Real.pi : ℂ) *
          ((ζ : ℂ) * (pathPhaseCoeff M N (-ψc) m n : ℂ) + ((-x) m n : ℂ) -
            (ζ : ℂ) * ((ϑmax - ϑ m : ℝ) : ℂ))) =
        Complex.exp (-Complex.I * Real.pi * ζ * ϑmax) *
          star (Complex.exp (Complex.I * (Real.pi : ℂ) *
            ((ζ : ℂ) * (pathPhaseCoeff M N ψc m n : ℂ) + (x m n : ℂ) -
              (ζ : ℂ) * (ϑ m : ℂ)))) := by
    intro m n
    rw [Complex.star_def, ← Complex.exp_conj]
    have hconj :
        starRingEnd ℂ (Complex.I * (Real.pi : ℂ) *
            ((ζ : ℂ) * (pathPhaseCoeff M N ψc m n : ℂ) + (x m n : ℂ) -
              (ζ : ℂ) * (ϑ m : ℂ))) =
          -Complex.I * (Real.pi : ℂ) *
            ((ζ : ℂ) * (pathPhaseCoeff M N ψc m n : ℂ) + (x m n : ℂ) -
              (ζ : ℂ) * (ϑ m : ℂ)) := by
      simp [Complex.conj_I]
    rw [hconj, ← Complex.exp_add]
    congr 1
    rw [pathPhaseCoeff_neg, Pi.neg_apply, Pi.neg_apply]
    push_cast
    ring
  have hsum :
      (∑ m : Fin M, ∑ n : Fin N, Complex.exp (Complex.I * (Real.pi : ℂ) *
          ((ζ : ℂ) * (pathPhaseCoeff M N (-ψc) m n : ℂ) + ((-x) m n : ℂ) -
            (ζ : ℂ) * ((ϑmax - ϑ m : ℝ) : ℂ)))) =
        Complex.exp (-Complex.I * Real.pi * ζ * ϑmax) *
          star (∑ m : Fin M, ∑ n : Fin N, Complex.exp (Complex.I * (Real.pi : ℂ) *
            ((ζ : ℂ) * (pathPhaseCoeff M N ψc m n : ℂ) + (x m n : ℂ) -
              (ζ : ℂ) * (ϑ m : ℂ)))) := by
    simp_rw [hterm, ← Finset.mul_sum, star_sum]
  have hphase : Complex.exp (-Complex.I * (Real.pi : ℂ) * (ζ : ℂ) * (ϑmax : ℂ)) =
      Complex.exp (Complex.I * ((-(Real.pi * ζ * ϑmax) : ℝ) : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [hsum, norm_mul, hphase, norm_exp_real_mul_I, one_mul, norm_star]

/-- Subcarrier-averaged hybrid array gain in terms of normalized subcarrier ratios `ζ` and
normalized time delays `ϑ`. -/
noncomputable def avgHybridArrayGainFromNormDelay {K : ℕ} (ζ : Fin K → ℝ) (ψc : ℝ)
    (M N : ℕ) (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, hybridArrayGainFromNormDelay (ζ k) ψc M N x ϑ

/-- Definitional unfolding lemma for `avgHybridArrayGainFromNormDelay`. -/
theorem avgHybridArrayGainFromNormDelay_def {K : ℕ} (ζ : Fin K → ℝ) (ψc : ℝ)
    (M N : ℕ) (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) :
    avgHybridArrayGainFromNormDelay ζ ψc M N x ϑ =
      (1 / (K : ℝ)) * ∑ k : Fin K, hybridArrayGainFromNormDelay (ζ k) ψc M N x ϑ :=
  rfl

/-- Sign invariance of the subcarrier-averaged hybrid array gain under
`(ψc, x, ϑ) ↦ (-ψc, -x, fun m ↦ ϑmax - ϑ m)`. -/
theorem avgHybridArrayGainFromNormDelay_signInvariant {K : ℕ} (ζ : Fin K → ℝ)
    (ψc ϑmax : ℝ) (M N : ℕ) (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ) :
    avgHybridArrayGainFromNormDelay ζ (-ψc) M N (-x) (fun m ↦ ϑmax - ϑ m) =
      avgHybridArrayGainFromNormDelay ζ ψc M N x ϑ := by
  simp only [avgHybridArrayGainFromNormDelay_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact hybridArrayGainFromNormDelay_signInvariant (ζ k) ψc ϑmax M N x ϑ

private lemma mem_delayBox_signFlip {M N : ℕ} {ϑmax : ℝ}
    {x : Fin M → Fin N → ℝ} {ϑ : Fin M → ℝ}
    (hmem : (x, ϑ) ∈ (Set.univ : Set (Fin M → Fin N → ℝ)) ×ˢ
      Set.pi Set.univ fun _ : Fin M ↦ Set.Icc 0 ϑmax) :
    (-x, fun m ↦ ϑmax - ϑ m) ∈ (Set.univ : Set (Fin M → Fin N → ℝ)) ×ˢ
      Set.pi Set.univ fun _ : Fin M ↦ Set.Icc 0 ϑmax := by
  refine ⟨Set.mem_univ _, fun m _ ↦ ?_⟩
  rcases hmem.2 m (Set.mem_univ m) with ⟨h0, hm⟩
  exact ⟨sub_nonneg.mpr hm, sub_le_self ϑmax h0⟩

/-- If `(x, ϑ)` maximizes `hybridArrayGainFromNormDelay ζ ψc M N` over the delay box
`Set.univ ×ˢ Set.pi Set.univ (fun _ ↦ Set.Icc 0 ϑmax)`, then `(-x, fun m ↦ ϑmax - ϑ m)`
maximizes `hybridArrayGainFromNormDelay ζ (-ψc) M N` over the same feasible box. -/
theorem isMaxOn_hybridArrayGain_signInvariant (ζ ψc ϑmax : ℝ) (M N : ℕ)
    (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ)
    (hmax : IsMaxOn
      (fun p : (Fin M → Fin N → ℝ) × (Fin M → ℝ) ↦
        hybridArrayGainFromNormDelay ζ ψc M N p.1 p.2)
      ((Set.univ : Set (Fin M → Fin N → ℝ)) ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc 0 ϑmax)
      (x, ϑ)) :
    IsMaxOn
      (fun p : (Fin M → Fin N → ℝ) × (Fin M → ℝ) ↦
        hybridArrayGainFromNormDelay ζ (-ψc) M N p.1 p.2)
      ((Set.univ : Set (Fin M → Fin N → ℝ)) ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc 0 ϑmax)
      (-x, fun m ↦ ϑmax - ϑ m) := by
  rw [isMaxOn_iff] at hmax ⊢
  rintro ⟨x', ϑ'⟩ hmem
  dsimp only at hmax ⊢
  have hflip : (-x', fun m ↦ ϑmax - ϑ' m) ∈
      (Set.univ : Set (Fin M → Fin N → ℝ)) ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc 0 ϑmax :=
    mem_delayBox_signFlip hmem
  have hsub : (fun m ↦ ϑmax - (ϑmax - ϑ' m)) = ϑ' := by
    ext m
    ring
  have hinv_lhs :
      hybridArrayGainFromNormDelay ζ (-ψc) M N x' ϑ' =
        hybridArrayGainFromNormDelay ζ ψc M N (-x') (fun m ↦ ϑmax - ϑ' m) := by
    calc
      hybridArrayGainFromNormDelay ζ (-ψc) M N x' ϑ'
        = hybridArrayGainFromNormDelay ζ (-ψc) M N (-(-x'))
            (fun m ↦ ϑmax - (ϑmax - ϑ' m)) := by rw [neg_neg, hsub]
      _ = hybridArrayGainFromNormDelay ζ ψc M N (-x') (fun m ↦ ϑmax - ϑ' m) :=
          hybridArrayGainFromNormDelay_signInvariant ζ ψc ϑmax M N (-x')
            (fun m ↦ ϑmax - ϑ' m)
  rw [hinv_lhs, hybridArrayGainFromNormDelay_signInvariant ζ ψc ϑmax M N x ϑ]
  exact hmax (-x', fun m ↦ ϑmax - ϑ' m) hflip

/-- Maximizer preservation for the subcarrier-averaged hybrid array gain under
`(ψc, x, ϑ) ↦ (-ψc, -x, fun m ↦ ϑmax - ϑ m)`. -/
theorem isMaxOn_avgHybridArrayGain_signInvariant {K : ℕ} (ζ : Fin K → ℝ) (ψc ϑmax : ℝ)
    (M N : ℕ) (x : Fin M → Fin N → ℝ) (ϑ : Fin M → ℝ)
    (hmax : IsMaxOn
      (fun p : (Fin M → Fin N → ℝ) × (Fin M → ℝ) ↦
        avgHybridArrayGainFromNormDelay ζ ψc M N p.1 p.2)
      ((Set.univ : Set (Fin M → Fin N → ℝ)) ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc 0 ϑmax)
      (x, ϑ)) :
    IsMaxOn
      (fun p : (Fin M → Fin N → ℝ) × (Fin M → ℝ) ↦
        avgHybridArrayGainFromNormDelay ζ (-ψc) M N p.1 p.2)
      ((Set.univ : Set (Fin M → Fin N → ℝ)) ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc 0 ϑmax)
      (-x, fun m ↦ ϑmax - ϑ m) := by
  rw [isMaxOn_iff] at hmax ⊢
  rintro ⟨x', ϑ'⟩ hmem
  dsimp only at hmax ⊢
  have hflip : (-x', fun m ↦ ϑmax - ϑ' m) ∈
      (Set.univ : Set (Fin M → Fin N → ℝ)) ×ˢ Set.pi Set.univ fun _ ↦ Set.Icc 0 ϑmax :=
    mem_delayBox_signFlip hmem
  have hsub : (fun m ↦ ϑmax - (ϑmax - ϑ' m)) = ϑ' := by
    ext m
    ring
  have hinv_lhs :
      avgHybridArrayGainFromNormDelay ζ (-ψc) M N x' ϑ' =
        avgHybridArrayGainFromNormDelay ζ ψc M N (-x') (fun m ↦ ϑmax - ϑ' m) := by
    calc
      avgHybridArrayGainFromNormDelay ζ (-ψc) M N x' ϑ'
        = avgHybridArrayGainFromNormDelay ζ (-ψc) M N (-(-x'))
            (fun m ↦ ϑmax - (ϑmax - ϑ' m)) := by rw [neg_neg, hsub]
      _ = avgHybridArrayGainFromNormDelay ζ ψc M N (-x') (fun m ↦ ϑmax - ϑ' m) :=
          avgHybridArrayGainFromNormDelay_signInvariant ζ ψc ϑmax M N (-x')
            (fun m ↦ ϑmax - ϑ' m)
  rw [hinv_lhs, avgHybridArrayGainFromNormDelay_signInvariant ζ ψc ϑmax M N x ϑ]
  exact hmax (-x', fun m ↦ ϑmax - ϑ' m) hflip

/-- Direct sign invariance of the hybrid precoder column array gain in physical time delays under
`ψc ↦ -ψc`, `x ↦ -x`, and `t' l m = tmax - t l m`, assuming `0 < M`, `0 < N`, and `0 < fc`. -/
theorem arrayGain_hybridPrecoderCol_signInvariant {fc : ℝ} (B tmax : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : 0 < fc)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ)
    (k : Fin K) (l : Fin nRF) (ψc : ℝ) :
    arrayGain (hybridPrecoderCol fc B K M N nRF (-x) (fun l' m ↦ tmax - t l' m) k l)
        (subcarrierRatio fc B K k * (-ψc)) =
      arrayGain (hybridPrecoderCol fc B K M N nRF x t k l)
        (subcarrierRatio fc B K k * ψc) := by
  rw [arrayGain_hybridPrecoderCol_eq_fromNormDelay B hM hN hfc.ne' (-x)
      (fun l' m ↦ tmax - t l' m) k l (-ψc),
    arrayGain_hybridPrecoderCol_eq_fromNormDelay B hM hN hfc.ne' x t k l ψc]
  have hx : (-x) l = -(x l) := Pi.neg_apply x l
  have ht : (fun m ↦ normDelay fc (tmax - t l m)) =
      fun m ↦ normDelayMax fc tmax - normDelay fc (t l m) := by
    ext m
    exact (normDelayMax_sub_normDelay fc tmax (t l m)).symm
  rw [hx, ht]
  exact hybridArrayGainFromNormDelay_signInvariant (subcarrierRatio fc B K k) ψc
    (normDelayMax fc tmax) M N (x l) (fun m ↦ normDelay fc (t l m))

end SignInvariance

/-! ### Optimal Fully-Digital Reference Precoder -/

section FullyDigital

/-- Optimal fully-digital precoding matrix $\mathbf{F}_k^\star$ of size `(M * N) × nRF` at the
`k`-th subcarrier, whose `l`-th column is the steering vector
`ulaSteering (M * N) (subcarrierRatio fc B K k * ψc l)`. -/
noncomputable def fullyDigitalOptPrecoder (fc B : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (k : Fin K) : Matrix (Fin (M * N)) (Fin nRF) ℂ :=
  Matrix.of fun r l ↦ ulaSteering (M * N) (subcarrierRatio fc B K k * ψc l) r

/-- Definitional unfolding lemma for `fullyDigitalOptPrecoder`. -/
theorem fullyDigitalOptPrecoder_def (fc B : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (k : Fin K) :
    fullyDigitalOptPrecoder fc B K M N nRF ψc k =
      Matrix.of fun r l ↦ ulaSteering (M * N) (subcarrierRatio fc B K k * ψc l) r :=
  rfl

/-- Entrywise evaluation of `fullyDigitalOptPrecoder`. -/
@[simp]
theorem fullyDigitalOptPrecoder_apply (fc B : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (k : Fin K) (r : Fin (M * N)) (l : Fin nRF) :
    fullyDigitalOptPrecoder fc B K M N nRF ψc k r l =
      ulaSteering (M * N) (subcarrierRatio fc B K k * ψc l) r :=
  rfl

/-- Entrywise evaluation of `fullyDigitalOptPrecoder` at product index `finProdFinEquiv (m, n)`. -/
theorem fullyDigitalOptPrecoder_apply_prod (fc B : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (k : Fin K) (m : Fin M) (n : Fin N) (l : Fin nRF) :
    fullyDigitalOptPrecoder fc B K M N nRF ψc k (finProdFinEquiv (m, n)) l =
      ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
          pathPhaseCoeff M N (ψc l) m n) := by
  rw [fullyDigitalOptPrecoder_apply, ulaSteering_apply]
  have hprod_idx : (finProdFinEquiv (m, n) : ℕ) = (m : ℕ) * N + (n : ℕ) := by
    change (n : ℕ) + N * (m : ℕ) = (m : ℕ) * N + (n : ℕ)
    ring
  rw [hprod_idx, pathPhaseCoeff_def]
  congr 1
  · push_cast
    rfl
  · congr 1
    push_cast
    ring

/-- The `l`-th column of `fullyDigitalOptPrecoder` equals the steering vector
`ulaSteering (M * N) (subcarrierRatio fc B K k * ψc l)`. -/
theorem fullyDigitalOptPrecoder_col_eq_ulaSteering (fc B : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (k : Fin K) (l : Fin nRF) :
    (fun r ↦ fullyDigitalOptPrecoder fc B K M N nRF ψc k r l) =
      ulaSteering (M * N) (subcarrierRatio fc B K k * ψc l) :=
  rfl

/-- The optimal fully-digital precoder belongs to `constModulusMatrices (M * N) nRF`. -/
theorem fullyDigitalOptPrecoder_mem_constModulusMatrices (fc B : ℝ) (K M N nRF : ℕ)
    (ψc : Fin nRF → ℝ) (k : Fin K) :
    fullyDigitalOptPrecoder fc B K M N nRF ψc k ∈ constModulusMatrices (M * N) nRF := by
  rw [mem_constModulusMatrices_iff]
  intro r l
  rw [fullyDigitalOptPrecoder_apply]
  exact ulaSteering_norm (M * N) (subcarrierRatio fc B K k * ψc l) r

/-- Each column of `fullyDigitalOptPrecoder` achieves unit array gain at the `k`-th subcarrier
whenever `0 < M` and `0 < N`. -/
theorem arrayGain_fullyDigitalOptPrecoder_col_eq_one (fc B : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (ψc : Fin nRF → ℝ) (k : Fin K) (l : Fin nRF) :
    arrayGain (fun r ↦ fullyDigitalOptPrecoder fc B K M N nRF ψc k r l)
        (subcarrierRatio fc B K k * ψc l) = 1 := by
  rw [fullyDigitalOptPrecoder_col_eq_ulaSteering]
  exact arrayGain_ulaSteering_self (Nat.mul_pos hM hN) (subcarrierRatio fc B K k * ψc l)

private lemma norm_toLp_of_constModulus {Nt : ℕ} (hNt : 0 < Nt) {v : Fin Nt → ℂ}
    (hv : ∀ n, ‖v n‖ = 1 / Real.sqrt Nt) :
    ‖WithLp.toLp 2 v‖ = 1 := by
  have hNt0 : (Nt : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNt.ne'
  have hsq : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hv, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg Nt),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  nlinarith [norm_nonneg (WithLp.toLp 2 v)]

private lemma arrayGain_eq_norm_inner {Nt : ℕ} (v : Fin Nt → ℂ) (ψ : ℝ) :
    arrayGain v ψ =
      ‖⟪WithLp.toLp 2 (ulaSteering Nt ψ), WithLp.toLp 2 v⟫_ℂ‖ := by
  rw [arrayGain_def, EuclideanSpace.inner_toLp_toLp, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  exact mul_comm _ _

/-- Cauchy--Schwarz upper bound: any constant-modulus vector `v` with `‖v n‖ = 1 / Real.sqrt Nt`
has array gain at most `1` whenever `0 < Nt`. -/
theorem arrayGain_le_one_of_constModulus {Nt : ℕ} (hNt : 0 < Nt)
    {v : Fin Nt → ℂ} (hv : ∀ n, ‖v n‖ = 1 / Real.sqrt Nt) (ψ : ℝ) :
    arrayGain v ψ ≤ 1 := by
  rw [arrayGain_eq_norm_inner]
  have hu : ‖WithLp.toLp 2 (ulaSteering Nt ψ)‖ = 1 :=
    norm_toLp_of_constModulus hNt (ulaSteering_norm Nt ψ)
  have hw : ‖WithLp.toLp 2 v‖ = 1 := norm_toLp_of_constModulus hNt hv
  calc
    ‖⟪WithLp.toLp 2 (ulaSteering Nt ψ), WithLp.toLp 2 v⟫_ℂ‖
      ≤ ‖WithLp.toLp 2 (ulaSteering Nt ψ)‖ * ‖WithLp.toLp 2 v‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [hu, hw, mul_one]

/-- Repaired Cauchy--Schwarz equality characterization: for `0 < Nt` and a constant-modulus
vector `v` (`‖v n‖ = 1 / Real.sqrt Nt`), `arrayGain v ψ = 1` holds if and only if `v` equals
`ulaSteering Nt ψ` up to a global phase factor $e^{j\theta}$. -/
theorem arrayGain_eq_one_iff_exists_phase_mul_ulaSteering {Nt : ℕ} (hNt : 0 < Nt)
    {v : Fin Nt → ℂ} (hv : ∀ n, ‖v n‖ = 1 / Real.sqrt Nt) (ψ : ℝ) :
    arrayGain v ψ = 1 ↔ ∃ θ : ℝ, v = (Complex.exp (Complex.I * θ) : ℂ) • ulaSteering Nt ψ := by
  let u : EuclideanSpace ℂ (Fin Nt) := WithLp.toLp 2 (ulaSteering Nt ψ)
  let w : EuclideanSpace ℂ (Fin Nt) := WithLp.toLp 2 v
  have hu : ‖u‖ = 1 := norm_toLp_of_constModulus hNt (ulaSteering_norm Nt ψ)
  have hw : ‖w‖ = 1 := norm_toLp_of_constModulus hNt hv
  constructor
  · intro hgain
    rw [arrayGain_eq_norm_inner] at hgain
    let z : ℂ := ⟪u, w⟫_ℂ
    have hz_norm : ‖z‖ = 1 := hgain
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff z).mp hz_norm
    have hz_eq : z = Complex.exp (Complex.I * θ) := by
      rw [← hθ, mul_comm]
    have huu : ⟪u, u⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hu]
      norm_num
    have hww : ⟪w, w⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hw]
      norm_num
    have hwu : ⟪w, u⟫_ℂ = starRingEnd ℂ z := (inner_conj_symm w u).symm
    have hzz : starRingEnd ℂ z * z = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
      norm_num
    have hdiff_inner : ⟪w - z • u, w - z • u⟫_ℂ = 0 := by
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
      have huz : ⟪u, w⟫_ℂ = z := rfl
      rw [hww, hwu, huu, huz, hzz]
      ring
    have hdiff_zero : w - z • u = 0 := inner_self_eq_zero.mp hdiff_inner
    have hw_eq : w = z • u := sub_eq_zero.mp hdiff_zero
    refine ⟨θ, ?_⟩
    ext n
    have hn := congrArg (fun x : EuclideanSpace ℂ (Fin Nt) ↦ x n) hw_eq
    simpa [u, w, hz_eq] using hn
  · rintro ⟨θ, rfl⟩
    rw [arrayGain_eq_norm_inner]
    have hw_eq : WithLp.toLp 2 ((Complex.exp (Complex.I * θ) : ℂ) • ulaSteering Nt ψ) =
        (Complex.exp (Complex.I * θ) : ℂ) • u := rfl
    rw [hw_eq, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    norm_num

/-- Explicit counterexample showing that the global-phase factor in
`arrayGain_eq_one_iff_exists_phase_mul_ulaSteering` is necessary: `v = -ulaSteering 4 0` lies
in the constant-modulus sphere `‖v n‖ = 1 / Real.sqrt 4` and attains `arrayGain v 0 = 1`, yet
`v ≠ ulaSteering 4 0`. -/
theorem cauchySchwarz_iff_counterexample :
    (∀ n : Fin 4, ‖(-ulaSteering 4 0) n‖ = 1 / Real.sqrt 4) ∧
      arrayGain (-ulaSteering 4 0) 0 = 1 ∧
      -ulaSteering 4 0 ≠ ulaSteering 4 0 := by
  have hnorm : ∀ n : Fin 4, ‖(-ulaSteering 4 0) n‖ = 1 / Real.sqrt 4 := by
    intro n
    rw [Pi.neg_apply, norm_neg]
    exact ulaSteering_norm 4 0 n
  have hgain : arrayGain (-ulaSteering 4 0) 0 = 1 := by
    rw [arrayGain_eq_one_iff_exists_phase_mul_ulaSteering (by decide) hnorm 0]
    refine ⟨Real.pi, ?_⟩
    ext n
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  have hne : -ulaSteering 4 0 ≠ ulaSteering 4 0 := by
    intro heq
    have h0 := congrArg (fun f : Fin 4 → ℂ ↦ f 0) heq
    have h0' : -((Real.sqrt 4 : ℂ)⁻¹) = (Real.sqrt 4 : ℂ)⁻¹ := by
      simpa [ulaSteering_apply] using h0
    have hsqrt4 : Real.sqrt 4 = 2 := by norm_num
    rw [hsqrt4] at h0'
    norm_num at h0'
  exact ⟨hnorm, hgain, hne⟩

end FullyDigital

/-! ### Frobenius Approximation Objective Reformulation -/

section FrobeniusObj

/-- Average squared Frobenius-norm approximation error between the optimal fully-digital precoder
`fullyDigitalOptPrecoder` and the hybrid product `psPrecoder * ttdPrecoder` across all `K`
subcarriers. -/
noncomputable def frobeniusApproxObj (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) : ℝ :=
  (1 / (K : ℝ)) *
    ∑ k : Fin K,
      ‖fullyDigitalOptPrecoder fc B K M N nRF ψc k -
        psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k‖ ^ 2

/-- Definitional unfolding lemma for `frobeniusApproxObj`. -/
theorem frobeniusApproxObj_def (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) :
    frobeniusApproxObj fc B K M N nRF ψc x t =
      (1 / (K : ℝ)) *
        ∑ k : Fin K,
          ‖fullyDigitalOptPrecoder fc B K M N nRF ψc k -
            psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k‖ ^ 2 :=
  rfl

/-- `frobeniusApproxObj` is non-negative. -/
theorem frobeniusApproxObj_nonneg (fc B : ℝ) (K M N nRF : ℕ) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) :
    0 ≤ frobeniusApproxObj fc B K M N nRF ψc x t := by
  rw [frobeniusApproxObj_def]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg K))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact phase-domain exponential reformulation of the Frobenius approximation objective when
`0 < M`, `0 < N`, and `fc ≠ 0`. -/
theorem frobeniusApproxObj_eq_phaseExpSum {fc : ℝ} (B : ℝ) {K M N nRF : ℕ}
    (hM : 0 < M) (hN : 0 < N) (hfc : fc ≠ 0) (ψc : Fin nRF → ℝ)
    (x : Fin nRF → Fin M → Fin N → ℝ) (t : Fin nRF → Fin M → ℝ) :
    frobeniusApproxObj fc B K M N nRF ψc x t =
      (1 / ((M * N : ℕ) : ℝ)) * (1 / (K : ℝ)) *
        ∑ k : Fin K, ∑ l : Fin nRF, ∑ m : Fin M, ∑ n : Fin N,
          ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
              pathPhaseCoeff M N (ψc l) m n) -
            Complex.exp (Complex.I * Real.pi * x l m n) *
              Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                normDelay fc (t l m))‖ ^ 2 := by
  have hMNpos : 0 < M * N := Nat.mul_pos hM hN
  have hscale_nonneg : (0 : ℝ) ≤ 1 / Real.sqrt ((M * N : ℕ) : ℝ) :=
    (one_div_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hMNpos))).le
  have hscale_sq :
      ‖((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ)‖ ^ 2 = 1 / ((M * N : ℕ) : ℝ) := by
    rw [Complex.norm_real, Real.norm_of_nonneg hscale_nonneg,
      div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg (M * N))]
  have hfreq_delay : ∀ k : Fin K, ∀ l : Fin nRF, ∀ m : Fin M,
      2 * subcarrierFreq fc B K k * t l m =
        subcarrierRatio fc B K k * normDelay fc (t l m) := by
    intro k l m
    rw [subcarrierRatio_def, normDelay_def]
    field_simp
  have hk_term : ∀ k : Fin K,
      ‖fullyDigitalOptPrecoder fc B K M N nRF ψc k -
          psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k‖ ^ 2 =
        (1 / ((M * N : ℕ) : ℝ)) *
          ∑ l : Fin nRF, ∑ m : Fin M, ∑ n : Fin N,
            ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                pathPhaseCoeff M N (ψc l) m n) -
              Complex.exp (Complex.I * Real.pi * x l m n) *
                Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                  normDelay fc (t l m))‖ ^ 2 := by
    intro k
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Finset.sum_comm]
    have hl_term : ∀ l : Fin nRF,
        (∑ r : Fin (M * N),
          Complex.normSq ((fullyDigitalOptPrecoder fc B K M N nRF ψc k -
            psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k) r l)) =
          (1 / ((M * N : ℕ) : ℝ)) *
            ∑ m : Fin M, ∑ n : Fin N,
              ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                  pathPhaseCoeff M N (ψc l) m n) -
                Complex.exp (Complex.I * Real.pi * x l m n) *
                  Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                    normDelay fc (t l m))‖ ^ 2 := by
      intro l
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hmn_term : ∀ m : Fin M, ∀ n : Fin N,
          Complex.normSq ((fullyDigitalOptPrecoder fc B K M N nRF ψc k -
              psPrecoder M N nRF x * ttdPrecoder fc B K M nRF t k)
              (finProdFinEquiv (m, n)) l) =
            (1 / ((M * N : ℕ) : ℝ)) *
              ‖Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                  pathPhaseCoeff M N (ψc l) m n) -
                Complex.exp (Complex.I * Real.pi * x l m n) *
                  Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                    normDelay fc (t l m))‖ ^ 2 := by
        intro m n
        rw [Matrix.sub_apply, fullyDigitalOptPrecoder_apply_prod, psPrecoder_mul_ttdPrecoder_apply]
        have hfd : -Complex.I * 2 * (Real.pi : ℂ) * (subcarrierFreq fc B K k : ℂ) * (t l m : ℂ) =
            -Complex.I * (Real.pi : ℂ) * (subcarrierRatio fc B K k : ℂ) *
              (normDelay fc (t l m) : ℂ) := by
          have hfd_r : (2 * subcarrierFreq fc B K k * t l m : ℂ) =
              (subcarrierRatio fc B K k * normDelay fc (t l m) : ℂ) := by
            exact_mod_cast hfreq_delay k l m
          linear_combination (-Complex.I * (Real.pi : ℂ)) * hfd_r
        have hsub :
            ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
                  Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                    pathPhaseCoeff M N (ψc l) m n) -
                ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * Real.pi * x l m n) *
                  Complex.exp (-Complex.I * 2 * Real.pi * subcarrierFreq fc B K k * t l m) =
              ((1 / Real.sqrt ((M * N : ℕ) : ℝ) : ℝ) : ℂ) *
                (Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                    pathPhaseCoeff M N (ψc l) m n) -
                  Complex.exp (Complex.I * Real.pi * x l m n) *
                    Complex.exp (-Complex.I * Real.pi * subcarrierRatio fc B K k *
                      normDelay fc (t l m))) := by
          rw [hfd]
          ring
        rw [hsub, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, hscale_sq]
      simp_rw [hmn_term, ← Finset.mul_sum]
    simp_rw [hl_term, ← Finset.mul_sum]
  rw [frobeniusApproxObj_def]
  simp_rw [hk_term, ← Finset.mul_sum]
  ring

end FrobeniusObj

end Papers.arxiv_2111_10365
