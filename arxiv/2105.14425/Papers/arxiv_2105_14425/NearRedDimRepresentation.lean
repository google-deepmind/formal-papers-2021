module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.AmplitudeDefs

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2105_14425.JacobiTheta

/-!
# Near-Dimensional-Reduction Parametric Representation

Formalization of the small-compactification-length (`L_α → 0⁺`) parametric representation for
spin-0 Feynman amplitudes on `ℝ^{D - d} × ∏_{α=1}^d S^1_{L_α}` (`arXiv:2105.14425v2`, Section 3,
lines 412–473), under standard Lean axioms:

1. **Fractional shift `nearRedDimShift`**: fundamental-domain bounds `[-1/2, 1/2]`, proper-time
   scale invariance, and sector-coordinate identification with `barredZtilde`.
2. **Minimization of `nearRedDimObjective` and small-length dominance**: existence of integer
   lattice minimizers for all `L`, optimality at `w = 0` when `M⁻¹ B̃_α = 0` (including `np = 0`),
   rounding optimality when `M` is diagonal (`L = 1`) or `nearRedDimShift = 0`, and `L_α → 0⁺`
   asymptotic dominance.
3. **Static zero-mode reduction**: reduction of the `w = 0, np = 0` mode and `L_α → 0⁺` limit at
   `np = 0` to `bulkSchwingerIntegrand` and `bulkSchwingerAmplitude` in `D - d` dimensions.

The shifted lattice split and sectorized Epstein-zeta representation
(``, lines 446–504) are formalized in `NearRedDimSectorized.lean`.

## Main declarations

- `Papers.arxiv_2105_14425.abs_nearRedDimShift_le_half`,
  `Papers.arxiv_2105_14425.nearRedDimShift_mem_Icc`,
  `Papers.arxiv_2105_14425.nearRedDimShift_smul`,
  `Papers.arxiv_2105_14425.nearRedDimShift_sectorCoord`
- `Papers.arxiv_2105_14425.exists_isMinOn_nearRedDimObjective`,
  `Papers.arxiv_2105_14425.nearRedDimObjective_zero_min_of_shift_zero`,
  `Papers.arxiv_2105_14425.nearRedDimObjective_np_zero`,
  `Papers.arxiv_2105_14425.shifted_quadForm_zero_min_of_shift_eq_zero`,
  `Papers.arxiv_2105_14425.shifted_quadForm_zero_min_of_isDiag`,
  `Papers.arxiv_2105_14425.shifted_quadForm_zero_min_of_one_loop`
- `Papers.arxiv_2105_14425.tendsto_nearRedDim_dominant_finset`,
  `Papers.arxiv_2105_14425.tendsto_nearRedDim_dominant`,
  `Papers.arxiv_2105_14425.compactifiedSimplifiedIntegrand_eq_nearRedDimObjective`
- `Papers.arxiv_2105_14425.nearRedDimLeadingIntegrand`,
  `Papers.arxiv_2105_14425.nearRedDimLeadingIntegrand_np_zero`,
  `Papers.arxiv_2105_14425.integral_nearRedDimLeadingIntegrand_np_zero`,
  `Papers.arxiv_2105_14425.tendsto_compactifiedSimplifiedIntegrand_np_zero`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`),
Section 3 (``, lines 412–473).

## Formalization Notes

For `L ≥ 2` with non-diagonal `loopMatrix G u`, componentwise rounding need not minimize
`(w - Z̃_α)ᵀ M (w - Z̃_α)` at `w = 0`; true lattice minimizer existence holds for all `L`, and
rounding optimality holds for diagonal `M` (`L = 1`) and `Z̃_α = 0`. Counterexamples are
formalized in `Errata.lean`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2105_14425

/-! ### Fractional Shift `nearRedDimShift` Properties -/

/-- Each coordinate of `nearRedDimShift G u np` has absolute value at most `1 / 2`. -/
theorem abs_nearRedDimShift_le_half {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (u : Fin (L + n) → ℝ)
    (np : Fin n → ℤ) (ℓ : Fin L) :
    |nearRedDimShift G u np ℓ| ≤ 1 / 2 := by
  rw [nearRedDimShift_def]
  exact abs_sub_round _

/-- Each coordinate of `nearRedDimShift G u np` lies in `[-1 / 2, 1 / 2]`. -/
theorem nearRedDimShift_mem_Icc {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (u : Fin (L + n) → ℝ)
    (np : Fin n → ℤ) (ℓ : Fin L) :
    nearRedDimShift G u np ℓ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
  have h := abs_nearRedDimShift_le_half G u np ℓ
  rw [abs_le] at h
  exact ⟨by linarith, h.2⟩

/-- Scale invariance of `nearRedDimShift` under positive rescaling `u ↦ s • u`. -/
theorem nearRedDimShift_smul {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) {s : ℝ} (hs : 0 < s)
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ) :
    nearRedDimShift G (fun i ↦ s * u i) np = nearRedDimShift G u np := by
  have hdet : (loopMatrix G u).det ≠ 0 := (loopMatrix_det_pos G hu).ne'
  have hinv : (s • loopMatrix G u)⁻¹ = s⁻¹ • (loopMatrix G u)⁻¹ :=
    Matrix.inv_eq_left_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs.ne', one_smul,
        Matrix.nonsing_inv_mul _ (Ne.isUnit hdet)])
  ext ℓ
  simp only [nearRedDimShift_def, loopMatrix_smul, loopLinearVec_smul_u, hinv, Matrix.smul_mulVec,
    Matrix.mulVec_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- Along sector coordinates `u_i = sectorCoord m s t i`, `nearRedDimShift` equals
`barredZtilde hI G np t` for every `s > 0` and `t ∈ unitCube m`. -/
theorem nearRedDimShift_sectorCoord {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) {s : ℝ} (hs : 0 < s)
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) (np : Fin n → ℤ) :
    nearRedDimShift G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) np =
      barredZtilde hI G np t := by
  have h_eq : (fun i : Fin (L + n) ↦ sectorCoord m s t (Fin.cast hI i)) =
      fun i ↦ s * unitSectorCoord m t (Fin.cast hI i) :=
    funext fun i ↦ sectorCoord_eq_mul_unitSectorCoord m s t (Fin.cast hI i)
  rw [h_eq, barredZtilde_def]
  exact nearRedDimShift_smul G hs
    (fun i ↦ unitSectorCoord_pos m (mem_unitCube.mp ht) (Fin.cast hI i)) np

/-! ### Minimization of `nearRedDimObjective` and Small-Length Dominance -/

private lemma posDef_quad_nonneg {L : ℕ} {Y : Matrix (Fin L) (Fin L) ℝ} (hY : Y.PosDef)
    (x : Fin L → ℝ) : 0 ≤ dotProduct x (Y *ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (hY.dotProduct_mulVec_pos hx).le

private lemma posDef_quad_lower_bound {L : ℕ} {Y : Matrix (Fin L) (Fin L) ℝ} (hY : Y.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin L → ℝ, c * (∑ ℓ : Fin L, x ℓ ^ 2) ≤ dotProduct x (Y *ᵥ x) := by
  cases L with
  | zero => exact ⟨1, one_pos, fun x ↦ by simp [dotProduct]⟩
  | succ k =>
    let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := hY.isHermitian.eigenvectorUnitary
    let d : Fin (k + 1) → ℝ := hY.isHermitian.eigenvalues
    let c : ℝ := Finset.univ.inf' Finset.univ_nonempty d
    have hc : 0 < c :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hY.eigenvalues_pos i
    have hUU : U * Uᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hY.isHermitian.eigenvectorUnitary
    have hspec : Y = U * Matrix.diagonal d * Uᵀ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hY.isHermitian.spectral_theorem
    refine ⟨c, hc, fun x ↦ ?_⟩
    have h1 : dotProduct x (Y *ᵥ x) = ∑ i : Fin (k + 1), d i * (Uᵀ *ᵥ x) i ^ 2 := by
      rw [hspec]
      simp only [← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ i : Fin (k + 1), (Uᵀ *ᵥ x) i ^ 2 = ∑ i : Fin (k + 1), x i ^ 2 := by
      have h_dot : dotProduct (Uᵀ *ᵥ x) (Uᵀ *ᵥ x) = dotProduct x x := by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
          Matrix.one_mulVec]
      simpa [dotProduct, sq] using h_dot
    rw [h1, ← h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le d (Finset.mem_univ i)) (sq_nonneg _)

private lemma finite_sublevel_nearRedDimObjective {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ) (R : ℝ) :
    {w : Fin L → ℤ | nearRedDimObjective G u np w ≤ R}.Finite := by
  obtain ⟨c, hc, hlb⟩ := posDef_quad_lower_bound (posDef_loopMatrix G hu)
  let btilde := loopLinearVec G u (fun v ↦ (np v : ℝ))
  let x := (loopMatrix G u)⁻¹ *ᵥ btilde
  let C₀ := treeQuadForm G u (fun v ↦ (np v : ℝ)) - dotProduct btilde x
  let K : ℝ := (∑ ℓ : Fin L, |x ℓ|) + Real.sqrt (max 0 ((R - C₀) / c))
  let B : ℕ := Nat.ceil K
  refine (Set.Finite.pi fun _ : Fin L ↦ Set.finite_Icc (-(B : ℤ)) (B : ℤ)).subset
    fun w hw ℓ _ ↦ ?_
  have hquad : dotProduct (fun j ↦ (w j : ℝ) - x j)
      (loopMatrix G u *ᵥ fun j ↦ (w j : ℝ) - x j) ≤ R - C₀ := by
    have hw' : C₀ + dotProduct (fun j ↦ (w j : ℝ) - x j)
        (loopMatrix G u *ᵥ fun j ↦ (w j : ℝ) - x j) ≤ R := hw
    linarith
  have hsq_ell : ((w ℓ : ℝ) - x ℓ) ^ 2 ≤ max 0 ((R - C₀) / c) := by
    have hsum : ((w ℓ : ℝ) - x ℓ) ^ 2 ≤ ∑ j : Fin L, ((w j : ℝ) - x j) ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin L ↦ ((w j : ℝ) - x j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ℓ)
    have hdiv : ∑ j : Fin L, ((w j : ℝ) - x j) ^ 2 ≤ (R - C₀) / c :=
      (le_div_iff₀ hc).mpr (by linarith [hlb (fun j ↦ (w j : ℝ) - x j)])
    exact (hsum.trans hdiv).trans (le_max_right _ _)
  have habs_diff : |(w ℓ : ℝ) - x ℓ| ≤ Real.sqrt (max 0 ((R - C₀) / c)) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_ell
  have hx_le : |x ℓ| ≤ ∑ j : Fin L, |x j| :=
    Finset.single_le_sum (f := fun j : Fin L ↦ |x j|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ ℓ)
  have habs_w : |(w ℓ : ℝ)| ≤ (B : ℝ) := by
    have htri : |(w ℓ : ℝ)| ≤ |x ℓ| + |(w ℓ : ℝ) - x ℓ| := by
      calc |(w ℓ : ℝ)| = |x ℓ + ((w ℓ : ℝ) - x ℓ)| := by ring_nf
        _ ≤ |x ℓ| + |(w ℓ : ℝ) - x ℓ| := abs_add_le _ _
    exact (htri.trans (add_le_add hx_le habs_diff)).trans (Nat.le_ceil K)
  rw [← Int.cast_abs, ← Int.cast_natCast] at habs_w
  exact abs_le.mp (Int.cast_le.mp habs_w)

/-- Existence of a global integer lattice minimizer of `nearRedDimObjective G u np` for arbitrary
loop number `L` whenever `∀ i, 0 < u i`. -/
theorem exists_isMinOn_nearRedDimObjective {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ) :
    ∃ w_min : Fin L → ℤ, ∀ w : Fin L → ℤ,
      nearRedDimObjective G u np w_min ≤ nearRedDimObjective G u np w := by
  have hfin := finite_sublevel_nearRedDimObjective G hu np (nearRedDimObjective G u np 0)
  have h0_mem :
      (0 : Fin L → ℤ) ∈ {w | nearRedDimObjective G u np w ≤ nearRedDimObjective G u np 0} :=
    Set.mem_ofPred.mpr le_rfl
  obtain ⟨w_min, hw_mem, hw_min⟩ := Finset.exists_min_image hfin.toFinset
    (nearRedDimObjective G u np) ⟨0, hfin.mem_toFinset.mpr h0_mem⟩
  refine ⟨w_min, fun w ↦ ?_⟩
  by_cases hw : nearRedDimObjective G u np w ≤ nearRedDimObjective G u np 0
  · exact hw_min w (hfin.mem_toFinset.mpr hw)
  · exact (hfin.mem_toFinset.mp hw_mem).trans (le_of_not_ge hw)

private lemma loopLinearVec_zero {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (u : Fin (L + n) → ℝ) :
    loopLinearVec G u 0 = 0 := by
  rw [loopLinearVec_def, Matrix.mulVec_zero, Matrix.mulVec_zero]

private lemma treeQuadForm_zero {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (u : Fin (L + n) → ℝ) :
    treeQuadForm G u 0 = 0 := by
  rw [treeQuadForm_def, Matrix.mulVec_zero, Matrix.mulVec_zero, dotProduct_zero]

/-- When `(loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u np = 0`, `w = 0` strictly and uniquely minimizes
`nearRedDimObjective G u np` over `Fin L → ℤ`. -/
theorem nearRedDimObjective_zero_min_of_shift_zero {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ)
    (hshift : (loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ)) = 0)
    {w : Fin L → ℤ} (hw : w ≠ 0) :
    nearRedDimObjective G u np 0 < nearRedDimObjective G u np w := by
  rw [nearRedDimObjective_def, nearRedDimObjective_def, hshift]
  have h0_vec : (fun ℓ : Fin L ↦ ((0 : Fin L → ℤ) ℓ : ℝ) - (0 : Fin L → ℝ) ℓ) = 0 :=
    funext fun _ ↦ by simp
  have hw_vec : (fun ℓ : Fin L ↦ (w ℓ : ℝ) - (0 : Fin L → ℝ) ℓ) = fun ℓ ↦ (w ℓ : ℝ) :=
    funext fun _ ↦ sub_zero _
  rw [h0_vec, hw_vec, Matrix.mulVec_zero, dotProduct_zero, dotProduct_zero, add_zero,
    lt_add_iff_pos_right]
  exact (posDef_loopMatrix G hu).dotProduct_mulVec_pos fun h0 ↦
    hw (funext fun ℓ ↦ Int.cast_eq_zero.mp (congrFun h0 ℓ))

/-- At vanishing external Matsubara modes `np = 0`, `w = 0` strictly and uniquely minimizes
`nearRedDimObjective G u 0`. -/
theorem nearRedDimObjective_np_zero {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) {w : Fin L → ℤ} (hw : w ≠ 0) :
    nearRedDimObjective G u 0 0 < nearRedDimObjective G u 0 w := by
  refine nearRedDimObjective_zero_min_of_shift_zero G hu 0 ?_ hw
  have hq : (fun v : Fin n ↦ ((0 : Fin n → ℤ) v : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
  rw [hq, loopLinearVec_zero, Matrix.mulVec_zero]

/-- When `nearRedDimShift G u np = 0`, `w = 0` strictly and uniquely minimizes the shifted loop
quadratic form `(w - Z̃_α)ᵀ M (w - Z̃_α)`. -/
theorem shifted_quadForm_zero_min_of_shift_eq_zero {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ)
    (hz : nearRedDimShift G u np = 0) {w : Fin L → ℤ} (hw : w ≠ 0) :
    dotProduct (nearRedDimShift G u np) (loopMatrix G u *ᵥ nearRedDimShift G u np) <
      dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)
        (loopMatrix G u *ᵥ ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)) := by
  rw [hz, sub_zero, Matrix.mulVec_zero, dotProduct_zero]
  exact (posDef_loopMatrix G hu).dotProduct_mulVec_pos fun h0 ↦
    hw (funext fun ℓ ↦ Int.cast_eq_zero.mp (congrFun h0 ℓ))

/-- When `loopMatrix G u` has vanishing off-diagonal entries and `∀ i, 0 < u i`, `w = 0` minimizes
the shifted loop quadratic form `(w - nearRedDimShift G u np)ᵀ M (w - nearRedDimShift G u np)`. -/
theorem shifted_quadForm_zero_min_of_isDiag {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i)
    (hdiag : ∀ ℓ₁ ℓ₂ : Fin L, ℓ₁ ≠ ℓ₂ → loopMatrix G u ℓ₁ ℓ₂ = 0)
    (np : Fin n → ℤ) (w : Fin L → ℤ) :
    dotProduct (nearRedDimShift G u np) (loopMatrix G u *ᵥ nearRedDimShift G u np) ≤
      dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)
        (loopMatrix G u *ᵥ ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)) := by
  have hM_pos : ∀ ℓ : Fin L, 0 < loopMatrix G u ℓ ℓ := fun _ ↦ (posDef_loopMatrix G hu).diag_pos
  have hdiag_eq : loopMatrix G u = Matrix.diagonal (fun ℓ ↦ loopMatrix G u ℓ ℓ) := by
    ext ℓ₁ ℓ₂
    by_cases h : ℓ₁ = ℓ₂
    · subst h; simp
    · simp [h, hdiag ℓ₁ ℓ₂ h]
  rw [hdiag_eq]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
  refine Finset.sum_le_sum fun ℓ _ ↦ ?_
  have hz := abs_nearRedDimShift_le_half G u np ℓ
  have hsq : nearRedDimShift G u np ℓ ^ 2 ≤ ((w ℓ : ℝ) - nearRedDimShift G u np ℓ) ^ 2 := by
    by_cases hk : w ℓ = 0
    · simp [hk]
    · have hk1 : (1 : ℝ) ≤ |(w ℓ : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have habs : |nearRedDimShift G u np ℓ| ≤ |(w ℓ : ℝ) - nearRedDimShift G u np ℓ| := by
        linarith [abs_sub_abs_le_abs_sub (w ℓ : ℝ) (nearRedDimShift G u np ℓ)]
      rw [← sq_abs (nearRedDimShift G u np ℓ), ← sq_abs ((w ℓ : ℝ) - nearRedDimShift G u np ℓ)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  nlinarith [hM_pos ℓ]

/-- At one loop (`L = 1`), `w = 0` unconditionally minimizes the shifted loop quadratic form
`(w - nearRedDimShift G u np)ᵀ M (w - nearRedDimShift G u np)` over `Fin 1 → ℤ`. -/
theorem shifted_quadForm_zero_min_of_one_loop {n : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (1 + n)))
    {u : Fin (1 + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ) (w : Fin 1 → ℤ) :
    dotProduct (nearRedDimShift G u np) (loopMatrix G u *ᵥ nearRedDimShift G u np) ≤
      dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)
        (loopMatrix G u *ᵥ ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)) :=
  shifted_quadForm_zero_min_of_isDiag G hu
    (fun (i j : Fin 1) hij ↦ absurd (Subsingleton.elim i j) hij) np w

private lemma summable_exp_neg_nearRedDimObjective_sub {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ)
    {τ : ℝ} (hτ : 0 < τ) (c₀ : ℝ) :
    Summable fun w : Fin L → ℤ ↦
      Real.exp (-τ * (nearRedDimObjective G u np w - c₀)) := by
  let x := (loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))
  let C_base := treeQuadForm G u (fun v ↦ (np v : ℝ)) -
    dotProduct (loopLinearVec G u (fun v ↦ (np v : ℝ))) x - c₀
  have htheta := summable_cexp_neg_quadraticForm (posDef_loopMatrix G hu)
    (div_pos hτ Real.pi_pos) (-x) 0
  have hnorm : Summable fun w : Fin L → ℤ ↦
      Real.exp (-τ * dotProduct (fun ℓ ↦ (w ℓ : ℝ) - x ℓ)
        (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ) - x ℓ)) := by
    refine htheta.norm.congr fun w ↦ ?_
    rw [Complex.norm_exp]
    congr 1
    let q : ℝ := dotProduct (fun ℓ ↦ (w ℓ : ℝ) - x ℓ)
      (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ) - x ℓ)
    simp only [Pi.neg_apply, zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero,
      ← sub_eq_add_neg]
    change (-Real.pi * ((τ / Real.pi : ℝ) : ℂ) * (q : ℂ)).re = -τ * q
    have hcast : (-Real.pi * ((τ / Real.pi : ℝ) : ℂ) * (q : ℂ)) = ((-τ * q : ℝ) : ℂ) := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [hcast, Complex.ofReal_re]
  refine (hnorm.mul_left (Real.exp (-τ * C_base))).congr fun w ↦ ?_
  rw [← Real.exp_add, nearRedDimObjective_def]
  congr 1
  dsimp only [C_base, x]
  ring

/-- Small-length (`L_α → 0⁺`) asymptotic dominance of `nearRedDimObjective G u np`: multiplying
the internal Matsubara sum by `exp ((4π² / L_α²) * G_α(w_min))` converges to `(S.card : ℝ)` where
`S` is the finite set of global integer minimizers. -/
theorem tendsto_nearRedDim_dominant_finset {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ)
    (S : Finset (Fin L → ℤ))
    (hS : ∀ w : Fin L → ℤ, w ∈ S ↔
      ∀ w' : Fin L → ℤ, nearRedDimObjective G u np w ≤ nearRedDimObjective G u np w')
    {w_min : Fin L → ℤ} (hw_min : w_min ∈ S) :
    Tendsto
      (fun Lα : ℝ ↦
        Real.exp ((4 * Real.pi ^ 2 / Lα ^ 2) * nearRedDimObjective G u np w_min) *
          ∑' w : Fin L → ℤ,
            Real.exp (-(4 * Real.pi ^ 2 / Lα ^ 2) * nearRedDimObjective G u np w))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (S.card : ℝ)) := by
  let g : (Fin L → ℤ) → ℝ := fun w ↦
    nearRedDimObjective G u np w - nearRedDimObjective G u np w_min
  have hg_nonneg : ∀ w, 0 ≤ g w := fun w ↦ sub_nonneg.mpr ((hS w_min).mp hw_min w)
  have hg_zero_iff : ∀ w, w ∈ S ↔ g w = 0 := fun w ↦
    ⟨fun hw ↦ le_antisymm (sub_nonpos.mpr ((hS w).mp hw w_min)) (hg_nonneg w),
      fun hgw ↦ (hS w).mpr fun w' ↦ by
        linarith [(hS w_min).mp hw_min w', sub_eq_zero.mp hgw]⟩
  have hbound : Summable fun w : Fin L → ℤ ↦ Real.exp (-1 * g w) :=
    summable_exp_neg_nearRedDimObjective_sub G hu np one_pos _
  have hF_tendsto : Tendsto
      (fun τ : ℝ ↦ ∑' w : Fin L → ℤ, Real.exp (-(max τ 1) * g w))
      atTop (nhds (∑' w : Fin L → ℤ, if w ∈ S then (1 : ℝ) else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun w ↦ ?_)
      (Filter.Eventually.of_forall fun τ w ↦ ?_)
    · by_cases hw : w ∈ S
      · simp only [hw, ↓reduceIte, (hg_zero_iff w).mp hw, mul_zero, Real.exp_zero]
        exact tendsto_const_nhds
      · simp only [hw, ↓reduceIte]
        have hgw_pos : 0 < g w :=
          lt_of_le_of_ne (hg_nonneg w) fun h0 ↦ hw ((hg_zero_iff w).mpr h0.symm)
        have hmax : Tendsto (fun τ : ℝ ↦ max τ 1) atTop atTop :=
          tendsto_atTop_mono (fun τ ↦ le_max_left τ 1) tendsto_id
        have h1 : Tendsto (fun τ : ℝ ↦ max τ 1 * g w) atTop atTop :=
          Filter.Tendsto.atTop_mul_const hgw_pos hmax
        have hneg : Tendsto (fun τ : ℝ ↦ -(max τ 1) * g w) atTop atBot :=
          (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun τ ↦ by dsimp; ring
        exact Real.tendsto_exp_atBot.comp hneg
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (by nlinarith [le_max_right τ 1, hg_nonneg w])
  have htsum_S : (∑' w : Fin L → ℤ, if w ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    rw [tsum_eq_sum (s := S) fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hw]
    simp
  rw [htsum_S] at hF_tendsto
  have hτ_atTop : Tendsto (fun Lα : ℝ ↦ 4 * Real.pi ^ 2 / Lα ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
    have hc0 : Tendsto (fun Lα : ℝ ↦ Lα ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 ^ 2)) :=
      (continuous_pow 2).continuousWithinAt
    rw [zero_pow two_ne_zero] at hc0
    have hsq : Tendsto (fun Lα : ℝ ↦ Lα ^ 2) (nhdsWithin 0 (Set.Ioi 0))
        (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hc0, eventually_nhdsWithin_of_forall fun _ hx ↦ sq_pos_of_pos hx⟩
    exact ((Filter.Tendsto.const_mul_atTop (by positivity)
      tendsto_inv_nhdsGT_zero).comp hsq).congr fun _ ↦ (div_eq_mul_inv _ _).symm
  refine (hF_tendsto.comp hτ_atTop).congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity : (0 : ℝ) < 2 * Real.pi))] with Lα hpos hlt
  change ∑' w : Fin L → ℤ, Real.exp (-(max (4 * Real.pi ^ 2 / Lα ^ 2) 1) * g w) = _
  have hpos' : 0 < Lα := hpos
  have hlt' : Lα < 2 * Real.pi := hlt
  have hτ_gt_one : 1 ≤ 4 * Real.pi ^ 2 / Lα ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hpos'), one_mul]
    nlinarith [Real.pi_pos]
  rw [max_eq_left hτ_gt_one, ← tsum_mul_left]
  refine tsum_congr fun w ↦ ?_
  rw [← Real.exp_add]
  congr 1
  dsimp only [g]
  ring

/-- Small-length (`L_α → 0⁺`) asymptotic dominance when `w_min` is the unique integer minimizer of
`nearRedDimObjective G u np`: the normalized Matsubara sum converges to `1`. -/
theorem tendsto_nearRedDim_dominant {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) (np : Fin n → ℤ)
    (w_min : Fin L → ℤ)
    (huniq : ∀ w : Fin L → ℤ, w ≠ w_min →
      nearRedDimObjective G u np w_min < nearRedDimObjective G u np w) :
    Tendsto
      (fun Lα : ℝ ↦
        Real.exp ((4 * Real.pi ^ 2 / Lα ^ 2) * nearRedDimObjective G u np w_min) *
          ∑' w : Fin L → ℤ,
            Real.exp (-(4 * Real.pi ^ 2 / Lα ^ 2) * nearRedDimObjective G u np w))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hS : ∀ w : Fin L → ℤ, w ∈ ({w_min} : Finset (Fin L → ℤ)) ↔
      ∀ w' : Fin L → ℤ, nearRedDimObjective G u np w ≤ nearRedDimObjective G u np w' := by
    intro w
    rw [Finset.mem_singleton]
    refine ⟨fun hw w' ↦ ?_, fun hw ↦ ?_⟩
    · subst hw
      exact if hw' : w' = w then hw' ▸ le_rfl else (huniq w' hw').le
    · by_contra hne
      exact not_lt_of_ge (hw w_min) (huniq w hne)
  simpa using tendsto_nearRedDim_dominant_finset G hu np {w_min} hS (Finset.mem_singleton_self _)

/-- Expresses `compactifiedSimplifiedIntegrand` directly via `nearRedDimObjective G u (np α) w`
and the non-compactified Symanzik factor in `Dnc` dimensions. -/
theorem compactifiedSimplifiedIntegrand_eq_nearRedDimObjective (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (mass : Fin (L + n) → ℝ) (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc))
    (np : Fin d → Fin n → ℤ) {u : Fin (L + n) → ℝ} (hu : ∀ i, 0 < u i) :
    compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u =
      C_G *
        (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
        (Real.exp (- (symanzikV G u p / symanzikU G u)) /
          (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
        ∏ α : Fin d,
          ((1 / (Llen α) ^ L) *
            ∑' w : Fin L → ℤ,
              Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
                nearRedDimObjective G u (np α) w)) := by
  rw [compactifiedSimplifiedIntegrand_def, symanzikV_fullExternalMomentum, add_div, neg_add,
    Real.exp_add, mul_div_right_comm (Real.exp (- (symanzikV G u p / symanzikU G u)))]
  have hV_scale : ∀ α : Fin d,
      symanzikV G u (fun v ↦ matsubaraFreq (Llen α) (np α v)) =
        (4 * Real.pi ^ 2 / (Llen α) ^ 2) * symanzikV G u (fun v ↦ (np α v : ℝ)) := by
    intro α
    rw [symanzikV_real, symanzikV_real, ← mul_assoc]
    simp only [matsubaraFreq_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hexp_prod :
      Real.exp (- ((∑ α : Fin d,
          symanzikV G u (fun v ↦ matsubaraFreq (Llen α) (np α v))) / symanzikU G u)) =
        ∏ α : Fin d, Real.exp (-(4 * Real.pi ^ 2 / (Llen α) ^ 2) *
          (symanzikV G u (fun v ↦ (np α v : ℝ)) / symanzikU G u)) := by
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    rw [hV_scale α]; congr 1; ring
  rw [hexp_prod, ← mul_assoc (C_G * _), mul_assoc (C_G * _ * _), ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun α _ ↦ ?_
  rw [mul_left_comm, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun w ↦ ?_
  rw [← Real.exp_add, nearRedDimObjective_eq G hT hu (np α) w]
  congr 1
  ring

/-! ### Static Zero-Mode Reduction -/

/-- Leading zero-mode Schwinger integrand over `u : Fin (L + n) → ℝ` retaining only the shifted
internal zero mode `w = 0` in each compactified direction. -/
def nearRedDimLeadingIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) : ℝ :=
  C_G *
    (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
      (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
    (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
      (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
    ∏ α : Fin d,
      ((1 / (Llen α) ^ L) *
        Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
          dotProduct (nearRedDimShift G u (np α))
            (loopMatrix G u *ᵥ nearRedDimShift G u (np α))))

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearRedDimLeadingIntegrand`. -/
theorem nearRedDimLeadingIntegrand_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) :
    nearRedDimLeadingIntegrand Dnc C_G G mass Llen p np u =
      C_G *
        (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
        (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
          (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
        ∏ α : Fin d,
          ((1 / (Llen α) ^ L) *
            Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              dotProduct (nearRedDimShift G u (np α))
                (loopMatrix G u *ᵥ nearRedDimShift G u (np α)))) := by
  rfl

/-- Static zero-mode integrand identity: at `np = 0`, retaining only the internal zero mode
`w = 0` gives `(1 / (∏ α, Llen α)^L)` times the `Dnc`-dimensional `bulkSchwingerIntegrand`. -/
theorem nearRedDimLeadingIntegrand_np_zero (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (u : Fin (L + n) → ℝ) :
    nearRedDimLeadingIntegrand Dnc C_G G mass Llen p 0 u =
      (1 / (∏ α : Fin d, Llen α) ^ L) * bulkSchwingerIntegrand Dnc 0 C_G G mass p u := by
  have hq : (fun v : Fin n ↦ ((0 : Fin n → ℤ) v : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
  have hshift0 : nearRedDimShift G u 0 = 0 := by
    ext ℓ
    rw [nearRedDimShift_def, hq, loopLinearVec_zero, Matrix.mulVec_zero]
    simp
  have hV0 : symanzikV G u (fullExternalMomentum Llen p 0) = symanzikV G u p := by
    rw [symanzikV_fullExternalMomentum]
    simp [symanzikV_real]
  have hprod : (∏ α : Fin d, (1 / (Llen α) ^ L)) = 1 / (∏ α : Fin d, Llen α) ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
  rw [nearRedDimLeadingIntegrand_def, bulkSchwingerIntegrand_def, hV0]
  simp only [Pi.zero_apply, hshift0, Matrix.mulVec_zero, dotProduct_zero, mul_zero, Real.exp_zero,
    mul_one, add_zero, hprod]
  ring

/-- Static zero-mode amplitude identity: integrating the zero-mode integrand at `np = 0` over
`(0, ∞)^{L + n}` yields `(1 / (∏ α, Llen α)^L)` times `bulkSchwingerAmplitude`. -/
theorem integral_nearRedDimLeadingIntegrand_np_zero (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) :
    (∫ u in posOrthant (L + n), nearRedDimLeadingIntegrand Dnc C_G G mass Llen p 0 u) =
      (1 / (∏ α : Fin d, Llen α) ^ L) * bulkSchwingerAmplitude Dnc 0 C_G G mass p := by
  simp_rw [nearRedDimLeadingIntegrand_np_zero, integral_const_mul, bulkSchwingerAmplitude_def]

/-- Small-length limit at `np = 0`: as `Llen l α → 0⁺` for every `α : Fin d`,
`(∏ α, (Llen l α)^L) * compactifiedSimplifiedIntegrand Dnc C_G G mass (Llen l) p 0 u` converges to
`bulkSchwingerIntegrand Dnc 0 C_G G mass p u` for every `u ∈ posOrthant (L + n)`. -/
theorem tendsto_compactifiedSimplifiedIntegrand_np_zero {ι : Type*} {flt : Filter ι}
    (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : ι → Fin d → ℝ)
    (hLlen : ∀ α : Fin d, Tendsto (fun l ↦ Llen l α) flt (nhdsWithin 0 (Ioi 0)))
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) {u : Fin (L + n) → ℝ}
    (hu : u ∈ posOrthant (L + n)) :
    Tendsto
      (fun l ↦ (∏ α : Fin d, (Llen l α) ^ L) *
        compactifiedSimplifiedIntegrand Dnc C_G G mass (Llen l) p 0 u)
      flt (nhds (bulkSchwingerIntegrand Dnc 0 C_G G mass p u)) := by
  have hu_pos : ∀ i, 0 < u i := mem_posOrthant.mp hu
  have hq0 : (fun v : Fin n ↦ ((0 : Fin n → ℤ) v : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
  have hobj_w : ∀ w : Fin L → ℤ, nearRedDimObjective G u 0 w =
      dotProduct (fun ℓ ↦ (w ℓ : ℝ)) (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ)) := fun w ↦ by
    rw [nearRedDimObjective_def, hq0, loopLinearVec_zero, treeQuadForm_zero, Matrix.mulVec_zero,
      dotProduct_zero, sub_zero, zero_add]
    simp only [Pi.zero_apply, sub_zero]
  have htheta_lim : ∀ α : Fin d,
      Tendsto
        (fun l ↦ ∑' w : Fin L → ℤ,
          Real.exp (-(4 * Real.pi ^ 2 / (Llen l α) ^ 2) *
            dotProduct (fun ℓ ↦ (w ℓ : ℝ)) (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ))))
        flt (nhds 1) := fun α ↦ by
    refine ((tendsto_nearRedDim_dominant G hu_pos 0 0 fun w hw ↦
      nearRedDimObjective_np_zero G hu_pos hw).comp (hLlen α)).congr fun l ↦ ?_
    dsimp only [Function.comp_def]
    simp_rw [hobj_w]
    simp
  have hprod_lim :
      Tendsto
        (fun l ↦ ∏ α : Fin d,
          ∑' w : Fin L → ℤ,
            Real.exp (-(4 * Real.pi ^ 2 / (Llen l α) ^ 2) *
              dotProduct (fun ℓ ↦ (w ℓ : ℝ)) (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ))))
        flt (nhds 1) := by
    classical
    refine (Finset.univ : Finset (Fin d)).induction_on (by simp [tendsto_const_nhds]) ?_
    intro α s hα ih
    simpa [Finset.prod_insert hα] using (htheta_lim α).mul ih
  have hconst_lim := hprod_lim.const_mul (bulkSchwingerIntegrand Dnc 0 C_G G mass p u)
  rw [mul_one] at hconst_lim
  have hev_pos : ∀ᶠ l in flt, ∀ α : Fin d, 0 < Llen l α :=
    Filter.eventually_all.mpr fun α ↦ (hLlen α).eventually self_mem_nhdsWithin
  refine hconst_lim.congr' ?_
  filter_upwards [hev_pos] with l hl
  have hV0 : symanzikV G u (fullExternalMomentum (Llen l) p 0) = symanzikV G u p := by
    rw [symanzikV_fullExternalMomentum]; simp [symanzikV_real]
  have hprod_eq :
      (∏ α : Fin d, (Llen l α) ^ L) *
        (∏ α : Fin d, (1 / (Llen l α) ^ L) *
          ∑' w : Fin L → ℤ,
            Real.exp (-(4 * Real.pi ^ 2 / (Llen l α) ^ 2) *
              dotProduct
                (fun ℓ ↦ (w ℓ : ℝ) -
                  ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ ((0 : ℤ) : ℝ))) ℓ)
                (loopMatrix G u *ᵥ
                  fun ℓ ↦ (w ℓ : ℝ) -
                    ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ ((0 : ℤ) : ℝ))) ℓ))) =
      ∏ α : Fin d,
        ∑' w : Fin L → ℤ,
          Real.exp (-(4 * Real.pi ^ 2 / (Llen l α) ^ 2) *
            dotProduct (fun ℓ ↦ (w ℓ : ℝ)) (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    have hne : (Llen l α) ^ L ≠ 0 := pow_ne_zero L (hl α).ne'
    have hq'' : (fun v : Fin n ↦ ((0 : ℤ) : ℝ)) = 0 := funext fun _ ↦ Int.cast_zero
    rw [hq'', loopLinearVec_zero, Matrix.mulVec_zero]
    simp only [Pi.zero_apply, sub_zero]
    field_simp [hne]
  rw [compactifiedSimplifiedIntegrand_def, bulkSchwingerIntegrand_def, hV0]
  simp only [Nat.add_zero, Pi.zero_apply]
  rw [← hprod_eq]
  ring

end Papers.arxiv_2105_14425

end
