module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.NearRedDimRepresentation

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2105_14425.JacobiTheta
import Papers.arxiv_2105_14425.ProperTimeIntegrals
import Papers.arxiv_2105_14425.SymanzikTwoTrees

/-!
# Shifted Lattice Split and Sectorized Epstein-Zeta Representation

Formalization of the shifted internal-mode decomposition and sectorized Epstein-zeta parametric
representation (``) for spin-0 Feynman amplitudes near dimensional
reduction (`arXiv:2105.14425v2`, Section 3, lines 446–504), under standard Lean axioms:

1. **Integer mode-shift reindexing (`Eqs. 448–463`)**: shifting internal loop Matsubara modes by
   `round (M⁻¹ B̃_α)` centers the quadratic exponent around `nearRedDimShift`
   (`Z̃_α ∈ [-1/2, 1/2]^L`) and preserves the lattice series via `Equiv.addRight`.
2. **Joint-lattice product expansion and zero/nonzero split (`Eqs. 468–480`)**: decomposition of
   `compactifiedSimplifiedIntegrand` into `nearRedDimLeadingIntegrand` (`w = 0`) plus
   `nearRedDimSubdominantIntegrand` (`{w : Fin d → Fin L → ℤ // w ≠ 0}`), with explicit `d = 1`
   single-factor specialization.
3. **Sectorized proper-time Gamma integration (``)**: strict
   positivity of the barred mass-momentum denominator, unconditional summability of the
   Epstein-zeta series `nearRedDimSeriesTerm` via Jacobi-theta ultraviolet majorization and
   Tonelli's theorem, radial proper-time integration to `nearRedDimAngularIntegrand`, and full
   positive-orthant reduction of `compactifiedSimplifiedAmplitude` to the unit cube `(0, 1)^m`.

## Main declarations

- `Papers.arxiv_2105_14425.nearRedDimObjective_add_round_eq`,
  `Papers.arxiv_2105_14425.tsum_exp_nearRedDimShift_eq`,
  `Papers.arxiv_2105_14425.summable_exp_nearRedDimShift`
- `Papers.arxiv_2105_14425.nearRedDimSubdominantIntegrand`,
  `Papers.arxiv_2105_14425.compactifiedSimplifiedIntegrand_eq_leading_add_subdominant`,
  `Papers.arxiv_2105_14425.nearRedDimSubdominantIntegrand_fin_one`
- `Papers.arxiv_2105_14425.summable_nearRedDimSeriesTerm`
- `Papers.arxiv_2105_14425.integrableOn_nearRedDimAngularIntegrand`,
`Papers.arxiv_2105_14425.compactifiedSimplifiedAmplitude_eq_integral_nearRedDimAngularIntegrand`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`),
Section 3 (``, lines 446–504), including ``.

## Formalization Notes

For `d ≥ 2`, separating the global zero mode `w = 0` from the product `∏_α ∑_{w_α}` yields a joint
nonzero sum over `{w : Fin d → Fin L → ℤ // w ≠ 0}` summing the Matsubara quadratic forms across
all compactified directions `α : Fin d` (matching `` verbatim when
`d = 1`). Counterexamples are formalized in `Errata.lean`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2105_14425

/-! ### 1. Integer Mode-Shift Reindexing (`Eqs. 448–463`) -/

/-- Shifting `w : Fin L → ℤ` by `round (M⁻¹ B̃_α)` expresses `nearRedDimObjective` in terms of
`nearRedDimShift G u np`. -/
theorem nearRedDimObjective_add_round_eq {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (u : Fin (L + n) → ℝ)
    (np : Fin n → ℤ) (w : Fin L → ℤ) :
    nearRedDimObjective G u np
        (fun ℓ ↦ w ℓ + round (((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ)) =
      treeQuadForm G u (fun v ↦ (np v : ℝ)) -
        dotProduct (loopLinearVec G u (fun v ↦ (np v : ℝ)))
          ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) +
        dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)
          (loopMatrix G u *ᵥ ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)) := by
  rw [nearRedDimObjective_def]
  have h : (fun ℓ : Fin L ↦ ((w ℓ + round (((loopMatrix G u)⁻¹ *ᵥ
      loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ) : ℤ) : ℝ) -
      ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ) =
      (fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np := by
    ext ℓ; rw [Pi.sub_apply, nearRedDimShift_def, Int.cast_add]; ring
  rw [h]

/-- Reindexing `w : Fin L → ℤ` by `Equiv.addRight (fun ℓ ↦ round ((M⁻¹ B̃_α) ℓ))` centers the
internal Matsubara lattice series around `nearRedDimShift G u np`. -/
theorem tsum_exp_nearRedDimShift_eq {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (u : Fin (L + n) → ℝ)
    (Lα : ℝ) (np : Fin n → ℤ) :
    (∑' w : Fin L → ℤ, Real.exp (- (4 * Real.pi ^ 2 / Lα ^ 2) *
        dotProduct (fun ℓ ↦ (w ℓ : ℝ) -
            ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ)
          (loopMatrix G u *ᵥ fun ℓ ↦ (w ℓ : ℝ) -
            ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ))) =
      ∑' w : Fin L → ℤ, Real.exp (- (4 * Real.pi ^ 2 / Lα ^ 2) *
        dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)
          (loopMatrix G u *ᵥ ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np))) := by
  let y : Fin L → ℤ :=
    fun ℓ ↦ round (((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ)
  rw [← (Equiv.addRight y).tsum_eq]
  refine tsum_congr fun w ↦ ?_
  have h : (fun ℓ : Fin L ↦ (((Equiv.addRight y w) ℓ : ℤ) : ℝ) -
      ((loopMatrix G u)⁻¹ *ᵥ loopLinearVec G u (fun v ↦ (np v : ℝ))) ℓ) =
      (fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np := by
    ext ℓ; change ((w ℓ + y ℓ : ℤ) : ℝ) - _ = ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np) ℓ
    rw [Pi.sub_apply, nearRedDimShift_def, Int.cast_add]; dsimp [y]; ring
  rw [h]

private lemma summable_exp_neg_quadForm_shift {L : ℕ} {Y : Matrix (Fin L) (Fin L) ℝ}
    (hY : Y.PosDef) {τ : ℝ} (hτ : 0 < τ) (z : Fin L → ℝ) :
    Summable fun w : Fin L → ℤ ↦
      Real.exp (-τ * dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - z) (Y *ᵥ ((fun ℓ ↦ (w ℓ : ℝ)) - z))) := by
  refine (summable_cexp_neg_quadraticForm hY (div_pos hτ Real.pi_pos) (-z) 0).norm.congr
    fun w ↦ ?_
  rw [Complex.norm_exp]; congr 1
  let q : ℝ := dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - z) (Y *ᵥ ((fun ℓ ↦ (w ℓ : ℝ)) - z))
  have hvec : (fun i ↦ (w i : ℝ) + (-z) i) = (fun ℓ ↦ (w ℓ : ℝ)) - z :=
    funext fun _ ↦ (sub_eq_add_neg _ _).symm
  simp only [hvec, zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero]
  change (-Real.pi * ((τ / Real.pi : ℝ) : ℂ) * (q : ℂ)).re = -τ * q
  rw [show (-Real.pi * ((τ / Real.pi : ℝ) : ℂ) * (q : ℂ)) = ((-τ * q : ℝ) : ℂ) by
    push_cast; field_simp [Real.pi_ne_zero], Complex.ofReal_re]

/-- Summability of the shifted internal Matsubara lattice series for `u ∈ posOrthant (L + n)` and
`0 < Lα`. -/
theorem summable_exp_nearRedDimShift {n L : ℕ}
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) {u : Fin (L + n) → ℝ}
    (hu : u ∈ posOrthant (L + n)) {Lα : ℝ} (hLα : 0 < Lα) (np : Fin n → ℤ) :
    Summable fun w : Fin L → ℤ ↦ Real.exp (- (4 * Real.pi ^ 2 / Lα ^ 2) *
      dotProduct ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np)
        (loopMatrix G u *ᵥ ((fun ℓ ↦ (w ℓ : ℝ)) - nearRedDimShift G u np))) :=
  summable_exp_neg_quadForm_shift (posDef_loopMatrix G (mem_posOrthant.mp hu))
    (by positivity) (nearRedDimShift G u np)

/-! ### 2. Joint-Lattice Product Expansion and Zero/Nonzero Split (`Eqs. 468–480`) -/

private lemma summable_and_tsum_prod_pi_nonneg {d : ℕ} {ι : Type*}
    (f : Fin d → ι → ℝ) (h0 : ∀ α a, 0 ≤ f α a) (hf : ∀ α, Summable (f α)) :
    (Summable fun w : Fin d → ι ↦ ∏ α : Fin d, f α (w α)) ∧
      (∑' w : Fin d → ι, ∏ α : Fin d, f α (w α)) = ∏ α : Fin d, ∑' a : ι, f α a := by
  induction d with
  | zero => refine ⟨(hasSum_fintype _).summable, by rw [tsum_fintype]; simp [Finset.univ_unique]⟩
  | succ d ih =>
    obtain ⟨htail_sum, htail_eq⟩ :=
      ih (fun j ↦ f j.succ) (fun j a ↦ h0 j.succ a) (fun j ↦ hf j.succ)
    have hf0 : Summable fun a ↦ ‖f 0 a‖ :=
      (hf 0).congr fun a ↦ (Real.norm_of_nonneg (h0 0 a)).symm
    have htail_norm : Summable fun w : Fin d → ι ↦ ‖∏ j : Fin d, f j.succ (w j)‖ :=
      htail_sum.congr fun w ↦
        (Real.norm_of_nonneg (Finset.prod_nonneg fun j _ ↦ h0 j.succ (w j))).symm
    let e : (ι × (Fin d → ι)) ≃ (Fin (d + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
    have hprod (p : ι × (Fin d → ι)) :
        (∏ α : Fin (d + 1), f α (e p α)) = f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      rw [Fin.prod_univ_succ]; simp [e]
    refine ⟨e.summable_iff.mp ((summable_mul_of_summable_norm hf0 htail_norm).congr
      fun p ↦ (hprod p).symm), ?_⟩
    rw [← e.tsum_eq]; simp_rw [hprod]
    rw [← tsum_mul_tsum_of_summable_norm hf0 htail_norm, htail_eq, Fin.prod_univ_succ]

private lemma tsum_split_zero_compl_real {β : Type*} [Zero β] {f : β → ℝ} (hf : Summable f) :
    (∑' w : β, f w) = f 0 + ∑' w : {w : β // w ≠ 0}, f w.1 := by
  classical
  rw [← hf.tsum_subtype_add_tsum_subtype_compl ({0} : Set β)]
  congr 1
  rw [show ({0} : Set β) = (({0} : Finset β) : Set β) by simp, Finset.tsum_subtype',
    Finset.sum_singleton]

/-- Subdominant nonzero-mode Schwinger integrand over `u : Fin (L + n) → ℝ`, summing over joint
nonzero internal Matsubara mode tuples `{w : Fin d → Fin L → ℤ // w ≠ 0}`. -/
def nearRedDimSubdominantIntegrand (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) : ℝ :=
  C_G * (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
      (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
    (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
      (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
    ((1 / (∏ α : Fin d, Llen α) ^ L) *
      ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
        Real.exp (- ∑ α : Fin d, (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
          dotProduct ((fun ℓ ↦ (w.1 α ℓ : ℝ)) - nearRedDimShift G u (np α))
            (loopMatrix G u *ᵥ ((fun ℓ ↦ (w.1 α ℓ : ℝ)) - nearRedDimShift G u (np α)))))

/-- Definitional expansion of `Papers.arxiv_2105_14425.nearRedDimSubdominantIntegrand`. -/
theorem nearRedDimSubdominantIntegrand_def (Dnc : ℕ) {d n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin d → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) :
    nearRedDimSubdominantIntegrand Dnc C_G G mass Llen p np u =
      C_G * (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
        (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
          (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
        ((1 / (∏ α : Fin d, Llen α) ^ L) *
          ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
            Real.exp (- ∑ α : Fin d, (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
              dotProduct ((fun ℓ ↦ (w.1 α ℓ : ℝ)) - nearRedDimShift G u (np α))
                (loopMatrix G u *ᵥ ((fun ℓ ↦ (w.1 α ℓ : ℝ)) - nearRedDimShift G u (np α))))) := by
  rfl

/-- **Near-Dimensional-Reduction Shifted Lattice Split**:
for positive compactification lengths `∀ α, 0 < Llen α` and Schwinger parameters
`u ∈ posOrthant (L + n)`, `compactifiedSimplifiedIntegrand` splits into
`nearRedDimLeadingIntegrand` (`w = 0`) plus `nearRedDimSubdominantIntegrand` (`w ≠ 0`). -/
theorem compactifiedSimplifiedIntegrand_eq_leading_add_subdominant (Dnc : ℕ) {d n L : ℕ}
    (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {u : Fin (L + n) → ℝ} (hu : u ∈ posOrthant (L + n)) :
    compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np u =
      nearRedDimLeadingIntegrand Dnc C_G G mass Llen p np u +
        nearRedDimSubdominantIntegrand Dnc C_G G mass Llen p np u := by
  let f : Fin d → (Fin L → ℤ) → ℝ := fun α v ↦ Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
    dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) - nearRedDimShift G u (np α))
      (loopMatrix G u *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) - nearRedDimShift G u (np α))))
  obtain ⟨hf_sum, hf_prod⟩ := summable_and_tsum_prod_pi_nonneg f
    (fun _ _ ↦ (Real.exp_pos _).le) (fun α ↦ summable_exp_nearRedDimShift G hu (hLlen α) (np α))
  have hprod_term (w : Fin d → Fin L → ℤ) :
      (∏ α : Fin d, f α (w α)) = Real.exp (- ∑ α : Fin d, (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
        dotProduct ((fun ℓ ↦ (w α ℓ : ℝ)) - nearRedDimShift G u (np α))
          (loopMatrix G u *ᵥ ((fun ℓ ↦ (w α ℓ : ℝ)) - nearRedDimShift G u (np α)))) := by
    simp only [f, ← Real.exp_sum]; congr 1; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hprod_len : (∏ α : Fin d, (1 / (Llen α) ^ L)) = 1 / (∏ α : Fin d, Llen α) ^ L := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
  have hf_zero : (∏ α : Fin d, (1 / (Llen α) ^ L)) * (∏ α : Fin d, f α 0) =
      ∏ α : Fin d, ((1 / (Llen α) ^ L) * Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) *
        dotProduct (nearRedDimShift G u (np α))
          (loopMatrix G u *ᵥ nearRedDimShift G u (np α)))) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun α _ ↦ ?_
    congr 1; dsimp only [f]
    have h0 : ((fun ℓ : Fin L ↦ ((0 : Fin L → ℤ) ℓ : ℝ)) - nearRedDimShift G u (np α)) =
        - nearRedDimShift G u (np α) := funext fun _ ↦ by simp
    rw [h0, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  rw [compactifiedSimplifiedIntegrand_def, nearRedDimLeadingIntegrand_def,
    nearRedDimSubdominantIntegrand_def]
  simp_rw [tsum_exp_nearRedDimShift_eq]
  change _ * (∏ α : Fin d, ((1 / (Llen α) ^ L) * ∑' v : Fin L → ℤ, f α v)) = _
  rw [Finset.prod_mul_distrib, ← hf_prod, tsum_split_zero_compl_real hf_sum, mul_add, mul_add]
  have h0_apply : (0 : Fin d → Fin L → ℤ) = fun _ ↦ 0 := rfl
  rw [h0_apply, hf_zero, hprod_len]
  simp_rw [hprod_term]

/-- Single-compactified-dimension (`d = 1`) specialization of `nearRedDimSubdominantIntegrand`,
reducing the joint nonzero tuple sum to `{w : Fin L → ℤ // w ≠ 0}`. -/
theorem nearRedDimSubdominantIntegrand_fin_one (Dnc : ℕ) {n L : ℕ} (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (mass : Fin (L + n) → ℝ)
    (Llen : Fin 1 → ℝ) (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin 1 → Fin n → ℤ)
    (u : Fin (L + n) → ℝ) :
    nearRedDimSubdominantIntegrand Dnc C_G G mass Llen p np u =
      C_G * (Real.exp (- ∑ i : Fin (L + n), u i * (mass i) ^ 2) /
          (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2)) *
        (Real.exp (- (symanzikV G u (fullExternalMomentum Llen p np) / symanzikU G u)) /
          (symanzikU G u) ^ ((Dnc : ℝ) / 2)) *
        ((1 / (Llen 0) ^ L) * ∑' w : {w : Fin L → ℤ // w ≠ 0},
          Real.exp (- (4 * Real.pi ^ 2 / (Llen 0) ^ 2) *
            dotProduct ((fun ℓ ↦ (w.1 ℓ : ℝ)) - nearRedDimShift G u (np 0))
              (loopMatrix G u *ᵥ ((fun ℓ ↦ (w.1 ℓ : ℝ)) - nearRedDimShift G u (np 0))))) := by
  rw [nearRedDimSubdominantIntegrand_def, Fin.prod_univ_one]
  congr 2
  let e : {w : Fin 1 → Fin L → ℤ // w ≠ 0} ≃ {w : Fin L → ℤ // w ≠ 0} :=
    { toFun := fun w ↦ ⟨w.1 0, fun h0 ↦ w.2 (funext fun α ↦ Subsingleton.elim α 0 ▸ h0)⟩
      invFun := fun w ↦ ⟨fun _ ↦ w.1, fun h0 ↦ w.2 (congrFun h0 0)⟩
      left_inv := fun w ↦ Subtype.ext (funext fun α ↦ congrArg w.1 (Subsingleton.elim 0 α))
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [← e.tsum_eq]
  refine tsum_congr fun w ↦ ?_
  have hew : (e w).1 = w.1 0 := rfl
  rw [Fin.sum_univ_one, hew]; congr 1
  ring

/-! ### 3. Sectorized Proper-Time Gamma Integration (``) -/

private lemma barredMassSq_pos {m : ℕ} {mass : Fin (m + 1) → ℝ} (hmass : ∀ i, 0 < mass i)
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) : 0 < barredMassSq mass t :=
  Finset.sum_pos
    (fun i _ ↦ mul_pos (unitSectorCoord_pos m (mem_unitCube.mp ht) i) (sq_pos_of_pos (hmass i)))
    Finset.univ_nonempty

private lemma barredV_castEdges_nonneg {n L m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    (q : Fin n → E) {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    0 ≤ barredV (castEdges hI G) q t := by
  have hconn := spanningTreeFinset_castEdges_nonempty hI G
    ⟨trailingTreeEdges n L, (isTrailingSpanningTree_iff G).mp hT⟩
  rw [barredV_def, symanzikV_eq_symanzikVTree (castEdges hI G) hconn
    (unitSectorCoord_pos m (mem_unitCube.mp ht)) q, symanzikVTree_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _)
    (Finset.prod_nonneg fun i _ ↦ (unitSectorCoord_pos m (mem_unitCube.mp ht) i).le)

private lemma barredMassSq_add_barredV_div_barredU_pos {Dnc d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i) (Llen : Fin d → ℝ)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    0 < barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
      barredV (castEdges hI G) (fullExternalMomentum Llen p np) t / barredU (castEdges hI G) t :=
  add_pos_of_pos_of_nonneg (barredMassSq_pos (fun i ↦ hmass (Fin.cast hI.symm i)) ht)
    (div_nonneg (barredV_castEdges_nonneg hI G hT (fullExternalMomentum Llen p np) ht)
      (barredU_castEdges_pos hI G hT (mem_unitCube.mp ht)).le)

private lemma nu_red_pos {Dnc d L m : ℕ}
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ)) :
    0 < (m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2 := by
  have hdL : 0 ≤ (d : ℝ) * (L : ℝ) / 2 := by positivity
  have h : ((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) -
      ((m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2) = (d : ℝ) * (L : ℝ) / 2 := by
    push_cast; ring
  linarith [sub_pos.mpr hν]

private def barredModeQuad {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (Lα : ℝ) (np : Fin n → ℤ)
    (t : Fin m → ℝ) (v : Fin L → ℤ) : ℝ :=
  dotProduct ((fun ℓ ↦ matsubaraFreq Lα (v ℓ)) - barredZ hI G Lα np t)
    (barredM hI G t *ᵥ ((fun ℓ ↦ matsubaraFreq Lα (v ℓ)) - barredZ hI G Lα np t))

private lemma barredModeQuad_eq_barredZtilde {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (Lα : ℝ) (np : Fin n → ℤ)
    (t : Fin m → ℝ) (v : Fin L → ℤ) :
    barredModeQuad hI G Lα np t v = (4 * Real.pi ^ 2 / Lα ^ 2) *
      dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G np t)
        (barredM hI G t *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G np t)) := by
  have hvec : ((fun ℓ ↦ matsubaraFreq Lα (v ℓ)) - barredZ hI G Lα np t) =
      (2 * Real.pi / Lα) • ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G np t) := by
    ext ℓ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, matsubaraFreq_apply, barredZ_def]
    ring
  rw [barredModeQuad, hvec, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]
  generalize dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G np t)
    (barredM hI G t *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G np t)) = q
  ring

private lemma barredModeQuad_nonneg {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (Lα : ℝ) (np : Fin n → ℤ)
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) (v : Fin L → ℤ) :
    0 ≤ barredModeQuad hI G Lα np t v := by
  rw [barredModeQuad]
  by_cases hx : ((fun ℓ ↦ matsubaraFreq Lα (v ℓ)) - barredZ hI G Lα np t) = 0
  · rw [hx]; simp
  · exact ((posDef_barredM hI G (mem_unitCube.mp ht)).dotProduct_mulVec_pos hx).le

private lemma barredModeQuad_zero {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (Lα : ℝ) (np : Fin n → ℤ)
    (t : Fin m → ℝ) :
    barredModeQuad hI G Lα np t 0 =
      dotProduct (barredZ hI G Lα np t) (barredM hI G t *ᵥ barredZ hI G Lα np t) := by
  have h0 : ((fun ℓ : Fin L ↦ matsubaraFreq Lα ((0 : Fin L → ℤ) ℓ)) - barredZ hI G Lα np t) =
      - barredZ hI G Lα np t := funext fun _ ↦ by simp
  rw [barredModeQuad, h0, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

private lemma summable_exp_barredModeQuad {n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) {Lα : ℝ} (hLα : 0 < Lα)
    (np : Fin n → ℤ) {t : Fin m → ℝ} (ht : t ∈ unitCube m) {s : ℝ} (hs : 0 < s) :
    Summable fun v : Fin L → ℤ ↦ Real.exp (- s * barredModeQuad hI G Lα np t v) := by
  have hc : 0 < s * (4 * Real.pi ^ 2 / Lα ^ 2) := by positivity
  refine (summable_exp_neg_quadForm_shift (posDef_barredM hI G (mem_unitCube.mp ht)) hc
    (barredZtilde hI G np t)).congr fun v ↦ ?_
  rw [barredModeQuad_eq_barredZtilde]; congr 1
  generalize dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G np t)
    (barredM hI G t *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G np t)) = q
  ring

private lemma theta_small_s_bound {L : ℕ} {Y : Matrix (Fin L) (Fin L) ℝ} (hY : Y.PosDef)
    {c : ℝ} (hc : 0 < c) (z : Fin L → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      (∑' v : Fin L → ℤ, Real.exp (- (s * c) *
        dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) - z) (Y *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) - z)))) ≤
        K * s ^ (-(L : ℝ) / 2) := by
  let τ₀ : ℝ := c / Real.pi
  have hτ₀ : 0 < τ₀ := div_pos hc Real.pi_pos
  have hdet : 0 < Y.det := hY.det_pos
  have hdual_sum : Summable fun a : Fin L → ℤ ↦
      Real.exp (- (Real.pi / τ₀) *
        dotProduct (fun i ↦ (a i : ℝ)) (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ))) := by
    simpa [sub_zero, div_eq_mul_inv] using
      summable_exp_neg_quadForm_shift hY.inv (div_pos Real.pi_pos hτ₀) 0
  let C_dual : ℝ := ∑' a : Fin L → ℤ,
    Real.exp (- (Real.pi / τ₀) * dotProduct (fun i ↦ (a i : ℝ)) (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ)))
  have hC_dual : 0 ≤ C_dual := tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  let K : ℝ := τ₀ ^ (-(L : ℝ) / 2) * Y.det ^ (-(1 : ℝ) / 2) * C_dual
  refine ⟨K, by positivity, fun {s} hs hs1 ↦ ?_⟩
  have hτs : 0 < s * τ₀ := mul_pos hs hτ₀
  have hlhs : ((∑' v : Fin L → ℤ, Real.exp (- (s * c) *
      dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) - z) (Y *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) - z))) : ℝ) : ℂ) =
      ∑' a : Fin L → ℤ, Complex.exp (-Real.pi * (s * τ₀ : ℝ) *
        dotProduct (fun i ↦ (a i : ℝ) + (-z) i) (Y *ᵥ fun i ↦ (a i : ℝ) + (-z) i) +
        2 * Real.pi * Complex.I * dotProduct (0 : Fin L → ℝ) (fun i ↦ (a i : ℝ))) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun a ↦ ?_
    rw [Complex.ofReal_exp]; congr 1
    have hvec : (fun i ↦ (a i : ℝ) + (-z) i) = (fun ℓ ↦ (a ℓ : ℝ)) - z :=
      funext fun _ ↦ (sub_eq_add_neg _ _).symm
    simp only [hvec, zero_dotProduct, Complex.ofReal_zero, mul_zero, add_zero, τ₀]
    push_cast; field_simp [Real.pi_ne_zero]
  have hnorm_eq := congrArg (‖·‖) (hlhs.trans (tsum_cexp_neg_quadraticForm hY hτs (-z) 0))
  rw [Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)] at hnorm_eq
  rw [hnorm_eq, show Complex.exp (-2 * Real.pi * Complex.I * dotProduct (0 : Fin L → ℝ) (-z)) = 1
    by simp, one_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hτs.le _) (Real.rpow_nonneg hdet.le _))]
  let term : (Fin L → ℤ) → ℂ := fun a ↦
    Complex.exp (-Real.pi / (s * τ₀ : ℝ) *
        dotProduct (fun i ↦ (a i : ℝ) - (0 : Fin L → ℝ) i)
          (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ) - (0 : Fin L → ℝ) i) +
      2 * Real.pi * Complex.I * dotProduct (fun i ↦ (a i : ℝ)) (-z))
  have hnorm_term (a : Fin L → ℤ) :
      ‖term a‖ = Real.exp (-(Real.pi / (s * τ₀)) *
        dotProduct (fun i ↦ (a i : ℝ)) (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ))) := by
    dsimp only [term]; rw [Complex.norm_exp]; congr 1; simp only [Pi.zero_apply, sub_zero]
    generalize dotProduct (fun i ↦ (a i : ℝ)) (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ)) = q₁
    generalize dotProduct (fun i ↦ (a i : ℝ)) (-z) = q₂
    have hcast : -(Real.pi : ℂ) / ((s * τ₀ : ℝ) : ℂ) * (q₁ : ℝ) +
        2 * Real.pi * Complex.I * (q₂ : ℝ) =
        ((-(Real.pi / (s * τ₀)) * q₁ : ℝ) : ℂ) + ((2 * Real.pi * q₂ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcast, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
      add_zero]
  have hsum_c : Summable fun a ↦ ‖term a‖ :=
    (summable_exp_neg_quadForm_shift hY.inv (div_pos Real.pi_pos hτs) 0).congr fun a ↦ by
      rw [hnorm_term a]; simp [sub_zero]
  have htsum_le : ‖∑' a, term a‖ ≤ C_dual := by
    refine (norm_tsum_le_tsum_norm hsum_c).trans (Summable.tsum_le_tsum (fun a ↦ ?_) hsum_c
      hdual_sum)
    rw [hnorm_term a]; refine Real.exp_le_exp.mpr ?_
    have hq_nn : 0 ≤ dotProduct (fun i ↦ (a i : ℝ)) (Y⁻¹ *ᵥ fun i ↦ (a i : ℝ)) :=
      if ha : (fun i : Fin L ↦ (a i : ℝ)) = 0 then by rw [ha]; simp
      else (hY.inv.dotProduct_mulVec_pos ha).le
    have hdiv := div_le_div_of_nonneg_left Real.pi_pos.le hτs (by nlinarith : s * τ₀ ≤ τ₀)
    nlinarith
  rw [Real.mul_rpow hs.le hτ₀.le]
  exact (mul_le_mul_of_nonneg_left htsum_le (by positivity)).trans_eq (by dsimp [K]; ring)

private lemma sum_neg_mul_eq {d : ℕ} (s : ℝ) (f : Fin d → ℝ) :
    (∑ α : Fin d, -s * f α) = -(∑ α : Fin d, f α) * s := by
  rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma summable_and_integral_tsum_properTime (Dnc : ℕ) {d n L m : ℕ}
    (hI : L + n = m + 1) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    (∑' w : Fin d → Fin L → ℤ, ∫⁻ s in Ioi (0 : ℝ),
        ‖s ^ (((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) - 1) *
          Real.exp (- (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
            barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
              barredU (castEdges hI G) t +
            ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s)‖ₑ) ≠ ⊤ := by
  let ν_red : ℝ := (m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2
  let ν_bulk : ℝ := (m + 1 : ℝ) - ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2
  have hν_bulk : 0 < ν_bulk := sub_pos.mpr hν
  have hν_red : 0 < ν_red := nu_red_pos hν
  set a : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
    barredV (castEdges hI G) (fullExternalMomentum Llen p np) t / barredU (castEdges hI G) t
  have ha : 0 < a := barredMassSq_add_barredV_div_barredU_pos hI G hT hmass Llen p np ht
  let g : (Fin d → Fin L → ℤ) → ℝ → ℝ := fun w s ↦ s ^ (ν_red - 1) *
    Real.exp (- (a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s)
  have hg_int (w : Fin d → Fin L → ℤ) : IntegrableOn (g w) (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν_red (add_pos_of_pos_of_nonneg ha
      (Finset.sum_nonneg fun α _ ↦ barredModeQuad_nonneg hI G (Llen α) (np α) ht (w α)))
  have hMbar : (barredM hI G t).PosDef := posDef_barredM hI G (mem_unitCube.mp ht)
  have hsmall_ex (α : Fin d) : ∃ K : ℝ, 0 ≤ K ∧ ∀ {s : ℝ}, 0 < s → s ≤ 1 →
      (∑' v : Fin L → ℤ, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t v)) ≤
        K * s ^ (-(L : ℝ) / 2) := by
    have hLα := hLlen α
    obtain ⟨K, hK0, hK⟩ := theta_small_s_bound hMbar (c := 4 * Real.pi ^ 2 / (Llen α) ^ 2)
      (by positivity) (barredZtilde hI G (np α) t)
    refine ⟨K, hK0, fun {s} hs hs1 ↦ (hK hs hs1).trans_eq' (tsum_congr fun v ↦ ?_)⟩
    rw [barredModeQuad_eq_barredZtilde]; congr 1
    generalize dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G (np α) t)
      (barredM hI G t *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G (np α) t)) = q
    ring
  choose K hK_nonneg hK_bound using hsmall_ex
  let C_primal : Fin d → ℝ := fun α ↦
    ∑' v : Fin L → ℤ, Real.exp (- barredModeQuad hI G (Llen α) (np α) t v)
  have hC_primal_bound (α : Fin d) {s : ℝ} (hs1 : 1 ≤ s) :
      (∑' v : Fin L → ℤ, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t v)) ≤
        C_primal α :=
    Summable.tsum_le_tsum
      (fun v ↦ Real.exp_le_exp.mpr
        (by nlinarith [barredModeQuad_nonneg hI G (Llen α) (np α) ht v]))
      (summable_exp_barredModeQuad hI G (hLlen α) (np α) ht (lt_of_lt_of_le zero_lt_one hs1))
      ((summable_exp_barredModeQuad hI G (hLlen α) (np α) ht zero_lt_one).congr fun _ ↦ by simp)
  let B : ℝ → ℝ := fun s ↦ (∏ α : Fin d, K α) * (s ^ (ν_bulk - 1) * Real.exp (-a * s)) +
    (∏ α : Fin d, C_primal α) * (s ^ (ν_red - 1) * Real.exp (-a * s))
  have hB_int : IntegrableOn B (Ioi (0 : ℝ)) :=
    ((integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν_bulk ha).const_mul _).add
      ((integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν_red ha).const_mul _)
  have hg_sum_s {s : ℝ} (hs : 0 < s) :
      Summable (fun w : Fin d → Fin L → ℤ ↦ g w s) ∧ (∑' w, g w s) ≤ B s := by
    obtain ⟨hprod_sum, hprod_eq⟩ := summable_and_tsum_prod_pi_nonneg
      (fun α v ↦ Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t v))
      (fun _ _ ↦ (Real.exp_pos _).le)
      (fun α ↦ summable_exp_barredModeQuad hI G (hLlen α) (np α) ht hs)
    have hg_rew (w : Fin d → Fin L → ℤ) : g w s = s ^ (ν_red - 1) * Real.exp (-a * s) *
        ∏ α : Fin d, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t (w α)) := by
      dsimp only [g]
      rw [← Real.exp_sum, mul_assoc, ← Real.exp_add, sum_neg_mul_eq]; congr 2; ring
    refine ⟨(hprod_sum.mul_left _).congr fun w ↦ (hg_rew w).symm, ?_⟩
    simp_rw [hg_rew]; rw [tsum_mul_left, hprod_eq]
    have hC_nn : 0 ≤ ∏ α : Fin d, C_primal α :=
      Finset.prod_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le
    have hK_nn : 0 ≤ ∏ α : Fin d, K α := Finset.prod_nonneg fun α _ ↦ hK_nonneg α
    have hB1_nn : 0 ≤ (∏ α : Fin d, K α) * (s ^ (ν_bulk - 1) * Real.exp (-a * s)) :=
      mul_nonneg hK_nn (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
    have hB2_nn : 0 ≤ (∏ α : Fin d, C_primal α) * (s ^ (ν_red - 1) * Real.exp (-a * s)) :=
      mul_nonneg hC_nn (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)
    by_cases hs1 : s ≤ 1
    · have hprod_le :
          (∏ α : Fin d, ∑' v, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t v)) ≤
            (∏ α : Fin d, K α) * s ^ (-(d : ℝ) * (L : ℝ) / 2) := by
        refine (Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
          fun α _ ↦ hK_bound α hs hs1).trans_eq ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast (s ^ (-(L : ℝ) / 2)) d, ← Real.rpow_mul hs.le]; congr 2; ring
      have hrpow_c : s ^ (ν_red - 1) * s ^ (-(d : ℝ) * (L : ℝ) / 2) = s ^ (ν_bulk - 1) := by
        rw [← Real.rpow_add hs]; congr 1; dsimp only [ν_red, ν_bulk]; push_cast; ring
      have hterm_le : s ^ (ν_red - 1) * Real.exp (-a * s) *
          (∏ α : Fin d, ∑' v, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t v)) ≤
          (∏ α : Fin d, K α) * (s ^ (ν_bulk - 1) * Real.exp (-a * s)) := by
        refine (mul_le_mul_of_nonneg_left hprod_le
          (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)).trans_eq ?_
        rw [show s ^ (ν_red - 1) * Real.exp (-a * s) *
            ((∏ α : Fin d, K α) * s ^ (-(d : ℝ) * (L : ℝ) / 2)) =
            (∏ α : Fin d, K α) *
              ((s ^ (ν_red - 1) * s ^ (-(d : ℝ) * (L : ℝ) / 2)) * Real.exp (-a * s)) by ring,
          hrpow_c]
      dsimp only [B]; linarith
    · have hprod_le :
          (∏ α : Fin d, ∑' v, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t v)) ≤
            ∏ α : Fin d, C_primal α :=
        Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
          fun α _ ↦ hC_primal_bound α (le_of_not_ge hs1)
      have hterm_le := mul_le_mul_of_nonneg_left hprod_le
        (mul_nonneg (Real.rpow_nonneg hs.le (ν_red - 1)) (Real.exp_pos (-a * s)).le)
      dsimp only [B]; linarith
  have hB_nn_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact (tsum_nonneg fun _ ↦
      mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le).trans (hg_sum_s hs).2
  have hB_lt_top := (hasFiniteIntegral_iff_ofReal hB_nn_ae).mp hB_int.hasFiniteIntegral
  change (∑' w : Fin d → Fin L → ℤ, ∫⁻ s in Ioi (0 : ℝ), ‖g w s‖ₑ) ≠ ⊤
  rw [← lintegral_tsum fun w ↦ (hg_int w).aestronglyMeasurable.eNorm]
  refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae ?_) hB_lt_top)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have h_en (w : Fin d → Fin L → ℤ) : ‖g w s‖ₑ = ENNReal.ofReal (g w s) := by
    rw [← ofReal_norm,
      Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
  simp_rw [h_en]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun _ ↦ mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le) (hg_sum_s hs).1]
  exact ENNReal.ofReal_le_ofReal (hg_sum_s hs).2

private lemma summable_nearRedDim_full (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ)) {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    Summable fun w : Fin d → Fin L → ℤ ↦
      1 / (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
        barredV (castEdges hI G) (fullExternalMomentum Llen p np) t / barredU (castEdges hI G) t +
        ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) ^
          ((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) := by
  let ν : ℝ := (m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2
  have hν_pos : 0 < ν := nu_red_pos hν
  set a : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
    barredV (castEdges hI G) (fullExternalMomentum Llen p np) t / barredU (castEdges hI G) t
  have ha : 0 < a := barredMassSq_add_barredV_div_barredU_pos hI G hT hmass Llen p np ht
  have htoReal := ENNReal.summable_toReal
    (summable_and_integral_tsum_properTime Dnc hI G hT hmass hLlen p np hν ht)
  have hint_eq (w : Fin d → Fin L → ℤ) :
      (∫⁻ s in Ioi (0 : ℝ), ‖s ^ (ν - 1) * Real.exp (- (a +
        ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s)‖ₑ).toReal =
        Real.Gamma ν *
          (1 / (a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) ^ ν) := by
    have haw : 0 < a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α) :=
      add_pos_of_pos_of_nonneg ha
        (Finset.sum_nonneg fun α _ ↦ barredModeQuad_nonneg hI G (Llen α) (np α) ht (w α))
    have hg_int := integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν_pos haw
    have hnn_ae : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun s : ℝ ↦ s ^ (ν - 1) *
        Real.exp (- (a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      exact mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le
    have hl :
        (∫⁻ s in Ioi (0 : ℝ), ‖s ^ (ν - 1) * Real.exp (- (a +
          ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s)‖ₑ) =
          ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (s ^ (ν - 1) * Real.exp (- (a +
            ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.exp_pos _).le)]
    rw [hl, ← integral_eq_lintegral_of_nonneg_ae hnn_ae hg_int.aestronglyMeasurable,
      integral_Ioi_rpow_sub_one_mul_exp_neg hν_pos haw, Real.rpow_neg haw.le, one_div]
  refine ((htoReal.congr hint_eq).mul_left (Real.Gamma ν)⁻¹).congr fun w ↦ ?_
  rw [← mul_assoc, inv_mul_cancel₀ (Real.Gamma_pos_of_pos hν_pos).ne', one_mul]

/-- **Summability of the Epstein-Zeta Angular Series (`nearRedDimSeriesTerm`)**:
for `IsTrailingSpanningTree G`, positive masses and compactification lengths, ultraviolet
convergence `(Dnc + d) * L / 2 < m + 1`, and `t ∈ unitCube m`, the joint nonzero-mode series in
`nearRedDimSeriesTerm` is unconditionally summable. -/
theorem summable_nearRedDimSeriesTerm (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ)) {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    Summable fun w : {w : Fin d → Fin L → ℤ // w ≠ 0} ↦
      1 / (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
        barredV (castEdges hI G) (fullExternalMomentum Llen p np) t / barredU (castEdges hI G) t +
        ∑ α : Fin d, dotProduct
          ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) - barredZ hI G (Llen α) (np α) t)
          (barredM hI G t *ᵥ ((fun ℓ ↦ matsubaraFreq (Llen α) (w.1 α ℓ)) -
            barredZ hI G (Llen α) (np α) t))) ^ ((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) :=
  (summable_nearRedDim_full Dnc hI G hT hmass hLlen p np hν ht).subtype _

private lemma sector_compactifiedSimplifiedIntegrand_eq (Dnc : ℕ) {d n L m : ℕ}
    (hI : L + n = m + 1) (C_G : ℝ) (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n)))
    (hT : IsTrailingSpanningTree G) (mass : Fin (L + n) → ℝ)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    {s : ℝ} (hs : 0 < s) {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    (s ^ m * sectorJacobian m t) * compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np
        (fun i ↦ sectorCoord m s t (Fin.cast hI i)) =
      ((1 / (∏ α : Fin d, Llen α) ^ L) * C_G * sectorJacobian m t /
          ((4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) *
            (barredU (castEdges hI G) t) ^ ((Dnc : ℝ) / 2))) *
        ∑' w : Fin d → Fin L → ℤ,
          s ^ (((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) - 1) *
            Real.exp (- (barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
              barredV (castEdges hI G) (fullExternalMomentum Llen p np) t /
                barredU (castEdges hI G) t +
              ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s) := by
  have hnI : n ≤ m + 1 := by omega
  have hsub : m + 1 - n = L := by omega
  have hUbar_pos : 0 < barredU (castEdges hI G) t :=
    barredU_castEdges_pos hI G hT (mem_unitCube.mp ht)
  have hsL_pos : 0 < s ^ L := pow_pos hs L
  have hU_eq : symanzikU G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) =
      s ^ L * barredU (castEdges hI G) t := by
    rw [← symanzikU_castEdges hI G (sectorCoord m s t),
      symanzikU_sectorCoord (castEdges hI G) hs.ne' hnI t, hsub]
  have hV_eq : symanzikV G (fun i ↦ sectorCoord m s t (Fin.cast hI i))
      (fullExternalMomentum Llen p np) =
      s ^ L * s * barredV (castEdges hI G) (fullExternalMomentum Llen p np) t := by
    rw [← symanzikV_castEdges hI G (sectorCoord m s t),
      symanzikV_sectorCoord (castEdges hI G) hs.ne' hnI _ t, hsub, pow_succ]
  have hmass_eq : (∑ i : Fin (L + n), sectorCoord m s t (Fin.cast hI i) * (mass i) ^ 2) =
      s * barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t := by
    rw [barredMassSq_def, Finset.mul_sum]
    refine Fintype.sum_equiv (finCongr hI) _ _ fun i ↦ ?_
    simp [sectorCoord_eq_mul_unitSectorCoord]; ring
  set Ubar : ℝ := barredU (castEdges hI G) t
  set Vbar : ℝ := barredV (castEdges hI G) (fullExternalMomentum Llen p np) t
  set Msq : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t
  have hdiv_V : (s ^ L * s * Vbar) / (s ^ L * Ubar) = s * (Vbar / Ubar) := by
    field_simp [hsL_pos.ne', hUbar_pos.ne']
  have hU_rpow : (s ^ L * Ubar) ^ ((Dnc : ℝ) / 2) =
      s ^ ((Dnc : ℝ) * (L : ℝ) / 2) * Ubar ^ ((Dnc : ℝ) / 2) := by
    rw [Real.mul_rpow hsL_pos.le hUbar_pos.le, ← Real.rpow_natCast s L, ← Real.rpow_mul hs.le]
    congr 2; ring
  have hs_rpow : s ^ m / s ^ ((Dnc : ℝ) * (L : ℝ) / 2) =
      s ^ (((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hs.le, ← Real.rpow_natCast s m, ← Real.rpow_add hs]
    congr 1; ring
  have hprod_theta :
      (∏ α : Fin d, ((1 / (Llen α) ^ L) * ∑' v : Fin L → ℤ, Real.exp (- (4 * Real.pi ^ 2 /
          (Llen α) ^ 2) * dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) -
            nearRedDimShift G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) (np α))
          (loopMatrix G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) -
            nearRedDimShift G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) (np α)))))) =
        (1 / (∏ α : Fin d, Llen α) ^ L) * ∑' w : Fin d → Fin L → ℤ,
          ∏ α : Fin d, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t (w α)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
    congr 1
    have hinner (α : Fin d) (v : Fin L → ℤ) :
        Real.exp (- (4 * Real.pi ^ 2 / (Llen α) ^ 2) * dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) -
            nearRedDimShift G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) (np α))
          (loopMatrix G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) -
            nearRedDimShift G (fun i ↦ sectorCoord m s t (Fin.cast hI i)) (np α)))) =
          Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t v) := by
      rw [nearRedDimShift_sectorCoord hI G hs ht (np α), loopMatrix_sectorCoord hI G s t,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, barredModeQuad_eq_barredZtilde]
      congr 1
      generalize dotProduct ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G (np α) t)
        (barredM hI G t *ᵥ ((fun ℓ ↦ (v ℓ : ℝ)) - barredZtilde hI G (np α) t)) = q
      ring
    simp_rw [hinner]
    exact (summable_and_tsum_prod_pi_nonneg _ (fun _ _ ↦ (Real.exp_pos _).le)
      fun α ↦ summable_exp_barredModeQuad hI G (hLlen α) (np α) ht hs).2.symm
  rw [compactifiedSimplifiedIntegrand_def]
  simp_rw [tsum_exp_nearRedDimShift_eq]
  rw [hU_eq, hV_eq, hmass_eq, hdiv_V, hU_rpow, hprod_theta]
  have htsum_pull : s ^ (((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) - 1) *
      (Real.exp (-(s * Msq)) * Real.exp (-(s * (Vbar / Ubar)))) *
      (∑' w : Fin d → Fin L → ℤ,
        ∏ α : Fin d, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t (w α))) =
      ∑' w : Fin d → Fin L → ℤ, s ^ (((m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2) - 1) *
        Real.exp (- (Msq + Vbar / Ubar +
          ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s) := by
    rw [← tsum_mul_left]; refine tsum_congr fun w ↦ ?_
    rw [← Real.exp_sum, ← Real.exp_add, mul_assoc, ← Real.exp_add, sum_neg_mul_eq]; congr 2; ring
  rw [← htsum_pull, ← hs_rpow]
  generalize sectorJacobian m t = J
  generalize (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) = P4
  generalize Ubar ^ ((Dnc : ℝ) / 2) = Ud
  generalize 1 / (∏ α : Fin d, Llen α) ^ L = L0
  generalize (∑' w : Fin d → Fin L → ℤ,
    ∏ α : Fin d, Real.exp (- s * barredModeQuad hI G (Llen α) (np α) t (w α))) = T
  generalize s ^ ((Dnc : ℝ) * (L : ℝ) / 2) = sD
  generalize Real.exp (-(s * Msq)) = eM
  generalize Real.exp (-(s * (Vbar / Ubar))) = eV
  ring

/-- **Sectorized Radial Proper-Time Evaluation**:
integrating `(s ^ m * sectorJacobian m t) * compactifiedSimplifiedIntegrand ...` over `s ∈ (0, ∞)`
yields `nearRedDimAngularIntegrand Dnc hI C_G G mass Llen p np t`. -/
theorem integral_sector_compactifiedSimplifiedIntegrand_eq_nearRedDimAngularIntegrand
    (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ)) {t : Fin m → ℝ} (ht : t ∈ unitCube m) :
    (∫ s in Ioi (0 : ℝ), (s ^ m * sectorJacobian m t) *
        compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np
          (fun i ↦ sectorCoord m s t (Fin.cast hI i))) =
      nearRedDimAngularIntegrand Dnc hI C_G G mass Llen p np t := by
  let ν : ℝ := (m + 1 : ℝ) - (Dnc : ℝ) * (L : ℝ) / 2
  have hν_pos : 0 < ν := nu_red_pos hν
  set a : ℝ := barredMassSq (fun i ↦ mass (Fin.cast hI.symm i)) t +
    barredV (castEdges hI G) (fullExternalMomentum Llen p np) t / barredU (castEdges hI G) t
  have ha : 0 < a := barredMassSq_add_barredV_div_barredU_pos hI G hT hmass Llen p np ht
  have haw_pos (w : Fin d → Fin L → ℤ) :
      0 < a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α) :=
    add_pos_of_pos_of_nonneg ha
      (Finset.sum_nonneg fun α _ ↦ barredModeQuad_nonneg hI G (Llen α) (np α) ht (w α))
  rw [setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦
        sector_compactifiedSimplifiedIntegrand_eq Dnc hI C_G G hT mass hLlen p np hs ht,
    integral_const_mul,
    MeasureTheory.integral_tsum
      (fun w ↦
        (integrableOn_Ioi_rpow_sub_one_mul_exp_neg hν_pos (haw_pos w)).aestronglyMeasurable)
      (summable_and_integral_tsum_properTime Dnc hI G hT hmass hLlen p np hν ht)]
  have heval (w : Fin d → Fin L → ℤ) :
      (∫ s in Ioi (0 : ℝ), s ^ (ν - 1) *
          Real.exp (- (a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) * s)) =
        Real.Gamma ν *
          (1 / (a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w α)) ^ ν) := by
    rw [integral_Ioi_rpow_sub_one_mul_exp_neg hν_pos (haw_pos w), Real.rpow_neg (haw_pos w).le,
      one_div]
  rw [tsum_congr heval, tsum_mul_left,
    tsum_split_zero_compl_real (summable_nearRedDim_full Dnc hI G hT hmass hLlen p np hν ht)]
  have h0_apply : (0 : Fin d → Fin L → ℤ) = fun _ ↦ 0 := rfl
  rw [h0_apply]; simp_rw [barredModeQuad_zero]
  rw [nearRedDimAngularIntegrand_def, nearRedDimZeroTerm_def, nearRedDimSeriesTerm_def]
  change _ = _ + (1 / (∏ α : Fin d, Llen α) ^ L) * C_G * sectorJacobian m t *
    (Real.Gamma ν / ((4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) *
      (barredU (castEdges hI G) t) ^ ((Dnc : ℝ) / 2))) *
    ∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
      1 / (a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w.1 α)) ^ ν
  generalize 1 / (∏ α : Fin d, Llen α) ^ L = L0
  generalize sectorJacobian m t = J
  generalize (4 * Real.pi) ^ ((Dnc : ℝ) * (L : ℝ) / 2) *
    (barredU (castEdges hI G) t) ^ ((Dnc : ℝ) / 2) = D0
  generalize Real.Gamma ν = Gν
  generalize 1 / (a + ∑ α : Fin d, dotProduct (barredZ hI G (Llen α) (np α) t)
    (barredM hI G t *ᵥ barredZ hI G (Llen α) (np α) t)) ^ ν = Z0
  generalize (∑' w : {w : Fin d → Fin L → ℤ // w ≠ 0},
    1 / (a + ∑ α : Fin d, barredModeQuad hI G (Llen α) (np α) t (w.1 α)) ^ ν) = Z1
  ring

private lemma integrableOn_posOrthant_cast {I₁ I₂ : ℕ} (hI : I₁ = I₂) (f : (Fin I₁ → ℝ) → ℝ) :
    IntegrableOn f (posOrthant I₁) ↔
      IntegrableOn (fun x : Fin I₂ → ℝ ↦ f (fun i ↦ x (Fin.cast hI i))) (posOrthant I₂) := by
  subst hI; rfl

private lemma integral_posOrthant_cast {I₁ I₂ : ℕ} (hI : I₁ = I₂) (f : (Fin I₁ → ℝ) → ℝ) :
    (∫ x in posOrthant I₁, f x) = ∫ x in posOrthant I₂, f (fun i ↦ x (Fin.cast hI i)) := by
  subst hI; rfl

/-- Integrability of `nearRedDimAngularIntegrand` on `unitCube m` whenever
`compactifiedSimplifiedIntegrand` is integrable on `posOrthant (L + n)`. -/
theorem integrableOn_nearRedDimAngularIntegrand
    (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    (hint : IntegrableOn (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np)
      (posOrthant (L + n))) :
    IntegrableOn (nearRedDimAngularIntegrand Dnc hI C_G G mass Llen p np) (unitCube m) := by
  have hint_sec := (integrableOn_sector_real_iff m _).mp ((integrableOn_posOrthant_cast hI _).mp
    hint)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_sec
  exact IntegrableOn.congr_fun hint_sec.integral_prod_right
    (fun t ht ↦ integral_sector_compactifiedSimplifiedIntegrand_eq_nearRedDimAngularIntegrand
      Dnc hI C_G G hT hmass hLlen p np hν ht)
    (measurableSet_unitCube m)

/-- **Near-Dimensional-Reduction Sectorized Amplitude Representation**:
when `compactifiedSimplifiedIntegrand` is integrable on `posOrthant (L + n)`,
`compactifiedSimplifiedAmplitude` equals the angular integral of `nearRedDimAngularIntegrand`
over `unitCube m`. -/
theorem compactifiedSimplifiedAmplitude_eq_integral_nearRedDimAngularIntegrand
    (Dnc : ℕ) {d n L m : ℕ} (hI : L + n = m + 1) (C_G : ℝ)
    (G : DirectedMultigraph (Fin (n + 1)) (Fin (L + n))) (hT : IsTrailingSpanningTree G)
    {mass : Fin (L + n) → ℝ} (hmass : ∀ i, 0 < mass i)
    {Llen : Fin d → ℝ} (hLlen : ∀ α, 0 < Llen α)
    (p : Fin n → EuclideanSpace ℝ (Fin Dnc)) (np : Fin d → Fin n → ℤ)
    (hν : ((Dnc + d : ℕ) : ℝ) * (L : ℝ) / 2 < (m + 1 : ℝ))
    (hint : IntegrableOn (compactifiedSimplifiedIntegrand Dnc C_G G mass Llen p np)
      (posOrthant (L + n))) :
    compactifiedSimplifiedAmplitude Dnc C_G G mass Llen p np =
      ∫ t in unitCube m, nearRedDimAngularIntegrand Dnc hI C_G G mass Llen p np t := by
  have hint_m := (integrableOn_posOrthant_cast hI _).mp hint
  have hint_sec := (integrableOn_sector_real_iff m _).mp hint_m
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_sec
  rw [compactifiedSimplifiedAmplitude_def, integral_posOrthant_cast hI,
    integral_Ioi_pi_eq_sector_real hint_m, MeasureTheory.integral_integral_swap hint_sec]
  exact setIntegral_congr_fun (measurableSet_unitCube m) fun t ht ↦
    integral_sector_compactifiedSimplifiedIntegrand_eq_nearRedDimAngularIntegrand
      Dnc hI C_G G hT hmass hLlen p np hν ht

end Papers.arxiv_2105_14425

end
