module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Amritanshu Pandey, Larry
   Pileggi, "Three-Phase Infeasibility Analysis for Distribution Grid Studies",
   arXiv:2110.11244, https://arxiv.org/abs/2110.11244, DOI:
   https://doi.org/10.1016/j.epsr.2022.108486. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11244.LeastSquaresStationarity
public import Papers.arxiv_2110_11244.RestorationDefs

/-!
# Three-Phase Infeasibility Analysis: Least-Squares KKT Necessity and Spread

Unconditional Linear Independence Constraint Qualification (LICQ), Karush–Kuhn–Tucker (KKT)
characterization, unique Lagrange multiplier necessity (`i_f = λ`), and off-diagonal admittance
spread for the least-squares Three-Phase Infeasibility Analysis (TPIA) formulation.

## Main declarations

- `Papers.arxiv_2110_11244.leastSquaresNLP_hasLICQ`,
  `Papers.arxiv_2110_11244.leastSquaresPQNLP_hasLICQ`
- `Papers.arxiv_2110_11244.isKKTPoint_leastSquaresNLP_iff`,
  `Papers.arxiv_2110_11244.isKKTPoint_leastSquaresPQNLP_iff`
- `Papers.arxiv_2110_11244.existsUnique_isKKTPoint_leastSquaresNLP_of_isLocalMinOn`,
  `Papers.arxiv_2110_11244.isKKTPoint_self_and_isNetworkStationary_of_isLocalMinOn`
- `Papers.arxiv_2110_11244.existsUnique_isKKTPoint_leastSquaresPQNLP_of_isLocalMinOn`,
  `Papers.arxiv_2110_11244.isKKTPoint_self_and_isPQNetworkStationary_of_isLocalMinOn`
- `Papers.arxiv_2110_11244.primal_dual_eq_and_phasorMag_pos_iff_of_isKKTPoint`,
  `Papers.arxiv_2110_11244.primal_dual_eq_and_phasorMag_pos_iff_of_isKKTPoint_pq`
- `Papers.arxiv_2110_11244.offDiag_admittance_coupling_of_isPQNetworkStationary`,
  `Papers.arxiv_2110_11244.offDiag_admittance_coupling_of_isNetworkStationary`
- `Papers.arxiv_2110_11244.eq_zero_of_isLocalMinOn_leastSquaresPQNLP_of_sparseOne`,
  `Papers.arxiv_2110_11244.eq_zero_of_isLocalMinOn_leastSquaresNLP_of_sparseOne`
- `Papers.arxiv_2110_11244.not_isLocalMinOn_leastSquaresPQNLP_of_not_isPQTPFSolution_of_sparseOne`
- `Papers.arxiv_2110_11244.exists_coupled_infeasible_no_sparseOne_isLocalMinOn_fin2`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (lines 33, 58, 60): KKT multiplier identity `i_f = λ`, positivity
  equivalence `|λ_k^Ω| > 0 ↔ |i_{f,k}^Ω| > 0`, and non-sparsity / spread of least-squares
  infeasibility currents across coupled networks.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 4. Unconditional LICQ, KKT Characterization, and Unique Multiplier Necessity -/

section KKTNecessity
variable {ι : Type*} [Fintype ι]

private lemma licq_of_slack_eval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DecidableEq ι] (eqCon : ι ⊕ ι → E → ℝ) (x : E) (eL eR : ι → E)
    (hL : ∀ i k, fderiv ℝ (eqCon (.inl i)) x (eL k) = -Pi.single (M := fun _ ↦ ℝ) k 1 i)
    (hR : ∀ i k, fderiv ℝ (eqCon (.inr i)) x (eL k) = 0)
    (hL' : ∀ i k, fderiv ℝ (eqCon (.inl i)) x (eR k) = 0)
    (hR' : ∀ i k, fderiv ℝ (eqCon (.inr i)) x (eR k) = -Pi.single (M := fun _ ↦ ℝ) k 1 i) :
    ∀ μ : ι ⊕ ι → ℝ, (∑ c, μ c • fderiv ℝ (eqCon c) x) = 0 → μ = 0 := by
  intro μ hsum; ext c; rw [Pi.zero_apply]; cases c with
  | inl k =>
    have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L (eL k)) hsum
    simp only [Fintype.sum_sum_type, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, zero_apply, hL, hR, mul_zero, Finset.sum_const_zero, add_zero] at h0
    have hs : -((fun i ↦ μ (.inl i)) ⬝ᵥ Pi.single k (1 : ℝ)) = 0 := by
      simpa [dotProduct, Finset.sum_neg_distrib] using h0
    rw [dotProduct_single_one] at hs; linarith
  | inr k =>
    have h0 := congr_arg (fun L : StrongDual ℝ E ↦ L (eR k)) hsum
    simp only [Fintype.sum_sum_type, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      smul_eq_mul, zero_apply, hL', hR', mul_zero, Finset.sum_const_zero, zero_add] at h0
    have hs : -((fun i ↦ μ (.inr i)) ⬝ᵥ Pi.single k (1 : ℝ)) = 0 := by
      simpa [dotProduct, Finset.sum_neg_distrib] using h0
    rw [dotProduct_single_one] at hs; linarith

/-- Unconditional LICQ for `leastSquaresNLP` at every nonvanishing-voltage point. -/
theorem leastSquaresNLP_hasLICQ (net : ACNetwork ι) (ifR ifI vR vI q : ι → ℝ)
    (hV : IsNonvanishingVoltage vR vI) :
    (leastSquaresNLP net).HasLICQ (ifR, ifI, vR, vI, q) := by
  classical
  rw [(leastSquaresNLP net).hasLICQ_iff_forall_sum_eq_zero]
  intro μ _ _ hsum
  have hz : ((0 : ι → ℝ), (0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  refine ⟨licq_of_slack_eval (leastSquaresNLP net).eqCon (ifR, ifI, vR, vI, q)
    (fun k ↦ (Pi.single k 1, 0, 0, 0, 0)) (fun k ↦ (0, Pi.single k 1, 0, 0, 0))
    (fun i k ↦ by simp [fderiv_leastSquaresNLP_eqCon_inl_apply net hV, hz])
    (fun i k ↦ by simp [fderiv_leastSquaresNLP_eqCon_inr_apply net hV, hz])
    (fun i k ↦ by simp [fderiv_leastSquaresNLP_eqCon_inl_apply net hV, hz])
    (fun i k ↦ by simp [fderiv_leastSquaresNLP_eqCon_inr_apply net hV, hz])
    μ (by simpa using hsum), funext fun j ↦ Empty.elim j⟩

/-- Unconditional LICQ for `leastSquaresPQNLP` at every nonvanishing-voltage point. -/
theorem leastSquaresPQNLP_hasLICQ (net : ACNetwork ι) (ifR ifI vR vI : ι → ℝ)
    (hV : IsNonvanishingVoltage vR vI) :
    (leastSquaresPQNLP net).HasLICQ (ifR, ifI, vR, vI) := by
  classical
  rw [(leastSquaresPQNLP net).hasLICQ_iff_forall_sum_eq_zero]
  intro μ _ _ hsum
  have hz : ((0 : ι → ℝ), (0 : ι → ℝ)) = 0 := rfl
  refine ⟨licq_of_slack_eval (leastSquaresPQNLP net).eqCon (ifR, ifI, vR, vI)
    (fun k ↦ (Pi.single k 1, 0, 0, 0)) (fun k ↦ (0, Pi.single k 1, 0, 0))
    (fun i k ↦ by simp [fderiv_leastSquaresPQNLP_eqCon_inl_apply net hV, hz])
    (fun i k ↦ by simp [fderiv_leastSquaresPQNLP_eqCon_inr_apply net hV, hz])
    (fun i k ↦ by simp [fderiv_leastSquaresPQNLP_eqCon_inl_apply net hV, hz])
    (fun i k ↦ by simp [fderiv_leastSquaresPQNLP_eqCon_inr_apply net hV, hz])
    μ (by simpa using hsum), funext fun j ↦ Empty.elim j⟩

/-- Exact equivalence between `IsKKTPoint` for `leastSquaresNLP` and primal feasibility together
with `(8a)`–`(8e)`. -/
theorem isKKTPoint_leastSquaresNLP_iff (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (lamR lamI : ι → ℝ) :
    (leastSquaresNLP net).IsKKTPoint (ifR, ifI, vR, vI, q) (Sum.elim (-lamR) (-lamI)) Empty.elim ↔
      IsL2TPIAFeasible net ifR ifI vR vI q ∧
        ifR = lamR ∧ ifI = lamI ∧ IsNetworkStationary net vR vI q lamR lamI := by
  rw [(leastSquaresNLP net).isKKTPoint_iff_fderiv_lagrangian (Sum.elim (-lamR) (-lamI))
    Empty.elim ((contDiffAt_leastSquaresNLP_obj net _).differentiableAt one_ne_zero)
    (fun c ↦ (contDiffAt_leastSquaresNLP_eqCon net hV c).differentiableAt one_ne_zero)
    (fun j ↦ Empty.elim j),
    show (fun y : TPIAPrimal ι ↦ (leastSquaresNLP net).lagrangian y (Sum.elim (-lamR) (-lamI))
        Empty.elim) =
      fun y ↦ leastSquaresLagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 lamR lamI from
      funext fun ⟨a, b, c, d, e⟩ ↦ leastSquaresNLP_lagrangian_eq net a b c d e lamR lamI,
    fderiv_leastSquaresLagrangian_eq_zero_iff net hV,
    ← isL2TPIAFeasible_iff_leastSquaresNLP_isFeasible net hV]
  simp [sub_eq_zero]

/-- Exact equivalence between `IsKKTPoint` for `leastSquaresPQNLP` and PQ-bus primal feasibility
together with `(8a)`–`(8b)` and `(8d)`–`(8e)`. -/
theorem isKKTPoint_leastSquaresPQNLP_iff (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (lamR lamI : ι → ℝ) :
    (leastSquaresPQNLP net).IsKKTPoint (ifR, ifI, vR, vI) (Sum.elim (-lamR) (-lamI)) Empty.elim ↔
      IsL2PQTPIAFeasible net ifR ifI vR vI ∧
        ifR = lamR ∧ ifI = lamI ∧ IsPQNetworkStationary net vR vI lamR lamI := by
  rw [(leastSquaresPQNLP net).isKKTPoint_iff_fderiv_lagrangian (Sum.elim (-lamR) (-lamI))
    Empty.elim ((contDiffAt_leastSquaresPQNLP_obj net _).differentiableAt one_ne_zero)
    (fun c ↦ (contDiffAt_leastSquaresPQNLP_eqCon net hV c).differentiableAt one_ne_zero)
    (fun j ↦ Empty.elim j),
    show (fun y : TPIAPQPrimal ι ↦ (leastSquaresPQNLP net).lagrangian y (Sum.elim (-lamR) (-lamI))
        Empty.elim) =
      fun y ↦ leastSquaresLagrangian net y.1 y.2.1 y.2.2.1 y.2.2.2 net.reactivePower lamR lamI from
      funext fun ⟨a, b, c, d⟩ ↦ leastSquaresPQNLP_lagrangian_eq net a b c d lamR lamI,
    fderiv_leastSquaresLagrangian_pq_eq_zero_iff net hV,
    ← isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible net hV]
  simp [sub_eq_zero]

/-- Unique KKT multiplier existence at any local minimizer of `leastSquaresNLP` with nonvanishing
voltage magnitudes. -/
theorem existsUnique_isKKTPoint_leastSquaresNLP_of_isLocalMinOn (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q)
    (hmin : IsLocalMinOn (leastSquaresNLP net).obj (leastSquaresNLP net).feasibleSet
      (ifR, ifI, vR, vI, q)) :
    ∃! p : (ι ⊕ ι → ℝ) × (Empty → ℝ),
      (leastSquaresNLP net).IsKKTPoint (ifR, ifI, vR, vI, q) p.1 p.2 := by
  have hV : IsNonvanishingVoltage vR vI := (isL2TPIAFeasible_iff net ifR ifI vR vI q).1 hfeas |>.1
  exact (leastSquaresNLP net).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    ((isL2TPIAFeasible_iff_leastSquaresNLP_isFeasible net hV).1 hfeas) hmin
    ((contDiffAt_leastSquaresNLP_obj net _).differentiableAt one_ne_zero)
    (fun c ↦ contDiffAt_leastSquaresNLP_eqCon net hV c) (fun j ↦ Empty.elim j)
    (leastSquaresNLP_hasLICQ net ifR ifI vR vI q hV)

/-- At any local minimizer of `leastSquaresNLP`, the unique KKT multipliers equal `(ifR, ifI)` and
the network stationarity equations `(8c)`–`(8e)` hold at `(ifR, ifI)`. -/
theorem isKKTPoint_self_and_isNetworkStationary_of_isLocalMinOn (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q)
    (hmin : IsLocalMinOn (leastSquaresNLP net).obj (leastSquaresNLP net).feasibleSet
      (ifR, ifI, vR, vI, q)) :
    (leastSquaresNLP net).IsKKTPoint (ifR, ifI, vR, vI, q) (Sum.elim (-ifR) (-ifI)) Empty.elim ∧
      IsNetworkStationary net vR vI q ifR ifI := by
  have hV : IsNonvanishingVoltage vR vI := (isL2TPIAFeasible_iff net ifR ifI vR vI q).1 hfeas |>.1
  obtain ⟨⟨μ, nu⟩, hkkt, _⟩ :=
    existsUnique_isKKTPoint_leastSquaresNLP_of_isLocalMinOn net hfeas hmin
  rw [show μ = Sum.elim (-fun i ↦ -μ (.inl i)) (-fun i ↦ -μ (.inr i)) from
      funext fun c ↦ by cases c <;> simp,
    show nu = Empty.elim from funext fun j ↦ Empty.elim j,
    isKKTPoint_leastSquaresNLP_iff net hV] at hkkt
  obtain ⟨_, hR, hI, hstat⟩ := hkkt
  rw [← hR, ← hI] at hstat
  exact ⟨(isKKTPoint_leastSquaresNLP_iff net hV ifR ifI).2 ⟨hfeas, rfl, rfl, hstat⟩, hstat⟩

/-- Unique KKT multiplier existence at any local minimizer of `leastSquaresPQNLP` with nonvanishing
voltage magnitudes. -/
theorem existsUnique_isKKTPoint_leastSquaresPQNLP_of_isLocalMinOn (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI)
    (hmin : IsLocalMinOn (leastSquaresPQNLP net).obj (leastSquaresPQNLP net).feasibleSet
      (ifR, ifI, vR, vI)) :
    ∃! p : (ι ⊕ ι → ℝ) × (Empty → ℝ),
      (leastSquaresPQNLP net).IsKKTPoint (ifR, ifI, vR, vI) p.1 p.2 := by
  have hV : IsNonvanishingVoltage vR vI := (isL2TPIAFeasible_iff net ifR ifI vR vI
    net.reactivePower).1 ((isL2PQTPIAFeasible_iff net ifR ifI vR vI).1 hfeas) |>.1
  exact (leastSquaresPQNLP net).existsUnique_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    ((isL2PQTPIAFeasible_iff_leastSquaresPQNLP_isFeasible net hV).1 hfeas) hmin
    ((contDiffAt_leastSquaresPQNLP_obj net _).differentiableAt one_ne_zero)
    (fun c ↦ contDiffAt_leastSquaresPQNLP_eqCon net hV c) (fun j ↦ Empty.elim j)
    (leastSquaresPQNLP_hasLICQ net ifR ifI vR vI hV)

/-- At any local minimizer of `leastSquaresPQNLP`, the unique KKT multipliers equal `(ifR, ifI)` and
the PQ-bus network stationarity equations `(8d)`–`(8e)` hold at `(ifR, ifI)`. -/
theorem isKKTPoint_self_and_isPQNetworkStationary_of_isLocalMinOn (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI)
    (hmin : IsLocalMinOn (leastSquaresPQNLP net).obj (leastSquaresPQNLP net).feasibleSet
      (ifR, ifI, vR, vI)) :
    (leastSquaresPQNLP net).IsKKTPoint (ifR, ifI, vR, vI) (Sum.elim (-ifR) (-ifI)) Empty.elim ∧
      IsPQNetworkStationary net vR vI ifR ifI := by
  have hV : IsNonvanishingVoltage vR vI := (isL2TPIAFeasible_iff net ifR ifI vR vI
    net.reactivePower).1 ((isL2PQTPIAFeasible_iff net ifR ifI vR vI).1 hfeas) |>.1
  obtain ⟨⟨μ, nu⟩, hkkt, _⟩ :=
    existsUnique_isKKTPoint_leastSquaresPQNLP_of_isLocalMinOn net hfeas hmin
  rw [show μ = Sum.elim (-fun i ↦ -μ (.inl i)) (-fun i ↦ -μ (.inr i)) from
      funext fun c ↦ by cases c <;> simp,
    show nu = Empty.elim from funext fun j ↦ Empty.elim j,
    isKKTPoint_leastSquaresPQNLP_iff net hV] at hkkt
  obtain ⟨_, hR, hI, hstat⟩ := hkkt
  rw [← hR, ← hI] at hstat
  exact ⟨(isKKTPoint_leastSquaresPQNLP_iff net hV ifR ifI).2 ⟨hfeas, rfl, rfl, hstat⟩, hstat⟩

/-- Primal-dual current and magnitude coupling at any KKT point of `leastSquaresNLP`:
`ifR = lamR`, `ifI = lamI`, and `0 < phasorMag (lamR k) (lamI k) ↔ 0 < phasorMag (ifR k) (ifI k)`
for every node/phase index `k`. -/
theorem primal_dual_eq_and_phasorMag_pos_iff_of_isKKTPoint (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) {lamR lamI : ι → ℝ}
    (hkkt : (leastSquaresNLP net).IsKKTPoint (ifR, ifI, vR, vI, q)
      (Sum.elim (-lamR) (-lamI)) Empty.elim) :
    (ifR = lamR ∧ ifI = lamI) ∧
      ∀ k : ι, 0 < phasorMag (lamR k) (lamI k) ↔ 0 < phasorMag (ifR k) (ifI k) := by
  obtain ⟨_, hR, hI, _⟩ := (isKKTPoint_leastSquaresNLP_iff net hV lamR lamI).1 hkkt
  exact ⟨⟨hR, hI⟩, fun k ↦ by rw [hR, hI]⟩

/-- Primal-dual current and magnitude coupling at any KKT point of `leastSquaresPQNLP`. -/
theorem primal_dual_eq_and_phasorMag_pos_iff_of_isKKTPoint_pq (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) {lamR lamI : ι → ℝ}
    (hkkt : (leastSquaresPQNLP net).IsKKTPoint (ifR, ifI, vR, vI)
      (Sum.elim (-lamR) (-lamI)) Empty.elim) :
    (ifR = lamR ∧ ifI = lamI) ∧
      ∀ k : ι, 0 < phasorMag (lamR k) (lamI k) ↔ 0 < phasorMag (ifR k) (ifI k) := by
  obtain ⟨_, hR, hI, _⟩ := (isKKTPoint_leastSquaresPQNLP_iff net hV lamR lamI).1 hkkt
  exact ⟨⟨hR, hI⟩, fun k ↦ by rw [hR, hI]⟩

end KKTNecessity

/-! ### 5. Analytical Off-Diagonal Admittance Spread Theorem -/

section OffDiagonalSpread
variable {ι : Type*} [Fintype ι]

private lemma offDiag_admittance_coupling_aux (net : ACNetwork ι) {vR vI q ifR ifI : ι → ℝ}
    (hVR : net.conductance.transpose *ᵥ ifR +
      nonlinearCurrentRealDerivVR net.activePower vR vI q * ifR +
      net.susceptance.transpose *ᵥ ifI +
      nonlinearCurrentImagDerivVR net.activePower vR vI q * ifI = 0)
    (hVI : -(net.susceptance.transpose *ᵥ ifR) +
      nonlinearCurrentRealDerivVI net.activePower vR vI q * ifR +
      net.conductance.transpose *ᵥ ifI +
      nonlinearCurrentImagDerivVI net.activePower vR vI q * ifI = 0)
    {m : ι} (hmR : ifR m = 0) (hmI : ifI m = 0) :
    (∑ k, (net.conductance k m * ifR k + net.susceptance k m * ifI k)) = 0 ∧
      (∑ k, (-net.susceptance k m * ifR k + net.conductance k m * ifI k)) = 0 := by
  have h1 := congr_fun hVR m; have h2 := congr_fun hVI m
  simp only [Pi.zero_apply, Pi.add_apply, Pi.neg_apply, Pi.mul_apply, hmR, hmI, mul_zero,
    add_zero, Matrix.mulVec, dotProduct, Matrix.transpose_apply] at h1 h2
  rw [← Finset.sum_add_distrib] at h1; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib] at h2
  exact ⟨by simpa using h1, by simpa [neg_mul] using h2⟩

/-- At any index `m` with zero slack current under `IsPQNetworkStationary`, the diagonal
nonlinear derivative terms drop out, leaving pure off-diagonal admittance coupling sums. -/
theorem offDiag_admittance_coupling_of_isPQNetworkStationary (net : ACNetwork ι)
    {vR vI ifR ifI : ι → ℝ} (hstat : IsPQNetworkStationary net vR vI ifR ifI)
    {m : ι} (hmR : ifR m = 0) (hmI : ifI m = 0) :
    (∑ k, (net.conductance k m * ifR k + net.susceptance k m * ifI k)) = 0 ∧
      (∑ k, (-net.susceptance k m * ifR k + net.conductance k m * ifI k)) = 0 :=
  offDiag_admittance_coupling_aux net ((isPQNetworkStationary_iff net vR vI ifR ifI).1 hstat).1
    ((isPQNetworkStationary_iff net vR vI ifR ifI).1 hstat).2 hmR hmI

/-- Variable-`Q` version of `offDiag_admittance_coupling_of_isPQNetworkStationary`. -/
theorem offDiag_admittance_coupling_of_isNetworkStationary (net : ACNetwork ι)
    {vR vI q ifR ifI : ι → ℝ} (hstat : IsNetworkStationary net vR vI q ifR ifI)
    {m : ι} (hmR : ifR m = 0) (hmI : ifI m = 0) :
    (∑ k, (net.conductance k m * ifR k + net.susceptance k m * ifI k)) = 0 ∧
      (∑ k, (-net.susceptance k m * ifR k + net.conductance k m * ifI k)) = 0 :=
  offDiag_admittance_coupling_aux net ((isNetworkStationary_iff net vR vI q ifR ifI).1 hstat).2.1
    ((isNetworkStationary_iff net vR vI q ifR ifI).1 hstat).2.2 hmR hmI

private lemma eq_zero_of_coupling_sparseOne (net : ACNetwork ι) {vR vI q ifR ifI : ι → ℝ}
    (hVR : net.conductance.transpose *ᵥ ifR +
      nonlinearCurrentRealDerivVR net.activePower vR vI q * ifR +
      net.susceptance.transpose *ᵥ ifI +
      nonlinearCurrentImagDerivVR net.activePower vR vI q * ifI = 0)
    (hVI : -(net.susceptance.transpose *ᵥ ifR) +
      nonlinearCurrentRealDerivVI net.activePower vR vI q * ifR +
      net.conductance.transpose *ᵥ ifI +
      nonlinearCurrentImagDerivVI net.activePower vR vI q * ifI = 0)
    {k₀ : ι} (hsupp : ∀ k ≠ k₀, ifR k = 0 ∧ ifI k = 0)
    {m : ι} (hm : m ≠ k₀) (hGB : (net.conductance k₀ m) ^ 2 + (net.susceptance k₀ m) ^ 2 ≠ 0) :
    ifR = 0 ∧ ifI = 0 := by
  obtain ⟨hmR, hmI⟩ := hsupp m hm
  obtain ⟨hs1, hs2⟩ := offDiag_admittance_coupling_aux net hVR hVI hmR hmI
  have hsingle (c d : ι → ℝ) :
      (∑ k, (c k * ifR k + d k * ifI k)) = c k₀ * ifR k₀ + d k₀ * ifI k₀ :=
    Finset.sum_eq_single k₀ (fun k _ hk ↦ by obtain ⟨h1, h2⟩ := hsupp k hk; simp [h1, h2])
      (fun hmem ↦ (hmem (Finset.mem_univ k₀)).elim)
  have hs1' : net.conductance k₀ m * ifR k₀ + net.susceptance k₀ m * ifI k₀ = 0 :=
    (hsingle (fun k ↦ net.conductance k m) (fun k ↦ net.susceptance k m)).symm.trans hs1
  have hs2' : -net.susceptance k₀ m * ifR k₀ + net.conductance k₀ m * ifI k₀ = 0 :=
    (hsingle (fun k ↦ -net.susceptance k m) (fun k ↦ net.conductance k m)).symm.trans hs2
  have hdetR : ((net.conductance k₀ m) ^ 2 + (net.susceptance k₀ m) ^ 2) * ifR k₀ = 0 := by
    linear_combination net.conductance k₀ m * hs1' - net.susceptance k₀ m * hs2'
  have hdetI : ((net.conductance k₀ m) ^ 2 + (net.susceptance k₀ m) ^ 2) * ifI k₀ = 0 := by
    linear_combination net.susceptance k₀ m * hs1' + net.conductance k₀ m * hs2'
  have hk₀R : ifR k₀ = 0 := (mul_eq_zero.1 hdetR).resolve_left hGB
  have hk₀I : ifI k₀ = 0 := (mul_eq_zero.1 hdetI).resolve_left hGB
  refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_⟩
  · by_cases hk : k = k₀ <;> [simp [hk, hk₀R]; exact (hsupp k hk).1]
  · by_cases hk : k = k₀ <;> [simp [hk, hk₀I]; exact (hsupp k hk).2]

/-- **No 1-sparse nonzero local minimizer in coupled PQ-bus networks**: if `(ifR, ifI, vR, vI)` is
a feasible local minimizer of `leastSquaresPQNLP` supported on at most one index `k₀`, and `k₀`
couples via nonzero admittance `(G_{k₀ m})^2 + (B_{k₀ m})^2 ≠ 0` to some `m ≠ k₀`, then
`ifR = 0` and `ifI = 0`. -/
theorem eq_zero_of_isLocalMinOn_leastSquaresPQNLP_of_sparseOne (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI)
    (hmin : IsLocalMinOn (leastSquaresPQNLP net).obj (leastSquaresPQNLP net).feasibleSet
      (ifR, ifI, vR, vI))
    {k₀ : ι} (hsupp : ∀ k ≠ k₀, ifR k = 0 ∧ ifI k = 0)
    {m : ι} (hm : m ≠ k₀) (hGB : (net.conductance k₀ m) ^ 2 + (net.susceptance k₀ m) ^ 2 ≠ 0) :
    ifR = 0 ∧ ifI = 0 := by
  have hstat := (isKKTPoint_self_and_isPQNetworkStationary_of_isLocalMinOn net hfeas hmin).2
  exact eq_zero_of_coupling_sparseOne net ((isPQNetworkStationary_iff net vR vI ifR ifI).1 hstat).1
    ((isPQNetworkStationary_iff net vR vI ifR ifI).1 hstat).2 hsupp hm hGB

/-- **No 1-sparse nonzero local minimizer in coupled variable-`Q` networks**. -/
theorem eq_zero_of_isLocalMinOn_leastSquaresNLP_of_sparseOne (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hfeas : IsL2TPIAFeasible net ifR ifI vR vI q)
    (hmin : IsLocalMinOn (leastSquaresNLP net).obj (leastSquaresNLP net).feasibleSet
      (ifR, ifI, vR, vI, q))
    {k₀ : ι} (hsupp : ∀ k ≠ k₀, ifR k = 0 ∧ ifI k = 0)
    {m : ι} (hm : m ≠ k₀) (hGB : (net.conductance k₀ m) ^ 2 + (net.susceptance k₀ m) ^ 2 ≠ 0) :
    ifR = 0 ∧ ifI = 0 := by
  have hstat := (isKKTPoint_self_and_isNetworkStationary_of_isLocalMinOn net hfeas hmin).2
  exact eq_zero_of_coupling_sparseOne net
    ((isNetworkStationary_iff net vR vI q ifR ifI).1 hstat).2.1
    ((isNetworkStationary_iff net vR vI q ifR ifI).1 hstat).2.2 hsupp hm hGB

/-- An infeasible coupled network cannot admit a 1-sparse local minimizer for `leastSquaresPQNLP`.
-/
theorem not_isLocalMinOn_leastSquaresPQNLP_of_not_isPQTPFSolution_of_sparseOne
    (net : ACNetwork ι) {ifR ifI vR vI : ι → ℝ}
    (hinfeas : ¬ IsPQTPFSolution net vR vI) (hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI)
    {k₀ : ι} (hsupp : ∀ k ≠ k₀, ifR k = 0 ∧ ifI k = 0)
    {m : ι} (hm : m ≠ k₀) (hGB : (net.conductance k₀ m) ^ 2 + (net.susceptance k₀ m) ^ 2 ≠ 0) :
    ¬ IsLocalMinOn (leastSquaresPQNLP net).obj (leastSquaresPQNLP net).feasibleSet
      (ifR, ifI, vR, vI) := by
  intro hmin
  obtain ⟨hR0, hI0⟩ :=
    eq_zero_of_isLocalMinOn_leastSquaresPQNLP_of_sparseOne net hfeas hmin hsupp hm hGB
  obtain ⟨hV, hresR, hresI⟩ := (isL2TPIAFeasible_iff net ifR ifI vR vI net.reactivePower).1
    ((isL2PQTPIAFeasible_iff net ifR ifI vR vI).1 hfeas)
  rw [hR0, sub_zero] at hresR; rw [hI0, sub_zero] at hresI
  exact hinfeas ((isPQTPFSolution_iff net vR vI).2
    ((isTPFSolution_iff net vR vI net.reactivePower).2 ⟨hV, hresR, hresI⟩))

/-- Non-vacuity witness on `Fin 2`: a coupled infeasible `ACNetwork (Fin 2)` admitting a
1-sparse feasible TPIA point that therefore fails to be a local minimizer of
`leastSquaresPQNLP`. -/
theorem exists_coupled_infeasible_no_sparseOne_isLocalMinOn_fin2 :
    ∃ (net : ACNetwork (Fin 2)) (ifR ifI vR vI : Fin 2 → ℝ) (k₀ m : Fin 2),
      (¬ ∃ vR' vI', IsPQTPFSolution net vR' vI') ∧ IsL2PQTPIAFeasible net ifR ifI vR vI ∧
      (∀ k ≠ k₀, ifR k = 0 ∧ ifI k = 0) ∧ m ≠ k₀ ∧
      (net.conductance k₀ m) ^ 2 + (net.susceptance k₀ m) ^ 2 ≠ 0 ∧
      ¬ IsLocalMinOn (leastSquaresPQNLP net).obj (leastSquaresPQNLP net).feasibleSet
        (ifR, ifI, vR, vI) := by
  let net : ACNetwork (Fin 2) :=
    { conductance := Matrix.of fun i j : Fin 2 ↦ if i = j then (0 : ℝ) else 1
      susceptance := 0
      activePower := fun i : Fin 2 ↦ if i = 0 then 0 else -1
      reactivePower := 0 }
  let vR : Fin 2 → ℝ := fun _ ↦ 1
  let vI : Fin 2 → ℝ := 0
  let ifR : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  let ifI : Fin 2 → ℝ := 0
  have hinfeas : ¬ ∃ vR' vI', IsPQTPFSolution net vR' vI' := by
    rintro ⟨vR', vI', hsol⟩
    obtain ⟨hV, hresR, hresI⟩ := (isTPFSolution_iff net vR' vI' net.reactivePower).1
      ((isPQTPFSolution_iff net vR' vI').1 hsol)
    have hR0 : kclResidualReal net vR' vI' net.reactivePower 0 = 0 := congr_fun hresR 0
    have hI0 : kclResidualImag net vR' vI' net.reactivePower 0 = 0 := congr_fun hresI 0
    simp only [kclResidualReal_apply, kclResidualImag_apply, nonlinearCurrentReal_apply,
      nonlinearCurrentImag_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, net,
      Matrix.of_apply, Matrix.zero_apply, Pi.zero_apply, zero_mul, add_zero, sub_zero] at hR0 hI0
    exact ((isNonvanishingVoltage_iff_ne_zero vR' vI').1 hV 1).elim
      (fun h ↦ h (by simpa using hR0)) (fun h ↦ h (by simpa using hI0))
  have hfeas : IsL2PQTPIAFeasible net ifR ifI vR vI := by
    rw [isL2PQTPIAFeasible_iff, isL2TPIAFeasible_iff]
    refine ⟨(isNonvanishingVoltage_iff_ne_zero vR vI).2 fun i ↦ by simp [vR], ?_, ?_⟩
    · ext i; fin_cases i <;> simp [kclResidualReal_apply, nonlinearCurrentReal_apply,
        voltageMagSq_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, net, vR, vI, ifR]
    · ext i; fin_cases i <;> simp [kclResidualImag_apply, nonlinearCurrentImag_apply,
        Matrix.mulVec, dotProduct, net, vR, vI, ifI]
  have hsupp : ∀ k ≠ (0 : Fin 2), ifR k = 0 ∧ ifI k = 0 := fun k hk ↦ by
    fin_cases k
    · exact absurd rfl hk
    · simp [ifR, ifI]
  have hne : (1 : Fin 2) ≠ 0 := by decide
  have hGB : (net.conductance 0 1) ^ 2 + (net.susceptance 0 1) ^ 2 ≠ 0 := by simp [net]
  exact ⟨net, ifR, ifI, vR, vI, 0, 1, hinfeas, hfeas, hsupp, hne, hGB,
    not_isLocalMinOn_leastSquaresPQNLP_of_not_isPQTPFSolution_of_sparseOne
      net (fun hsol ↦ hinfeas ⟨vR, vI, hsol⟩) hfeas hsupp hne hGB⟩

end OffDiagonalSpread

end Papers.arxiv_2110_11244
