module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Albeverio, Alexander K. Motovilov,
   "Optimal bounds on the speed of subspace evolution", arXiv:2111.05677v2,
   https://arxiv.org/abs/2111.05677, DOI: https://doi.org/10.1088/1751-8121/ac6bcf.
   Copyright © 2021 Sergio Albeverio, Alexander K. Motovilov (retained under CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/). Provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2111_05677.DispersionSpeedLimit
public import Papers.arxiv_2111_05677.TwoLevelSystem

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift

/-!
# Sharpness Equalities, Remark 3.4 Counterexample, and Infinite-Dimensional Unbounded Witness

This module formalizes the sharpness equalities, counterexamples, and infinite-dimensional
unbounded non-vacuity witnesses for Sergio Albeverio and Alexander K. Motovilov,
*Optimal bounds on the speed of subspace evolution* (`arXiv:2111.05677v2`):

1. **Remark 3.2 (`\label{rhoth}`) converse failure**: `Q.projectionGap R < c` does not imply
   `Q.maxPrincipalAngle R < c` (`exists_projectionGap_lt_not_maxPrincipalAngle_lt`).
2. **Remarks 3.11, 3.14, and 3.17 sharpness equalities** on the two-level quantum system
   (`EuclideanSpace ℂ (Fin 2)`): exact equality attainment in Theorem 3.6 (`\label{TBound}`),
   Corollary 3.9 (`\label{TtPb}`), `\label{VHPbf2}`, Theorem 3.12 (`\label{TBoundE}`,
   `\label{TtPb1}`), Lemma 3.16 (`\label{AMm}`), and Theorem 3.18 (`\label{EEmima}`,
   `\label{FBound}`, `\label{TtPbE}`), together with `spectrum_twoLevelHamiltonianCLM`.
3. **Remark 3.4 `\label{impr1}` counterexample** on `EuclideanSpace ℂ (Fin 3)` with strictly
   nontrivial proper subspaces `⊥ < R < Q < ⊤` showing that `\sin \varphi(Q, R) = \|R^\perp Q\|`
   differs from the transposed norm `\|Q^\perp R\|`.
4. **Infinite-dimensional unbounded self-adjoint non-vacuity witness** on
   `lp (fun _ : ℕ ↦ ℂ) 2` (`ℓ²(ℕ; ℂ)`) with diagonal Hamiltonian `(A f)_n = (n + 1) f_n`
   and one-dimensional superposition subspace `P₀ = ℂ ∙ ((1 / √2)(e_0 + e_1))`, jointly
   inhabiting all hypotheses of Theorem 2.1, Lemma 3.1, Theorem 3.6, Corollary 3.9, and
   Theorem 3.12 with strictly positive evolution speed `V_{A, P₀} = ΔE_{P₀} = 1 / 2`.

All declarations live in `namespace Papers.arxiv_2111_05677`.

## Main declarations

* `exists_projectionGap_lt_not_maxPrincipalAngle_lt`,
  `twoLevel_commutatorSpeedLimit_sharp`,
  `twoLevel_dispersionSpeedLimit_sharp`,
  `spectrum_twoLevelHamiltonianCLM`,
  `twoLevel_spectralWidth_sharp`,
  `counterexample_directedMaxPrincipalAngle_eq_impr1`.
* `unboundedNumberDomain`, `mem_unboundedNumberDomain_iff`,
  `unboundedNumberPMap`, `unboundedNumberPMap_domain`,
  `isSelfAdjoint_unboundedNumberPMap`, `unbounded_unboundedNumberPMap`,
  `unboundedNumberSubspace`, `unboundedNumberSubspace_def`,
  `instHasOrthogonalProjectionUnboundedNumberSubspace`,
  `exists_unbounded_infiniteDim_subspaceEvolution_witness`.

## Source correspondence

Cites `main.tex` (`arXiv:2111.05677v2`):
* `\label{rhoth}` (Remark 3.2, lines 939–946):
  `exists_projectionGap_lt_not_maxPrincipalAngle_lt`.
* `\label{t12}`, `\label{impr1}` (Remark 3.4, eqs. (3.12)–(3.13), lines 974–982):
  `counterexample_directedMaxPrincipalAngle_eq_impr1`.
* `\label{exmpl}`, `\label{HPexnorm}`, `\label{HPnormEE}`, `\label{ThetEx}` (Remarks 3.11, 3.14,
  3.17, lines 1183–1192, 1279–1285, 1334–1337):
  `twoLevel_commutatorSpeedLimit_sharp`, `twoLevel_dispersionSpeedLimit_sharp`,
  `spectrum_twoLevelHamiltonianCLM`, `twoLevel_spectralWidth_sharp`.
* Joint intended-domain non-vacuity for Theorem 2.1 (`\label{Lmain}`), Lemma 3.1
  (`\label{Lnaive}`), Theorem 3.6 (`\label{Th2}`), Corollary 3.9 (`\label{Cor1}`), and
  Theorem 3.12 (`\label{TTtheta}`):
  `unboundedNumberPMap`, `isSelfAdjoint_unboundedNumberPMap`, `unbounded_unboundedNumberPMap`,
  `unboundedNumberSubspace`, `exists_unbounded_infiniteDim_subspaceEvolution_witness`.

## Formalization notes

* In Remark 3.4 (`main.tex`, Eq. (3.13), lines 979–982),
  the paper states that `\sin \varphi(\mathfrak{Q}, \mathfrak{R}) = \|Q^\perp R\|` is
  equivalent to `\sin \varphi(\mathfrak{Q}, \mathfrak{R}) = \sup_{x \in \mathfrak{Q}, \|x\|=1}
  \mathrm{dist}(x, \mathfrak{R})` (Eq. (3.12)). Because `\mathrm{dist}(x,
  \mathfrak{R}) = \|R^\perp x\|` for `x \in \mathfrak{Q}`, the true supremum equals `\|R^\perp Q\|`
  (`MaximalAngle.sin_directedMaxPrincipalAngle`), whereas
  `\|Q^\perp R\| = \sin \varphi(\mathfrak{R}, \mathfrak{Q})`.
  `counterexample_directedMaxPrincipalAngle_eq_impr1` provides a compiling counterexample on
  `EuclideanSpace ℂ (Fin 3)` with strictly nontrivial proper subspaces `⊥ < R < Q < ⊤`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set ContinuousLinearMap
open scoped InnerProductSpace ENNReal Papers.arxiv_2111_05677

namespace Papers.arxiv_2111_05677

open LinearPMap

section SharpnessAndErratum

private lemma maxPrincipalAngle_congr' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q₁ Q₂ R₁ R₂ : Submodule ℂ H}
    [Q₁.HasOrthogonalProjection] [Q₂.HasOrthogonalProjection]
    [R₁.HasOrthogonalProjection] [R₂.HasOrthogonalProjection]
    (hQ : Q₁ = Q₂) (hR : R₁ = R₂) :
    Q₁.maxPrincipalAngle R₁ = Q₂.maxPrincipalAngle R₂ := by
  subst hQ hR; rfl

private lemma projectionGap_eq_zero_of_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {Q R : Submodule ℂ H}
    [Q.HasOrthogonalProjection] [R.HasOrthogonalProjection] (h : Q = R) :
    Q.projectionGap R = 0 := by
  subst h
  exact Submodule.projectionGap_self Q

/-- **Remark 3.2 (`\label{rhoth}`, lines 943–945) converse failure**:
the bound `Q.projectionGap R < c` does not imply `Q.maxPrincipalAngle R < c` in general; for
orthogonal one-dimensional subspaces `Q, R` of `EuclideanSpace ℂ (Fin 2)` and `c = 5 / 4`,
`Q.projectionGap R = 1 < 5 / 4` while `Q.maxPrincipalAngle R = π / 2 > 5 / 4`. -/
theorem exists_projectionGap_lt_not_maxPrincipalAngle_lt :
    ∃ Q R : Submodule ℂ (EuclideanSpace ℂ (Fin 2)),
      ∃ _ : Q.HasOrthogonalProjection, ∃ _ : R.HasOrthogonalProjection,
      ∃ c : ℝ, 0 < c ∧ Q.projectionGap R < c ∧ ¬ Q.maxPrincipalAngle R < c := by
  let Q : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {twoLevelBasisLeft}
  let R : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := Submodule.span ℂ {twoLevelBasisRight}
  have hQ_proj : Q.starProjection =
      InnerProductSpace.rankOne ℂ twoLevelBasisLeft twoLevelBasisLeft := by
    ext x
    simp [Q, Submodule.starProjection_unit_singleton ℂ norm_twoLevelBasisLeft,
      InnerProductSpace.rankOne_apply]
  have hR_proj : R.starProjection =
      InnerProductSpace.rankOne ℂ twoLevelBasisRight twoLevelBasisRight := by
    ext x
    simp [R, Submodule.starProjection_unit_singleton ℂ norm_twoLevelBasisRight,
      InnerProductSpace.rankOne_apply]
  have hgap : Q.projectionGap R = 1 := by
    rw [Submodule.projectionGap_def, hQ_proj, hR_proj]
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hsq : ‖(InnerProductSpace.rankOne ℂ twoLevelBasisLeft twoLevelBasisLeft -
          InnerProductSpace.rankOne ℂ twoLevelBasisRight twoLevelBasisRight) x‖ ^ 2 ≤
          (1 * ‖x‖) ^ 2 := by
        have happly : (InnerProductSpace.rankOne ℂ twoLevelBasisLeft twoLevelBasisLeft -
            InnerProductSpace.rankOne ℂ twoLevelBasisRight twoLevelBasisRight) x =
            ⟪twoLevelBasisLeft, x⟫_ℂ • twoLevelBasisLeft -
              ⟪twoLevelBasisRight, x⟫_ℂ • twoLevelBasisRight := by
          simp [InnerProductSpace.rankOne_apply]
        have hpyth := norm_add_smul_sq_of_orthonormal norm_twoLevelBasisLeft
          norm_twoLevelBasisRight inner_twoLevelBasisLeft_twoLevelBasisRight
          ⟪twoLevelBasisLeft, x⟫_ℂ (-⟪twoLevelBasisRight, x⟫_ℂ)
        rw [neg_smul, ← sub_eq_add_neg, norm_neg] at hpyth
        have hbessel := norm_inner_sq_add_norm_inner_sq_le norm_twoLevelBasisLeft
          norm_twoLevelBasisRight inner_twoLevelBasisLeft_twoLevelBasisRight x
        rw [one_mul, happly, hpyth]
        exact hbessel
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq
    · have hleft : (InnerProductSpace.rankOne ℂ twoLevelBasisLeft twoLevelBasisLeft -
          InnerProductSpace.rankOne ℂ twoLevelBasisRight twoLevelBasisRight) twoLevelBasisLeft =
          twoLevelBasisLeft := by
        have h21 : ⟪twoLevelBasisRight, twoLevelBasisLeft⟫_ℂ = 0 := by
          rw [← inner_conj_symm, inner_twoLevelBasisLeft_twoLevelBasisRight, _root_.map_zero]
        simp [InnerProductSpace.rankOne_apply, norm_twoLevelBasisLeft, h21]
      have hle := (InnerProductSpace.rankOne ℂ twoLevelBasisLeft twoLevelBasisLeft -
        InnerProductSpace.rankOne ℂ twoLevelBasisRight twoLevelBasisRight).le_opNorm
          twoLevelBasisLeft
      rwa [hleft, norm_twoLevelBasisLeft, mul_one] at hle
  have hang : Q.maxPrincipalAngle R = Real.pi / 2 := by
    rw [Submodule.maxPrincipalAngle_def, hgap, Real.arcsin_one]
  refine ⟨Q, R, inferInstance, inferInstance, 5 / 4, by norm_num, ?_, ?_⟩
  · rw [hgap]; norm_num
  · rw [hang]; linarith [Real.pi_gt_three]

/-- **Remark 3.11 (lines 1188–1192) sharpness of Theorem 3.6 `\eqref{TBound}` and Corollary 3.9
`\eqref{TtPb}`**:
in Example 3.10 on `EuclideanSpace ℂ (Fin 2)`, with `A = twoLevelHamiltonianPMap ... E₁ E₂` and
`P₀ = twoLevelSubspace ...`:
1. `commutatorNorm A hA P₀ hdom = |E₂ - E₁| / 2`,
2. whenever `|E₂ - E₁| / 2 * |t - s| ≤ π / 2`, exact equality holds in Theorem 3.6:
   `ϑ(P_s, P_t) = commutatorNorm A hA P₀ hdom * |t - s|`, and
3. when `E₁ ≠ E₂` and `0 < θ ≤ π / 2`, setting `T_θ := θ / (|E₂ - E₁| / 2)` gives `0 < T_θ`,
   `ϑ(P₀, P_{T_θ}) = θ`, and exact equality `T_θ = θ / commutatorNorm A hA P₀ hdom`. -/
theorem twoLevel_commutatorSpeedLimit_sharp (E₁ E₂ : ℝ) :
    let e₁ := twoLevelBasisLeft
    let e₂ := twoLevelBasisRight
    let A := twoLevelHamiltonianPMap e₁ e₂ E₁ E₂
    let hA := isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂
    let P₀ := twoLevelSubspace e₁ e₂
    let hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain := fun _ _ ↦ trivial
    commutatorNorm A hA P₀ hdom = |E₂ - E₁| / 2 ∧
      (∀ s t : ℝ, |E₂ - E₁| / 2 * |t - s| ≤ Real.pi / 2 →
        (subspacePath A hA P₀ s).maxPrincipalAngle (subspacePath A hA P₀ t) =
          commutatorNorm A hA P₀ hdom * |t - s|) ∧
      (E₁ ≠ E₂ → ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 2 →
        let T_θ := θ / (|E₂ - E₁| / 2)
        0 < T_θ ∧
          P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ) = θ ∧
          T_θ = θ / commutatorNorm A hA P₀ hdom) := by
  intro e₁ e₂ A hA P₀ hdom
  have hV : commutatorNorm A hA P₀ hdom = |E₂ - E₁| / 2 :=
    sSup_norm_pathCommutatorPMap_twoLevelHamiltonianPMap_zero
      norm_twoLevelBasisLeft norm_twoLevelBasisRight inner_twoLevelBasisLeft_twoLevelBasisRight
      E₁ E₂ hdom
  refine ⟨hV, fun s t hpi ↦ ?_, fun hne θ hθ hθpi ↦ ?_⟩
  · rw [hV]
    exact maxPrincipalAngle_subspacePath_twoLevelSubspace
      norm_twoLevelBasisLeft norm_twoLevelBasisRight inner_twoLevelBasisLeft_twoLevelBasisRight
      E₁ E₂ s t hpi
  · have hpos : 0 < |E₂ - E₁| / 2 := by
      have : 0 < |E₂ - E₁| := abs_pos.mpr (sub_ne_zero.mpr hne.symm)
      linarith
    set T_θ := θ / (|E₂ - E₁| / 2)
    have hT_pos : 0 < T_θ := div_pos hθ hpos
    have hpi : |E₂ - E₁| / 2 * |T_θ - 0| ≤ Real.pi / 2 := by
      rw [sub_zero, abs_of_pos hT_pos, mul_div_cancel₀ _ hpos.ne']
      exact hθpi
    have hang := maxPrincipalAngle_subspacePath_twoLevelSubspace
      norm_twoLevelBasisLeft norm_twoLevelBasisRight inner_twoLevelBasisLeft_twoLevelBasisRight
      E₁ E₂ 0 T_θ hpi
    rw [maxPrincipalAngle_congr' (subspacePath_zero A hA P₀) rfl, sub_zero, abs_of_pos hT_pos,
      mul_div_cancel₀ _ hpos.ne'] at hang
    exact ⟨hT_pos, hang, by rw [hV]⟩

/-- **Remark 3.14 (lines 1279–1285) sharpness of `\eqref{VHPbf2}` and Theorem 3.12
`\eqref{TBoundE}`, `\eqref{TtPb1}`**:
in Example 3.10 on `EuclideanSpace ℂ (Fin 2)`:
1. `subspaceEnergyDispersion A P₀ = |E₂ - E₁| / 2 = commutatorNorm A hA P₀ hdom`,
2. whenever `|E₂ - E₁| / 2 * |t - s| ≤ π / 2`, exact equality holds in Theorem 3.12:
   `ϑ(P_s, P_t) = subspaceEnergyDispersion A P₀ * |t - s|`, and
3. when `E₁ ≠ E₂` and `0 < θ ≤ π / 2`, setting `T_θ := θ / (|E₂ - E₁| / 2)` gives
   `ϑ(P₀, P_{T_θ}) = θ` and exact equality `T_θ = θ / subspaceEnergyDispersion A P₀`. -/
theorem twoLevel_dispersionSpeedLimit_sharp (E₁ E₂ : ℝ) :
    let e₁ := twoLevelBasisLeft
    let e₂ := twoLevelBasisRight
    let A := twoLevelHamiltonianPMap e₁ e₂ E₁ E₂
    let hA := isSelfAdjoint_twoLevelHamiltonianPMap e₁ e₂ E₁ E₂
    let P₀ := twoLevelSubspace e₁ e₂
    let hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain := fun _ _ ↦ trivial
    subspaceEnergyDispersion A P₀ = |E₂ - E₁| / 2 ∧
      commutatorNorm A hA P₀ hdom = subspaceEnergyDispersion A P₀ ∧
      (∀ s t : ℝ, |E₂ - E₁| / 2 * |t - s| ≤ Real.pi / 2 →
        (subspacePath A hA P₀ s).maxPrincipalAngle (subspacePath A hA P₀ t) =
          subspaceEnergyDispersion A P₀ * |t - s|) ∧
      (E₁ ≠ E₂ → ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 2 →
        let T_θ := θ / (|E₂ - E₁| / 2)
        0 < T_θ ∧
          P₀.maxPrincipalAngle (subspacePath A hA P₀ T_θ) = θ ∧
          T_θ = θ / subspaceEnergyDispersion A P₀) := by
  intro e₁ e₂ A hA P₀ hdom
  let ψ₀ : A.domain := ⟨twoLevelInitialState e₁ e₂, trivial⟩
  have hψ₀ : ‖(ψ₀ : EuclideanSpace ℂ (Fin 2))‖ = 1 :=
    norm_twoLevelInitialState norm_twoLevelBasisLeft norm_twoLevelBasisRight
      inner_twoLevelBasisLeft_twoLevelBasisRight
  have hΔ_state : stateEnergyDispersion A ψ₀ = |E₂ - E₁| / 2 := by
    rw [isFormalAdjoint_stateEnergyDispersion_eq_sqrt_re hA.isFormalAdjoint]
    exact sqrt_norm_twoLevelHamiltonianCLM_initialState_sq_sub_inner_sq
      norm_twoLevelBasisLeft norm_twoLevelBasisRight
      inner_twoLevelBasisLeft_twoLevelBasisRight E₁ E₂
  have hΔ : subspaceEnergyDispersion A P₀ = |E₂ - E₁| / 2 := by
    change subspaceEnergyDispersion A (Submodule.span ℂ {(ψ₀ : EuclideanSpace ℂ (Fin 2))}) = _
    rw [subspaceEnergyDispersion_span_singleton A hψ₀, hΔ_state]
  obtain ⟨hV, hTBound, hTtPb⟩ := twoLevel_commutatorSpeedLimit_sharp E₁ E₂
  refine ⟨hΔ, hV.trans hΔ.symm, fun s t hpi ↦ ?_, fun hne θ hθ hθpi ↦ ?_⟩
  · have htb := hTBound s t hpi
    rw [hV] at htb
    rw [hΔ]
    exact htb
  · obtain ⟨hT_pos, hang, hT_eq⟩ := hTtPb hne θ hθ hθpi
    exact ⟨hT_pos, hang, hT_eq.trans (by rw [hV, hΔ])⟩

/-- Spectrum of the two-level Hamiltonian `twoLevelHamiltonianCLM twoLevelBasisLeft
twoLevelBasisRight E₁ E₂` on `EuclideanSpace ℂ (Fin 2)`: `spectrum ℝ T = {E₁, E₂}`. -/
theorem spectrum_twoLevelHamiltonianCLM (E₁ E₂ : ℝ) :
    spectrum ℝ (twoLevelHamiltonianCLM twoLevelBasisLeft twoLevelBasisRight E₁ E₂) = {E₁, E₂} := by
  set e₁ := twoLevelBasisLeft
  set e₂ := twoLevelBasisRight
  set T := twoLevelHamiltonianCLM e₁ e₂ E₁ E₂
  have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by simp [e₁, norm_twoLevelBasisLeft]
  have he₂₂ : ⟪e₂, e₂⟫_ℂ = 1 := by simp [e₂, norm_twoLevelBasisRight]
  have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by
    rw [← inner_conj_symm, inner_twoLevelBasisLeft_twoLevelBasisRight, _root_.map_zero]
  have hTx (v : EuclideanSpace ℂ (Fin 2)) :
      T v = ((E₁ : ℂ) * ⟪e₁, v⟫_ℂ) • e₁ + ((E₂ : ℂ) * ⟪e₂, v⟫_ℂ) • e₂ :=
    twoLevelHamiltonianCLM_apply e₁ e₂ E₁ E₂ v
  have he₁_in : E₁ ∈ spectrum ℝ T := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have hmul :
        (u.val * u.inv) e₁ =
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₁ := by
      rw [u.val_inv]
    change u.val (u.inv e₁) = e₁ at hmul
    rw [hu] at hmul
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ ⟪e₁, v⟫_ℂ) hmul
    have hzero : ⟪e₁, (algebraMap ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) E₁ -
        T) (u.inv e₁)⟫_ℂ = 0 := by
      rw [_root_.sub_apply, algebraMap_real_eq_smul_id, _root_.smul_apply,
        ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, hTx,
        inner_add_right, inner_smul_right, inner_smul_right, he₁₁,
        inner_twoLevelBasisLeft_twoLevelBasisRight]
      ring
    rw [hzero, he₁₁] at h1
    exact zero_ne_one h1
  have he₂_in : E₂ ∈ spectrum ℝ T := by
    rw [spectrum.mem_iff]
    rintro ⟨u, hu⟩
    have hmul :
        (u.val * u.inv) e₂ =
          (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) e₂ := by
      rw [u.val_inv]
    change u.val (u.inv e₂) = e₂ at hmul
    rw [hu] at hmul
    have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ ⟪e₂, v⟫_ℂ) hmul
    have hzero : ⟪e₂, (algebraMap ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) E₂ -
        T) (u.inv e₂)⟫_ℂ = 0 := by
      rw [_root_.sub_apply, algebraMap_real_eq_smul_id, _root_.smul_apply,
        ContinuousLinearMap.id_apply, inner_sub_right, inner_smul_right, hTx,
        inner_add_right, inner_smul_right, inner_smul_right, he₂₂, he₂₁]
      ring
    rw [hzero, he₂₂] at h1
    exact zero_ne_one h1
  ext r
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hr ↦ ?_, ?_⟩
  · by_contra hne
    push Not at hne
    have hr1 : ((r - E₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne.1)
    have hr2 : ((r - E₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne.2)
    let S : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
      ((r - E₁ : ℝ)⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ e₁ e₁ +
        ((r - E₂ : ℝ)⁻¹ : ℂ) • InnerProductSpace.rankOne ℂ e₂ e₂
    have hSv (v : EuclideanSpace ℂ (Fin 2)) :
        S v = ((r - E₁ : ℝ)⁻¹ : ℂ) • (⟪e₁, v⟫_ℂ • e₁) +
          ((r - E₂ : ℝ)⁻¹ : ℂ) • (⟪e₂, v⟫_ℂ • e₂) := by
      simp only [S, _root_.add_apply, _root_.smul_apply, InnerProductSpace.rankOne_apply]
    have hunit : IsUnit (algebraMap ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) r -
        T) := by
      refine ⟨⟨algebraMap ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) r - T,
        S, ?_, ?_⟩, rfl⟩
      · refine ContinuousLinearMap.ext fun x ↦ ?_
        have hcomp : ((algebraMap ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) r -
            T) * S) x = (r : ℂ) • S x - T (S x) := by
          rw [mul_apply_eq_comp, _root_.sub_apply, algebraMap_real_eq_smul_id, _root_.smul_apply,
            ContinuousLinearMap.id_apply]
        rw [hcomp, one_apply_eq_self]
        have hx : x = ⟪e₁, x⟫_ℂ • e₁ + ⟪e₂, x⟫_ℂ • e₂ := by
          ext i
          fin_cases i <;>
            simp [e₁, e₂, twoLevelBasisLeft_def, twoLevelBasisRight_def,
              EuclideanSpace.inner_single_left, EuclideanSpace.single]
        have hS1 : ⟪e₁, S x⟫_ℂ = ((r - E₁ : ℝ)⁻¹ : ℂ) * ⟪e₁, x⟫_ℂ := by
          rw [hSv, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            inner_smul_right, he₁₁, inner_twoLevelBasisLeft_twoLevelBasisRight]
          ring
        have hS2 : ⟪e₂, S x⟫_ℂ = ((r - E₂ : ℝ)⁻¹ : ℂ) * ⟪e₂, x⟫_ℂ := by
          rw [hSv, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
            inner_smul_right, he₂₂, he₂₁]
          ring
        rw [hTx, hS1, hS2, hSv]
        have h1 : (r : ℂ) • (((r - E₁ : ℝ)⁻¹ : ℂ) • (⟪e₁, x⟫_ℂ • e₁) +
              ((r - E₂ : ℝ)⁻¹ : ℂ) • (⟪e₂, x⟫_ℂ • e₂)) -
            (((E₁ : ℂ) * (((r - E₁ : ℝ)⁻¹ : ℂ) * ⟪e₁, x⟫_ℂ)) • e₁ +
              ((E₂ : ℂ) * (((r - E₂ : ℝ)⁻¹ : ℂ) * ⟪e₂, x⟫_ℂ)) • e₂) =
            ((((r - E₁ : ℝ) : ℂ) * ((r - E₁ : ℝ)⁻¹ : ℂ)) * ⟪e₁, x⟫_ℂ) • e₁ +
              ((((r - E₂ : ℝ) : ℂ) * ((r - E₂ : ℝ)⁻¹ : ℂ)) * ⟪e₂, x⟫_ℂ) • e₂ := by
          push_cast; module
        rw [h1, mul_inv_cancel₀ hr1, mul_inv_cancel₀ hr2, one_mul, one_mul, ← hx]
      · refine ContinuousLinearMap.ext fun x ↦ ?_
        have hcomp :
            (S * (algebraMap ℝ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) r - T))
              x = S ((r : ℂ) • x - T x) := by
          rw [mul_apply_eq_comp, _root_.sub_apply, algebraMap_real_eq_smul_id, _root_.smul_apply,
            ContinuousLinearMap.id_apply]
        rw [hcomp, one_apply_eq_self]
        have hx : x = ⟪e₁, x⟫_ℂ • e₁ + ⟪e₂, x⟫_ℂ • e₂ := by
          ext i
          fin_cases i <;>
            simp [e₁, e₂, twoLevelBasisLeft_def, twoLevelBasisRight_def,
              EuclideanSpace.inner_single_left, EuclideanSpace.single]
        have hT1 : ⟪e₁, (r : ℂ) • x - T x⟫_ℂ = ((r - E₁ : ℝ) : ℂ) * ⟪e₁, x⟫_ℂ := by
          rw [inner_sub_right, inner_smul_right, hTx, inner_add_right, inner_smul_right,
            inner_smul_right, he₁₁, inner_twoLevelBasisLeft_twoLevelBasisRight]
          push_cast; ring
        have hT2 : ⟪e₂, (r : ℂ) • x - T x⟫_ℂ = ((r - E₂ : ℝ) : ℂ) * ⟪e₂, x⟫_ℂ := by
          rw [inner_sub_right, inner_smul_right, hTx, inner_add_right, inner_smul_right,
            inner_smul_right, he₂₂, he₂₁]
          push_cast; ring
        rw [hSv, hT1, hT2, smul_smul, smul_smul, ← mul_assoc, ← mul_assoc,
          inv_mul_cancel₀ hr1, inv_mul_cancel₀ hr2, one_mul, one_mul, ← hx]
    exact hr hunit
  · rintro (rfl | rfl)
    · exact he₁_in
    · exact he₂_in

/-- **Remark 3.17 (lines 1334–1337) sharpness of Lemma 3.16 `\eqref{AMm}` and Theorem 3.18
`\eqref{EEmima}`, `\eqref{FBound}`, `\eqref{TtPbE}`**:
in Example 3.10 on `EuclideanSpace ℂ (Fin 2)`, with
`T := twoLevelHamiltonianCLM twoLevelBasisLeft twoLevelBasisRight E₁ E₂` and
`P₀ := twoLevelSubspace twoLevelBasisLeft twoLevelBasisRight`:
1. `spectrumMin T = min E₁ E₂`, `spectrumMax T = max E₁ E₂`, and
   `(spectrumMax T - spectrumMin T) / 2 = |E₂ - E₁| / 2`,
2. exact equality holds in Lemma 3.16 `\eqref{AMm}` at `e = twoLevelInitialState e₁ e₂`:
   `‖T e‖ ^ 2 - (Re ⟪T e, e⟫) ^ 2 = (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2`,
3. exact equality holds in Theorem 3.18 `\eqref{EEmima}`:
   `subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ = (spectrumMax T - spectrumMin T) / 2`,
4. exact equality holds in Theorem 3.18 `\eqref{FBound}` and `\eqref{TtPbE}`:
   `ϑ(P_s, P_t) = ((spectrumMax T - spectrumMin T) / 2) * |t - s|` and
   `T_θ = (2 * θ) / (spectrumMax T - spectrumMin T)` when `E₁ ≠ E₂`. -/
theorem twoLevel_spectralWidth_sharp (E₁ E₂ : ℝ) :
    let e₁ := twoLevelBasisLeft
    let e₂ := twoLevelBasisRight
    let T := twoLevelHamiltonianCLM e₁ e₂ E₁ E₂
    let e := twoLevelInitialState e₁ e₂
    let P₀ := twoLevelSubspace e₁ e₂
    spectrumMin T = min E₁ E₂ ∧
      spectrumMax T = max E₁ E₂ ∧
      (spectrumMax T - spectrumMin T) / 2 = |E₂ - E₁| / 2 ∧
      ‖T e‖ ^ 2 - (RCLike.re ⟪T e, e⟫_ℂ) ^ 2 =
        (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2 ∧
      subspaceEnergyDispersion (T.toLinearMap.toPMap ⊤) P₀ =
        (spectrumMax T - spectrumMin T) / 2 ∧
      (∀ s t : ℝ, |E₂ - E₁| / 2 * |t - s| ≤ Real.pi / 2 →
        (subspacePath (T.toLinearMap.toPMap ⊤)
            (isSelfAdjoint_toPMap_top (isSelfAdjoint_twoLevelHamiltonianCLM e₁ e₂ E₁ E₂))
            P₀ s).maxPrincipalAngle
          (subspacePath (T.toLinearMap.toPMap ⊤)
            (isSelfAdjoint_toPMap_top (isSelfAdjoint_twoLevelHamiltonianCLM e₁ e₂ E₁ E₂))
            P₀ t) =
          ((spectrumMax T - spectrumMin T) / 2) * |t - s|) ∧
      (E₁ ≠ E₂ → ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi / 2 →
        let T_θ := θ / (|E₂ - E₁| / 2)
        0 < T_θ ∧
          P₀.maxPrincipalAngle
            (subspacePath (T.toLinearMap.toPMap ⊤)
              (isSelfAdjoint_toPMap_top (isSelfAdjoint_twoLevelHamiltonianCLM e₁ e₂ E₁ E₂))
              P₀ T_θ) = θ ∧
          T_θ = (2 * θ) / (spectrumMax T - spectrumMin T)) := by
  intro e₁ e₂ T e P₀
  have hspec : spectrum ℝ T = ({E₁, E₂} : Set ℝ) := spectrum_twoLevelHamiltonianCLM E₁ E₂
  have hmin : spectrumMin T = min E₁ E₂ := by
    rw [spectrumMin_def, hspec, csInf_pair]
  have hmax : spectrumMax T = max E₁ E₂ := by
    rw [spectrumMax_def, hspec, csSup_pair]
  have hhalf : (spectrumMax T - spectrumMin T) / 2 = |E₂ - E₁| / 2 := by
    rw [hmin, hmax, max_sub_min_eq_abs, abs_sub_comm]
  have hvar : ‖T e‖ ^ 2 - (RCLike.re ⟪T e, e⟫_ℂ) ^ 2 =
      (1 / 4) * (spectrumMax T - spectrumMin T) ^ 2 := by
    have h1 := norm_twoLevelHamiltonianCLM_initialState_sq
      norm_twoLevelBasisLeft norm_twoLevelBasisRight
      inner_twoLevelBasisLeft_twoLevelBasisRight E₁ E₂
    have h2 := re_inner_twoLevelHamiltonianCLM_initialState
      norm_twoLevelBasisLeft norm_twoLevelBasisRight
      inner_twoLevelBasisLeft_twoLevelBasisRight E₁ E₂
    change ‖T e‖ ^ 2 = (E₁ ^ 2 + E₂ ^ 2) / 2 at h1
    change RCLike.re ⟪T e, e⟫_ℂ = (E₁ + E₂) / 2 at h2
    rw [h1, h2, hmin, hmax, max_sub_min_eq_abs, sq_abs]
    ring
  obtain ⟨hΔ, _, hTBound, hTtPb⟩ := twoLevel_dispersionSpeedLimit_sharp E₁ E₂
  have hA_eq : (T.toLinearMap.toPMap ⊤) = twoLevelHamiltonianPMap e₁ e₂ E₁ E₂ := rfl
  refine ⟨hmin, hmax, hhalf, hvar, ?_, fun s t hpi ↦ ?_, fun hne θ hθ hθpi ↦ ?_⟩
  · rw [hA_eq, hΔ, hhalf]
  · have htb := hTBound s t hpi
    rw [hΔ, ← hhalf] at htb
    exact htb
  · obtain ⟨hT_pos, hang, hT_eq⟩ := hTtPb hne θ hθ hθpi
    have h2 : (2 * θ) / (spectrumMax T - spectrumMin T) =
        θ / subspaceEnergyDispersion (twoLevelHamiltonianPMap e₁ e₂ E₁ E₂) P₀ := by
      rw [hΔ, ← hhalf, div_div_eq_mul_div, mul_comm]
    exact ⟨hT_pos, hang, hT_eq.trans h2.symm⟩

/-- **Counterexample to equation `\eqref{impr1}` in Remark 3.4
(`main.tex`, eq. (3.13), lines 979–982)**:
for the strictly nontrivial proper closed subspaces
`Q = Submodule.span ℂ {e₀, e₁}` and `R = Submodule.span ℂ {e₀}` in `EuclideanSpace ℂ (Fin 3)`
(`⊥ < R < Q < ⊤`, so `Q ≠ ⊥`, `Q ≠ ⊤`, `R ≠ ⊥`, `R ≠ ⊤`), one has
`\sup_{x \in Q, \|x\| = 1} \mathrm{dist}(x, R) = 1` and `\sin \varphi(Q, R) = \|R^\perp Q\| = 1`,
whereas the transposed norm `\|Q^\perp R\|` written in `\eqref{impr1}` equals `0`. -/
theorem counterexample_directedMaxPrincipalAngle_eq_impr1 :
    let e₀ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 1 1
    let Q : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀, e₁}
    let R : Submodule ℂ (EuclideanSpace ℂ (Fin 3)) := Submodule.span ℂ {e₀}
    Q ≠ ⊥ ∧ Q ≠ ⊤ ∧ R ≠ ⊥ ∧ R ≠ ⊤ ∧
      sSup ((fun x : EuclideanSpace ℂ (Fin 3) ↦ Metric.infDist x (R : Set _)) ''
        {x : EuclideanSpace ℂ (Fin 3) | x ∈ Q ∧ ‖x‖ = 1}) = 1 ∧
      Real.sin (directedMaxPrincipalAngle Q R) = 1 ∧
      ‖Qᗮ.starProjection ∘L R.starProjection‖ = 0 ∧
      Real.sin (directedMaxPrincipalAngle Q R) ≠ ‖Qᗮ.starProjection ∘L R.starProjection‖ := by
  intro e₀ e₁ Q R
  let e₂ : EuclideanSpace ℂ (Fin 3) := EuclideanSpace.single 2 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have hRQ : R ≤ Q := Submodule.span_mono (by simp)
  have hR_ne_bot : R ≠ ⊥ := by
    intro hbot
    have hmem : e₀ ∈ R := Submodule.mem_span_singleton_self e₀
    rw [hbot, Submodule.mem_bot] at hmem
    rw [hmem, norm_zero] at he₀_norm
    exact zero_ne_one he₀_norm
  have hQ_ne_bot : Q ≠ ⊥ := fun hbot ↦ hR_ne_bot (le_bot_iff.mp (hRQ.trans hbot.le))
  have hQ_ne_top : Q ≠ ⊤ := by
    intro htop
    have hmem : e₂ ∈ Q := htop.symm ▸ Submodule.mem_top
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 hmem
    have h2 := congrArg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v.ofLp 2) hab
    simp [e₀, e₁, e₂, EuclideanSpace.single] at h2
  have hR_ne_top : R ≠ ⊤ := fun htop ↦ hQ_ne_top (top_le_iff.mp (htop.ge.trans hRQ))
  have htrans : ‖Qᗮ.starProjection ∘L R.starProjection‖ = 0 := by
    rw [norm_eq_zero]
    ext x
    rw [ContinuousLinearMap.comp_apply, _root_.zero_apply, Submodule.starProjection_orthogonal_val,
      Q.starProjection_eq_self_iff.2 (hRQ (R.starProjection_apply_mem x)), sub_self]
  have hsin : Real.sin (directedMaxPrincipalAngle Q R) = 1 := by
    refine le_antisymm (Real.sin_le_one _) ?_
    rw [sin_directedMaxPrincipalAngle]
    have he₁_Q : Q.starProjection e₁ = e₁ :=
      Q.starProjection_eq_self_iff.2 (Submodule.subset_span (by simp))
    have he₁_R : R.starProjection e₁ = 0 := by
      simp [R, Submodule.starProjection_unit_singleton ℂ he₀_norm, he₀₁]
    have happly : (Rᗮ.starProjection ∘L Q.starProjection) e₁ = e₁ := by
      rw [ContinuousLinearMap.comp_apply, he₁_Q, Submodule.starProjection_orthogonal_val, he₁_R,
        sub_zero]
    have hle := (Rᗮ.starProjection ∘L Q.starProjection).le_opNorm e₁
    rwa [happly, he₁_norm, mul_one] at hle
  have hsSup : sSup ((fun x : EuclideanSpace ℂ (Fin 3) ↦ Metric.infDist x (R : Set _)) ''
      {x : EuclideanSpace ℂ (Fin 3) | x ∈ Q ∧ ‖x‖ = 1}) = 1 := by
    rw [← sin_directedMaxPrincipalAngle_eq_sSup_infDist R hQ_ne_bot, hsin]
  refine ⟨hQ_ne_bot, hQ_ne_top, hR_ne_bot, hR_ne_top, hsSup, hsin, htrans, ?_⟩
  rw [hsin, htrans]
  exact one_ne_zero

end SharpnessAndErratum

/-! ### Section 4: Infinite-dimensional unbounded self-adjoint non-vacuity witness on `ℓ²(ℕ; ℂ)` -/

section UnboundedWitness

/-- The dense domain `Dom(A) = {f ∈ ℓ²(ℕ; ℂ) | ((n + 1) f_n)_{n ∈ ℕ} ∈ ℓ²(ℕ; ℂ)}` of the
diagonal unbounded number operator on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
def unboundedNumberDomain : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {f : lp (fun _ : ℕ ↦ ℂ) 2 | Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * f n) 2}
  zero_mem' := by
    have hz : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (0 : lp (fun _ : ℕ ↦ ℂ) 2) n) = 0 := by
      ext n
      simp
    rw [Set.mem_ofPred_eq, hz]
    exact zero_memℓp
  add_mem' {f g} hf hg := by
    have hadd : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (f + g) n) =
        (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * f n) +
          (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * g n) := by
      ext n
      simp [mul_add]
    rw [Set.mem_ofPred_eq, hadd]
    exact Memℓp.add hf hg
  smul_mem' c {f} hf := by
    have hsmul : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (c • f) n) =
        c • (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * f n) := by
      ext n
      simp [mul_left_comm]
    rw [Set.mem_ofPred_eq, hsmul]
    exact hf.const_smul c

/-- Definitional membership characterization of `unboundedNumberDomain`. -/
theorem mem_unboundedNumberDomain_iff (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    f ∈ unboundedNumberDomain ↔ Memℓp (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * f n) 2 :=
  Iff.rfl

/-- The unbounded diagonal self-adjoint operator `(A f)_n = (n + 1) f_n` on
`lp (fun _ : ℕ ↦ ℂ) 2`. -/
def unboundedNumberPMap : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  domain := unboundedNumberDomain
  toFun :=
    { toFun := fun f ↦
        ⟨fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * (f : lp (fun _ : ℕ ↦ ℂ) 2) n, f.2⟩
      map_add' := fun f g ↦ by
        ext n
        change ((n + 1 : ℕ) : ℂ) * (f + g : lp (fun _ : ℕ ↦ ℂ) 2) n =
          ((n + 1 : ℕ) : ℂ) * (f : lp (fun _ : ℕ ↦ ℂ) 2) n +
            ((n + 1 : ℕ) : ℂ) * (g : lp (fun _ : ℕ ↦ ℂ) 2) n
        rw [lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        ext n
        change ((n + 1 : ℕ) : ℂ) * (c • f : lp (fun _ : ℕ ↦ ℂ) 2) n =
          c * (((n + 1 : ℕ) : ℂ) * (f : lp (fun _ : ℕ ↦ ℂ) 2) n)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }

@[simp]
theorem unboundedNumberPMap_domain :
    unboundedNumberPMap.domain = unboundedNumberDomain := rfl

private lemma unboundedNumberPMap_apply_coord (f : unboundedNumberPMap.domain) (n : ℕ) :
    (unboundedNumberPMap f : lp (fun _ : ℕ ↦ ℂ) 2) n =
      ((n + 1 : ℕ) : ℂ) * (f : lp (fun _ : ℕ ↦ ℂ) 2) n := rfl

private lemma single_mem_unboundedNumberDomain (k : ℕ) (c : ℂ) :
    (lp.single 2 k c : lp (fun _ : ℕ ↦ ℂ) 2) ∈ unboundedNumberDomain := by
  rw [mem_unboundedNumberDomain_iff]
  let g : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 k (((k + 1 : ℕ) : ℂ) * c)
  refine Memℓp.mono' (lp.memℓp g) fun n ↦ ?_
  by_cases hn : n = k
  · subst hn
    simp only [g, lp.single_apply_self, le_refl]
  · simp only [g, lp.single_apply_ne 2 k _ hn, mul_zero, norm_zero, le_refl]

private lemma unboundedNumberPMap_single (k : ℕ) (c : ℂ) :
    unboundedNumberPMap ⟨lp.single 2 k c, single_mem_unboundedNumberDomain k c⟩ =
      ((k + 1 : ℕ) : ℂ) • lp.single 2 k c := by
  ext n
  rw [unboundedNumberPMap_apply_coord, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_single]
  by_cases hn : n = k
  · subst hn
    simp [Pi.single_eq_same]
  · simp [Pi.single_eq_of_ne hn]

private lemma norm_natCast_add_one_add_I_ge_one (n : ℕ) :
    (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ) + Complex.I‖ := by
  have hre : (((n + 1 : ℕ) : ℂ) + Complex.I).re = (n : ℝ) + 1 := by simp
  have him : (((n + 1 : ℕ) : ℂ) + Complex.I).im = 1 := by simp
  have h1 : (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ) + Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith
  nlinarith [norm_nonneg (((n + 1 : ℕ) : ℂ) + Complex.I)]

private lemma norm_natCast_add_one_sub_I_ge_one (n : ℕ) :
    (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ) - Complex.I‖ := by
  have hre : (((n + 1 : ℕ) : ℂ) - Complex.I).re = (n : ℝ) + 1 := by simp
  have him : (((n + 1 : ℕ) : ℂ) - Complex.I).im = -1 := by simp
  have h1 : (1 : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ) - Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    nlinarith
  nlinarith [norm_nonneg (((n + 1 : ℕ) : ℂ) - Complex.I)]

private lemma natCast_add_one_le_norm_add_I (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ) + Complex.I‖ := by
  have hre : (((n + 1 : ℕ) : ℂ) + Complex.I).re = (n : ℝ) + 1 := by simp
  have him : (((n + 1 : ℕ) : ℂ) + Complex.I).im = 1 := by simp
  have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ‖((n + 1 : ℕ) : ℂ) + Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    push_cast
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h1

private lemma natCast_add_one_le_norm_sub_I (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ≤ ‖((n + 1 : ℕ) : ℂ) - Complex.I‖ := by
  have hre : (((n + 1 : ℕ) : ℂ) - Complex.I).re = (n : ℝ) + 1 := by simp
  have him : (((n + 1 : ℕ) : ℂ) - Complex.I).im = -1 := by simp
  have h1 : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ ‖((n + 1 : ℕ) : ℂ) - Complex.I‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    push_cast
    nlinarith
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 h1

private lemma memℓp_inv_add_I_mul (φ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) + Complex.I)⁻¹ * φ n) 2 := by
  refine Memℓp.mono' (lp.memℓp φ) fun n ↦ ?_
  rw [norm_mul, norm_inv]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (norm_natCast_add_one_add_I_ge_one n))

private lemma memℓp_natCast_mul_inv_add_I_mul (φ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) + Complex.I)⁻¹ * φ n)) 2 := by
  refine Memℓp.mono' (lp.memℓp φ) fun n ↦ ?_
  simp only [norm_mul, norm_inv, Complex.norm_natCast]
  have hpos : 0 < ‖((n + 1 : ℕ) : ℂ) + Complex.I‖ :=
    lt_of_lt_of_le zero_lt_one (norm_natCast_add_one_add_I_ge_one n)
  have hle : ((n + 1 : ℕ) : ℝ) * ‖((n + 1 : ℕ) : ℂ) + Complex.I‖⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    exact natCast_add_one_le_norm_add_I n
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg (φ n)) hle

private lemma memℓp_inv_sub_I_mul (φ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦ (((n + 1 : ℕ) : ℂ) - Complex.I)⁻¹ * φ n) 2 := by
  refine Memℓp.mono' (lp.memℓp φ) fun n ↦ ?_
  rw [norm_mul, norm_inv]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (norm_natCast_add_one_sub_I_ge_one n))

private lemma memℓp_natCast_mul_inv_sub_I_mul (φ : lp (fun _ : ℕ ↦ ℂ) 2) :
    Memℓp (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) - Complex.I)⁻¹ * φ n)) 2 := by
  refine Memℓp.mono' (lp.memℓp φ) fun n ↦ ?_
  simp only [norm_mul, norm_inv, Complex.norm_natCast]
  have hpos : 0 < ‖((n + 1 : ℕ) : ℂ) - Complex.I‖ :=
    lt_of_lt_of_le zero_lt_one (norm_natCast_add_one_sub_I_ge_one n)
  have hle : ((n + 1 : ℕ) : ℝ) * ‖((n + 1 : ℕ) : ℂ) - Complex.I‖⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hpos]
    exact natCast_add_one_le_norm_sub_I n
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg (φ n)) hle

/-- The unbounded diagonal operator `unboundedNumberPMap` on `lp (fun _ : ℕ ↦ ℂ) 2` is
self-adjoint (`IsSelfAdjoint unboundedNumberPMap`). -/
theorem isSelfAdjoint_unboundedNumberPMap : IsSelfAdjoint unboundedNumberPMap := by
  refine LinearPMap.isSelfAdjoint_of_surjective_addSub unboundedNumberPMap ?_ ?_ ?_
  · intro x y
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [unboundedNumberPMap_apply_coord, unboundedNumberPMap_apply_coord]
    have hsm : ((n + 1 : ℕ) : ℂ) * (x : lp (fun _ : ℕ ↦ ℂ) 2) n =
        ((n + 1 : ℕ) : ℂ) • (x : lp (fun _ : ℕ ↦ ℂ) 2) n := rfl
    have hsm' : ((n + 1 : ℕ) : ℂ) * (y : lp (fun _ : ℕ ↦ ℂ) 2) n =
        ((n + 1 : ℕ) : ℂ) • (y : lp (fun _ : ℕ ↦ ℂ) 2) n := rfl
    rw [hsm, hsm', inner_smul_left, inner_smul_right, Complex.conj_natCast]
  · intro φ
    let ψ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨_, memℓp_inv_add_I_mul φ⟩
    have hψ_dom : ψ ∈ unboundedNumberDomain := memℓp_natCast_mul_inv_add_I_mul φ
    refine ⟨⟨ψ, hψ_dom⟩, ?_⟩
    ext n
    rw [lp.coeFn_add, Pi.add_apply, unboundedNumberPMap_apply_coord, lp.coeFn_smul, Pi.smul_apply]
    change ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) + Complex.I)⁻¹ * φ n) +
      Complex.I * ((((n + 1 : ℕ) : ℂ) + Complex.I)⁻¹ * φ n) = φ n
    have hne : ((n + 1 : ℕ) : ℂ) + Complex.I ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (norm_natCast_add_one_add_I_ge_one n))
    calc ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) + Complex.I)⁻¹ * φ n) +
          Complex.I * ((((n + 1 : ℕ) : ℂ) + Complex.I)⁻¹ * φ n)
        = (((n + 1 : ℕ) : ℂ) + Complex.I) * ((((n + 1 : ℕ) : ℂ) + Complex.I)⁻¹ * φ n) := by ring
      _ = φ n := mul_inv_cancel_left₀ hne (φ n)
  · intro φ
    let ψ : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨_, memℓp_inv_sub_I_mul φ⟩
    have hψ_dom : ψ ∈ unboundedNumberDomain := memℓp_natCast_mul_inv_sub_I_mul φ
    refine ⟨⟨ψ, hψ_dom⟩, ?_⟩
    ext n
    rw [lp.coeFn_sub, Pi.sub_apply, unboundedNumberPMap_apply_coord, lp.coeFn_smul, Pi.smul_apply]
    change ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) - Complex.I)⁻¹ * φ n) -
      Complex.I * ((((n + 1 : ℕ) : ℂ) - Complex.I)⁻¹ * φ n) = φ n
    have hne : ((n + 1 : ℕ) : ℂ) - Complex.I ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (norm_natCast_add_one_sub_I_ge_one n))
    calc ((n + 1 : ℕ) : ℂ) * ((((n + 1 : ℕ) : ℂ) - Complex.I)⁻¹ * φ n) -
          Complex.I * ((((n + 1 : ℕ) : ℂ) - Complex.I)⁻¹ * φ n)
        = (((n + 1 : ℕ) : ℂ) - Complex.I) * ((((n + 1 : ℕ) : ℂ) - Complex.I)⁻¹ * φ n) := by ring
      _ = φ n := mul_inv_cancel_left₀ hne (φ n)

private lemma norm_lp_single_two (k : ℕ) :
    ‖(lp.single 2 k (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := by
  rw [lp.norm_single (by norm_num)]
  exact norm_one

/-- `unboundedNumberPMap` is genuinely unbounded on `lp (fun _ : ℕ ↦ ℂ) 2`: for every `C : ℝ`,
there exists `f ∈ unboundedNumberPMap.domain` with `C * ‖(f : H)‖ < ‖unboundedNumberPMap f‖`. -/
theorem unbounded_unboundedNumberPMap :
    ∀ C : ℝ, ∃ f : unboundedNumberPMap.domain,
      C * ‖(f : lp (fun _ : ℕ ↦ ℂ) 2)‖ < ‖unboundedNumberPMap f‖ := by
  intro C
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let f : unboundedNumberPMap.domain :=
    ⟨lp.single 2 k (1 : ℂ), single_mem_unboundedNumberDomain k 1⟩
  have hf_norm : ‖(f : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 := norm_lp_single_two k
  have hAf_norm : ‖unboundedNumberPMap f‖ = (k : ℝ) + 1 := by
    rw [unboundedNumberPMap_single k 1, norm_smul, norm_lp_single_two k, mul_one,
      Complex.norm_natCast]
    push_cast
    rfl
  refine ⟨f, ?_⟩
  rw [hf_norm, mul_one, hAf_norm]
  linarith

/-- One-dimensional initial subspace `P₀ = ℂ ∙ ((1 / √2)(e_0 + e_1))` inside
`lp (fun _ : ℕ ↦ ℂ) 2` for the infinite-dimensional unbounded non-vacuity witness. -/
def unboundedNumberSubspace : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  twoLevelSubspace (lp.single 2 0 (1 : ℂ)) (lp.single 2 1 (1 : ℂ))

/-- Definitional expansion of `unboundedNumberSubspace`. -/
theorem unboundedNumberSubspace_def :
    unboundedNumberSubspace =
      twoLevelSubspace (lp.single 2 0 (1 : ℂ)) (lp.single 2 1 (1 : ℂ)) := rfl

/-- Orthogonal projection instance for the one-dimensional subspace `unboundedNumberSubspace`. -/
instance instHasOrthogonalProjectionUnboundedNumberSubspace :
    unboundedNumberSubspace.HasOrthogonalProjection := by
  rw [unboundedNumberSubspace_def]
  infer_instance

/-- **Joint infinite-dimensional unbounded self-adjoint non-vacuity witness**:
on the infinite-dimensional Hilbert space `H = lp (fun _ : ℕ ↦ ℂ) 2`, the self-adjoint operator
`A = unboundedNumberPMap` and closed subspace `P₀ = unboundedNumberSubspace` satisfy all
hypotheses of Theorem 2.1, Lemma 3.1, Theorem 3.6, Corollary 3.9, and Theorem 3.12 simultaneously:
1. `¬ FiniteDimensional ℂ H`,
2. `A` is self-adjoint and strictly unbounded on `A.domain`,
3. `P₀ ≠ ⊥` and `∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain`,
4. `[A, P₀]` is bounded with `commutatorNorm A hA P₀ hdom = 1 / 2 > 0`,
5. `IsBoundedEnergyDispersion A P₀` holds with `subspaceEnergyDispersion A P₀ = 1 / 2 > 0`, and
6. the subspace evolution is nontrivial: `subspacePath A hA P₀ 0 ≠ subspacePath A hA P₀ Real.pi`. -/
theorem exists_unbounded_infiniteDim_subspaceEvolution_witness :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
      ∃ A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      ∃ hA : IsSelfAdjoint A,
      (∀ C : ℝ, ∃ f : A.domain, C * ‖(f : lp (fun _ : ℕ ↦ ℂ) 2)‖ < ‖A f‖) ∧
      ∃ P₀ : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2),
      ∃ _ : P₀.HasOrthogonalProjection,
      P₀ ≠ ⊥ ∧
      ∃ hdom : ∀ f ∈ A.domain, P₀.starProjection f ∈ A.domain,
      IsBoundedCommutator A hA P₀ hdom ∧
      commutatorNorm A hA P₀ hdom = 1 / 2 ∧
      IsBoundedEnergyDispersion A P₀ ∧
      subspaceEnergyDispersion A P₀ = 1 / 2 ∧
      subspacePath A hA P₀ 0 ≠ subspacePath A hA P₀ Real.pi := by
  have hnot_fd : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    intro hfd
    let e : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
    have horth : Orthonormal ℂ e := by
      refine orthonormal_iff_ite.mpr fun m n ↦ ?_
      rw [lp.inner_single_left, lp.coeFn_single]
      by_cases hmn : m = n
      · subst hmn
        simp [Pi.single_eq_same]
      · simp [hmn]
    let d := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    have hli : LinearIndependent ℂ (fun k : Fin (d + 1) ↦ e k.1) :=
      horth.linearIndependent.comp _ Fin.val_injective
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    exact Nat.not_succ_le_self d hcard
  let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 0 (1 : ℂ)
  let e₁ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 1 (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := norm_lp_single_two 0
  have he₁_norm : ‖e₁‖ = 1 := norm_lp_single_two 1
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by
    rw [lp.inner_single_left, lp.coeFn_single]
    simp
  let ψ₀ : unboundedNumberPMap.domain :=
    ⟨twoLevelInitialState e₀ e₁,
      unboundedNumberDomain.smul_mem _
        (unboundedNumberDomain.add_mem (single_mem_unboundedNumberDomain 0 1)
          (single_mem_unboundedNumberDomain 1 1))⟩
  have hψ₀_norm : ‖(ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2)‖ = 1 :=
    norm_twoLevelInitialState he₀_norm he₁_norm he₀₁
  have hP₀_eq : unboundedNumberSubspace = Submodule.span ℂ {(ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2)} := rfl
  have hP₀_ne : unboundedNumberSubspace ≠ ⊥ := by
    intro hbot
    have hmem : (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2) ∈ unboundedNumberSubspace :=
      Submodule.mem_span_singleton_self (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2)
    rw [hbot, Submodule.mem_bot] at hmem
    have hnorm := hψ₀_norm
    rw [hmem, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hdom : ∀ f ∈ unboundedNumberPMap.domain,
      unboundedNumberSubspace.starProjection f ∈ unboundedNumberPMap.domain := by
    intro f _
    have hmem : unboundedNumberSubspace.starProjection f ∈
        Submodule.span ℂ {(ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2)} :=
      hP₀_eq ▸ unboundedNumberSubspace.starProjection_apply_mem f
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
    rw [← hc]
    exact unboundedNumberDomain.smul_mem c ψ₀.2
  have hdisp : IsBoundedEnergyDispersion unboundedNumberPMap unboundedNumberSubspace := by
    rw [hP₀_eq]
    exact isBoundedEnergyDispersion_span_singleton unboundedNumberPMap hψ₀_norm
  have hAψ₀ : unboundedNumberPMap ψ₀ =
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • ((1 : ℂ) • e₀ + (2 : ℂ) • e₁) := by
    have hψ_eq : ψ₀ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) •
        (⟨e₀, single_mem_unboundedNumberDomain 0 1⟩ +
          ⟨e₁, single_mem_unboundedNumberDomain 1 1⟩) :=
      Subtype.ext rfl
    rw [hψ_eq, unboundedNumberPMap.map_smul, unboundedNumberPMap.map_add,
      unboundedNumberPMap_single 0 1, unboundedNumberPMap_single 1 1]
    norm_num
    rfl
  have hnorm_Aψ₀_sq : ‖unboundedNumberPMap ψ₀‖ ^ 2 = (1 ^ 2 + 2 ^ 2 : ℝ) / 2 := by
    rw [hAψ₀, norm_smul, mul_pow, norm_add_smul_sq_of_orthonormal he₀_norm he₁_norm he₀₁]
    simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), norm_one]
    norm_num
  have hinner_Aψ₀ :
      RCLike.re ⟪unboundedNumberPMap ψ₀, (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ = (1 + 2 : ℝ) / 2 := by
    have he₀₀ : ⟪e₀, e₀⟫_ℂ = 1 := by simp [he₀_norm]
    have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by simp [he₁_norm]
    have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by rw [← inner_conj_symm, he₀₁, _root_.map_zero]
    have hc : ⟪unboundedNumberPMap ψ₀, (ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ =
        (((1 + 2 : ℝ) / 2 : ℝ) : ℂ) := by
      change ⟪unboundedNumberPMap ψ₀, twoLevelInitialState e₀ e₁⟫_ℂ = _
      rw [hAψ₀, twoLevelInitialState_def, inner_smul_left, inner_smul_right, map_inv₀,
        Complex.conj_ofReal]
      simp only [inner_add_left, inner_add_right, inner_smul_left, map_one,
        map_ofNat, he₀₀, he₁₁, he₀₁, he₁₀, mul_one, mul_zero, add_zero, zero_add]
      rw [← mul_assoc, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      push_cast
      norm_num
    rw [hc]
    rfl
  have hΔ_state : stateEnergyDispersion unboundedNumberPMap ψ₀ = 1 / 2 := by
    rw [isFormalAdjoint_stateEnergyDispersion_eq_sqrt_re
      isSelfAdjoint_unboundedNumberPMap.isFormalAdjoint, hnorm_Aψ₀_sq, hinner_Aψ₀]
    have hsub : (1 ^ 2 + 2 ^ 2 : ℝ) / 2 - ((1 + 2 : ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    have hsqrt_quarter : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsub, hsqrt_quarter]
  have hΔ : subspaceEnergyDispersion unboundedNumberPMap unboundedNumberSubspace = 1 / 2 := by
    rw [hP₀_eq, subspaceEnergyDispersion_span_singleton unboundedNumberPMap hψ₀_norm, hΔ_state]
  have hcomm : IsBoundedCommutator unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap
      unboundedNumberSubspace hdom :=
    isBoundedCommutator_of_isBoundedEnergyDispersion
      unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap unboundedNumberSubspace hdom hdisp
  have hV : commutatorNorm unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap
      unboundedNumberSubspace hdom = 1 / 2 := by
    have hV_eq := commutatorNorm_span_singleton_eq_stateEnergyDispersion
      unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap hψ₀_norm
      (span_singleton_starProjection_mem_domain unboundedNumberPMap ψ₀)
    calc commutatorNorm unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap
          unboundedNumberSubspace hdom
        = commutatorNorm unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap
            (Submodule.span ℂ {(ψ₀ : lp (fun _ : ℕ ↦ ℂ) 2)})
            (span_singleton_starProjection_mem_domain unboundedNumberPMap ψ₀) := by
          rw [commutatorNorm_def, commutatorNorm_def]
          congr 1
      _ = stateEnergyDispersion unboundedNumberPMap ψ₀ := hV_eq
      _ = 1 / 2 := hΔ_state
  have he₀_ev : unboundedNumberPMap ⟨e₀, single_mem_unboundedNumberDomain 0 1⟩ =
      ((1 : ℝ) : ℂ) • e₀ := by
    simpa [e₀] using unboundedNumberPMap_single 0 1
  have he₁_ev : unboundedNumberPMap ⟨e₁, single_mem_unboundedNumberDomain 1 1⟩ =
      ((2 : ℝ) : ℂ) • e₁ := by
    simpa [e₁] using unboundedNumberPMap_single 1 1
  have hU₀ (τ : ℝ) :
      schrodingerUnitary unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap τ e₀ =
        Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (τ : ℂ)) • e₀ :=
    schrodingerUnitary_apply_of_eigenvalue unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap
      ⟨e₀, single_mem_unboundedNumberDomain 0 1⟩ 1 he₀_ev τ
  have hU₁ (τ : ℝ) :
      schrodingerUnitary unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap τ e₁ =
        Complex.exp (-Complex.I * ((2 : ℝ) : ℂ) * (τ : ℂ)) • e₁ :=
    schrodingerUnitary_apply_of_eigenvalue unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap
      ⟨e₁, single_mem_unboundedNumberDomain 1 1⟩ 2 he₁_ev τ
  have hpath_eq (τ : ℝ) :
      subspacePath unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap unboundedNumberSubspace τ =
        subspacePath (twoLevelHamiltonianPMap e₀ e₁ 1 2)
          (isSelfAdjoint_twoLevelHamiltonianPMap e₀ e₁ 1 2) (twoLevelSubspace e₀ e₁) τ := by
    change Submodule.map
        (schrodingerUnitary unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap τ :
          lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (Submodule.span ℂ {twoLevelInitialState e₀ e₁}) =
      Submodule.map (schrodingerUnitary (twoLevelHamiltonianPMap e₀ e₁ 1 2)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₀ e₁ 1 2) τ :
        lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
        (Submodule.span ℂ {twoLevelInitialState e₀ e₁})
    rw [Submodule.map_span, Submodule.map_span, Set.image_singleton, Set.image_singleton]
    congr 2
    change schrodingerUnitary unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap τ
        (twoLevelInitialState e₀ e₁) =
      schrodingerUnitary (twoLevelHamiltonianPMap e₀ e₁ 1 2)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₀ e₁ 1 2) τ (twoLevelInitialState e₀ e₁)
    rw [schrodingerUnitary_twoLevelHamiltonianPMap_initialState he₀_norm he₁_norm he₀₁ 1 2 τ,
      twoLevelInitialState_def, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_add,
      hU₀ τ, hU₁ τ]
  have hne_path :
      subspacePath unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap
        unboundedNumberSubspace 0 ≠
      subspacePath unboundedNumberPMap isSelfAdjoint_unboundedNumberPMap
        unboundedNumberSubspace Real.pi := by
    intro heq
    have hgap := projectionGap_subspacePath_twoLevelSubspace he₀_norm he₁_norm he₀₁ 1 2 0 Real.pi
    have harg : |2 - 1| / 2 * |Real.pi - 0| = Real.pi / 2 := by
      rw [sub_zero, abs_of_pos Real.pi_pos]
      norm_num
      ring
    rw [harg, Real.sin_pi_div_two, abs_one] at hgap
    have heq' : subspacePath (twoLevelHamiltonianPMap e₀ e₁ 1 2)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₀ e₁ 1 2) (twoLevelSubspace e₀ e₁) 0 =
        subspacePath (twoLevelHamiltonianPMap e₀ e₁ 1 2)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₀ e₁ 1 2) (twoLevelSubspace e₀ e₁) Real.pi := by
      rw [← hpath_eq 0, ← hpath_eq Real.pi, heq]
    have h0 : (subspacePath (twoLevelHamiltonianPMap e₀ e₁ 1 2)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₀ e₁ 1 2) (twoLevelSubspace e₀ e₁) 0).projectionGap
        (subspacePath (twoLevelHamiltonianPMap e₀ e₁ 1 2)
        (isSelfAdjoint_twoLevelHamiltonianPMap e₀ e₁ 1 2) (twoLevelSubspace e₀ e₁) Real.pi) = 0 :=
      projectionGap_eq_zero_of_eq heq'
    rw [h0] at hgap
    exact zero_ne_one hgap
  exact ⟨hnot_fd, unboundedNumberPMap, isSelfAdjoint_unboundedNumberPMap,
    unbounded_unboundedNumberPMap, unboundedNumberSubspace, inferInstance, hP₀_ne, hdom,
    hcomm, hV, hdisp, hΔ, hne_path⟩

end UnboundedWitness

end Papers.arxiv_2111_05677

end
