module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mateljević, N. Mutavdžić, "The Boundary
   Schwarz lemma for harmonic and pluriharmonic mappings and some generalisations",
   arXiv:2111.02384, https://arxiv.org/abs/2111.02384. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_02384.ExtremalDerivatives
public import Papers.arxiv_2111_02384.HyperbolicPoisson
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Probability.Moments.UniformSphere
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.PDE.MaximumPrinciple.HopfLemma

/-!
# Hopf Lemma and Hyperbolic-Harmonic Counterexample (`arxiv-2111.02384`)

This module formalizes the boundary Hopf lemma in non-divergence form (`\cite{gilbarg_trudinger}`,
Lemma 3.4) and the hyperbolic-harmonic Hopf counterexample from Section 4 of M. Mateljević and
N. Mutavdžić, *"The Boundary Schwarz lemma for harmonic and pluriharmonic mappings and some
generalisations"* (`arXiv:2111.02384v5`, source `SchNM_MM_Malay.tex`):

1. Non-divergence elliptic operator `ellipticOperator` and `hopf_lemma_interior_sphere`, deduced
   from `TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv` by
   rescaling by the smallest eigenvalue `λ_min(x)` of `a(x)`.
2. The hyperbolic-harmonic boundary-cap function `hyperbolicHopfCounterexampleFn` on `ball 0 1`
   (`3 ≤ n`, `c ∈ (0, 1)`, `‖x₀‖ = 1`), showing that it is `Δ₀`-harmonic, maps `ball 0 1` into
   `(-1, 1)`, attains `1` continuously at `x₀`, has vanishing outer radial normal derivative at
   `x₀`, and violates the drift condition `(\ref{BCondition})`.

## Main declarations

* `Papers.«arxiv-2111.02384».ellipticOperator`,
  `Papers.«arxiv-2111.02384».inv_quarter_mul_hyperbolicLaplacian_eq_ellipticOperator`:
  non-divergence second-order operator and identification with `Δ₀`.
* `Papers.«arxiv-2111.02384».hopf_lemma_interior_sphere`: Hopf's boundary-point lemma under an
  interior sphere condition and eigenvalue-ratio / drift bounds (`SchNM_MM_Malay.tex:1133-1153`).
* `Papers.«arxiv-2111.02384».hyperbolicHopfCounterexampleFn`,
  `Papers.«arxiv-2111.02384».isHyperbolicHarmonicOn_hyperbolicHopfCounterexampleFn`,
  `Papers.«arxiv-2111.02384».hyperbolicHopfCounterexampleFn_mem_Ioo`,
  `Papers.«arxiv-2111.02384».continuousWithinAt_hyperbolicHopfCounterexampleFn`,
  `Papers.«arxiv-2111.02384».hasDerivWithinAt_hyperbolicHopfCounterexampleFn`,
  `Papers.«arxiv-2111.02384».hyperbolicLaplacian_drift_unbounded`,
  `Papers.«arxiv-2111.02384».hyperbolicHopf_counterexample`: hyperbolic-harmonic counterexample to
  dropping the drift bound in Hopf's lemma (`SchNM_MM_Malay.tex:1115-1157`).

## Source correspondence

* `SchNM_MM_Malay.tex:1133-1153`: non-divergence operator `L`, condition `(\ref{BCondition})`,
  and Hopf's lemma (`\cite{gilbarg_trudinger}`, Lemma 3.4).
* `SchNM_MM_Malay.tex:1115-1132`, `L1155-1157`: hyperbolic-harmonic counterexample and failure of
  `(\ref{BCondition})` for `Δ₀` when `n > 2`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_02384

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Non-Divergence Operator and Hopf Boundary-Point Lemma -/

section HopfLemma

/-- Non-divergence second-order differential operator
`L u(x) = ∑ᵢⱼ aⁱʲ(x) Dᵢⱼ u(x) + ∂_{b(x)} u(x) + c(x) u(x)` on `ℝⁿ`. -/
def ellipticOperator {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, a x i j *
    fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    fderiv ℝ u x (b x) + c x * u x

theorem ellipticOperator_def {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    ellipticOperator a b c u = fun x ↦
      (∑ i : Fin n, ∑ j : Fin n, a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u x (b x) + c x * u x := by
  rfl

@[simp]
theorem ellipticOperator_apply {n : ℕ}
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ellipticOperator a b c u x =
      (∑ i : Fin n, ∑ j : Fin n, a x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        fderiv ℝ u x (b x) + c x * u x := by
  rfl

/-- Away from `‖x‖ = 1`, `((1 - ‖x‖²) / 4)⁻¹ * Δ₀ u(x)` equals `ellipticOperator` with identity
principal part, radial drift `(2(n - 2)/(1 - ‖x‖²)) • x`, and zero potential. -/
theorem inv_quarter_mul_hyperbolicLaplacian_eq_ellipticOperator {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ ≠ 1) :
    ((1 - ‖x‖ ^ 2) / 4)⁻¹ * hyperbolicLaplacian n u x =
      ellipticOperator (fun _ ↦ 1) (fun y ↦ (2 * ((n : ℝ) - 2) / (1 - ‖y‖ ^ 2)) • y) 0 u x := by
  rw [ellipticOperator_apply, Pi.zero_apply, zero_mul, add_zero,
    inv_quarter_mul_hyperbolicLaplacian_eq_nonDivergence hx]

private lemma eigenvalues₀_min_pos {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) :
    0 < hA.isHermitian.eigenvalues₀ ⟨n - 1, by simp; omega⟩ := by
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have hpos := hA.eigenvalues_pos (e ⟨n - 1, by simp; omega⟩)
  simpa [Matrix.IsHermitian.eigenvalues, e] using hpos

private lemma eigenvalues₀_min_le_eigenvalues {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvalues₀ ⟨n - 1, by simp; omega⟩ ≤ hA.eigenvalues i := by
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i
  have hk : k ≤ ⟨n - 1, by simp; omega⟩ := by
    change k.val ≤ n - 1
    have hlt : k.val < n := Nat.lt_of_lt_of_eq k.isLt (Fintype.card_fin n)
    omega
  exact hA.eigenvalues₀_antitone hk

private lemma eigenvalues_le_eigenvalues₀_max {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (i : Fin n) :
    hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, by simp; omega⟩ := by
  let k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm i
  have hk : ⟨0, by simp; omega⟩ ≤ k := Nat.zero_le k.val
  exact hA.eigenvalues₀_antitone hk

private lemma inner_toEuclideanLin_eq_toQuadraticForm' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ⟪ξ, A.toEuclideanLin ξ⟫_ℝ = A.toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, star_trivial, dotProduct_comm]

private lemma minEig_mul_norm_sq_le_toQuadraticForm' {n : ℕ} (hn : 1 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (ξ : EuclideanSpace ℝ (Fin n)) :
    hA.eigenvalues₀ ⟨n - 1, by simp; omega⟩ * ‖ξ‖ ^ 2 ≤ A.toQuadraticForm' ξ := by
  let b := hA.eigenvectorBasis
  let c : Fin n → ℝ := fun j ↦ ⟪b j, ξ⟫_ℝ
  have hrepr : ∑ j : Fin n, c j • b j = ξ := b.sum_repr' ξ
  have hnorm_sq : ‖ξ‖ ^ 2 = ∑ j : Fin n, ‖c j‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => rw [← hrepr]
    rw [b.orthonormal.inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, RCLike.conj_to_real, sq]
  have hquad : A.toQuadraticForm' ξ = ∑ j : Fin n, hA.eigenvalues j * ‖c j‖ ^ 2 := by
    rw [← inner_toEuclideanLin_eq_toQuadraticForm']
    conv_lhs => rw [← hrepr]
    exact hA.inner_toEuclideanLin_sum_smul_eigenvectorBasis c
  rw [hnorm_sq, hquad, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  exact mul_le_mul_of_nonneg_right (eigenvalues₀_min_le_eigenvalues hn hA j) (sq_nonneg _)

private lemma trace_le_card_mul_maxEig {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    A.trace ≤ (n : ℝ) * hA.eigenvalues₀ ⟨0, by simp; omega⟩ := by
  rw [hA.trace_eq_sum_eigenvalues]
  calc
    ∑ i : Fin n, hA.eigenvalues i ≤ ∑ _i : Fin n, hA.eigenvalues₀ ⟨0, by simp; omega⟩ :=
      Finset.sum_le_sum fun i _ ↦ eigenvalues_le_eigenvalues₀_max hn hA i
    _ = (n : ℝ) * hA.eigenvalues₀ ⟨0, by simp; omega⟩ := by simp

/-- **Hopf boundary-point lemma** (`\cite{gilbarg_trudinger}`, Lemma 3.4,
`SchNM_MM_Malay.tex:1133-1153`): if `L u = a^{ij} D_{ij} u + b^i D_i u + c u ≥ 0` on an open
set `Ω ⊆ ℝⁿ` (`1 ≤ n`), `a(x)` is positive definite and uniformly elliptic (`λ_max / λ_min ≤ K`),
the normalized drift `|b^i(x)| / λ_min(x)` is bounded by `k`, `c = 0` on `Ω`, `u ∈ C²(Ω)` is
continuous at `x₀ ∈ ∂B(y, R)` from within `Ω` with `B(y, R) ⊆ Ω`, and `u < u(x₀)` on `Ω`,
then any outer normal derivative of `u` at `x₀` is strictly positive. -/
theorem hopf_lemma_interior_sphere {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (ha_pos : ∀ x ∈ Ω, (a x).PosDef)
    (ha_unif : ∃ K : ℝ, ∀ x (hx : x ∈ Ω),
      (ha_pos x hx).isHermitian.eigenvalues₀ ⟨0, by simp; omega⟩ /
        (ha_pos x hx).isHermitian.eigenvalues₀ ⟨n - 1, by simp; omega⟩ ≤ K)
    (hb_bound : ∃ k : ℝ, ∀ x (hx : x ∈ Ω), ∀ i : Fin n,
      |b x i| / (ha_pos x hx).isHermitian.eigenvalues₀ ⟨n - 1, by simp; omega⟩ ≤ k)
    (hc0 : ∀ x ∈ Ω, c x = 0)
    (hu_cd : ContDiffOn ℝ 2 u Ω)
    (hsub : ∀ x ∈ Ω, 0 ≤ ellipticOperator a b c u x)
    {y x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ}
    (hR : 0 < R) (hball : Metric.ball y R ⊆ Ω) (hx₀ : x₀ ∈ Metric.sphere y R)
    (hcont : ContinuousWithinAt u Ω x₀)
    (hmax : ∀ x ∈ Ω, u x < u x₀)
    {d : ℝ} (hd : HasDerivWithinAt (fun t : ℝ ↦ u (x₀ + t • (R⁻¹ • (x₀ - y)))) d (Iic 0) 0) :
    0 < d := by
  classical
  obtain ⟨K, hK⟩ := ha_unif
  obtain ⟨k, hk⟩ := hb_bound
  let lamMin : ∀ x, x ∈ Ω → ℝ := fun x hx ↦
    (ha_pos x hx).isHermitian.eigenvalues₀ ⟨n - 1, by simp; omega⟩
  let aTilde : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    if hx : x ∈ Ω then (lamMin x hx)⁻¹ • a x else 1
  let bTilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    if hx : x ∈ Ω then (lamMin x hx)⁻¹ • b x else 0
  let Λ : ℝ := (n : ℝ) * max K 0
  let β : ℝ := √(n : ℝ) * max k 0
  have haTilde : ∀ x ∈ ball y R, ∀ ξ : EuclideanSpace ℝ (Fin n),
      (1 : ℝ) * ‖ξ‖ ^ 2 ≤ (aTilde x).toQuadraticForm' ξ := by
    intro x hx ξ
    have hxΩ : x ∈ Ω := hball hx
    have hlam_pos : 0 < lamMin x hxΩ := eigenvalues₀_min_pos hn (ha_pos x hxΩ)
    have hq := minEig_mul_norm_sq_le_toQuadraticForm' hn (ha_pos x hxΩ).isHermitian ξ
    have hmul := mul_le_mul_of_nonneg_left hq (inv_pos.mpr hlam_pos).le
    rw [← mul_assoc, inv_mul_cancel₀ hlam_pos.ne'] at hmul
    dsimp [aTilde]
    split_ifs
    rw [Matrix.toQuadraticForm'_smul, _root_.smul_apply, smul_eq_mul]
    exact hmul
  have htrTilde : ∀ x ∈ ball y R, (aTilde x).trace ≤ Λ := by
    intro x hx
    have hxΩ : x ∈ Ω := hball hx
    have hlam_pos : 0 < lamMin x hxΩ := eigenvalues₀_min_pos hn (ha_pos x hxΩ)
    have htr := trace_le_card_mul_maxEig hn (ha_pos x hxΩ).isHermitian
    have hmul := mul_le_mul_of_nonneg_left htr (inv_pos.mpr hlam_pos).le
    dsimp [aTilde, Λ]
    split_ifs
    rw [Matrix.trace_smul, smul_eq_mul]
    calc
      (lamMin x hxΩ)⁻¹ * (a x).trace
        ≤ (lamMin x hxΩ)⁻¹ *
            ((n : ℝ) * (ha_pos x hxΩ).isHermitian.eigenvalues₀ ⟨0, by simp; omega⟩) := hmul
      _ = (n : ℝ) * ((ha_pos x hxΩ).isHermitian.eigenvalues₀ ⟨0, by simp; omega⟩ /
            lamMin x hxΩ) := by ring
      _ ≤ (n : ℝ) * max K 0 :=
          mul_le_mul_of_nonneg_left ((hK x hxΩ).trans (le_max_left K 0)) (Nat.cast_nonneg n)
  have hbTilde : ∀ x ∈ ball y R, ‖bTilde x‖ ≤ β := by
    intro x hx
    have hxΩ : x ∈ Ω := hball hx
    have hlam_pos : 0 < lamMin x hxΩ := eigenvalues₀_min_pos hn (ha_pos x hxΩ)
    have hcoord : ∀ i : Fin n, |bTilde x i| ≤ max k 0 := fun i ↦ by
      dsimp [bTilde]
      split_ifs
      rw [PiLp.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hlam_pos), inv_mul_eq_div]
      exact (hk x hxΩ i).trans (le_max_left k 0)
    have hsq : ‖bTilde x‖ ^ 2 ≤ β ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc
        ∑ i : Fin n, (bTilde x i) ^ 2 = ∑ i : Fin n, |bTilde x i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sq_abs]
        _ ≤ ∑ _i : Fin n, (max k 0) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = (n : ℝ) * (max k 0) ^ 2 := by simp
        _ = β ^ 2 := by dsimp [β]; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg n) (le_max_right k 0))
  have hsubTilde : ∀ x ∈ ball y R, (0 : ℝ) * u x ≤
      ∑ i : Fin n, ∑ j : Fin n, aTilde x i j *
        fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        fderiv ℝ u x (bTilde x) := by
    intro x hx
    have hxΩ : x ∈ Ω := hball hx
    have hlam_pos : 0 < lamMin x hxΩ := eigenvalues₀_min_pos hn (ha_pos x hxΩ)
    have hL := hsub x hxΩ
    rw [ellipticOperator_apply, hc0 x hxΩ, zero_mul, add_zero] at hL
    have heq :
        ∑ i : Fin n, ∑ j : Fin n, aTilde x i j *
            fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ u x (bTilde x) =
          (lamMin x hxΩ)⁻¹ *
            ((∑ i : Fin n, ∑ j : Fin n, a x i j *
              fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
              fderiv ℝ u x (b x)) := by
      dsimp [aTilde, bTilde]
      split_ifs
      rw [map_smul, smul_eq_mul, mul_add]
      congr 1
      simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    rw [zero_mul, heq]
    exact mul_nonneg (inv_pos.mpr hlam_pos).le hL
  exact TauCeti.PDE.pos_of_hasDerivWithinAt_of_mul_le_sum_mul_fderiv_fderiv_add_fderiv hR hx₀
    one_pos haTilde htrTilde hbTilde (fun _ _ ↦ le_rfl)
    (fun x hx ↦ hu_cd.contDiffAt (hΩ.mem_nhds (hball hx)))
    (hcont.mono hball) hsubTilde (fun x hx ↦ hmax x (hball hx)) (Or.inl fun _ _ ↦ rfl) hd

end HopfLemma

/-! ### 2. Hyperbolic-Harmonic Hopf Counterexample (`SchNM_MM_Malay.tex:1115-1157`) -/

section HyperbolicHopfCounterexample

private lemma isFiniteMeasure_toSphere {n : ℕ} (hn : 1 ≤ n) :
    IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
  ⟨by rw [toSphere_univ_eq_ofReal_roundSphereVolume hn]; exact ENNReal.ofReal_lt_top⟩

/-- Explicit hyperbolic-harmonic boundary-cap function
`u(x) = 2 P_hyp[χ_{S(x₀, α(c))}](x) - 1` on `ball 0 1`, extended by `1` outside `ball 0 1`. -/
def hyperbolicHopfCounterexampleFn (n : ℕ) (c : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let S := Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))
  if ‖x‖ < 1 then 2 * hyperbolicPoissonIntegral (S.indicator fun _ ↦ (1 : ℝ)) x - 1 else 1

theorem hyperbolicHopfCounterexampleFn_def (n : ℕ) (c : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    hyperbolicHopfCounterexampleFn n c x₀ = fun x ↦
      let S := Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))
      if ‖x‖ < 1 then 2 * hyperbolicPoissonIntegral (S.indicator fun _ ↦ (1 : ℝ)) x - 1 else 1 := by
  rfl

@[simp]
theorem hyperbolicHopfCounterexampleFn_of_lt_one {n : ℕ} {c : ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    hyperbolicHopfCounterexampleFn n c x₀ x =
      2 * hyperbolicPoissonIntegral
        ((Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))).indicator
          fun _ ↦ (1 : ℝ)) x - 1 := by
  simp [hyperbolicHopfCounterexampleFn, hx]

@[simp]
theorem hyperbolicHopfCounterexampleFn_of_one_le {n : ℕ} {c : ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx : 1 ≤ ‖x‖) :
    hyperbolicHopfCounterexampleFn n c x₀ x = 1 := by
  simp [hyperbolicHopfCounterexampleFn, not_lt.mpr hx]

theorem hyperbolicHopfCounterexampleFn_self {n : ℕ} (c : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1) :
    hyperbolicHopfCounterexampleFn n c x₀ x₀ = 1 :=
  hyperbolicHopfCounterexampleFn_of_one_le hx₀.ge

/-- The boundary-cap Poisson integral `hyperbolicHopfCounterexampleFn n c x₀` is
hyperbolic-harmonic on `ball 0 1` (`1 ≤ n`). -/
theorem isHyperbolicHarmonicOn_hyperbolicHopfCounterexampleFn {n : ℕ} (hn : 1 ≤ n)
    (c : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsHyperbolicHarmonicOn n (hyperbolicHopfCounterexampleFn n c x₀) (ball 0 1) := by
  let S := Metric.closedSphericalCap x₀ (Real.cos (realSphericalCapAngle n c))
  let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := S.indicator fun _ ↦ 1
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere hn
  have hS_meas : MeasurableSet S := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hg : Integrable g volume.toSphere := (integrable_const (1 : ℝ)).indicator hS_meas
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ 2 * hyperbolicPoissonIntegral g x - 1
  have hf_eq : f = (2 : ℝ) • hyperbolicPoissonIntegral g - fun _ ↦ (1 : ℝ) := rfl
  have hf : IsHyperbolicHarmonicOn n f (ball 0 1) := by
    rw [hf_eq]
    exact ((isHyperbolicHarmonicOn_hyperbolicPoissonIntegral hn hg).smul 2 isOpen_ball).sub
      isOpen_ball (IsHyperbolicHarmonicOn.const n 1 (ball 0 1))
  rw [isHyperbolicHarmonicOn_def] at hf ⊢
  refine ⟨hf.1.congr fun x hx ↦ hyperbolicHopfCounterexampleFn_of_lt_one (mem_ball_zero_iff.mp hx),
    fun x hx ↦ ?_⟩
  have hnear : hyperbolicHopfCounterexampleFn n c x₀ =ᶠ[𝓝 x] f :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦
      hyperbolicHopfCounterexampleFn_of_lt_one (mem_ball_zero_iff.mp hy)
  rw [(hyperbolicLaplacian_congr_nhds hnear).eq_of_nhds]
  exact hf.2 x hx

private lemma hyperbolicPoissonIntegral_indicator_pos_of_open_subset {n : ℕ} (hn : 1 ≤ n)
    {A U : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hA : MeasurableSet A) (hU : IsOpen U) (hUne : U.Nonempty) (hUA : U ⊆ A)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ‖x‖ < 1) :
    0 < hyperbolicPoissonIntegral (A.indicator fun _ ↦ (1 : ℝ)) x := by
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere hn
  let μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := volume.toSphere
  let K : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ :=
    fun η ↦ hyperbolicPoissonKernel n x (η : EuclideanSpace ℝ (Fin n))
  have hK_cont : Continuous K := continuous_hyperbolicPoissonKernel_on_sphere x hx.ne
  have hK_int : Integrable K μ := by
    simpa only [mul_one] using integrable_hyperbolicPoissonKernel_mul (integrable_const (1 : ℝ))
      hx.ne
  have hK_pos : ∀ η, 0 < K η := hyperbolicPoissonKernel_pos_on_sphere hn x hx
  have hint_eq : hyperbolicPoissonIntegral (A.indicator fun _ ↦ (1 : ℝ)) x = ∫ η in A, K η ∂μ := by
    rw [hyperbolicPoissonIntegral_def]
    have hfun : (fun η ↦ K η * A.indicator (fun _ ↦ (1 : ℝ)) η) = A.indicator K := by
      ext η; by_cases hη : η ∈ A <;> simp [hη]
    rw [hfun, integral_indicator hA]
  obtain ⟨η₀, hη₀⟩ := hUne
  let V : Set (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := U ∩ {η | K η₀ / 2 < K η}
  have hV_open : IsOpen V := hU.inter (isOpen_lt continuous_const hK_cont)
  have hη₀_V : η₀ ∈ V := ⟨hη₀, half_lt_self (hK_pos η₀)⟩
  have hV_pos_unif :
      0 < TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) V := by
    have : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).IsOpenPosMeasure :=
      ProbabilityTheory.isOpenPosMeasure_uniformSphereMeasure
    exact hV_open.measure_pos _ ⟨η₀, hη₀_V⟩
  have hV_pos : 0 < μ.real V := by
    have hsph : μ V = ENNReal.ofReal (TauCeti.roundSphereVolume (n - 1)) *
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) V := by
      have hdef := TauCeti.Probability.uniformSphereMeasure_def (E := EuclideanSpace ℝ (Fin n))
      rw [hdef, _root_.smul_apply, smul_eq_mul, ← mul_assoc,
        toSphere_univ_eq_ofReal_roundSphereVolume hn,
        ENNReal.mul_inv_cancel
          (ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos (n - 1))).ne'
          ENNReal.ofReal_ne_top,
        one_mul]
    have hne0 : μ V ≠ 0 := by
      rw [hsph]
      exact mul_ne_zero
        (ENNReal.ofReal_pos.mpr (TauCeti.roundSphereVolume_pos (n - 1))).ne' hV_pos_unif.ne'
    exact ENNReal.toReal_pos hne0 (measure_ne_top μ V)
  have hVA : V ⊆ A := Set.inter_subset_left.trans hUA
  have hlow : 0 < (K η₀ / 2) * μ.real V := mul_pos (half_pos (hK_pos η₀)) hV_pos
  have hconst_int : (K η₀ / 2) * μ.real V = ∫ _ in V, K η₀ / 2 ∂μ := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hV_le_V : ∫ _ in V, K η₀ / 2 ∂μ ≤ ∫ η in V, K η ∂μ :=
    setIntegral_mono_on (integrableOn_const (measure_ne_top μ V)) hK_int.integrableOn
      hV_open.measurableSet fun η hη ↦ hη.2.le
  have hV_le_A : ∫ η in V, K η ∂μ ≤ ∫ η in A, K η ∂μ :=
    setIntegral_mono_set hK_int.integrableOn
      (Filter.Eventually.of_forall fun η ↦ (hK_pos η).le) (Filter.Eventually.of_forall hVA)
  rw [hint_eq]
  linarith

/-- On `ball 0 1`, `hyperbolicHopfCounterexampleFn n c x₀` takes values strictly in `(-1, 1)`
(`2 ≤ n`, `c ∈ (0, 1)`, `‖x₀‖ = 1`). -/
theorem hyperbolicHopfCounterexampleFn_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ ball 0 1) :
    hyperbolicHopfCounterexampleFn n c x₀ x ∈ Ioo (-1 : ℝ) 1 := by
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hα := realSphericalCapAngle_mem_Ioo hn hc
  let α := realSphericalCapAngle n c
  let S := Metric.closedSphericalCap x₀ (Real.cos α)
  let U₁ := Metric.openSphericalCap x₀ (Real.cos α)
  let U₂ := Metric.openSphericalCap (-x₀) (-Real.cos α)
  have hS_meas : MeasurableSet S := (Metric.isClosed_closedSphericalCap _ _).measurableSet
  have hSc_meas : MeasurableSet Sᶜ := hS_meas.compl
  let η₁ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := ⟨x₀, mem_sphere_zero_iff_norm.mpr hx₀⟩
  have hη₁ : η₁ ∈ U₁ := by
    rw [Metric.mem_openSphericalCap]
    have hinner : ⟪(η₁ : EuclideanSpace ℝ (Fin n)), x₀⟫_ℝ = 1 := by
      simp [η₁, hx₀]
    rw [hinner, ← Real.cos_zero]
    exact Real.strictAntiOn_cos (left_mem_Icc.mpr Real.pi_pos.le) (Ioo_subset_Icc_self hα) hα.1
  have hη₂ : -η₁ ∈ U₂ := by
    rw [Metric.mem_openSphericalCap, coe_neg_sphere, inner_neg_left, inner_neg_right,
      neg_neg]
    have hinner : ⟪(η₁ : EuclideanSpace ℝ (Fin n)), x₀⟫_ℝ = 1 := by
      simp [η₁, hx₀]
    rw [hinner, neg_lt]
    have hcos_lt : Real.cos Real.pi < Real.cos α :=
      Real.strictAntiOn_cos (Ioo_subset_Icc_self hα) (right_mem_Icc.mpr Real.pi_pos.le) hα.2
    simpa only [Real.cos_pi] using hcos_lt
  have hpos₁ : 0 < hyperbolicPoissonIntegral (S.indicator fun _ ↦ (1 : ℝ)) x :=
    hyperbolicPoissonIntegral_indicator_pos_of_open_subset (by omega) hS_meas
      (Metric.isOpen_openSphericalCap _ _) ⟨η₁, hη₁⟩
      (Metric.openSphericalCap_subset_closedSphericalCap _ _) hx1
  have hpos₂ : 0 < hyperbolicPoissonIntegral (Sᶜ.indicator fun _ ↦ (1 : ℝ)) x :=
    hyperbolicPoissonIntegral_indicator_pos_of_open_subset (by omega) hSc_meas
      (Metric.isOpen_openSphericalCap _ _) ⟨-η₁, hη₂⟩
      (by rw [Metric.compl_closedSphericalCap]) hx1
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere (by omega)
  have hsum : hyperbolicPoissonIntegral (S.indicator fun _ ↦ (1 : ℝ)) x +
      hyperbolicPoissonIntegral (Sᶜ.indicator fun _ ↦ (1 : ℝ)) x = 1 := by
    rw [← hyperbolicPoissonIntegral_add ((integrable_const (1 : ℝ)).indicator hS_meas)
      ((integrable_const (1 : ℝ)).indicator hSc_meas) hx1.ne]
    have hind : (S.indicator (fun _ ↦ (1 : ℝ)) + Sᶜ.indicator (fun _ ↦ (1 : ℝ))) =
        fun _ ↦ (1 : ℝ) := by
      ext η; by_cases hη : η ∈ S <;> simp [hη]
    rw [hind, hyperbolicPoissonIntegral_const (by omega) hx1 1]
  rw [hyperbolicHopfCounterexampleFn_of_lt_one hx1]
  exact ⟨by linarith, by linarith⟩

private lemma closedSphericalCap_compl_subset_dist_ge {n : ℕ} {α : ℝ}
    (hα : α ∈ Ioo 0 Real.pi) {v : EuclideanSpace ℝ (Fin n)} (hv : ‖v‖ = 1) :
    (Metric.closedSphericalCap v (Real.cos α))ᶜ ⊆
      {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
        2 * Real.sin (α / 2) ≤ dist (y : EuclideanSpace ℝ (Fin n)) v} := by
  intro y hy
  rw [mem_compl_iff, Metric.mem_closedSphericalCap, not_le] at hy
  rw [mem_ofPred_eq, dist_eq_norm]
  have hy_norm : ‖(y : EuclideanSpace ℝ (Fin n))‖ = 1 := norm_eq_of_mem_sphere y
  have hsq : ‖(y : EuclideanSpace ℝ (Fin n)) - v‖ ^ 2 =
      2 * (1 - inner ℝ (y : EuclideanSpace ℝ (Fin n)) v) := by
    rw [norm_sub_sq_real, hy_norm, hv]
    ring
  have hcos : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (α / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h2
    have h1 := Real.sin_sq_add_cos_sq (α / 2)
    linarith
  have hsin_nn : 0 ≤ 2 * Real.sin (α / 2) := by
    have hsin : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    linarith
  have hsq_le : (2 * Real.sin (α / 2)) ^ 2 ≤ ‖(y : EuclideanSpace ℝ (Fin n)) - v‖ ^ 2 := by
    rw [hsq]
    nlinarith [hcos, hy]
  exact (sq_le_sq₀ hsin_nn (norm_nonneg _)).mp hsq_le

/-- Boundary continuity of `hyperbolicHopfCounterexampleFn n c x₀` at `x₀` from inside
`ball 0 1` (`2 ≤ n`, `c ∈ (0, 1)`, `‖x₀‖ = 1`). -/
theorem continuousWithinAt_hyperbolicHopfCounterexampleFn {n : ℕ} (hn : 2 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1) :
    ContinuousWithinAt (hyperbolicHopfCounterexampleFn n c x₀) (ball 0 1) x₀ := by
  let α := realSphericalCapAngle n c
  let S := Metric.closedSphericalCap x₀ (Real.cos α)
  let χ : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ := S.indicator fun _ ↦ 1
  have hα : α ∈ Ioo 0 Real.pi := realSphericalCapAngle_mem_Ioo hn hc
  let δ : ℝ := 2 * Real.sin (α / 2)
  have hδ : 0 < δ := by
    have hsin : 0 < Real.sin (α / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.1]) (by linarith [hα.2, Real.pi_pos])
    linarith
  have : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere :=
    isFiniteMeasure_toSphere (by omega)
  have hS_meas : MeasurableSet S :=
    (Metric.isClosed_closedSphericalCap x₀ (Real.cos α)).measurableSet
  have hχ_int : Integrable χ volume.toSphere := (integrable_const (1 : ℝ)).indicator hS_meas
  have hsub : Sᶜ ⊆ {y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 |
      δ ≤ dist (y : EuclideanSpace ℝ (Fin n)) x₀} :=
    closedSphericalCap_compl_subset_dist_ge hα hx₀
  let B : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (1 - ‖x‖ ^ 2) ^ (n - 1) / (TauCeti.roundSphereVolume (n - 1) * (δ / 2) ^ (2 * (n - 1)))
  let σ : ℝ := volume.toSphere.real Sᶜ
  have h_le : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
      dist x x₀ ≤ δ / 2 →
        0 ≤ 1 - hyperbolicPoissonIntegral χ x ∧
          1 - hyperbolicPoissonIntegral χ x ≤ σ * B x := fun x hx hnear ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    have hsub_c := hyperbolicPoissonIntegral_sub_const (by omega : 1 ≤ n) hχ_int hx1 1
    have hind : (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        hyperbolicPoissonKernel n x y * (χ y - 1)) =
        fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          -(Sᶜ.indicator (fun z : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            hyperbolicPoissonKernel n x z) y) := by
      ext y; by_cases hy : y ∈ S <;> simp [χ, hy]
    have h_one_sub : 1 - hyperbolicPoissonIntegral χ x =
        ∫ y in Sᶜ, hyperbolicPoissonKernel n x y ∂volume.toSphere := by
      have h1 : 1 - hyperbolicPoissonIntegral χ x = -(hyperbolicPoissonIntegral χ x - 1) := by
        ring
      rw [h1, hsub_c, hind, integral_neg, integral_indicator hS_meas.compl, neg_neg]
    rw [h_one_sub]
    refine ⟨setIntegral_nonneg hS_meas.compl fun y _ ↦
        (hyperbolicPoissonKernel_pos_on_sphere (by omega) x hx1 y).le, ?_⟩
    have hK_int : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        hyperbolicPoissonKernel n x y) volume.toSphere := by
      simpa only [mul_one] using integrable_hyperbolicPoissonKernel_mul
        (integrable_const (1 : ℝ)) hx1.ne
    calc
      ∫ y in Sᶜ, hyperbolicPoissonKernel n x y ∂volume.toSphere
        ≤ ∫ _y in Sᶜ, B x ∂volume.toSphere :=
          setIntegral_mono_on hK_int.integrableOn (integrableOn_const (measure_ne_top _ _))
            hS_meas.compl fun y hy ↦
            hyperbolicPoissonKernel_le_of_dist_le_half_of_le_dist hδ hx1.le hnear (hsub hy)
      _ = σ * B x := by rw [setIntegral_const, smul_eq_mul]
  have hBlim : Tendsto (fun x ↦ σ * B x) (𝓝[ball 0 1] x₀) (𝓝 0) := by
    have hcont : Continuous (fun x ↦ σ * B x) := by dsimp [B]; fun_prop
    have hn_ne : n - 1 ≠ 0 := by omega
    have hBx₀ : σ * B x₀ = 0 := by simp [B, hx₀, hn_ne]
    simpa only [hBx₀] using (hcont.tendsto x₀).mono_left nhdsWithin_le_nhds
  have hnear : ∀ᶠ x in 𝓝[ball 0 1] x₀, dist x x₀ ≤ δ / 2 :=
    eventually_nhdsWithin_of_eventually_nhds (closedBall_mem_nhds _ (half_pos hδ))
  have h_zero : Tendsto (fun x ↦ 1 - hyperbolicPoissonIntegral χ x) (𝓝[ball 0 1] x₀) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hBlim
      (Filter.eventually_of_mem (hnear.and self_mem_nhdsWithin) fun x hx ↦
        (h_le x hx.2 hx.1).1)
      (Filter.eventually_of_mem (hnear.and self_mem_nhdsWithin) fun x hx ↦
        (h_le x hx.2 hx.1).2)
  have hP_lim : Tendsto (hyperbolicPoissonIntegral χ) (𝓝[ball 0 1] x₀) (𝓝 1) := by
    have h_eq : hyperbolicPoissonIntegral χ = fun x ↦ 1 - (1 - hyperbolicPoissonIntegral χ x) :=
      funext fun x ↦ by ring
    rw [h_eq]
    simpa only [sub_zero] using tendsto_const_nhds.sub h_zero
  have hu_lim : Tendsto (fun x ↦ 2 * hyperbolicPoissonIntegral χ x - 1)
      (𝓝[ball 0 1] x₀) (𝓝 1) := by
    simpa only [mul_one, show (2 : ℝ) - 1 = 1 by norm_num] using
      (hP_lim.const_mul 2).sub_const 1
  rw [ContinuousWithinAt, hyperbolicHopfCounterexampleFn_self c hx₀]
  exact hu_lim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦
    (hyperbolicHopfCounterexampleFn_of_lt_one (mem_ball_zero_iff.mp hx)).symm)

/-- **Vanishing outer radial normal derivative** (`SchNM_MM_Malay.tex:1115-1129`): for `3 ≤ n`,
`c ∈ (0, 1)`, and `‖x₀‖ = 1`, `hyperbolicHopfCounterexampleFn n c x₀` has left radial derivative `0`
at `x₀` along the outer unit normal `x₀`. -/
theorem hasDerivWithinAt_hyperbolicHopfCounterexampleFn {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1) :
    HasDerivWithinAt (fun t : ℝ ↦ hyperbolicHopfCounterexampleFn n c x₀ (x₀ + t • x₀))
      0 (Iic 0) 0 := by
  have h_ext := hasDerivWithinAt_hyperbolicExtremalUpperCl_one hn hc
  have h_lin : HasDerivWithinAt (fun t : ℝ ↦ 1 + t) 1 (Ioc (-1 : ℝ) 0) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).hasDerivWithinAt
  have hmaps : MapsTo (fun t : ℝ ↦ 1 + t) (Ioc (-1 : ℝ) 0) (Icc (0 : ℝ) 1) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hcomp : HasDerivWithinAt (fun t : ℝ ↦ hyperbolicExtremalUpperCl n c (1 + t))
      0 (Ioc (-1 : ℝ) 0) 0 := by
    have hcomp0 := h_ext.comp_of_eq 0 h_lin hmaps (add_zero 1).symm
    rw [zero_mul] at hcomp0
    exact hcomp0
  have hmem : Ioc (-1 : ℝ) 0 ∈ 𝓝[Iic (0 : ℝ)] 0 := by
    rw [show Ioc (-1 : ℝ) 0 = Iic (0 : ℝ) ∩ Ioi (-1 : ℝ) by ext t; simp [and_comm]]
    exact inter_mem_nhdsWithin (Iic 0) (Ioi_mem_nhds (by norm_num))
  have hcomp_Iic : HasDerivWithinAt (fun t : ℝ ↦ hyperbolicExtremalUpperCl n c (1 + t))
      0 (Iic (0 : ℝ)) 0 := hcomp.mono_of_mem_nhdsWithin hmem
  have heq : EqOn (fun t : ℝ ↦ hyperbolicExtremalUpperCl n c (1 + t))
      (fun t : ℝ ↦ hyperbolicHopfCounterexampleFn n c x₀ (x₀ + t • x₀)) (Ioc (-1 : ℝ) 0) := by
    intro t ht
    have hsmul : x₀ + t • x₀ = (1 + t) • x₀ := by module
    dsimp only
    rw [hsmul]
    rcases eq_or_lt_of_le ht.2 with rfl | ht0
    · simp [hx₀]
    · have h1t0 : 0 ≤ 1 + t := by linarith [ht.1]
      have h1t1 : 1 + t < 1 := by linarith
      have hnorm : ‖(1 + t) • x₀‖ = 1 + t := by
        rw [norm_smul, Real.norm_of_nonneg h1t0, hx₀, mul_one]
      rw [hyperbolicExtremalUpperCl_of_lt h1t1,
        hyperbolicExtremalUpper_eq_hyperbolicPoissonIntegral (by omega) hc hx₀ h1t0 h1t1,
        hyperbolicHopfCounterexampleFn_of_lt_one (by rw [hnorm]; exact h1t1)]
  have heq0 : hyperbolicExtremalUpperCl n c (1 + 0) =
      hyperbolicHopfCounterexampleFn n c x₀ (x₀ + (0 : ℝ) • x₀) := by
    simp [hx₀]
  exact hcomp_Iic.congr_of_eventuallyEq
    (eventually_of_mem hmem fun t ht ↦ (heq ht).symm) heq0.symm

/-- **Failure of the drift bound `(\ref{BCondition})` for `Δ₀`** (`SchNM_MM_Malay.tex:1155`):
for `3 ≤ n`, the first-order coefficient `(2(n - 2)/(1 - ‖x‖²)) * xᵢ` is unbounded on
`ball 0 1`. -/
theorem hyperbolicLaplacian_drift_unbounded {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ k : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ i : Fin n,
      |(2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)) * x i| ≤ k := by
  rintro ⟨k, hk⟩
  let k' : ℝ := max k 0
  have hk' : 0 ≤ k' := le_max_right k 0
  let r : ℝ := (4 * k' + 3) / (4 * k' + 4)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; linarith
  have hr_ge : (3 / 4 : ℝ) ≤ r := by
    dsimp [r]; rw [le_div_iff₀ (by linarith)]; linarith
  let i₀ : Fin n := ⟨0, by omega⟩
  let x : EuclideanSpace ℝ (Fin n) := r • EuclideanSpace.single i₀ (1 : ℝ)
  have hx_norm : ‖x‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le,
      show ‖EuclideanSpace.single i₀ (1 : ℝ)‖ = 1 by simp, mul_one]
  have hx_ball : x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_ball_zero_iff, hx_norm]; exact hr_lt
  have hbound := hk x hx_ball i₀
  have hxi : x i₀ = r := by simp [x, i₀]
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
    linarith
  have h1r : 0 < 1 - r ^ 2 := by nlinarith
  have h1r_le : 1 - r ^ 2 ≤ 1 / (2 * k' + 2) := by
    have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
    have h1_sub : 1 - r = 1 / (4 * k' + 4) := by
      dsimp [r]; field_simp [show (4 * k' + 4 : ℝ) ≠ 0 by linarith]; ring
    rw [hfac, h1_sub]
    have hpos2 : (2 * k' + 2 : ℝ) ≠ 0 := by linarith
    calc
      1 / (4 * k' + 4) * (1 + r) ≤ 1 / (4 * k' + 4) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / (2 * k' + 2) := by field_simp [hpos2]; ring
  have hpos_val : 0 ≤ (2 * ((n : ℝ) - 2) / (1 - r ^ 2)) * r := by positivity
  rw [hx_norm, hxi, abs_of_nonneg hpos_val] at hbound
  have hbig : 3 * k' + 3 ≤ (2 * ((n : ℝ) - 2) / (1 - r ^ 2)) * r := by
    calc
      3 * k' + 3 = (2 * (1 : ℝ) / (1 / (2 * k' + 2))) * (3 / 4) := by
          field_simp [show (2 * k' + 2 : ℝ) ≠ 0 by linarith]; ring
      _ ≤ (2 * ((n : ℝ) - 2) / (1 - r ^ 2)) * r := by
          refine mul_le_mul (div_le_div₀ (by positivity) (by linarith) h1r h1r_le) hr_ge
            (by positivity) (by positivity)
  linarith [le_max_left k 0]

/-- **Main hyperbolic-harmonic Hopf counterexample** (`SchNM_MM_Malay.tex:1115-1157`): for
`3 ≤ n`, `c ∈ (0, 1)`, and `‖x₀‖ = 1`, `u = hyperbolicHopfCounterexampleFn n c x₀` is
`Δ₀`-harmonic on `ball 0 1`, satisfies `-1 < u x < u x₀ = 1` on `ball 0 1`, is continuous at `x₀`
within `ball 0 1`, and has outer radial normal derivative `0` at `x₀`, demonstrating that the drift
condition `(\ref{BCondition})` in `hopf_lemma_interior_sphere` cannot be omitted. -/
theorem hyperbolicHopf_counterexample {n : ℕ} (hn : 3 ≤ n) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ = 1) :
    IsHyperbolicHarmonicOn n (hyperbolicHopfCounterexampleFn n c x₀) (ball 0 1) ∧
      hyperbolicHopfCounterexampleFn n c x₀ x₀ = 1 ∧
      (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1,
        -1 < hyperbolicHopfCounterexampleFn n c x₀ x ∧
          hyperbolicHopfCounterexampleFn n c x₀ x < hyperbolicHopfCounterexampleFn n c x₀ x₀) ∧
      ContinuousWithinAt (hyperbolicHopfCounterexampleFn n c x₀) (ball 0 1) x₀ ∧
      HasDerivWithinAt (fun t : ℝ ↦ hyperbolicHopfCounterexampleFn n c x₀ (x₀ + t • x₀))
        0 (Iic 0) 0 ∧
      (¬ ∃ k : ℝ, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1, ∀ i : Fin n,
        |(2 * ((n : ℝ) - 2) / (1 - ‖x‖ ^ 2)) * x i| ≤ k) := by
  have hself : hyperbolicHopfCounterexampleFn n c x₀ x₀ = 1 :=
    hyperbolicHopfCounterexampleFn_self c hx₀
  refine ⟨isHyperbolicHarmonicOn_hyperbolicHopfCounterexampleFn (by omega) c x₀, hself,
    fun x hx ↦ ?_,
    continuousWithinAt_hyperbolicHopfCounterexampleFn (by omega) hc hx₀,
    hasDerivWithinAt_hyperbolicHopfCounterexampleFn hn hc hx₀,
    hyperbolicLaplacian_drift_unbounded hn⟩
  have hmem := hyperbolicHopfCounterexampleFn_mem_Ioo (by omega) hc hx₀ hx
  exact ⟨hmem.1, hself ▸ hmem.2⟩

end HyperbolicHopfCounterexample

end Papers.arxiv_2111_02384
end
