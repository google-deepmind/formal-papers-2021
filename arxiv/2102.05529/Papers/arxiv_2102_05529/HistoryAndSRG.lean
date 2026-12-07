module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Willem H. Haemers, "Hoffman's ratio bound",
   arXiv:2102.05529 (v2), https://arxiv.org/abs/2102.05529. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.Delsarte
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import PaperLib.Combinatorics.SpectralGraph.StronglyRegular

import PaperLib.Combinatorics.DistanceRegular.EdgeRegular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Hoffman's Ratio Bound: Strongly Regular Graphs, Delsarte Bounds, and Chromatic Number

This module formalizes the first half of Section 3 (*History*) of Willem H. Haemers's survey
*Hoffman's ratio bound* (`arXiv:2102.05529v2`), covering strongly regular graph spectra (including
general regular complement spectra and degenerate `μ = 0` / complete cases), the 2-class symmetric
association scheme `(1, A_G, A_{Gᶜ})`, Delsarte's clique bound, the SRG eigenvalue identity and
LP clique–coclique derivation, and Hoffman's chromatic number lower bound. Lovász's sandwich,
Theorem 9, weighted-adjacency Hoffman bounds, and concrete witnesses live in
`Papers/arxiv_2102_05529/WeightedHoffman.lean`.

## Main declarations

- **SRG spectra & 2-class association scheme**: `eigenvalues₀_zero_adjMatrix_eq_of_regular`,
  `compl_eigenvalues₀_last_eq_of_regular`, `srg_eigenvalues₀_zero`, `srg_eigenvalues₀_one`,
  `srg_eigenvalues₀_last`, `srgSchemeAdj`, `srgSchemeIdempotent`,
  `isSymmAssociationScheme_srgSchemeAdj`, `isPrimitiveIdempotentBasis_srgScheme`,
  `valency_srgSchemeAdj`, `multiplicity_srgSchemeIdempotent`, `firstEigenmatrix_srgScheme`,
  `secondEigenmatrix_srgScheme_re`, `secondEigenmatrix_srgScheme_eval`, `srg_compl_eigenvalues`,
  `srgEigNeg_compl_eq`.
- **Delsarte clique bound, SRG identity & clique–coclique derivation**:
  `delsarte_clique_ncard_le_of_isSRGWith`, `delsarte_cliqueNum_le_of_isSRGWith`,
  `delsarte_cliqueNum_le_of_isSRGWith_pos`, `srg_indepNum_le_compl_delsarte`,
  `srg_eigenvalue_identity`, `srg_eigenvalue_identity_all`, `srg_delsarte_compl_eq_hoffman`,
  `srg_indepNum_le_hoffman_via_delsarte`, `IsPrimalSchemeLP`, `symm_scheme_primal_lp_product_le`,
  `srg_clique_coclique_mul_le`, `srg_indepNum_le_of_clique_coclique`.
- **Hoffman's chromatic bound**: `hoffman_chromaticNumber_bound`,
  `hoffman_chromaticNumber_of_regular`.

## Source correspondence

Corresponds to Section 3 of `main.tex`: Eq. (2)
($\omega \le 1 - k/\lambda_n$), complement and SRG eigenvalue identities
($(k-\lambda_2)(k-\lambda_n) = (k+\lambda_2\lambda_n)n$), Delsarte's LP clique–coclique derivation
of $\alpha \le n/(1 - k/\lambda_n)$, and Hoffman's chromatic bound
$\chi \ge 1 - \lambda_1/\lambda_n$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2102_05529

open scoped Finset Matrix

/-! ### Private Matrix and Spectral Helpers -/

private lemma map_ofReal_add {V : Type*} (A B : Matrix V V ℝ) :
    (A + B).map Complex.ofReal = A.map Complex.ofReal + B.map Complex.ofReal := by ext; simp
private lemma map_ofReal_sub {V : Type*} (A B : Matrix V V ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by ext; simp
private lemma map_ofReal_smul {V : Type*} (c : ℝ) (A : Matrix V V ℝ) :
    (c • A).map Complex.ofReal = (c : ℂ) • A.map Complex.ofReal := by ext; simp
private lemma map_ofReal_one {V : Type*} [DecidableEq V] :
    (1 : Matrix V V ℝ).map Complex.ofReal = 1 := by
  ext u v; by_cases h : u = v <;> simp [Matrix.one_apply, h]
private lemma map_ofReal_mul {V : Type*} [Fintype V] (A B : Matrix V V ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext; simp [Matrix.mul_apply]
private lemma map_ofReal_allOnes {V : Type*} :
    (Matrix.of (fun _ _ : V ↦ (1 : ℝ))).map Complex.ofReal = AssociationScheme.allOnes V ℂ := by
  ext; simp

private lemma exists_unit_eigenvector_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (hW : W.IsSymm) (k : Fin (Fintype.card V)) :
    ∃ u : V → ℝ, u ⬝ᵥ u = 1 ∧ W *ᵥ u = hW.isHermitian.eigenvalues₀ k • u := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  refine ⟨(hW.isHermitian.eigenvectorBasis (e k)).ofLp, ?_, ?_⟩
  · have hsq := congrArg (· ^ 2) (hW.isHermitian.eigenvectorBasis.norm_eq_one (e k))
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      one_pow] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq; simpa only [dotProduct, sq] using hsq
  · simpa [Matrix.IsHermitian.eigenvalues, e] using hW.isHermitian.mulVec_eigenvectorBasis (e k)

private lemma compl_isRegularOfDegree_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    k ≤ Fintype.card V - 1 ∧ Gᶜ.IsRegularOfDegree (Fintype.card V - 1 - k) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsub : ∀ x : V, G.neighborFinset x ⊆ Finset.univ.erase x := fun x w hw ↦
    Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset x w).mp hw)).symm, Finset.mem_univ _⟩
  refine ⟨by have hc := Finset.card_le_card (hsub v₀); rwa [Finset.card_erase_of_mem
      (Finset.mem_univ v₀), Finset.card_univ, G.card_neighborFinset_eq_degree, hreg v₀] at hc,
    fun v ↦ ?_⟩
  rw [← Gᶜ.card_neighborFinset_eq_degree, show Gᶜ.neighborFinset v =
      Finset.univ.erase v \ G.neighborFinset v by ext w; simp [Gᶜ.mem_neighborFinset,
      G.mem_neighborFinset, Finset.mem_sdiff, Finset.mem_erase]; tauto,
    Finset.card_sdiff_of_subset (hsub v), Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, G.card_neighborFinset_eq_degree, hreg v]

private lemma zero_deg_eigenvalues₀ {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 0)
    (i : Fin (Fintype.card V)) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ i = 0 := by
  have hG0 : G.adjMatrix ℝ = 0 := by
    ext u v; by_cases hadj : G.Adj u v
    · exfalso; have h0 := hreg u; rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
      have hm := (G.mem_neighborFinset u v).mpr hadj; rw [h0] at hm; simp at hm
    · simp [SimpleGraph.adjMatrix_apply, hadj]
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  simpa [Matrix.IsHermitian.eigenvalues, e] using congr_fun
    ((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues_eq_zero_iff.mpr hG0) (e i)

private lemma eigenvalues₀_last_of_compl_zero {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] (hreg_c : Gᶜ.IsRegularOfDegree 0) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -1 := by
  let iN : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hG_eq : G.adjMatrix ℝ = Matrix.of (fun _ _ ↦ (1 : ℝ)) - 1 := by
    ext u v; by_cases huv : u = v
    · subst huv; simp [SimpleGraph.adjMatrix_apply]
    · by_cases hadj : G.Adj u v
      · simp [SimpleGraph.adjMatrix_apply, Matrix.one_apply_ne huv, hadj]
      · exfalso; have h0 := hreg_c u
        rw [← Gᶜ.card_neighborFinset_eq_degree, Finset.card_eq_zero] at h0
        have hm := (Gᶜ.mem_neighborFinset u v).mpr ⟨huv, hadj⟩; rw [h0] at hm; simp at hm
  refine le_antisymm ?_ ?_
  · obtain ⟨v₀, v₁, hv₀₁⟩ := exists_pair_ne V; let z : V → ℝ := Pi.single v₀ 1 - Pi.single v₁ 1
    have hzz : z ⬝ᵥ z = 2 := by
      simp only [dotProduct, z, Pi.sub_apply, Pi.single_apply, mul_sub, Finset.sum_sub_distrib,
        mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hv₀₁,
        hv₀₁.symm]; norm_num
    have hray := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec G.isSymm_adjMatrix z
    rw [show z ⬝ᵥ (G.adjMatrix ℝ *ᵥ z) = -2 by
      rw [hG_eq, Matrix.sub_mulVec, show Matrix.of (fun _ _ ↦ (1 : ℝ)) *ᵥ z = 0 from
        funext fun _ ↦ by simp [Matrix.mulVec, dotProduct, z, Finset.sum_sub_distrib],
        zero_sub, Matrix.one_mulVec, dotProduct_neg, hzz], hzz] at hray; linarith
  · obtain ⟨x, hx_dot, hx_eig⟩ := exists_unit_eigenvector_eigenvalues₀ G.isSymm_adjMatrix iN
    have hq : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = (∑ v : V, x v) ^ 2 - 1 := by
      rw [hG_eq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hx_dot]
      simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul, sq]
    rw [hx_eig, dotProduct_smul, smul_eq_mul, hx_dot, mul_one] at hq
    nlinarith [sq_nonneg (∑ v : V, x v)]

/-! ### 1. Eigenvalues and 2-Class Association Scheme of a Strongly Regular Graph -/

section SRGSpectrumAndScheme

/-- On any nonempty finite `k`-regular graph `G`, the largest adjacency eigenvalue `lam₁` equals
the degree `k`. -/
theorem eigenvalues₀_zero_adjMatrix_eq_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv_dot, hv_eig⟩ :=
      exists_unit_eigenvector_eigenvalues₀ (G.isSymm_adjMatrix (α := ℝ)) i₀
    have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv_dot
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_max_image Finset.univ (fun x : V ↦ |v x|)
      ⟨Classical.arbitrary V, Finset.mem_univ _⟩
    have hx₀_pos : 0 < |v x₀| := by
      by_contra hle0; exact hv_ne (funext fun x ↦ abs_eq_zero.mp (le_antisymm
        ((hx₀ x (Finset.mem_univ x)).trans (not_lt.mp hle0)) (abs_nonneg _)))
    have hmul : hA.eigenvalues₀ i₀ * |v x₀| ≤ (k : ℝ) * |v x₀| := by
      calc hA.eigenvalues₀ i₀ * |v x₀|
          ≤ |hA.eigenvalues₀ i₀| * |v x₀| :=
            mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
        _ = |∑ y ∈ G.neighborFinset x₀, v y| := by
            rw [← abs_mul, ← smul_eq_mul, ← Pi.smul_apply, ← hv_eig,
              SimpleGraph.adjMatrix_mulVec_apply]
        _ ≤ ∑ y ∈ G.neighborFinset x₀, |v y| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _y ∈ G.neighborFinset x₀, |v x₀| :=
            Finset.sum_le_sum fun y _ ↦ hx₀ y (Finset.mem_univ y)
        _ = (k : ℝ) * |v x₀| := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, hreg x₀, nsmul_eq_mul]
    exact le_of_mul_le_mul_right hmul hx₀_pos
  · let ones : V → ℝ := Function.const V 1
    have hA1 : G.adjMatrix ℝ *ᵥ ones = Function.const V (k : ℝ) := by
      ext v; simpa [ones] using
        G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
    have hray :=
      SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero (G.isSymm_adjMatrix (α := ℝ)) ones
    change ones ⬝ᵥ (G.adjMatrix ℝ *ᵥ ones) ≤ hA.eigenvalues₀ i₀ * (ones ⬝ᵥ ones) at hray
    rw [hA1, show ones ⬝ᵥ Function.const V (k : ℝ) = (k : ℝ) * (Fintype.card V : ℝ) by
        simp [ones, dotProduct, mul_comm],
      show ones ⬝ᵥ ones = (Fintype.card V : ℝ) by simp [ones, dotProduct]] at hray
    exact le_of_mul_le_mul_right hray (Nat.cast_pos.mpr Fintype.card_pos)

private lemma eig_le_eigenvalues₀_one_of_orth_ones {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {x : V → ℝ} (hx_ne : x ≠ 0) (hx_sum : ∑ v : V, x v = 0) {θ : ℝ}
    (hx_eig : G.adjMatrix ℝ *ᵥ x = θ • x) :
    θ ≤ (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ := by
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let i₁ : Fin (Fintype.card V) := ⟨1, Fintype.one_lt_card⟩
  let b := hA.eigenvectorBasis; by_contra! hlt
  have hθ_le_k : θ ≤ (k : ℝ) := by
    have hray := SimpleGraph.dotProduct_mulVec_le_eigenvalues₀_zero (G.isSymm_adjMatrix (α := ℝ)) x
    rw [hx_eig, dotProduct_smul, smul_eq_mul,
      eigenvalues₀_zero_adjMatrix_eq_of_regular hreg] at hray
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne
    exact le_of_mul_le_mul_right hray (Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _)
      ⟨v₀, Finset.mem_univ v₀, mul_self_pos.mpr hv₀⟩)
  have hproj : ∀ (y : V → ℝ) (μ : ℝ), G.adjMatrix ℝ *ᵥ y = μ • y → hA.eigenvalues₀ i₁ < μ →
      WithLp.toLp 2 y = ((b (e i₀)).ofLp ⬝ᵥ y) • b (e i₀) := fun y μ hy_eig hμ ↦ by
    have horth : ∀ i ≠ i₀, (b (e i)).ofLp ⬝ᵥ y = 0 := fun i hi0 ↦ by
      have hlam_lt : hA.eigenvalues₀ i < μ := (hA.eigenvalues₀_antitone
        (Fin.le_def.mpr (Nat.pos_of_ne_zero (fun h ↦ hi0 (Fin.ext h))) : i₁ ≤ i)).trans_lt hμ
      have heig_i : G.adjMatrix ℝ *ᵥ (b (e i)).ofLp = hA.eigenvalues₀ i • (b (e i)).ofLp := by
        simpa [Matrix.IsHermitian.eigenvalues, e] using hA.mulVec_eigenvectorBasis (e i)
      have hcomm := hA.star_dotProduct_mulVec_comm (b (e i)).ofLp y
      simp only [star_trivial] at hcomm
      rw [hy_eig, heig_i, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm y] at hcomm
      exact (mul_eq_zero.mp (show (μ - hA.eigenvalues₀ i) * ((b (e i)).ofLp ⬝ᵥ y) = 0 by
        linear_combination hcomm)).resolve_left (sub_ne_zero.mpr hlam_lt.ne')
    have hrep := b.sum_repr' (WithLp.toLp 2 y)
    rw [← Fintype.sum_equiv e (fun i ↦ inner ℝ (b (e i)) (WithLp.toLp 2 y) • b (e i))
      (fun j ↦ inner ℝ (b j) (WithLp.toLp 2 y) • b j) (fun _ ↦ rfl),
      Finset.sum_eq_single i₀] at hrep
    · rw [← hrep, show inner ℝ (b (e i₀)) (WithLp.toLp 2 y) = (b (e i₀)).ofLp ⬝ᵥ y by
        simp [PiLp.inner_apply, dotProduct, mul_comm]]
    · intro i _ hi0
      rw [show inner ℝ (b (e i)) (WithLp.toLp 2 y) = (b (e i)).ofLp ⬝ᵥ y by
        simp [PiLp.inner_apply, dotProduct, mul_comm], horth i hi0, zero_smul]
    · simp
  let ones : V → ℝ := Function.const V 1
  have h1_eig : G.adjMatrix ℝ *ᵥ ones = (k : ℝ) • ones := by
    ext v; simpa [ones] using G.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg (v := v)
  have hx_rep := hproj x θ hx_eig hlt
  have h1_rep := hproj ones k h1_eig (hlt.trans_le hθ_le_k)
  have hinner : inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 ones) = 0 := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm, ones] using hx_sum
  rw [hx_rep, h1_rep, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    b.orthonormal.1, one_pow, mul_one, starRingEnd_apply, star_trivial, mul_eq_zero] at hinner
  rcases hinner with hc | hc
  · apply hx_ne; have h0 := hx_rep; rw [hc, zero_smul] at h0
    ext v; exact congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp v) h0
  · let v₀ : V := Classical.arbitrary V; have h0 := h1_rep; rw [hc, zero_smul] at h0
    simpa [ones] using congrArg (fun z : EuclideanSpace ℝ V ↦ z.ofLp v₀) h0

/-- **Least eigenvalue of the complement of a regular graph**: for any nontrivial `k`-regular
graph `G`, `λₙ(Gᶜ) = -λ₂(G) - 1`. -/
theorem compl_eigenvalues₀_last_eq_of_regular {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    (Gᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ =
      -((G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩) - 1 := by
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  let hAc := (Gᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let iN : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  let J : Matrix V V ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ)); let ones : V → ℝ := Function.const V 1
  have hAc_eq : Gᶜ.adjMatrix ℝ = J - 1 - G.adjMatrix ℝ := by
    ext u v; by_cases huv : u = v
    · subst huv; simp [J, SimpleGraph.adjMatrix_apply]
    · by_cases hadj : G.Adj u v <;>
        simp [J, SimpleGraph.adjMatrix_apply, Matrix.one_apply_ne huv, huv, hadj]
  have hJ_mul : ∀ y : V → ℝ, ∑ v : V, y v = 0 → J *ᵥ y = 0 := fun y hy ↦ by
    ext u; simp [J, Matrix.mulVec, dotProduct, hy]
  have hle : hAc.eigenvalues₀ iN ≤ -hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ - 1 := by
    let u₀ := (hA.eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)).ofLp
    let u₁ := (hA.eigenvectorBasis (e ⟨1, Fintype.one_lt_card⟩)).ofLp
    let lam₀ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lam₁ := hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩
    have hdot_basis : ∀ i : Fin (Fintype.card V),
        (hA.eigenvectorBasis (e i)).ofLp ⬝ᵥ (hA.eigenvectorBasis (e i)).ofLp = 1 := fun i ↦ by
      have hsq := congrArg (· ^ 2) (hA.eigenvectorBasis.norm_eq_one (e i))
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        one_pow] at hsq
      simp only [Real.norm_eq_abs, sq_abs] at hsq; simpa [dotProduct, sq] using hsq
    have hu₀_dot : u₀ ⬝ᵥ u₀ = 1 := hdot_basis ⟨0, Fintype.card_pos⟩
    have hu₁_dot : u₁ ⬝ᵥ u₁ = 1 := hdot_basis ⟨1, Fintype.one_lt_card⟩
    have hu₀₁ : u₀ ⬝ᵥ u₁ = 0 := by
      have h := hA.eigenvectorBasis.orthonormal.2 (e.injective.ne
        (by simp : (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ≠ ⟨1, Fintype.one_lt_card⟩))
      dsimp only at h; rw [PiLp.inner_apply] at h; rw [dotProduct]
      simp_rw [mul_comm (u₀ _)]; exact h
    have heig₀ : G.adjMatrix ℝ *ᵥ u₀ = lam₀ • u₀ := by
      simpa [u₀, lam₀, Matrix.IsHermitian.eigenvalues, e] using
        hA.mulVec_eigenvectorBasis (e ⟨0, Fintype.card_pos⟩)
    have heig₁ : G.adjMatrix ℝ *ᵥ u₁ = lam₁ • u₁ := by
      simpa [u₁, lam₁, Matrix.IsHermitian.eigenvalues, e] using
        hA.mulVec_eigenvectorBasis (e ⟨1, Fintype.one_lt_card⟩)
    let s₀ := ∑ v : V, u₀ v; let s₁ := ∑ v : V, u₁ v
    have hy_ex : ∃ y : V → ℝ, (∑ v : V, y v = 0) ∧ y ⬝ᵥ y = 1 ∧
        lam₁ ≤ y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
      by_cases hs : s₀ ^ 2 + s₁ ^ 2 = 0
      · exact ⟨u₁, by nlinarith [sq_nonneg s₀, sq_nonneg s₁], hu₁_dot,
          by rw [heig₁, dotProduct_smul, smul_eq_mul, hu₁_dot, mul_one]⟩
      · have hs_pos : 0 < s₀ ^ 2 + s₁ ^ 2 :=
          lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hs)
        let r := Real.sqrt (s₀ ^ 2 + s₁ ^ 2); let a := s₁ / r; let b := -s₀ / r
        have hab : a ^ 2 + b ^ 2 = 1 := by
          dsimp [a, b, r]; rw [div_pow, div_pow, neg_sq, ← add_div, Real.sq_sqrt hs_pos.le,
            add_comm (s₁ ^ 2), div_self hs_pos.ne']
        refine ⟨a • u₀ + b • u₁, ?_, ?_, ?_⟩
        · simp [Finset.sum_add_distrib, ← Finset.mul_sum, a, b, s₀, s₁]; ring
        · simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            hu₀_dot, hu₁_dot, hu₀₁, show u₁ ⬝ᵥ u₀ = 0 by rw [dotProduct_comm, hu₀₁]]
          linear_combination hab
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, heig₀, heig₁]
          simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
            hu₀_dot, hu₁_dot, hu₀₁, show u₁ ⬝ᵥ u₀ = 0 by rw [dotProduct_comm, hu₀₁]]
          have h01 : lam₁ ≤ lam₀ := hA.eigenvalues₀_antitone (Fin.zero_le _)
          rw [show a * (lam₀ * (a * 1 + b * 0)) + b * (lam₁ * (a * 0 + b * 1)) =
              lam₁ * (a ^ 2 + b ^ 2) + (lam₀ - lam₁) * a ^ 2 by ring, hab, mul_one]
          linarith [mul_nonneg (sub_nonneg.mpr h01) (sq_nonneg a)]
    obtain ⟨y, hy_sum, hy_dot, hy_ray⟩ := hy_ex
    have hray_c := SimpleGraph.eigenvalues₀_last_le_dotProduct_mulVec Gᶜ.isSymm_adjMatrix y
    rw [show y ⬝ᵥ (Gᶜ.adjMatrix ℝ *ᵥ y) = -(y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) - y ⬝ᵥ y by
      rw [hAc_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, hJ_mul y hy_sum, zero_sub,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_neg]; ring, hy_dot] at hray_c
    change hAc.eigenvalues₀ _ * 1 ≤ _ at hray_c; rw [mul_one] at hray_c; linarith
  have hge : -hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ - 1 ≤ hAc.eigenvalues₀ iN := by
    obtain ⟨x, hx_dot, hx_eig⟩ := exists_unit_eigenvector_eigenvalues₀ Gᶜ.isSymm_adjMatrix iN
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_dot
    have htr : ∑ i : V, hAc.eigenvalues i = 0 := by
      simpa [Matrix.trace] using hAc.trace_eq_sum_eigenvalues.symm
    have hlamN_le_eig : ∀ i : V, hAc.eigenvalues₀ iN ≤ hAc.eigenvalues i := fun i ↦ by
      simpa [Matrix.IsHermitian.eigenvalues, e] using hAc.eigenvalues₀_antitone
        (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (e.symm i).is_lt) : e.symm i ≤ iN)
    have hlamN_le0 : hAc.eigenvalues₀ iN ≤ 0 := by
      by_contra! hpos
      have := Finset.sum_pos (fun i _ ↦ hpos.trans_le (hlamN_le_eig i)) Finset.univ_nonempty
      linarith
    rcases hlamN_le0.eq_or_lt with h0 | hlt
    · have hGc0 : Gᶜ.adjMatrix ℝ = 0 := hAc.eigenvalues_eq_zero_iff.mp (funext fun i ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by linarith [hlamN_le_eig j]).mp htr i
          (Finset.mem_univ i))
      obtain ⟨v₀, v₁, hv₀₁⟩ := exists_pair_ne V; let z : V → ℝ := Pi.single v₀ 1 - Pi.single v₁ 1
      have hz_ne : z ≠ 0 := fun hz0 ↦ by have hv := congr_fun hz0 v₀; simp [z, hv₀₁] at hv
      have hz_sum : ∑ v : V, z v = 0 := by simp [z, Finset.sum_sub_distrib]
      have hG_eq : G.adjMatrix ℝ = J - 1 := by
        ext u v; have huv := congr_fun (congr_fun hAc_eq u) v
        rw [hGc0] at huv; simp only [Matrix.zero_apply, Matrix.sub_apply] at huv ⊢; linarith
      have hz_eig : G.adjMatrix ℝ *ᵥ z = (-1 : ℝ) • z := by
        rw [hG_eq, Matrix.sub_mulVec, hJ_mul z hz_sum, zero_sub, Matrix.one_mulVec, neg_one_smul]
      linarith [eig_le_eigenvalues₀_one_of_orth_ones hreg hz_ne hz_sum hz_eig]
    · obtain ⟨_, hreg_c⟩ := compl_isRegularOfDegree_of_regular hreg
      have hGc1 : Gᶜ.adjMatrix ℝ *ᵥ ones = ((Fintype.card V - 1 - k : ℕ) : ℝ) • ones := by
        ext v; simpa [ones] using
          Gᶜ.adjMatrix_mulVec_const_apply_of_regular (a := (1 : ℝ)) hreg_c (v := v)
      have hcomm := hAc.star_dotProduct_mulVec_comm ones x; simp only [star_trivial] at hcomm
      rw [hx_eig, hGc1, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm x] at hcomm
      have hne : hAc.eigenvalues₀ iN ≠ ((Fintype.card V - 1 - k : ℕ) : ℝ) :=
        ne_of_lt (hlt.trans_le (Nat.cast_nonneg _))
      have hx_sum : ∑ v : V, x v = 0 := by
        simpa [ones, dotProduct] using (mul_eq_zero.mp (show (hAc.eigenvalues₀ iN -
          ((Fintype.card V - 1 - k : ℕ) : ℝ)) * (ones ⬝ᵥ x) = 0 by
          linear_combination hcomm)).resolve_left (sub_ne_zero.mpr hne)
      have hG_eq : G.adjMatrix ℝ = J - 1 - Gᶜ.adjMatrix ℝ := by
        ext u v; have huv := congr_fun (congr_fun hAc_eq u) v
        simp only [Matrix.sub_apply] at huv ⊢; linarith
      have hx_eigG : G.adjMatrix ℝ *ᵥ x = (-hAc.eigenvalues₀ iN - 1) • x := by
        rw [hG_eq, Matrix.sub_mulVec, Matrix.sub_mulVec, hJ_mul x hx_sum, zero_sub,
          Matrix.one_mulVec, hx_eig]; ext v; simp; ring
      linarith [eig_le_eigenvalues₀_one_of_orth_ones hreg hx_ne hx_sum hx_eigG]
  exact le_antisymm hle hge

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

private lemma srg_mu_zero_spec [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k)
    (hkn : k + 1 < n) (hμ0 : μ = 0) :
    have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; omega)
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    ℓ = k - 1 ∧ SimpleGraph.srgEigPos k ℓ μ = (k : ℝ) ∧ SimpleGraph.srgEigNeg k ℓ μ = -1 ∧
      hA.eigenvalues₀ ⟨1, by rw [hG.card]; omega⟩ = (k : ℝ) ∧
      hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hG.card]; omega)
  have hℓ : ℓ = k - 1 := by
    have hpar := SimpleGraph.IsSRGWith.param_eq G hG (by omega : 0 < n); rw [hμ0, mul_zero] at hpar
    have hge : k - 1 ≤ ℓ := by
      have h0 : k - ℓ - 1 = 0 := (Nat.mul_eq_zero.mp hpar).resolve_left (by omega); omega
    obtain ⟨u₀⟩ := ‹Nonempty V›
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp
      (by rw [G.card_neighborFinset_eq_degree, hG.regular u₀]; exact hk)
    have hc := Finset.card_le_card (show (G.commonNeighbors u₀ v₀).toFinset ⊆
        (G.neighborFinset u₀).erase v₀ from fun w hw ↦ by
      simp only [Set.mem_toFinset, SimpleGraph.mem_commonNeighbors, Finset.mem_erase,
        G.mem_neighborFinset] at hw ⊢; exact ⟨(G.ne_of_adj hw.2).symm, hw.1⟩)
    rw [Set.toFinset_card, hG.of_adj u₀ v₀ ((G.mem_neighborFinset u₀ v₀).mp hv₀),
      Finset.card_erase_of_mem hv₀, G.card_neighborFinset_eq_degree, hG.regular u₀] at hc; omega
  have hℓ_cast : (ℓ : ℝ) = (k : ℝ) - 1 := by rw [hℓ, Nat.cast_sub hk, Nat.cast_one]
  have hsqrt : Real.sqrt (SimpleGraph.srgDiscriminant k ℓ μ) = (k : ℝ) + 1 := by
    rw [show SimpleGraph.srgDiscriminant k ℓ μ = ((k : ℝ) + 1) ^ 2 by
      rw [SimpleGraph.srgDiscriminant_def, hℓ_cast, hμ0]; norm_num; ring,
      Real.sqrt_sq (by positivity)]
  have hr_eq : SimpleGraph.srgEigPos k ℓ μ = (k : ℝ) := by
    rw [SimpleGraph.srgEigPos_def, hsqrt, hℓ_cast, hμ0]; norm_num
  have hs_eq : SimpleGraph.srgEigNeg k ℓ μ = -1 := by
    rw [SimpleGraph.srgEigNeg_def, hsqrt, hℓ_cast, hμ0]; norm_num; ring
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
  have heig_mem : ∀ i : Fin (Fintype.card V),
      hA.eigenvalues₀ i = (k : ℝ) ∨ hA.eigenvalues₀ i = -1 := fun i ↦ by
    obtain ⟨x, hx_dot, hx_eig⟩ := exists_unit_eigenvector_eigenvalues₀ G.isSymm_adjMatrix i
    have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx_dot
    have hsq := hG.adjMatrix_sq_add_smul_adjMatrix ℝ
    simp only [hμ0, Nat.cast_zero, hℓ_cast, zero_smul] at hsq
    have hm : ((G.adjMatrix ℝ) ^ 2 + (0 - ((k : ℝ) - 1)) • G.adjMatrix ℝ +
        (0 - (k : ℝ)) • 1) *ᵥ x = 0 := by rw [hsq, Matrix.zero_mulVec]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, sq, ← Matrix.mulVec_mulVec, hx_eig,
      Matrix.mulVec_smul, hx_eig, smul_smul, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, hx_eig, smul_smul] at hm
    obtain ⟨v₀, hv₀⟩ := Function.ne_iff.mp hx_ne; have hv := congr_fun hm v₀
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hv
    rcases mul_eq_zero.mp (show (hA.eigenvalues₀ i - (k : ℝ)) * (hA.eigenvalues₀ i + 1) *
        x v₀ = 0 by linear_combination hv) with h | h
    · exact (mul_eq_zero.mp h).imp (fun h1 ↦ by linarith) (fun h2 ↦ by linarith)
    · exact (hv₀ h).elim
  have hlam₂ : hA.eigenvalues₀ ⟨1, by rw [hG.card]; omega⟩ = (k : ℝ) := by
    obtain ⟨u, v, huv, hnuv⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
      by_contra h; push Not at h
      exact hG.ne_top hkn (by ext a b; exact ⟨fun hab ↦ hab.ne, h a b⟩)
    let S : V → Finset V := fun a ↦ insert a (G.neighborFinset a)
    have hclosed : ∀ a w : V, w ∈ S a → G.neighborFinset w ⊆ S a := fun a w hw ↦ by
      rw [Finset.mem_insert, G.mem_neighborFinset] at hw
      rcases hw with rfl | haw; · exact Finset.subset_insert _ _
      · have heq := Finset.eq_of_subset_of_card_le (show insert a (G.neighborFinset a ∩
            G.neighborFinset w) ⊆ G.neighborFinset w from fun y hy ↦ by
            simp only [Finset.mem_insert, Finset.mem_inter, G.mem_neighborFinset] at hy ⊢
            rcases hy with rfl | ⟨_, hwy⟩; exacts [haw.symm, hwy])
          (by rw [Finset.card_insert_of_notMem (fun h ↦ G.loopless.irrefl a
                ((G.mem_neighborFinset a a).mp (Finset.mem_inter.mp h).1)),
              show (G.neighborFinset a ∩ G.neighborFinset w).card = k - 1 by
                rw [show G.neighborFinset a ∩ G.neighborFinset w = (G.commonNeighbors a w).toFinset
                    by ext y; simp [SimpleGraph.mem_commonNeighbors, G.mem_neighborFinset],
                  Set.toFinset_card, hG.of_adj a w haw, hℓ],
              G.card_neighborFinset_eq_degree, hG.regular w]; omega)
        intro y hy; rw [← heq] at hy; simp only [Finset.mem_insert, Finset.mem_inter] at hy ⊢
        rcases hy with rfl | ⟨hya, _⟩
        exacts [Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hya]
    have hdisj : Disjoint (S u) (S v) := by
      rw [Finset.disjoint_left]; intro w hwu hwv
      rw [Finset.mem_insert, G.mem_neighborFinset] at hwu hwv
      rcases hwu with rfl | huw
      · rcases hwv with rfl | hvw; exacts [huv rfl, hnuv hvw.symm]
      · rcases hwv with rfl | hvw
        · exact hnuv huw
        · have hm := Fintype.card_pos_iff.mpr ⟨(⟨w, huw, hvw⟩ : G.commonNeighbors u v)⟩
          rw [hG.of_not_adj huv hnuv, hμ0] at hm; omega
    let f : V → V → ℝ := fun a x ↦ if x ∈ S a then 1 else 0
    have hf_eig : ∀ a : V, G.adjMatrix ℝ *ᵥ f a = (k : ℝ) • f a := fun a ↦ by
      ext x; simp only [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, f]
      split_ifs with hx
      · rw [Finset.sum_congr rfl fun y hy ↦ by
            split_ifs with hyS <;> [rfl; exact (hyS (hclosed a x hx hy)).elim],
          Finset.sum_const, G.card_neighborFinset_eq_degree, hG.regular x, nsmul_eq_mul, mul_one]
      · rw [mul_zero]; exact Finset.sum_eq_zero fun y hy ↦ by
          split_ifs with hya
          · exact (hx (hclosed a y hya ((G.mem_neighborFinset y x).mpr
              ((G.mem_neighborFinset x y).mp hy).symm))).elim
          · rfl
    have hz_ne : f u - f v ≠ 0 := fun h0 ↦ by
      have hu_in : u ∈ S u := Finset.mem_insert_self u _; have hzu := congr_fun h0 u
      simp [f, hu_in, Finset.disjoint_left.mp hdisj hu_in] at hzu
    have hS_card : ∀ a : V, (S a).card = k + 1 := fun a ↦ by
      rw [Finset.card_insert_of_notMem (fun h ↦ G.loopless.irrefl a
        ((G.mem_neighborFinset a a).mp h)), G.card_neighborFinset_eq_degree, hG.regular a]
    exact le_antisymm ((hA.eigenvalues₀_antitone (Fin.zero_le _)).trans_eq
        (eigenvalues₀_zero_adjMatrix_eq_of_regular hG.regular))
      (eig_le_eigenvalues₀_one_of_orth_ones hG.regular hz_ne
        (by simp [f, Finset.sum_sub_distrib, hS_card u, hS_card v])
        (by rw [Matrix.mulVec_sub, hf_eig u, hf_eig v, smul_sub]))
  have hlamN : hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -1 := by
    have hlt := G.eigenvalues₀_last_adjMatrix_lt_zero hG.regular hk
    rcases heig_mem ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ with h | h
    · linarith [show (0 : ℝ) < (k : ℝ) from Nat.cast_pos.mpr hk]
    · exact h
  exact ⟨hℓ, hr_eq, hs_eq, hlam₂, hlamN⟩

/-- In a non-edgeless, non-complete strongly regular graph (`1 ≤ k`, `k + 1 < n`), the middle
eigenvalue `srgEigPos k ℓ μ` is nonnegative. -/
theorem srgEigPos_nonneg (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k) (hkn : k + 1 < n) :
    0 ≤ SimpleGraph.srgEigPos k ℓ μ := by
  classical
  by_cases hμ0 : μ = 0
  · obtain ⟨_, hr_eq, _, _, _⟩ := srg_mu_zero_spec hG hk hkn hμ0; rw [hr_eq]; positivity
  · exact (hG.hasThreeEigenvalues (Nat.pos_of_ne_zero hμ0) hkn).exists_perron_rank_one.2.1

/-- In a non-edgeless, non-complete strongly regular graph (`1 ≤ k`, `k + 1 < n`), the least
eigenvalue `srgEigNeg k ℓ μ` is strictly negative. -/
theorem srgEigNeg_lt_zero (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k) (hkn : k + 1 < n) :
    SimpleGraph.srgEigNeg k ℓ μ < 0 := by
  classical
  by_cases hμ0 : μ = 0
  · obtain ⟨_, _, hs_eq, _, _⟩ := srg_mu_zero_spec hG hk hkn hμ0; rw [hs_eq]; norm_num
  · have hle := (hG.hasThreeEigenvalues (Nat.pos_of_ne_zero hμ0) hkn).exists_perron_rank_one.2.2
    have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num); linarith

private lemma srg_roots_charpoly [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    have : Nonempty V := (hG.connected hμ hkn).nonempty
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    ((G.adjMatrix ℝ).charpoly).roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
  have : Nonempty V := (hG.connected hμ hkn).nonempty
  simpa [Function.comp_def] using
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.roots_charpoly_eq_eigenvalues₀

/-- The largest sorted eigenvalue `lam₁` of a connected non-complete strongly regular graph equals
its degree `k`. -/
theorem srg_eigenvalues₀_zero [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    have : Nonempty V := (hG.connected hμ hkn).nonempty
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = (k : ℝ) := by
  have : Nonempty V := (hG.connected hμ hkn).nonempty
  exact eigenvalues₀_zero_adjMatrix_eq_of_regular hG.regular

/-- The second largest sorted eigenvalue `lam₂` of a connected non-complete strongly regular graph
equals `srgEigPos k ℓ μ`. -/
theorem srg_eigenvalues₀_one [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨1, by have := hG.k_pos hμ hkn; have := hG.card; omega⟩ =
      SimpleGraph.srgEigPos k ℓ μ := by
  have : Nonempty V := (hG.connected hμ hkn).nonempty
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian; have hthree := hG.hasThreeEigenvalues hμ hkn
  have h1lt : 1 < Fintype.card V := by have := hG.k_pos hμ hkn; rw [hG.card]; omega
  have hroots := srg_roots_charpoly hG hμ hkn
  have hmem1 : hA.eigenvalues₀ ⟨1, h1lt⟩ ∈ G.spectrumMultiset := by
    rw [G.spectrumMultiset_def, hroots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ (⟨1, h1lt⟩ : Fin (Fintype.card V)))
  rcases hthree.mem_spectrum_imp _ hmem1 with h0 | h1 | h2
  · exfalso; have h0eq := srg_eigenvalues₀_zero hG hμ hkn
    have hcnt2 : 2 ≤ (Multiset.map hA.eigenvalues₀ Finset.univ.val).count (k : ℝ) := by
      have hsub : ({⟨0, Fintype.card_pos⟩, ⟨1, h1lt⟩} : Finset (Fin (Fintype.card V))) ⊆
          Finset.univ.filter fun t ↦ hA.eigenvalues₀ t = (k : ℝ) := fun t ht ↦ by
        rcases Finset.mem_insert.mp ht with rfl | ht1
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0eq⟩
        · rw [Finset.mem_singleton.mp ht1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
      simpa [Multiset.count_map, Finset.card_def, Finset.filter_val] using
        (Finset.card_pair (fun heq ↦ Nat.zero_ne_one (congrArg Fin.val heq) :
          (⟨0, Fintype.card_pos⟩ : Fin (Fintype.card V)) ≠ ⟨1, h1lt⟩)) ▸
          Finset.card_le_card hsub
    have hcnt1 : (Multiset.map hA.eigenvalues₀ Finset.univ.val).count (k : ℝ) = 1 := by
      rw [← hroots, ← G.spectrumMultiset_def, ← G.eigenvalueMultiplicity_def]
      exact hG.eigenvalueMultiplicity_k hμ hkn
    omega
  · exact h1
  · exfalso; obtain ⟨t, _, ht⟩ := Multiset.mem_map.mp (show SimpleGraph.srgEigPos k ℓ μ ∈ _ by
      rw [← hroots, ← G.spectrumMultiset_def]; exact hthree.mem_θ₁)
    rcases Nat.eq_zero_or_pos t.val with ht0 | htpos
    · rw [show t = ⟨0, Fintype.card_pos⟩ from Fin.ext ht0, srg_eigenvalues₀_zero hG hμ hkn] at ht
      exact hthree.lt_right.ne ht.symm
    · have hant := hA.eigenvalues₀_antitone (Fin.mk_le_mk.mpr htpos : (⟨1, h1lt⟩ : _) ≤ t)
      rw [ht, h2] at hant; exact hthree.lt_left.not_ge hant

/-- The least sorted eigenvalue `lamN` of a connected non-complete strongly regular graph equals
`srgEigNeg k ℓ μ`. -/
theorem srg_eigenvalues₀_last [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    have : Nonempty V := (hG.connected hμ hkn).nonempty
    (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ =
      SimpleGraph.srgEigNeg k ℓ μ := by
  have : Nonempty V := (hG.connected hμ hkn).nonempty
  let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian; have hthree := hG.hasThreeEigenvalues hμ hkn
  have hroots := srg_roots_charpoly hG hμ hkn
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp (show SimpleGraph.srgEigNeg k ℓ μ ∈ _ by
    rw [← hroots, ← G.spectrumMultiset_def]; exact hthree.mem_θ₂)
  have hmemL : hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ ∈
      G.spectrumMultiset := by
    rw [G.spectrumMultiset_def, hroots]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ
      (⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ : Fin (Fintype.card V)))
  refine le_antisymm (hi ▸ hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt i.is_lt)) ?_
  rcases hthree.mem_spectrum_imp _ hmemL with h0 | h1 | h2
  · exact (h0 ▸ (hthree.lt_left.trans hthree.lt_right)).le
  · exact (h1 ▸ hthree.lt_left).le
  · exact h2.ge

end SRGSpectrumAndScheme

section SRGSchemeDefs

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The canonical 3-matrix (`Fin 3`-indexed) adjacency family `(1, A_G, A_{Gᶜ})` of a finite
simple graph `G`. -/
noncomputable def srgSchemeAdj (i : Fin 3) : Matrix V V ℂ :=
  match i with | 0 => 1 | 1 => G.adjMatrix ℂ | 2 => Gᶜ.adjMatrix ℂ

/-- Definitional unfolding of `srgSchemeAdj`. -/
theorem srgSchemeAdj_def (i : Fin 3) :
    srgSchemeAdj G i = match i with | 0 => 1 | 1 => G.adjMatrix ℂ | 2 => Gᶜ.adjMatrix ℂ := rfl

/-- Evaluation of `srgSchemeAdj` at index `0` is `1`. -/
@[simp, grind =] theorem srgSchemeAdj_zero : srgSchemeAdj G 0 = 1 := rfl

/-- Evaluation of `srgSchemeAdj` at index `1` is `G.adjMatrix ℂ`. -/
@[simp, grind =] theorem srgSchemeAdj_one : srgSchemeAdj G 1 = G.adjMatrix ℂ := rfl

/-- Evaluation of `srgSchemeAdj` at index `2` is `Gᶜ.adjMatrix ℂ`. -/
@[simp, grind =] theorem srgSchemeAdj_two : srgSchemeAdj G 2 = Gᶜ.adjMatrix ℂ := rfl

section IdempotentDefs

variable [Fintype V] (k ℓ μ : ℕ)

/-- The canonical 3-matrix (`Fin 3`-indexed) primitive idempotent family `(E_k, E_r, E_s)` of a
strongly regular graph with parameters `(n, k, ℓ, μ)`. -/
noncomputable def srgSchemeIdempotent (j : Fin 3) : Matrix V V ℂ :=
  match j with
  | 0 => (G.spectralProj (k : ℝ)).map Complex.ofReal
  | 1 => (G.spectralProj (SimpleGraph.srgEigPos k ℓ μ)).map Complex.ofReal
  | 2 => (G.spectralProj (SimpleGraph.srgEigNeg k ℓ μ)).map Complex.ofReal

/-- Definitional unfolding of `srgSchemeIdempotent`. -/
theorem srgSchemeIdempotent_def (j : Fin 3) :
    srgSchemeIdempotent G k ℓ μ j = match j with
      | 0 => (G.spectralProj (k : ℝ)).map Complex.ofReal
      | 1 => (G.spectralProj (SimpleGraph.srgEigPos k ℓ μ)).map Complex.ofReal
      | 2 => (G.spectralProj (SimpleGraph.srgEigNeg k ℓ μ)).map Complex.ofReal := rfl

/-- Evaluation of `srgSchemeIdempotent` at index `0`. -/
@[simp, grind =] theorem srgSchemeIdempotent_zero :
    srgSchemeIdempotent G k ℓ μ 0 = (G.spectralProj (k : ℝ)).map Complex.ofReal := rfl

/-- Evaluation of `srgSchemeIdempotent` at index `1`. -/
@[simp, grind =] theorem srgSchemeIdempotent_one : srgSchemeIdempotent G k ℓ μ 1 =
    (G.spectralProj (SimpleGraph.srgEigPos k ℓ μ)).map Complex.ofReal := rfl

/-- Evaluation of `srgSchemeIdempotent` at index `2`. -/
@[simp, grind =] theorem srgSchemeIdempotent_two : srgSchemeIdempotent G k ℓ μ 2 =
    (G.spectralProj (SimpleGraph.srgEigNeg k ℓ μ)).map Complex.ofReal := rfl

end IdempotentDefs

private lemma sum_srgSchemeAdj_eq_allOnes :
    ∑ i : Fin 3, srgSchemeAdj G i = AssociationScheme.allOnes V ℂ := by
  rw [Fin.sum_univ_three]; ext u v
  by_cases huv : u = v <;> [subst huv; by_cases hadj : G.Adj u v] <;>
    simp [srgSchemeAdj, AssociationScheme.allOnes_apply, SimpleGraph.adjMatrix_apply,
      Matrix.one_apply_ne, *]

private lemma srgSchemeAdj_two_eq_allOnes_sub :
    srgSchemeAdj G 2 = AssociationScheme.allOnes V ℂ - 1 - srgSchemeAdj G 1 := by
  have hsumJ := sum_srgSchemeAdj_eq_allOnes G; rw [Fin.sum_univ_three] at hsumJ
  ext u v; have huv := congr_fun (congr_fun hsumJ u) v
  simp only [Matrix.add_apply, srgSchemeAdj_zero] at huv
  simp only [Matrix.sub_apply]; rw [← huv]; ring

end SRGSchemeDefs

section SRGSpectrumAndScheme

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- Every connected non-complete strongly regular graph (`0 < μ`, `k + 1 < n`) generates a
2-class symmetric association scheme `(1, A_G, A_{Gᶜ})`. -/
theorem isSymmAssociationScheme_srgSchemeAdj [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    IsSymmAssociationScheme (0 : Fin 3) (srgSchemeAdj G) := by
  have : Nonempty V := (hG.connected hμ hkn).nonempty
  let A := srgSchemeAdj G
  have hzo : ∀ i : Fin 3, AssociationScheme.IsZeroOneMatrix (A i) := fun i x y ↦ by
    fin_cases i <;> [by_cases h : x = y; by_cases h : G.Adj x y; by_cases h : Gᶜ.Adj x y] <;>
      simp [A, SimpleGraph.adjMatrix_apply, h]
  have hne : ∀ i : Fin 3, A i ≠ 0 := fun i h0 ↦ by
    fin_cases i
    · obtain ⟨u⟩ := ‹Nonempty V›; have h1 := congr_fun (congr_fun h0 u) u; simp [A] at h1
    · obtain ⟨u⟩ := ‹Nonempty V›
      obtain ⟨v, hv⟩ := Finset.card_pos.mp
        (by rw [G.card_neighborFinset_eq_degree, hG.regular u]; exact hG.k_pos hμ hkn)
      have h1 := congr_fun (congr_fun h0 u) v
      simp [A, SimpleGraph.adjMatrix_apply, (G.mem_neighborFinset u v).mp hv] at h1
    · obtain ⟨u, v, huv⟩ : ∃ u v : V, Gᶜ.Adj u v := by
        by_contra hno; push Not at hno
        exact hG.ne_top hkn (by ext a b; exact ⟨fun hab ↦ hab.ne, fun hab ↦ by
          by_contra hna; exact hno a b ⟨hab, hna⟩⟩)
      have h1 := congr_fun (congr_fun h0 u) v; simp [A, SimpleGraph.adjMatrix_apply, huv] at h1
  have hsym : ∀ i : Fin 3, (A i).IsSymm := fun i ↦ by
    fin_cases i <;> [exact Matrix.isSymm_one; exact G.isSymm_adjMatrix; exact Gᶜ.isSymm_adjMatrix]
  have hmul : ∀ i j : Fin 3, ∃ p : Fin 3 → ℂ, A i * A j = ∑ m : Fin 3, p m • A m := by
    have h11 : A 1 * A 1 = (k : ℂ) • A 0 + (ℓ : ℂ) • A 1 + (μ : ℂ) • A 2 := by
      have hm := hG.matrix_eq (α := ℂ)
      rw [sq, ← Nat.cast_smul_eq_nsmul ℂ k, ← Nat.cast_smul_eq_nsmul ℂ ℓ,
        ← Nat.cast_smul_eq_nsmul ℂ μ] at hm; exact hm
    have hsumJ : A 0 + A 1 + A 2 = AssociationScheme.allOnes V ℂ := by
      simpa [A, Fin.sum_univ_three] using sum_srgSchemeAdj_eq_allOnes G
    have h2_eq : A 2 = AssociationScheme.allOnes V ℂ - 1 - A 1 := srgSchemeAdj_two_eq_allOnes_sub G
    have h12 : A 1 * A 2 = 0 • A 0 + ((k : ℂ) - (ℓ : ℂ) - 1) • A 1 + ((k : ℂ) - (μ : ℂ)) • A 2 := by
      rw [h2_eq, Matrix.mul_sub, Matrix.mul_sub, show A 1 * AssociationScheme.allOnes V ℂ =
          (k : ℂ) • AssociationScheme.allOnes V ℂ by
          simpa [A, AssociationScheme.allOnes_def] using hG.adjMatrix_mul_allOnes ℂ,
        Matrix.mul_one, h11, ← hsumJ]
      ext; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        A, srgSchemeAdj_zero]; ring
    have h21 : A 2 * A 1 = 0 • A 0 + ((k : ℂ) - (ℓ : ℂ) - 1) • A 1 + ((k : ℂ) - (μ : ℂ)) • A 2 := by
      rw [h2_eq, Matrix.sub_mul, Matrix.sub_mul, show AssociationScheme.allOnes V ℂ * A 1 =
          (k : ℂ) • AssociationScheme.allOnes V ℂ by
          simpa [A, AssociationScheme.allOnes_def] using hG.allOnes_mul_adjMatrix ℂ,
        Matrix.one_mul, h11, ← hsumJ]
      ext; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        A, srgSchemeAdj_zero]; ring
    have h22 : A 2 * A 2 = ((n - k - 1 : ℕ) : ℂ) • A 0 + ((n - (2 * k - ℓ) : ℕ) : ℂ) • A 1 +
        ((n - (2 * k - μ) - 2 : ℕ) : ℂ) • A 2 := by
      have hm := hG.compl.matrix_eq (α := ℂ)
      rw [sq, show Gᶜᶜ.adjMatrix ℂ = G.adjMatrix ℂ by ext; simp [SimpleGraph.adjMatrix_apply],
        ← Nat.cast_smul_eq_nsmul ℂ (n - k - 1), ← Nat.cast_smul_eq_nsmul ℂ (n - (2 * k - μ) - 2),
        ← Nat.cast_smul_eq_nsmul ℂ (n - (2 * k - ℓ))] at hm
      rw [show A 2 = Gᶜ.adjMatrix ℂ from rfl, hm, show A 0 = 1 from rfl,
        show A 1 = G.adjMatrix ℂ from rfl]; abel
    intro i j; fin_cases i <;> fin_cases j
    · exact ⟨![1, 0, 0], by simp [A, Fin.sum_univ_three]⟩
    · exact ⟨![0, 1, 0], by simp [A, Fin.sum_univ_three]⟩
    · exact ⟨![0, 0, 1], by simp [A, Fin.sum_univ_three]⟩
    · exact ⟨![0, 1, 0], by simp [A, Fin.sum_univ_three]⟩
    · exact ⟨![(k : ℂ), (ℓ : ℂ), (μ : ℂ)], by rw [Fin.sum_univ_three]; simpa using h11⟩
    · exact ⟨![0, (k : ℂ) - (ℓ : ℂ) - 1, (k : ℂ) - (μ : ℂ)],
        by rw [Fin.sum_univ_three]; simpa using h12⟩
    · exact ⟨![0, 0, 1], by simp [A, Fin.sum_univ_three]⟩
    · exact ⟨![0, (k : ℂ) - (ℓ : ℂ) - 1, (k : ℂ) - (μ : ℂ)],
        by rw [Fin.sum_univ_three]; simpa using h21⟩
    · exact ⟨![((n - k - 1 : ℕ) : ℂ), ((n - (2 * k - ℓ) : ℕ) : ℂ),
          ((n - (2 * k - μ) - 2 : ℕ) : ℂ)], by rw [Fin.sum_univ_three]; simpa using h22⟩
  exact ⟨⟨hzo, hne, rfl, sum_srgSchemeAdj_eq_allOnes G, fun i ↦ ⟨i, (hsym i).eq⟩, hmul⟩, hsym⟩

/-- The spectral projections `(E_k, E_r, E_s)` form a primitive idempotent basis of the
2-class association scheme `srgSchemeAdj G`. -/
theorem isPrimitiveIdempotentBasis_srgScheme [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ)
    (hμ : 0 < μ) (hkn : k + 1 < n) :
    (isSymmAssociationScheme_srgSchemeAdj hG hμ hkn).1.IsPrimitiveIdempotentBasis (0 : Fin 3)
      (srgSchemeIdempotent G k ℓ μ) := by
  have hA := (isSymmAssociationScheme_srgSchemeAdj hG hμ hkn).1
  have hthree := hG.hasThreeEigenvalues hμ hkn
  let r := SimpleGraph.srgEigPos k ℓ μ; let s := SimpleGraph.srgEigNeg k ℓ μ
  let E := srgSchemeIdempotent G k ℓ μ
  have hn_pos : 0 < n := by omega
  have hrs : r ≠ s := hthree.lt_left.ne'; have hkr : (k : ℝ) ≠ r := hthree.lt_right.ne'
  have hks : (k : ℝ) ≠ s := (hthree.lt_left.trans hthree.lt_right).ne'
  have hAm_eq : (G.adjMatrix ℝ).map Complex.ofReal = srgSchemeAdj G 1 := by
    ext u v; by_cases hadj : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, hadj]
  have hAmem : (G.adjMatrix ℝ).map Complex.ofReal ∈ hA.boseMesnerSubmodule :=
    hAm_eq ▸ hA.apply_mem_boseMesnerSubmodule 1
  have hE0_eq : E 0 = ((Fintype.card V : ℂ)⁻¹) • AssociationScheme.allOnes V ℂ := by
    rw [show E 0 = (G.spectralProj (k : ℝ)).map Complex.ofReal from rfl, hG.spectralProj_k hμ hkn,
      map_ofReal_smul, map_ofReal_allOnes, hG.card, one_div, Complex.ofReal_inv,
      Complex.ofReal_natCast]
  have hlin : ∀ c₁ c₂ c₃ : ℝ,
      (c₁ • (G.adjMatrix ℝ - c₂ • 1 - c₃ • Matrix.of (fun _ _ : V ↦ (1 : ℝ)))).map
        Complex.ofReal ∈ hA.boseMesnerSubmodule := fun c₁ c₂ c₃ ↦ by
    rw [map_ofReal_smul, map_ofReal_sub, map_ofReal_sub, map_ofReal_smul, map_ofReal_one,
      map_ofReal_smul, map_ofReal_allOnes]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.sub_mem _ hAmem
      (Submodule.smul_mem _ _ hA.one_mem_boseMesnerSubmodule))
      (Submodule.smul_mem _ _ hA.allOnes_mem_boseMesnerSubmodule))
  have hE_mem : ∀ j : Fin 3, E j ∈ hA.boseMesnerSubmodule := fun j ↦ by
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [hE0_eq]; exact Submodule.smul_mem _ _ hA.allOnes_mem_boseMesnerSubmodule
    · rw [show E 1 = (G.spectralProj r).map Complex.ofReal from rfl,
        hG.spectralProj_eq hμ hkn (Or.inl ⟨rfl, rfl⟩)]; exact hlin _ _ _
    · rw [show E 2 = (G.spectralProj s).map Complex.ofReal from rfl,
        hG.spectralProj_eq hμ hkn (Or.inr ⟨rfl, rfl⟩)]; exact hlin _ _ _
  have hroots : ((G.adjMatrix ℝ).charpoly).roots.toFinset = {(k : ℝ), r, s} := by
    rw [← G.spectrumMultiset_def]; ext θ
    simp only [Multiset.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨hthree.mem_spectrum_imp θ, fun hθ ↦ by
      rcases hθ with rfl | rfl | rfl <;>
        [exact hthree.mem_θ₀; exact hthree.mem_θ₁; exact hthree.mem_θ₂]⟩
  have hE_sum : ∑ j : Fin 3, E j = 1 := by
    have h := G.sum_spectralProj_eq_one
    rw [hroots, Finset.sum_insert (by simp [hkr, hks]), Finset.sum_insert (by simp [hrs]),
      Finset.sum_singleton] at h
    rw [Fin.sum_univ_three, show E 0 = (G.spectralProj (k : ℝ)).map Complex.ofReal from rfl,
      show E 1 = (G.spectralProj r).map Complex.ofReal from rfl,
      show E 2 = (G.spectralProj s).map Complex.ofReal from rfl, ← map_ofReal_add,
      ← map_ofReal_add, add_assoc, h, map_ofReal_one]
  have hA1_eq : srgSchemeAdj G 1 = (k : ℂ) • E 0 + (r : ℂ) • E 1 + (s : ℂ) • E 2 := by
    have h := G.sum_smul_spectralProj_eq_adjMatrix
    rw [hroots, Finset.sum_insert (by simp [hkr, hks]), Finset.sum_insert (by simp [hrs]),
      Finset.sum_singleton] at h
    have hC := congrArg (fun M : Matrix V V ℝ ↦ M.map Complex.ofReal) h
    rw [map_ofReal_add, map_ofReal_add, map_ofReal_smul, map_ofReal_smul, map_ofReal_smul,
      hAm_eq] at hC; simpa [E, add_assoc] using hC.symm
  have hA2_eq : srgSchemeAdj G 2 = ((n : ℂ) - 1 - (k : ℂ)) • E 0 +
      (-1 - (r : ℂ)) • E 1 + (-1 - (s : ℂ)) • E 2 := by
    have hJ_eq : AssociationScheme.allOnes V ℂ = (n : ℂ) • E 0 := by
      rw [hE0_eq, smul_smul, hG.card, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne'), one_smul]
    rw [srgSchemeAdj_two_eq_allOnes_sub G, hJ_eq, ← hE_sum, Fin.sum_univ_three, hA1_eq]
    ext; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  refine ⟨hE_mem, le_antisymm (Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hE_mem j)
      (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ ?_), fun j h0 ↦ ?_, fun j ↦ ?_, fun j l ↦ ?_,
    hE_sum, hE0_eq⟩
  · have hm : ∀ j : Fin 3, E j ∈ Submodule.span ℂ (Set.range E) :=
      fun j ↦ Submodule.subset_span ⟨j, rfl⟩
    rw [← hi]; rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · rw [srgSchemeAdj_zero, ← hE_sum, Fin.sum_univ_three]
      exact Submodule.add_mem _ (Submodule.add_mem _ (hm 0) (hm 1)) (hm 2)
    · rw [hA1_eq]; exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
        (Submodule.smul_mem _ _ (hm 2))
    · rw [hA2_eq]; exact Submodule.add_mem _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (hm 0)) (Submodule.smul_mem _ _ (hm 1)))
        (Submodule.smul_mem _ _ (hm 2))
  · change E j = 0 at h0; have htr0 : (E j).trace = 0 := by rw [h0, Matrix.trace_zero]
    have htr : ∀ θ : ℝ, ((G.spectralProj θ).map Complex.ofReal).trace =
        (G.eigenvalueMultiplicity θ : ℂ) := fun θ ↦ by
      rw [show ((G.spectralProj θ).map Complex.ofReal).trace = ((G.spectralProj θ).trace : ℂ) by
          simp [Matrix.trace], G.trace_spectralProj_eq_count_roots, G.eigenvalueMultiplicity_def,
        G.spectrumMultiset_def]; norm_cast
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · rw [show E 0 = (G.spectralProj (k : ℝ)).map Complex.ofReal from rfl, htr,
        hG.eigenvalueMultiplicity_k hμ hkn] at htr0; norm_num at htr0
    · rw [show E 1 = (G.spectralProj r).map Complex.ofReal from rfl, htr] at htr0
      exact (Nat.cast_ne_zero.mpr hthree.eigenvalueMultiplicity_θ₁_pos.ne') htr0
    · rw [show E 2 = (G.spectralProj s).map Complex.ofReal from rfl, htr] at htr0
      exact (Nat.cast_ne_zero.mpr hthree.eigenvalueMultiplicity_θ₂_pos.ne') htr0
  · fin_cases j <;>
    · ext u v; simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
        Complex.conj_ofReal, srgSchemeIdempotent_def]
      exact congrArg Complex.ofReal ((G.spectralProj_isSymm _).apply u v)
  · let θof : Fin 3 → ℝ := ![k, r, s]
    have hθ_inj : Function.Injective θof := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [θof] at hab
      all_goals first | decide | exact absurd hab hkr | exact absurd hab hks |
        exact absurd hab hkr.symm | exact absurd hab hrs | exact absurd hab hks.symm |
        exact absurd hab hrs.symm
    change E j * E l = if j = l then E j else 0
    rw [show E j = (G.spectralProj (θof j)).map Complex.ofReal by fin_cases j <;> rfl,
      show E l = (G.spectralProj (θof l)).map Complex.ofReal by fin_cases l <;> rfl,
      ← map_ofReal_mul]
    by_cases hjl : j = l
    · subst hjl; simp [G.spectralProj_mul_self]
    · simp only [hjl, ↓reduceIte, G.spectralProj_mul_spectralProj_of_ne (hθ_inj.ne hjl)]; ext; simp

/-- Valencies of the 2-class strongly regular graph association scheme `srgSchemeAdj G`. -/
theorem valency_srgSchemeAdj [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    AssociationScheme.valency (srgSchemeAdj G) 0 = 1 ∧
      AssociationScheme.valency (srgSchemeAdj G) 1 = k ∧
      AssociationScheme.valency (srgSchemeAdj G) 2 = n - k - 1 := by
  have hA := (isSymmAssociationScheme_srgSchemeAdj hG hμ hkn).1
  obtain ⟨u⟩ := (hG.connected hμ hkn).nonempty; refine ⟨hA.valency_i₀, ?_, ?_⟩
  · rw [← hA.card_row_eq_valency 1 u, ← hG.regular u, ← G.card_neighborFinset_eq_degree]
    congr 1; ext y; by_cases hadj : G.Adj u y <;> simp [SimpleGraph.adjMatrix_apply, hadj]
  · rw [← hA.card_row_eq_valency 2 u, ← hG.compl.regular u, ← Gᶜ.card_neighborFinset_eq_degree]
    congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, srgSchemeAdj_two,
      SimpleGraph.adjMatrix_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not,
      Gᶜ.mem_neighborFinset]

/-- Primitive idempotent multiplicities of `srgSchemeIdempotent`. -/
theorem multiplicity_srgSchemeIdempotent [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    AssociationScheme.multiplicity (srgSchemeIdempotent G k ℓ μ 0) = 1 ∧
      AssociationScheme.multiplicity (srgSchemeIdempotent G k ℓ μ 1) =
        G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) ∧
      AssociationScheme.multiplicity (srgSchemeIdempotent G k ℓ μ 2) =
        G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) := by
  have hE := isPrimitiveIdempotentBasis_srgScheme hG hμ hkn
  have htr : ∀ θ : ℝ, ((G.spectralProj θ).map Complex.ofReal).trace =
      (G.eigenvalueMultiplicity θ : ℂ) := fun θ ↦ by
    rw [show ((G.spectralProj θ).map Complex.ofReal).trace = ((G.spectralProj θ).trace : ℂ) by
        simp [Matrix.trace], G.trace_spectralProj_eq_count_roots, G.eigenvalueMultiplicity_def,
      G.spectrumMultiset_def]; norm_cast
  exact ⟨hE.multiplicity_j₀,
    Nat.cast_injective (by rw [← hE.trace_eq_multiplicity 1, srgSchemeIdempotent_one, htr]),
    Nat.cast_injective (by rw [← hE.trace_eq_multiplicity 2, srgSchemeIdempotent_two, htr])⟩

/-- First eigenmatrix `P` of the 2-class strongly regular graph association scheme. -/
theorem firstEigenmatrix_srgScheme [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    let P := AssociationScheme.firstEigenmatrix (srgSchemeAdj G) (srgSchemeIdempotent G k ℓ μ)
    P 0 0 = 1 ∧ P 0 1 = (k : ℂ) ∧ P 0 2 = ((n - k - 1 : ℕ) : ℂ) ∧
    P 1 0 = 1 ∧ P 1 1 = (SimpleGraph.srgEigPos k ℓ μ : ℂ) ∧
      P 1 2 = (-(SimpleGraph.srgEigPos k ℓ μ) - 1 : ℂ) ∧
    P 2 0 = 1 ∧ P 2 1 = (SimpleGraph.srgEigNeg k ℓ μ : ℂ) ∧
      P 2 2 = (-(SimpleGraph.srgEigNeg k ℓ μ) - 1 : ℂ) := by
  have hE := isPrimitiveIdempotentBasis_srgScheme hG hμ hkn
  let E := srgSchemeIdempotent G k ℓ μ
  have hP_of : ∀ (j i : Fin 3) (c : ℂ), srgSchemeAdj G i * E j = c • E j →
      AssociationScheme.firstEigenmatrix (srgSchemeAdj G) E j i = c := fun j i c hc ↦
    sub_eq_zero.mp ((smul_eq_zero.mp (by
      rw [sub_smul, sub_eq_zero]; exact (hE.adj_mul_idempotent i j).symm.trans hc)).resolve_right
      (hE.ne_zero j))
  have hA1 : ∀ θ : ℝ, srgSchemeAdj G 1 * (G.spectralProj θ).map Complex.ofReal =
      (θ : ℂ) • (G.spectralProj θ).map Complex.ofReal := fun θ ↦ by
    have hAm : srgSchemeAdj G 1 = (G.adjMatrix ℝ).map Complex.ofReal := by
      ext u v; by_cases hadj : G.Adj u v <;> simp [SimpleGraph.adjMatrix_apply, hadj]
    rw [hAm, ← map_ofReal_mul, G.adjMatrix_mul_spectralProj, map_ofReal_smul]
  have hJ_E0 : AssociationScheme.allOnes V ℂ * E 0 = (n : ℂ) • E 0 := by
    rw [show E 0 = ((Fintype.card V : ℂ)⁻¹) • AssociationScheme.allOnes V ℂ from hE.apply_j₀,
      Matrix.mul_smul, show AssociationScheme.allOnes V ℂ * AssociationScheme.allOnes V ℂ =
        (Fintype.card V : ℂ) • AssociationScheme.allOnes V ℂ by ext; simp [Matrix.mul_apply],
      hG.card, smul_smul, smul_smul, mul_comm,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), one_smul]
  have hJ_Ej : ∀ j : Fin 3, j ≠ 0 → AssociationScheme.allOnes V ℂ * E j = 0 := fun j hj ↦ by
    rw [show AssociationScheme.allOnes V ℂ = (Fintype.card V : ℂ) • E 0 by
      rw [show E 0 = ((Fintype.card V : ℂ)⁻¹) • AssociationScheme.allOnes V ℂ from hE.apply_j₀,
        smul_smul, hG.card, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega : n ≠ 0)), one_smul],
      Matrix.smul_mul, hE.mul_eq_zero hj.symm, smul_zero]
  have hA2 := srgSchemeAdj_two_eq_allOnes_sub G
  have hnk : ((n - k - 1 : ℕ) : ℂ) = (n : ℂ) - 1 - (k : ℂ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n), Nat.cast_one]; ring
  refine ⟨hE.firstEigenmatrix_i₀ 0, hP_of 0 1 _ (hA1 _), hP_of 0 2 _ ?_,
    hE.firstEigenmatrix_i₀ 1, hP_of 1 1 _ (hA1 _), hP_of 1 2 _ ?_,
    hE.firstEigenmatrix_i₀ 2, hP_of 2 1 _ (hA1 _), hP_of 2 2 _ ?_⟩
  · rw [hA2, Matrix.sub_mul, Matrix.sub_mul, hJ_E0, Matrix.one_mul,
      show E 0 = (G.spectralProj (k : ℝ)).map Complex.ofReal from rfl, hA1, hnk,
      Complex.ofReal_natCast]
    ext; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [hA2, Matrix.sub_mul, Matrix.sub_mul, hJ_Ej 1 (by decide), zero_sub, Matrix.one_mul,
      show E 1 = (G.spectralProj (SimpleGraph.srgEigPos k ℓ μ)).map Complex.ofReal from rfl, hA1]
    ext; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring
  · rw [hA2, Matrix.sub_mul, Matrix.sub_mul, hJ_Ej 2 (by decide), zero_sub, Matrix.one_mul,
      show E 2 = (G.spectralProj (SimpleGraph.srgEigNeg k ℓ μ)).map Complex.ofReal from rfl, hA1]
    ext; simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- Real-entry reciprocity formula for the second eigenmatrix `Q` of `srgSchemeAdj G`. -/
theorem secondEigenmatrix_srgScheme_re [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) (i j : Fin 3) :
    (AssociationScheme.valency (srgSchemeAdj G) i : ℝ) *
        (AssociationScheme.secondEigenmatrix (srgSchemeAdj G)
          (srgSchemeIdempotent G k ℓ μ) i j).re =
      (AssociationScheme.firstEigenmatrix (srgSchemeAdj G)
          (srgSchemeIdempotent G k ℓ μ) j i).re *
        (AssociationScheme.multiplicity (srgSchemeIdempotent G k ℓ μ j) : ℝ) := by
  have hrec := congrArg Complex.re
    ((isPrimitiveIdempotentBasis_srgScheme hG hμ hkn).reciprocity i j)
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, mul_zero] at hrec; linarith

/-- Explicit values of the real parts of `secondEigenmatrix` on `srgSchemeAdj G`. -/
theorem secondEigenmatrix_srgScheme_eval [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    let Q := AssociationScheme.secondEigenmatrix (srgSchemeAdj G) (srgSchemeIdempotent G k ℓ μ)
    let f : ℝ := G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ)
    let g : ℝ := G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ)
    (Q 1 2).re = SimpleGraph.srgEigNeg k ℓ μ * g / (k : ℝ) ∧
      (Q 2 1).re = (-(SimpleGraph.srgEigPos k ℓ μ) - 1) * f / ((n : ℝ) - (k : ℝ) - 1) := by
  obtain ⟨_, hk1, hk2⟩ := valency_srgSchemeAdj hG hμ hkn
  obtain ⟨_, hm1, hm2⟩ := multiplicity_srgSchemeIdempotent hG hμ hkn
  obtain ⟨_, _, _, _, _, hP12, _, hP21, _⟩ := firstEigenmatrix_srgScheme hG hμ hkn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hG.k_pos hμ hkn)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
    linarith
  refine ⟨?_, ?_⟩
  · have h := secondEigenmatrix_srgScheme_re hG hμ hkn 1 2
    rw [hk1, hm2, hP21, Complex.ofReal_re] at h; exact (eq_div_iff hk_pos.ne').mpr (by linarith)
  · have h := secondEigenmatrix_srgScheme_re hG hμ hkn 2 1
    rw [hk2, hm1, hP12, Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_one] at h
    simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re, Complex.one_re] at h
    exact (eq_div_iff hnk_pos.ne').mpr (by linarith)

/-- **Complement eigenvalues of a strongly regular graph**: for a non-edgeless, non-complete
strongly regular graph `G` (`1 ≤ k`, `k + 1 < n`), `Gᶜ` is regular of degree `n - k - 1` and its
least eigenvalue is `-srgEigPos k ℓ μ - 1 = -lam₂(G) - 1`. -/
theorem srg_compl_eigenvalues [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k)
    (hkn : k + 1 < n) :
    have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; omega)
    Gᶜ.IsRegularOfDegree (n - k - 1) ∧
      (Gᶜ.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ =
        -SimpleGraph.srgEigPos k ℓ μ - 1 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; omega)
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hG.card]; omega)
  refine ⟨hG.compl.regular, ?_⟩
  rw [compl_eigenvalues₀_last_eq_of_regular G hG.regular]
  by_cases hμ0 : μ = 0
  · obtain ⟨_, hr_eq, _, hlam₂, _⟩ := srg_mu_zero_spec hG hk hkn hμ0
    have h1 : (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩ =
      (k : ℝ) := hlam₂; rw [h1, hr_eq]
  · have hμ : 0 < μ := Nat.pos_of_ne_zero hμ0
    rw [show (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) =
      ⟨1, by have := hG.k_pos hμ hkn; have := hG.card; omega⟩ from rfl,
      srg_eigenvalues₀_one hG hμ hkn]

/-- Algebraic complement eigenvalue formula: the SRG parameter formulas for `Gᶜ` give
`srgEigNeg (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) = -srgEigPos k ℓ μ - 1` and
`srgEigPos (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) = -srgEigNeg k ℓ μ - 1`. -/
theorem srgEigNeg_compl_eq (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    SimpleGraph.srgEigNeg (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) =
        -SimpleGraph.srgEigPos k ℓ μ - 1 ∧
      SimpleGraph.srgEigPos (n - k - 1) (n - (2 * k - μ) - 2) (n - (2 * k - ℓ)) =
        -SimpleGraph.srgEigNeg k ℓ μ - 1 := by
  classical
  have hk_pos := hG.k_pos hμ hkn; have hlk := hG.add_one_lt_k hμ hkn; have hμk := hG.μ_le_k hkn
  obtain ⟨u₀, v₀, hu₀v₀, hnu₀v₀⟩ : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra h; push Not at h; exact hG.ne_top hkn (by ext a b; exact ⟨fun hab ↦ hab.ne, h a b⟩)
  have h2kμ : 2 * k - μ + 2 ≤ n := by
    have hdisj : Disjoint ({u₀, v₀} : Finset V) (G.neighborFinset u₀ ∪ G.neighborFinset v₀) := by
      rw [Finset.disjoint_left]; intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union,
        G.mem_neighborFinset] at hw ⊢
      rcases hw with rfl | rfl
      · rintro (h | h); exacts [G.ne_of_adj h rfl, hnu₀v₀ h.symm]
      · rintro (h | h); exacts [hnu₀v₀ h, G.ne_of_adj h rfl]
    have hle := Finset.card_le_univ ({u₀, v₀} ∪ (G.neighborFinset u₀ ∪ G.neighborFinset v₀))
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hu₀v₀,
      hG.card_neighborFinset_union_of_not_adj hu₀v₀ hnu₀v₀, hG.card] at hle; omega
  have h2kℓ : 2 * k - ℓ ≤ n := by
    obtain ⟨u₁⟩ := (hG.connected hμ hkn).nonempty
    obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp
      (by rw [G.card_neighborFinset_eq_degree, hG.regular u₁]; exact hk_pos)
    have hle := (G.neighborFinset u₁ ∪ G.neighborFinset v₁).card_le_univ
    rwa [hG.card_neighborFinset_union_of_adj ((G.mem_neighborFinset u₁ v₁).mp hv₁), hG.card] at hle
  have hℓ' : ((n - (2 * k - μ) - 2 : ℕ) : ℝ) = (n : ℝ) - (2 * (k : ℝ) - (μ : ℝ)) - 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hμ' : ((n - (2 * k - ℓ) : ℕ) : ℝ) = (n : ℝ) - (2 * (k : ℝ) - (ℓ : ℝ)) := by
    rw [Nat.cast_sub h2kℓ, Nat.cast_sub (by omega)]; push_cast; ring
  rw [SimpleGraph.srgEigNeg_def, SimpleGraph.srgEigPos_def, SimpleGraph.srgEigPos_def,
    SimpleGraph.srgEigNeg_def, show SimpleGraph.srgDiscriminant (n - k - 1) (n - (2 * k - μ) - 2)
      (n - (2 * k - ℓ)) = SimpleGraph.srgDiscriminant k ℓ μ by
      rw [SimpleGraph.srgDiscriminant_def, SimpleGraph.srgDiscriminant_def, hℓ', hμ',
        show ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 1 by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring]; ring,
    hℓ', hμ']
  constructor <;> ring

end SRGSpectrumAndScheme

/-! ### 2. Delsarte's Clique Bound, SRG Identity, and Clique–Coclique Derivation -/

section DelsarteAndSRG

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n k ℓ μ : ℕ}

/-- **Delsarte's clique bound** on subsets: every clique `C` in a strongly regular graph `G`
(`0 < μ`, `k + 1 < n`) satisfies `|C| ≤ 1 - k / srgEigNeg k ℓ μ`. -/
theorem delsarte_clique_ncard_le_of_isSRGWith (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) {C : Set V} (hC : G.IsClique C) :
    (C.ncard : ℝ) ≤ 1 - (k : ℝ) / SimpleGraph.srgEigNeg k ℓ μ := by
  classical
  have hE := isPrimitiveIdempotentBasis_srgScheme hG hμ hkn
  obtain ⟨_, _, hm2⟩ := multiplicity_srgSchemeIdempotent hG hμ hkn
  obtain ⟨hQ12, _⟩ := secondEigenmatrix_srgScheme_eval hG hμ hkn
  have hs_lt := srgEigNeg_lt_zero hG (hG.k_pos hμ hkn) hkn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hG.k_pos hμ hkn)
  have hm2_pos : (0 : ℝ) < (G.eigenvalueMultiplicity (SimpleGraph.srgEigNeg k ℓ μ) : ℝ) :=
    Nat.cast_pos.mpr (hG.hasThreeEigenvalues hμ hkn).eigenvalueMultiplicity_θ₂_pos
  have hQ_neg : (AssociationScheme.secondEigenmatrix (srgSchemeAdj G)
      (srgSchemeIdempotent G k ℓ μ) 1 2).re < 0 := by
    rw [hQ12]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hs_lt hm2_pos) hk_pos
  have hb := hE.ncard_le_one_sub_div_of_constant_rel (k := 1) (by decide) (Y := C)
    (fun x hx y hy hxy ↦ by simp [SimpleGraph.adjMatrix_apply, hC hx hy hxy]) (j := 2) hQ_neg
  rw [hm2, hQ12] at hb; refine hb.trans_eq ?_; field_simp [hm2_pos.ne', hk_pos.ne', hs_lt.ne]

/-- **Delsarte's clique bound** (Delsarte 1973): for any non-edgeless, non-complete strongly
regular graph `G` (`1 ≤ k`, `k + 1 < n`), `ω(G) ≤ 1 - k / lamN`. -/
theorem delsarte_cliqueNum_le_of_isSRGWith [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k)
    (hkn : k + 1 < n) :
    have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; omega)
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (G.cliqueNum : ℝ) ≤ 1 - (k : ℝ) / SimpleGraph.srgEigNeg k ℓ μ ∧
      (G.cliqueNum : ℝ) ≤ 1 - (k : ℝ) / lamN := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; omega)
  obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
  by_cases hμ0 : μ = 0
  · obtain ⟨_, _, hs_eq, _, hlamN⟩ := srg_mu_zero_spec hG hk hkn hμ0
    have hcard_le : (S.card : ℝ) ≤ (k : ℝ) + 1 := by
      rcases S.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
      · simp only [Finset.card_empty, CharP.cast_eq_zero]; positivity
      · have hle := Finset.card_le_card (show S.erase v ⊆ G.neighborFinset v from fun w hw ↦ by
          rw [Finset.mem_erase] at hw
          exact (G.mem_neighborFinset v w).mpr (hS.isClique hv hw.2 hw.1.symm))
        rw [Finset.card_erase_of_mem hv, G.card_neighborFinset_eq_degree, hG.regular v] at hle
        have := Finset.card_pos.mpr ⟨v, hv⟩; exact_mod_cast (by omega : S.card ≤ k + 1)
    rw [hS.card_eq] at hcard_le
    have hval : 1 - (k : ℝ) / (-1 : ℝ) = (k : ℝ) + 1 := by ring
    exact ⟨by rw [hs_eq, hval]; exact hcard_le, by simpa [hlamN, hval] using hcard_le⟩
  · have hμ : 0 < μ := Nat.pos_of_ne_zero hμ0
    have hb := delsarte_clique_ncard_le_of_isSRGWith hG hμ hkn hS.isClique
    rw [Set.ncard_coe_finset, hS.card_eq] at hb
    exact ⟨hb, by simpa [srg_eigenvalues₀_last hG hμ hkn] using hb⟩

/-- **Delsarte's clique bound for all non-edgeless strongly regular graphs** (`1 ≤ k`, covering
`G = ⊤`, disconnected `μ = 0`, and primitive `0 < μ`): `ω(G) ≤ 1 - k / lamN`. -/
theorem delsarte_cliqueNum_le_of_isSRGWith_pos [DecidableEq V] [Nonempty V]
    (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    (G.cliqueNum : ℝ) ≤ 1 - (k : ℝ) / lamN := by
  obtain ⟨_, hreg_c⟩ := compl_isRegularOfDegree_of_regular hG.regular
  have hk1_le : k + 1 ≤ n := by rw [← hG.card]; omega
  rcases hk1_le.lt_or_eq with hlt | heq
  · exact (delsarte_cliqueNum_le_of_isSRGWith hG hk hlt).2
  · have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hG.card]; omega)
    rw [show Fintype.card V - 1 - k = 0 by rw [hG.card]; omega] at hreg_c
    intro hA lamN; have hlamN : lamN = -1 := eigenvalues₀_last_of_compl_zero hreg_c
    obtain ⟨S, hS⟩ := G.exists_isNClique_cliqueNum
    simpa [hlamN, show (n : ℝ) = (k : ℝ) + 1 by exact_mod_cast heq.symm,
      show 1 - (k : ℝ) / (-1 : ℝ) = (k : ℝ) + 1 by ring] using
      (show (G.cliqueNum : ℝ) ≤ (n : ℝ) by
        rw [← hS.card_eq, ← hG.card]; exact_mod_cast S.card_le_univ)

/-- Delsarte's bound on independent sets via the complement graph / relation `2`:
for any non-edgeless, non-complete strongly regular graph (`1 ≤ k`, `k + 1 < n`),
`α(G) ≤ 1 + (n - k - 1) / (srgEigPos k ℓ μ + 1)`. -/
theorem srg_indepNum_le_compl_delsarte (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k)
    (hkn : k + 1 < n) :
    (G.indepNum : ℝ) ≤ 1 + ((n : ℝ) - (k : ℝ) - 1) / (SimpleGraph.srgEigPos k ℓ μ + 1) := by
  classical
  by_cases hμ0 : μ = 0
  · have : Nonempty V := Fintype.card_pos_iff.mp (by rw [hG.card]; omega)
    obtain ⟨_, hr_eq, _, _, hlamN⟩ := srg_mu_zero_spec hG hk hkn hμ0
    have hhoff := G.indepNum_le_hoffman_ratio hG.regular hk
    dsimp only at hhoff; rw [hlamN, hG.card] at hhoff
    refine hhoff.trans_eq ?_; rw [hr_eq]; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]; ring
  · have hμ : 0 < μ := Nat.pos_of_ne_zero hμ0
    have hE := isPrimitiveIdempotentBasis_srgScheme hG hμ hkn
    obtain ⟨_, hm1, _⟩ := multiplicity_srgSchemeIdempotent hG hμ hkn
    obtain ⟨_, hQ21⟩ := secondEigenmatrix_srgScheme_eval hG hμ hkn
    have hr_nn := srgEigPos_nonneg hG hk hkn
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) - 1 := by
      have : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hm1_pos : (0 : ℝ) < (G.eigenvalueMultiplicity (SimpleGraph.srgEigPos k ℓ μ) : ℝ) :=
      Nat.cast_pos.mpr (hG.hasThreeEigenvalues hμ hkn).eigenvalueMultiplicity_θ₁_pos
    have hQ_neg : (AssociationScheme.secondEigenmatrix (srgSchemeAdj G)
        (srgSchemeIdempotent G k ℓ μ) 2 1).re < 0 := by
      rw [hQ21]; exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hm1_pos) hnk_pos
    obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
    have hb := hE.ncard_le_one_sub_div_of_constant_rel (k := 2) (by decide) (Y := (S : Set V))
      (fun x hx y hy hxy ↦ by simp [SimpleGraph.adjMatrix_apply, hxy, hS.isIndepSet hx hy hxy])
      (j := 1) hQ_neg
    rw [Set.ncard_coe_finset, hS.card_eq, hm1, hQ21] at hb; refine hb.trans_eq ?_
    field_simp [hm1_pos.ne', hnk_pos.ne', (by linarith : -SimpleGraph.srgEigPos k ℓ μ - 1 ≠ 0),
      (by linarith : SimpleGraph.srgEigPos k ℓ μ + 1 ≠ 0)]; ring

/-- **Strongly regular graph eigenvalue identity**: for `1 ≤ k` and `k + 1 < n`,
`(k - r) * (k - s) = (k + r * s) * n` (and `= μ * n`). -/
theorem srg_eigenvalue_identity (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k) (hkn : k + 1 < n) :
    let r := SimpleGraph.srgEigPos k ℓ μ
    let s := SimpleGraph.srgEigNeg k ℓ μ
    ((k : ℝ) - r) * ((k : ℝ) - s) = ((k : ℝ) + r * s) * (n : ℝ) ∧
      ((k : ℝ) - r) * ((k : ℝ) - s) = (μ : ℝ) * (n : ℝ) := by
  classical
  by_cases hμ0 : μ = 0
  · obtain ⟨_, hr_eq, hs_eq, _, _⟩ := srg_mu_zero_spec hG hk hkn hμ0
    rw [hr_eq, hs_eq, hμ0]; simp [sub_self, zero_mul]
  · have hμ : 0 < μ := Nat.pos_of_ne_zero hμ0
    let r := SimpleGraph.srgEigPos k ℓ μ; let s := SimpleGraph.srgEigNeg k ℓ μ
    have hmul := SimpleGraph.srgEigPos_mul_srgEigNeg (hG.srgDiscriminant_pos hμ hkn).le
    have hprod : ((k : ℝ) - r) * ((k : ℝ) - s) = (μ : ℝ) * (n : ℝ) := by
      calc ((k : ℝ) - r) * ((k : ℝ) - s)
          = (k : ℝ) ^ 2 - (r + s) * (k : ℝ) + r * s := by ring
        _ = (k : ℝ) * ((k : ℝ) - (ℓ : ℝ) - 1) + (μ : ℝ) * ((k : ℝ) + 1) := by
            rw [SimpleGraph.srgEigPos_add_srgEigNeg k ℓ μ, hmul]; ring
        _ = (μ : ℝ) * (n : ℝ) := by rw [hG.param_eq_real hμ hkn]; ring
    exact ⟨hprod.trans (by rw [show (k : ℝ) + r * s = (μ : ℝ) by rw [hmul]; ring]), hprod⟩

/-- **Unconditional strongly regular graph eigenvalue identity**: for every nontrivial strongly
regular graph `G` (covering `k = 0`, `G = ⊤`, `μ = 0`, and `0 < μ`),
`(k - λ₂) * (k - λₙ) = (k + λ₂ * λₙ) * n`. -/
theorem srg_eigenvalue_identity_all [DecidableEq V] [Nontrivial V] (hG : G.IsSRGWith n k ℓ μ) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₂ := hA.eigenvalues₀ ⟨1, Fintype.one_lt_card⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    ((k : ℝ) - lam₂) * ((k : ℝ) - lamN) = ((k : ℝ) + lam₂ * lamN) * (n : ℝ) := by
  intro hA lam₂ lamN
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [lam₂, lamN, zero_deg_eigenvalues₀ hG.regular]
  · obtain ⟨_, hreg_c⟩ := compl_isRegularOfDegree_of_regular hG.regular
    have hk1_le : k + 1 ≤ n := by rw [← hG.card]; omega
    rcases hk1_le.lt_or_eq with hkn | heq
    · by_cases hμ0 : μ = 0
      · obtain ⟨_, _, _, hlam₂, hlamN⟩ := srg_mu_zero_spec hG hk hkn hμ0
        rw [show lam₂ = (k : ℝ) by simpa [lam₂, Fin.ext_iff] using hlam₂,
          show lamN = -1 from hlamN]; simp
      · have hμ : 0 < μ := Nat.pos_of_ne_zero hμ0
        rw [show lam₂ = SimpleGraph.srgEigPos k ℓ μ by
              simpa [lam₂, Fin.ext_iff] using srg_eigenvalues₀_one hG hμ hkn,
          show lamN = SimpleGraph.srgEigNeg k ℓ μ from srg_eigenvalues₀_last hG hμ hkn]
        exact (srg_eigenvalue_identity hG hk hkn).1
    · rw [show Fintype.card V - 1 - k = 0 by rw [hG.card]; omega] at hreg_c
      have hc := compl_eigenvalues₀_last_eq_of_regular G hG.regular
      rw [zero_deg_eigenvalues₀ hreg_c] at hc
      rw [show lam₂ = -1 by linarith, show lamN = -1 from eigenvalues₀_last_of_compl_zero hreg_c,
        show (n : ℝ) = (k : ℝ) + 1 by exact_mod_cast heq.symm]; ring

/-- Algebraic equivalence between Delsarte's complement bound and Hoffman's ratio bound on a
strongly regular graph (`1 ≤ k`, `k + 1 < n`):
`1 + (n - k - 1) / (r + 1) = -n * s / (k - s) = n / (1 - k / s)`. -/
theorem srg_delsarte_compl_eq_hoffman (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k)
    (hkn : k + 1 < n) :
    let r := SimpleGraph.srgEigPos k ℓ μ
    let s := SimpleGraph.srgEigNeg k ℓ μ
    1 + ((n : ℝ) - (k : ℝ) - 1) / (r + 1) = -(n : ℝ) * s / ((k : ℝ) - s) ∧
      -(n : ℝ) * s / ((k : ℝ) - s) = (n : ℝ) / (1 - (k : ℝ) / s) := by
  have hr_nn := srgEigPos_nonneg hG hk hkn; have hs_lt := srgEigNeg_lt_zero hG hk hkn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1ks_ne : 1 - (k : ℝ) / SimpleGraph.srgEigNeg k ℓ μ ≠ 0 :=
    ne_of_gt (by have := div_neg_of_pos_of_neg hk_pos hs_lt; linarith)
  obtain ⟨hid, _⟩ := srg_eigenvalue_identity hG hk hkn
  refine ⟨?_, ?_⟩
  · rw [eq_div_iff (by linarith : (k : ℝ) - SimpleGraph.srgEigNeg k ℓ μ ≠ 0)]
    field_simp [(by linarith : SimpleGraph.srgEigPos k ℓ μ + 1 ≠ 0)]; linear_combination -hid
  · rw [eq_div_iff h1ks_ne]
    field_simp [hs_lt.ne, (by linarith : (k : ℝ) - SimpleGraph.srgEigNeg k ℓ μ ≠ 0)]; ring

/-- Deducing Hoffman's ratio bound on a strongly regular graph via Delsarte's complement bound and
the SRG eigenvalue identity (`1 ≤ k`, `k + 1 < n`). -/
theorem srg_indepNum_le_hoffman_via_delsarte (hG : G.IsSRGWith n k ℓ μ) (hk : 1 ≤ k)
    (hkn : k + 1 < n) :
    (G.indepNum : ℝ) ≤
      -(n : ℝ) * SimpleGraph.srgEigNeg k ℓ μ / ((k : ℝ) - SimpleGraph.srgEigNeg k ℓ μ) :=
  (srg_indepNum_le_compl_delsarte hG hk hkn).trans_eq
    (srg_delsarte_compl_eq_hoffman hG hk hkn).1

/-- Primal LP feasibility for Delsarte's bound on `M`-codes in an association scheme:
`a i₀ = 1`, `a ≥ 0`, `a` vanishes outside `{i₀} ∪ M`, and `(a Q)_j ≥ 0`. -/
def IsPrimalSchemeLP {X I J : Type*} [Fintype X] [Fintype I]
    (i₀ : I) (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (M : Set I) (a : I → ℝ) : Prop :=
  a i₀ = 1 ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, i ≠ i₀ → i ∉ M → a i = 0) ∧
    ∀ j, 0 ≤ (∑ i, (a i : ℂ) * AssociationScheme.secondEigenmatrix A E i j).re

/-- Definitional unfolding of `IsPrimalSchemeLP`. -/
theorem isPrimalSchemeLP_def {X I J : Type*} [Fintype X] [Fintype I]
    (i₀ : I) (A : I → Matrix X X ℂ) (E : J → Matrix X X ℂ) (M : Set I) (a : I → ℝ) :
    IsPrimalSchemeLP i₀ A E M a =
      (a i₀ = 1 ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, i ≠ i₀ → i ∉ M → a i = 0) ∧
        ∀ j, 0 ≤ (∑ i, (a i : ℂ) * AssociationScheme.secondEigenmatrix A E i j).re) := rfl

/-- Unfolding characterization of `IsPrimalSchemeLP`. -/
@[simp, grind =]
theorem isPrimalSchemeLP_iff {X I J : Type*} [Fintype X] [Fintype I]
    {i₀ : I} {A : I → Matrix X X ℂ} {E : J → Matrix X X ℂ} {M : Set I} {a : I → ℝ} :
    IsPrimalSchemeLP i₀ A E M a ↔
      a i₀ = 1 ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, i ≠ i₀ → i ∉ M → a i = 0) ∧
        ∀ j, 0 ≤ (∑ i, (a i : ℂ) * AssociationScheme.secondEigenmatrix A E i j).re := Iff.rfl

/-- Every nonempty `M`-code's inner distribution is primal-LP feasible. -/
theorem isPrimalSchemeLP_innerDist {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ} {hA : IsAssociationScheme i₀ A}
    {j₀ : J} {E : J → Matrix X X ℂ} (hE : hA.IsPrimitiveIdempotentBasis j₀ E)
    {M : Set I} {C : Set X} (hC : AssociationScheme.IsSchemeCode i₀ A M C) :
    IsPrimalSchemeLP i₀ A E M (AssociationScheme.innerDist A C) :=
  ⟨hA.innerDist_i₀ hC.1, AssociationScheme.innerDist_nonneg A C,
    fun _ hi₀ hiM ↦ hC.innerDist_eq_zero hi₀ hiM, fun j ↦ by
      simpa [AssociationScheme.macWilliamsTransform_def] using
        hE.re_macWilliamsTransform_nonneg C j⟩

/-- **Delsarte's LP clique–coclique product theorem**: in any symmetric association scheme, if
`a` and `b` are primal LP feasible for complementary relation sets `M` and `I \ ({i₀} ∪ M)`, then
`(∑ i, a i) * (∑ i, b i) ≤ |X|`. -/
theorem symm_scheme_primal_lp_product_le {X I J : Type*} [Fintype X] [DecidableEq X] [Fintype I]
    [Fintype J] [DecidableEq J] {i₀ : I} {A : I → Matrix X X ℂ}
    (hsym : IsSymmAssociationScheme i₀ A) {j₀ : J} {E : J → Matrix X X ℂ}
    (hE : hsym.1.IsPrimitiveIdempotentBasis j₀ E) {M : Set I} {a b : I → ℝ}
    (ha : IsPrimalSchemeLP i₀ A E M a)
    (hb : IsPrimalSchemeLP i₀ A E {i : I | i ≠ i₀ ∧ i ∉ M} b) :
    (∑ i, a i) * (∑ i, b i) ≤ (Fintype.card X : ℝ) := by
  classical
  have hA := hsym.1; let Q := AssociationScheme.secondEigenmatrix A E
  let aQ : J → ℂ := fun j ↦ ∑ i, (a i : ℂ) * Q i j; let bQ : J → ℂ := fun j ↦ ∑ i, (b i : ℂ) * Q i j
  let m : J → ℂ := fun j ↦ (AssociationScheme.multiplicity (E j) : ℂ)
  have him_Q := hE.im_secondEigenmatrix_eq_zero_of_isSymm hsym
  have hreal_vec : ∀ (c : I → ℝ) (j : J),
      ∑ i, (c i : ℂ) * Q i j = ((∑ i, (c i : ℂ) * Q i j).re : ℂ) := fun c j ↦ Complex.ext rfl (by
    rw [Complex.im_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        mul_eq_zero]; exact Or.inr (him_Q i j))
  have hsum_C : ∑ j, (m j)⁻¹ * aQ j * star (bQ j) = (Fintype.card X : ℂ) := by
    simp_rw [show ∀ j : J, (m j)⁻¹ * aQ j * star (bQ j) =
        ∑ i, ∑ r, (a i : ℂ) * (b r : ℂ) * ((m j)⁻¹ * Q i j * star (Q r j)) from fun j ↦ by
      simp only [aQ, bQ, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum,
        Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring]
    rw [Finset.sum_comm, show ∑ i, ∑ j, ∑ r, (a i : ℂ) * (b r : ℂ) *
        ((m j)⁻¹ * Q i j * star (Q r j)) =
        ∑ i, ∑ r, (a i : ℂ) * (b r : ℂ) * ∑ j, (m j)⁻¹ * Q i j * star (Q r j) from
      Finset.sum_congr rfl fun i _ ↦ by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦
        (Finset.mul_sum _ _ _).symm]
    simp_rw [Q, m, hE.secondEigenmatrix_orthogonality]
    simp_rw [show ∀ i, ∑ r, (a i : ℂ) * (b r : ℂ) * (if i = r then (Fintype.card X : ℂ) *
        ((AssociationScheme.valency A i : ℂ)⁻¹) else 0) = (a i : ℂ) * (b i : ℂ) *
        ((Fintype.card X : ℂ) * ((AssociationScheme.valency A i : ℂ)⁻¹)) from fun i ↦ by
      rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Ne.symm hr]) (by simp)]; simp]
    rw [Finset.sum_eq_single i₀]
    · rw [ha.1, hb.1, hA.valency_i₀]; simp
    · intro i _ hi₀; by_cases hiM : i ∈ M
      · rw [hb.2.2.1 i hi₀ (fun h ↦ h.2 hiM)]; simp
      · rw [ha.2.2.1 i hi₀ hiM]; simp
    · simp
  simp_rw [show ∀ j, (m j)⁻¹ * aQ j * star (bQ j) =
      ((((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) * (aQ j).re * (bQ j).re : ℝ) : ℂ) from
      fun j ↦ by dsimp only [m, aQ, bQ]; rw [hreal_vec a j, hreal_vec b j]; simp,
    ← Complex.ofReal_sum] at hsum_C
  have hreal : ∑ j, ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) * (aQ j).re * (bQ j).re =
      (Fintype.card X : ℝ) := by exact_mod_cast hsum_C
  have hle := Finset.single_le_sum
    (f := fun j ↦ ((AssociationScheme.multiplicity (E j) : ℝ)⁻¹) * (aQ j).re * (bQ j).re)
    (fun j _ ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (ha.2.2.2 j)) (hb.2.2.2 j)) (Finset.mem_univ j₀)
  have hc0 : ∀ c : I → ℝ, (∑ i, (c i : ℂ) * Q i j₀).re = ∑ i, c i := fun c ↦ by
    rw [show ∑ i, (c i : ℂ) * Q i j₀ = ((∑ i, c i : ℝ) : ℂ) by
      simp only [Q, hE.secondEigenmatrix_j₀, mul_one, Complex.ofReal_sum], Complex.ofReal_re]
  rw [hreal, hE.multiplicity_j₀, Nat.cast_one, inv_one, one_mul] at hle
  simpa [aQ, bQ, hc0 a, hc0 b] using hle

private lemma max_indepSet_isSchemeCode [DecidableEq V] (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    ∃ D : Finset V, D.card = G.indepNum ∧ AssociationScheme.IsSchemeCode (0 : Fin 3)
      (srgSchemeAdj G) {i : Fin 3 | i ≠ 0 ∧ i ∉ ({1} : Set (Fin 3))} (D : Set V) := by
  obtain ⟨D, hD⟩ := G.exists_isNIndepSet_indepNum; obtain ⟨u₀⟩ := (hG.connected hμ hkn).nonempty
  have hD_ne : (D : Set V).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Finset.coe_eq_empty] at hemp
    have h1 : 1 ≤ G.indepNum :=
      (show G.IsIndepSet (({u₀} : Finset V) : Set V) by simp).card_le_indepNum
    rw [← hD.card_eq, hemp, Finset.card_empty] at h1; omega
  refine ⟨D, hD.card_eq, hD_ne, fun i hi0 hi2 x hx y hy h1 ↦ ?_⟩; fin_cases i
  · exact hi0 rfl
  · by_cases hxy : x = y <;> simp [SimpleGraph.adjMatrix_apply, hxy, hD.isIndepSet hx hy] at h1
  · exact hi2 ⟨by decide, by simp⟩

/-- **Clique–coclique inequality** on a strongly regular graph: `ω(G) * α(G) ≤ n`. -/
theorem srg_clique_coclique_mul_le (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ) (hkn : k + 1 < n) :
    G.cliqueNum * G.indepNum ≤ n := by
  classical
  have hE := isPrimitiveIdempotentBasis_srgScheme hG hμ hkn
  obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum; obtain ⟨u₀⟩ := (hG.connected hμ hkn).nonempty
  have hC_ne : (C : Set V).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Finset.coe_eq_empty] at hemp
    have h1 : 1 ≤ G.cliqueNum :=
      (show G.IsClique (({u₀} : Finset V) : Set V) by simp).card_le_cliqueNum
    rw [← hC.card_eq, hemp, Finset.card_empty] at h1; omega
  have hC_code : AssociationScheme.IsSchemeCode (0 : Fin 3) (srgSchemeAdj G) {1} (C : Set V) := by
    refine ⟨hC_ne, fun i hi0 hi1 x hx y hy h1 ↦ ?_⟩; fin_cases i
    · exact hi0 rfl
    · exact hi1 rfl
    · by_cases hxy : x = y <;> simp [SimpleGraph.adjMatrix_apply, hxy, hC.isClique hx hy] at h1
  obtain ⟨D, hD_card, hD_code⟩ := max_indepSet_isSchemeCode hG hμ hkn
  have hcc := hE.clique_coclique_bound hC_code hD_code
  rwa [Set.ncard_coe_finset, Set.ncard_coe_finset, hC.card_eq, hD_card, hG.card] at hcc

/-- **Clique–coclique LP derivation of Hoffman's bound**: using Delsarte's primal LP product
bound on `srgSchemeAdj G`, `(1 - k / s) * α(G) ≤ n`, hence `α(G) ≤ n / (1 - k / s)`. -/
theorem srg_indepNum_le_of_clique_coclique (hG : G.IsSRGWith n k ℓ μ) (hμ : 0 < μ)
    (hkn : k + 1 < n) :
    let s := SimpleGraph.srgEigNeg k ℓ μ
    (1 - (k : ℝ) / s) * (G.indepNum : ℝ) ≤ (n : ℝ) ∧
      (G.indepNum : ℝ) ≤ (n : ℝ) / (1 - (k : ℝ) / s) := by
  classical
  have hS := isSymmAssociationScheme_srgSchemeAdj hG hμ hkn
  have hE := isPrimitiveIdempotentBasis_srgScheme hG hμ hkn
  let r := SimpleGraph.srgEigPos k ℓ μ; let s := SimpleGraph.srgEigNeg k ℓ μ
  let E := srgSchemeIdempotent G k ℓ μ
  let Q := AssociationScheme.secondEigenmatrix (srgSchemeAdj G) E
  have hr_nn := srgEigPos_nonneg hG (hG.k_pos hμ hkn) hkn
  have hs_lt := srgEigNeg_lt_zero hG (hG.k_pos hμ hkn) hkn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (hG.k_pos hμ hkn)
  have h1ks_pos : 0 < 1 - (k : ℝ) / s := by have := div_neg_of_pos_of_neg hk_pos hs_lt; linarith
  obtain ⟨_, hk1, _⟩ := valency_srgSchemeAdj hG hμ hkn
  obtain ⟨_, hm1, hm2⟩ := multiplicity_srgSchemeIdempotent hG hμ hkn
  obtain ⟨_, _, _, _, hP11, _, _, hP21, _⟩ := firstEigenmatrix_srgScheme hG hμ hkn
  have hQ11 : (Q 1 1).re = r * (G.eigenvalueMultiplicity r : ℝ) / (k : ℝ) := by
    have h := secondEigenmatrix_srgScheme_re hG hμ hkn 1 1
    rw [hk1, hm1, hP11, Complex.ofReal_re] at h; exact (eq_div_iff hk_pos.ne').mpr (by linarith)
  have hQ12 : (Q 1 2).re = s * (G.eigenvalueMultiplicity s : ℝ) / (k : ℝ) := by
    have h := secondEigenmatrix_srgScheme_re hG hμ hkn 1 2
    rw [hk1, hm2, hP21, Complex.ofReal_re] at h; exact (eq_div_iff hk_pos.ne').mpr (by linarith)
  let a : Fin 3 → ℝ := ![1, -(k : ℝ) / s, 0]
  have ha_lp : IsPrimalSchemeLP (0 : Fin 3) (srgSchemeAdj G) E {1} a := by
    refine ⟨rfl, fun i ↦ ?_, fun i hi0 hi1 ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> dsimp [a] <;>
        [norm_num; exact div_nonneg_of_nonpos (by linarith) (by linarith); norm_num]
    · fin_cases i; exacts [(hi0 rfl).elim, (hi1 rfl).elim, rfl]
    · rw [Fin.sum_univ_three]; simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul, add_zero,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
      · simp only [show AssociationScheme.secondEigenmatrix (srgSchemeAdj G) E 0 0 = 1 from
            hE.secondEigenmatrix_j₀ 0,
          show AssociationScheme.secondEigenmatrix (srgSchemeAdj G) E 1 0 = 1 from
            hE.secondEigenmatrix_j₀ 1, Complex.one_re]
        have := div_nonneg_of_nonpos (by linarith : -(k : ℝ) ≤ 0) hs_lt.le; linarith
      · rw [hE.secondEigenmatrix_i₀ 1, hm1, Complex.natCast_re, hQ11]
        rw [show (G.eigenvalueMultiplicity r : ℝ) + (-(k : ℝ) / s) *
            (r * (G.eigenvalueMultiplicity r : ℝ) / (k : ℝ)) =
            (G.eigenvalueMultiplicity r : ℝ) * (1 - r / s) by
          field_simp [hk_pos.ne', hs_lt.ne]; ring]
        exact mul_nonneg (Nat.cast_nonneg _)
          (by have := div_nonpos_of_nonneg_of_nonpos hr_nn hs_lt.le; linarith)
      · rw [hE.secondEigenmatrix_i₀ 2, hm2, Complex.natCast_re, hQ12]
        rw [show (G.eigenvalueMultiplicity s : ℝ) +
            (-(k : ℝ) / s) * (s * (G.eigenvalueMultiplicity s : ℝ) / (k : ℝ)) = 0 by
          field_simp [hk_pos.ne', hs_lt.ne]; rw [div_self hs_lt.ne]; ring]
  obtain ⟨D, hD_card, hD_code⟩ := max_indepSet_isSchemeCode hG hμ hkn
  have hprod := symm_scheme_primal_lp_product_le hS hE ha_lp (isPrimalSchemeLP_innerDist hE hD_code)
  rw [show ∑ i : Fin 3, a i = 1 - (k : ℝ) / s by
      rw [Fin.sum_univ_three]; simp [a, sub_eq_add_neg, neg_div],
    show ∑ i : Fin 3, AssociationScheme.innerDist (srgSchemeAdj G) (D : Set V) i =
      (G.indepNum : ℝ) by rw [hS.1.sum_innerDist, Set.ncard_coe_finset, hD_card],
    hG.card] at hprod
  exact ⟨hprod, (le_div_iff₀' h1ks_pos).mpr hprod⟩

end DelsarteAndSRG

/-! ### 3. Hoffman's Chromatic Number Lower Bound -/

section ChromaticBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Hoffman's chromatic number lower bound** for any finite simple graph `G ≠ ⊥`:
`1 - lam₁ / lamN ≤ χ(G)` (both as `G.chromaticNumber.toNat : ℝ` with
`(toNat : ℕ∞) = G.chromaticNumber` and for any `r`-coloring). -/
theorem hoffman_chromaticNumber_bound {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    have : Nonempty V := by
      by_contra hemp; rw [not_nonempty_iff] at hemp
      exact hG (by ext u v; exact False.elim (hemp.false u))
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    1 - lam₁ / lamN ≤ (G.chromaticNumber.toNat : ℝ) ∧
      (G.chromaticNumber.toNat : ℕ∞) = G.chromaticNumber ∧
      ∀ r : ℕ, G.Colorable r → 1 - lam₁ / lamN ≤ (r : ℝ) := by
  have : Nonempty V := by
    by_contra hemp; rw [not_nonempty_iff] at hemp
    exact hG (by ext u v; exact False.elim (hemp.false u))
  have hW : G.adjMatrix ℝ ∈ G.weightedAdjSet := G.adjMatrix_mem_weightedAdjSet
  have hlow := SimpleGraph.one_add_maxEig_div_neg_minEig_le_lovaszTheta_compl hW fun h0 ↦ hG (by
    ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
    have h1 := congr_fun (congr_fun h0 u) v; simp [SimpleGraph.adjMatrix_apply, hadj] at h1)
  rw [show 1 + hW.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ / (-hW.1.isHermitian.eigenvalues₀
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩) =
      1 - (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        (G.isSymm_adjMatrix (α := ℝ)).isHermitian.eigenvalues₀
          ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ by
    rw [div_neg, sub_eq_add_neg]] at hlow
  exact ⟨hlow.trans G.lovaszTheta_compl_le_chromaticNumber, ENat.natCast_toNat (ne_top_of_le_ne_top
      (ENat.natCast_ne_top _) G.colorable_of_fintype.chromaticNumber_le),
    fun r hr ↦ hlow.trans (SimpleGraph.lovaszTheta_le_of_compl_colorable (by simpa using hr))⟩

/-- **Haemers's coloring proof of Hoffman's chromatic bound** for nonempty `k`-regular graphs
(`1 ≤ k`): each color class has size at most `α(G)`, so
`1 - lam₁ / lamN = 1 - k / lamN ≤ n / α(G) ≤ χ(G)`. -/
theorem hoffman_chromaticNumber_of_regular {G : SimpleGraph V} [DecidableRel G.Adj] [Nonempty V]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) :
    let hA := (G.isSymm_adjMatrix (α := ℝ)).isHermitian
    let lam₁ := hA.eigenvalues₀ ⟨0, Fintype.card_pos⟩
    let lamN := hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
    1 - lam₁ / lamN = 1 - (k : ℝ) / lamN ∧
      1 - (k : ℝ) / lamN ≤ (Fintype.card V : ℝ) / (G.indepNum : ℝ) ∧
      (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
  intro hA lam₁ lamN
  have hlamN_lt : lamN < 0 := G.eigenvalues₀_last_adjMatrix_lt_zero hreg hk
  have hα_pos : (0 : ℝ) < (G.indepNum : ℝ) := by
    obtain ⟨u₀⟩ := ‹Nonempty V›
    exact Nat.cast_pos.mpr (show G.IsIndepSet (({u₀} : Finset V) : Set V) by simp).card_le_indepNum
  have hratio : 1 - (k : ℝ) / lamN ≤ (Fintype.card V : ℝ) / (G.indepNum : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right ((le_div_iff₀' (by linarith)).mp
      (G.indepNum_le_hoffman_ratio hreg hk)) (neg_pos.mpr hlamN_lt).le
    rw [show ((k : ℝ) - lamN) * (G.indepNum : ℝ) / (-lamN) =
        (1 - (k : ℝ) / lamN) * (G.indepNum : ℝ) by field_simp [hlamN_lt.ne]; ring,
      show (-(Fintype.card V : ℝ) * lamN) / (-lamN) = (Fintype.card V : ℝ) by
        field_simp [hlamN_lt.ne]] at hdiv
    exact (le_div_iff₀ hα_pos).mpr (by linarith)
  have hcol : (Fintype.card V : ℝ) / (G.indepNum : ℝ) ≤ (G.chromaticNumber.toNat : ℝ) := by
    obtain ⟨C⟩ := G.colorable_chromaticNumber_of_fintype
    have hle_nat : Fintype.card V ≤ G.chromaticNumber.toNat * G.indepNum := by
      calc Fintype.card V = ∑ c : Fin G.chromaticNumber.toNat,
            (Finset.univ.filter fun v : V ↦ C v = c).card := by
            rw [← Finset.card_univ]; exact Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ by simp)
        _ ≤ ∑ _c : Fin G.chromaticNumber.toNat, G.indepNum := Finset.sum_le_sum fun c _ ↦
            (show G.IsIndepSet ((Finset.univ.filter fun v : V ↦ C v = c : Finset V) : Set V)
              from fun u hu v hv _ hadj ↦ by
                simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
                  at hu hv
                exact C.valid hadj (hu.trans hv.symm)).card_le_indepNum
        _ = G.chromaticNumber.toNat * G.indepNum := by simp
    exact (div_le_iff₀ hα_pos).mpr (by exact_mod_cast hle_nat)
  exact ⟨by rw [show lam₁ = (k : ℝ) from eigenvalues₀_zero_adjMatrix_eq_of_regular hreg], hratio,
    hcol⟩

end ChromaticBound

end Papers.arxiv_2102_05529
