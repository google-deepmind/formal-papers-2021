module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Iverson, Emily J. King, Dustin G.
   Mixon, "A note on tight projective 2-designs", arXiv:2101.11756 (v2),
   https://arxiv.org/abs/2101.11756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.AttitudeRotation
public import Papers.arxiv_2101_11756.QuaternionicHilbert

import Mathlib.Tactic

/-!
# Quaternionic Projective $2$-Designs and Equi-isoclinic Tight Fusion Frames

Formalization of the second half of Section 4 (`L1073-L1183`) of Iverson–King–Mixon,
*A note on tight projective $2$-designs* (`arXiv:2101.11756v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_11756.lem_quat_hermitian_ortho_antiHermitian`,
  `Papers.arxiv_2101_11756.quatHermitianSubspace`,
  `Papers.arxiv_2101_11756.quatAntiHermitianSubspace`,
  `Papers.arxiv_2101_11756.quatAntiHermitianSubspace_eq_orthogonal`,
  `Papers.arxiv_2101_11756.finrank_quatHermitianSubspace`,
  `Papers.arxiv_2101_11756.finrank_quatAntiHermitianSubspace`: orthogonal decomposition of
  $\mathbb{H}^{d \times d}$ into Hermitian ($\dim = d + 4\binom{d}{2} = d(2d - 1)$) and
  anti-Hermitian ($\dim = 3d + 4\binom{d}{2} = d(2d + 1)$) matrices.
- `Papers.arxiv_2101_11756.quatRankOne`,
  `Papers.arxiv_2101_11756.quatPureSubspace`,
  `Papers.arxiv_2101_11756.quatPureAntiHermSubspace`,
  `Papers.arxiv_2101_11756.quatPureOrthonormalBasis`,
  `Papers.arxiv_2101_11756.quatPureOrthogonalBasis`: the $3$-dimensional real subspace
  $S(x) = \{x z x^* \mid \mathrm{Re}\, z = 0\} \le \mathcal{A}_d(\mathbb{H})$ and its orthogonal
  basis $\{x \mathrm{i} x^*, x \mathrm{j} x^*, x \mathrm{k} x^*\}$.
- `Papers.arxiv_2101_11756.crossGramian_quatPure_eq_rotMatrix`,
  `Papers.arxiv_2101_11756.exists_so3_crossGramian_quatPure`,
  `Papers.arxiv_2101_11756.thm_cousin_object`,
  `Papers.arxiv_2101_11756.cor_tight_quat_two_design_fusion_frame`: correspondence sending
  equiangular / projective $2$-design unit vectors $\{x_k\}$ in $\mathbb{H}^d$ to equi-isoclinic /
  tight fusion frames $\{S(x_k)\}$ in the $d(2d + 1)$-dimensional anti-Hermitian space.
- `Papers.arxiv_2101_11756.quatSimplexTwo`,
  `Papers.arxiv_2101_11756.isQuatTightProjectiveTwoDesign_quatSimplexTwo`,
  `Papers.arxiv_2101_11756.quatSimplexTwoSubspaces`,
  `Papers.arxiv_2101_11756.quatSimplexTwo_equiIsoclinic_tightFusionFrame`: explicit $d = 2$
  regular $5$-simplex realization in $\mathbb{HP}^1 \cong S^4$ yielding $6$ subspaces of dimension
  $3$ in $\mathbb{R}^{10}$.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`, Section 4 `L1073-L1183`):
  - Lemma 23 (`L1073-L1094`): Hermitian $\perp$ anti-Hermitian lemma
    (`lem_quat_hermitian_ortho_antiHermitian`) and dimension count.
  - `L1095-L1121`: $S(x)$ and orthogonal basis
    $\{x \mathrm{i} x^*, x \mathrm{j} x^*, x \mathrm{k} x^*\}$.
  - Theorem 24 (`L1124-L1175`): `thm_cousin_object_a`,
    `thm_cousin_object_b`, and `thm_cousin_object`.
  - `L1177-L1179`: `cor_tight_quat_two_design_fusion_frame` and the $d = 2$ realization of $6$
    subspaces of dimension $3$ in $\mathbb{R}^{10}$.

## Formalization Notes

None (note prose `L124` and `L135` write `2d(d-1)` whereas Abstract `L55`, `L1007`
`d + m(d^2 - d)`, `L1177` `d(2d-1)`, and `L1179` (`6` for `d=2`, `15` for `d=3`) give the true
count `d(2d-1)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators Matrix Quaternion

/-! ### 4. Hermitian and Anti-Hermitian Subspaces and Dimension Count (Lemma 23, `L1073-L1094`) -/

section HermitianOrthogonal

private lemma conjTranspose_real_smul {m n : Type*} (r : ℝ) (M : Matrix m n ℍ[ℝ]) :
    (r • M)ᴴ = r • Mᴴ := by
  ext i j <;> simp

private lemma finrank_real_quaternion : Module.finrank ℝ ℍ[ℝ] = 4 := by
  rw [Module.finrank_eq_card_basis Quaternion.orthonormalBasisOneIJK.toBasis, Fintype.card_fin]

/-- If $A, B \in \mathbb{H}^{d \times d}$ satisfy $A^* = A$ and $B^* = -B$, then
$\langle A, B \rangle = 0$. -/
theorem lem_quat_hermitian_ortho_antiHermitian {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℍ[ℝ])
    (hA : Aᴴ = A) (hB : Bᴴ = -B) : quatRealInner A B = 0 := by
  have hsymm : quatRealInner A B = quatRealInner B A := by
    rw [← QuatMatSpace.inner_def ⟨A⟩ ⟨B⟩, ← QuatMatSpace.inner_def ⟨B⟩ ⟨A⟩]
    exact real_inner_comm (⟨B⟩ : QuatMatSpace d) ⟨A⟩
  have hneg : quatRealInner B A = -quatRealInner A B := by
    rw [quatRealInner_eq_re_trace, quatRealInner_eq_re_trace, hB, Matrix.neg_mul,
      Matrix.trace_neg, QuaternionAlgebra.re_neg, lem_quat_re_trace_mul_comm, hA]
  linarith

/-- Real subspace $\{A \in \mathbb{H}^{d \times d} \mid A^* = A\}$ of quaternionic Hermitian
matrices. -/
def quatHermitianSubspace (d : ℕ) : Submodule ℝ (QuatMatSpace d) where
  carrier := {A : QuatMatSpace d | A.toMatrixᴴ = A.toMatrix}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq] at hA hB ⊢
    simp [Matrix.conjTranspose_add, hA, hB]
  smul_mem' r {A} hA := by
    rw [Set.mem_ofPred_eq] at hA ⊢
    simp [conjTranspose_real_smul, hA]

@[simp, grind =]
theorem mem_quatHermitianSubspace_iff {d : ℕ} {A : QuatMatSpace d} :
    A ∈ quatHermitianSubspace d ↔ A.toMatrixᴴ = A.toMatrix := Iff.rfl

/-- Real subspace $\{B \in \mathbb{H}^{d \times d} \mid B^* = -B\}$ of quaternionic anti-Hermitian
matrices. -/
def quatAntiHermitianSubspace (d : ℕ) : Submodule ℝ (QuatMatSpace d) where
  carrier := {B : QuatMatSpace d | B.toMatrixᴴ = -B.toMatrix}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    rw [Set.mem_ofPred_eq] at hA hB ⊢
    simp [Matrix.conjTranspose_add, hA, hB, add_comm]
  smul_mem' r {B} hB := by
    rw [Set.mem_ofPred_eq] at hB ⊢
    simp [conjTranspose_real_smul, hB]

@[simp, grind =]
theorem mem_quatAntiHermitianSubspace_iff {d : ℕ} {B : QuatMatSpace d} :
    B ∈ quatAntiHermitianSubspace d ↔ B.toMatrixᴴ = -B.toMatrix := Iff.rfl

/-- The real subspace of quaternionic anti-Hermitian matrices is the orthogonal complement of the
real subspace of quaternionic Hermitian matrices. -/
theorem quatAntiHermitianSubspace_eq_orthogonal (d : ℕ) :
    quatAntiHermitianSubspace d = (quatHermitianSubspace d)ᗮ := by
  ext B
  rw [Submodule.mem_orthogonal, mem_quatAntiHermitianSubspace_iff]
  refine ⟨fun hB A hA ↦
    (QuatMatSpace.inner_def A B).trans
      (lem_quat_hermitian_ortho_antiHermitian A.toMatrix B.toMatrix hA hB),
    fun hperp ↦ ?_⟩
  let H : QuatMatSpace d := (1 / 2 : ℝ) • ⟨B.toMatrix + B.toMatrixᴴ⟩
  let K : QuatMatSpace d := (1 / 2 : ℝ) • ⟨B.toMatrix - B.toMatrixᴴ⟩
  have hH : H ∈ quatHermitianSubspace d := by
    simp only [mem_quatHermitianSubspace_iff, H, QuatMatSpace.toMatrix_smul,
      conjTranspose_real_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
      add_comm]
  have hK : K ∈ quatAntiHermitianSubspace d := by
    simp only [mem_quatAntiHermitianSubspace_iff, K, QuatMatSpace.toMatrix_smul,
      conjTranspose_real_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    ext i j <;> simp <;> ring
  have hB_eq : B = H + K := by
    ext i j <;> simp [H, K] <;> ring
  have hHB : inner ℝ H B = 0 := hperp H hH
  have hHK : inner ℝ H K = 0 :=
    (QuatMatSpace.inner_def H K).trans
      (lem_quat_hermitian_ortho_antiHermitian H.toMatrix K.toMatrix hH hK)
  rw [hB_eq, inner_add_right, hHK, add_zero, inner_self_eq_zero] at hHB
  have hBK : B = K := by rw [hB_eq, hHB, zero_add]
  exact hBK ▸ hK

private abbrev UpperPair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

private lemma two_mul_choose_two (d : ℕ) : 2 * Nat.choose d 2 = d * (d - 1) := by
  rw [Nat.choose_two_right]
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · rw [show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega)]
  · have h1 : 2 * k + 1 - 1 = 2 * k := by omega
    rw [h1, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
      Nat.mul_div_cancel_left _ (by omega)]

private lemma card_upperPair (d : ℕ) : Fintype.card (UpperPair d) = Nat.choose d 2 := by
  let U : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 < p.2
  let L : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 < p.1
  let D : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hU : Fintype.card (UpperPair d) = U.card := Fintype.card_subtype _
  have hL : L = U.map ⟨Prod.swap, Prod.swap_injective⟩ := by
    ext ⟨i, j⟩; simp [L, U]
  have hD : D = Finset.univ.map ⟨fun i : Fin d ↦ (i, i), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
    ext ⟨i, j⟩
    simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ ⟨i, h ▸ rfl⟩, fun ⟨a, ha⟩ ↦ (Prod.mk.inj ha).1.symm.trans (Prod.mk.inj ha).2⟩
  have huniv : (Finset.univ : Finset (Fin d × Fin d)) = U ∪ (L ∪ D) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, U, L, D]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp
    · simp [hji]
  have hdisj1 : Disjoint U (L ∪ D) := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, U, L, D] at h1 h2
    omega
  have hdisj2 : Disjoint L D := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, L, D] at h1 h2
    omega
  have hcard_univ : (Finset.univ : Finset (Fin d × Fin d)).card = d * d := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [huniv, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2, hL, hD,
    Finset.card_map, Finset.card_map, Finset.card_univ, Fintype.card_fin] at hcard_univ
  have hdd : d * (d - 1) + d = d * d := by
    rcases d with _ | d
    · simp
    · simp; ring
  have hch := two_mul_choose_two d
  omega

private def quatHermitianLinearEquiv (d : ℕ) :
    quatHermitianSubspace d ≃ₗ[ℝ] (Fin d → ℝ) × (UpperPair d → ℍ[ℝ]) where
  toFun A := (fun i ↦ (A.1.toMatrix i i).re, fun p ↦ A.1.toMatrix p.1.1 p.1.2)
  invFun fg :=
    ⟨⟨Matrix.of fun i j ↦
        if h : i < j then fg.2 ⟨(i, j), h⟩
        else if h' : j < i then star (fg.2 ⟨(j, i), h'⟩)
        else (fg.1 i) • (1 : ℍ[ℝ])⟩, by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
      rcases lt_trichotomy i j with hij | rfl | hji
      · have hji : ¬ j < i := lt_asymm hij
        simp [hij, hji]
      · ext <;> simp
      · have hij : ¬ i < j := lt_asymm hji
        simp [hij, hji]⟩
  map_add' A B := by ext <;> simp
  map_smul' r A := by ext <;> simp
  left_inv A := by
    refine Subtype.ext (QuatMatSpace.ext (Matrix.ext fun i j ↦ ?_))
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij]
    · simp only [lt_irrefl, ↓reduceDIte]
      have hdiag := congrFun (congrFun A.2 i) i
      simp only [Matrix.conjTranspose_apply] at hdiag
      ext
      · simp
      · have := congrArg QuaternionAlgebra.imI hdiag; simp at this ⊢; linarith
      · have := congrArg QuaternionAlgebra.imJ hdiag; simp at this ⊢; linarith
      · have := congrArg QuaternionAlgebra.imK hdiag; simp at this ⊢; linarith
    · have hij : ¬ i < j := lt_asymm hji
      simp only [hij, hji, ↓reduceDIte]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun A.2 i) j
  right_inv fg := by
    rcases fg with ⟨f, g⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
    · simp
    · simp [hij]

/-- Quaternionic Hermitian $d \times d$ matrices have real dimension $d + 4\binom{d}{2}$. -/
@[simp, grind =]
theorem finrank_quatHermitianSubspace (d : ℕ) :
    Module.finrank ℝ (quatHermitianSubspace d) = d + 4 * Nat.choose d 2 := by
  rw [(quatHermitianLinearEquiv d).finrank_eq, Module.finrank_prod, Module.finrank_pi,
    Module.finrank_pi_fintype ℝ]
  simp only [Fintype.card_fin, finrank_real_quaternion, Finset.sum_const, Finset.card_univ,
    card_upperPair, smul_eq_mul]
  ring

/-- Closed-form dimension $\dim_{\mathbb{R}} \mathcal{H}_d(\mathbb{H}) = d(2d - 1)$. -/
theorem finrank_quatHermitianSubspace_eq_mul (d : ℕ) :
    Module.finrank ℝ (quatHermitianSubspace d) = d * (2 * d - 1) := by
  rw [finrank_quatHermitianSubspace]
  rcases d with _ | d
  · simp
  · have hsub : 2 * (d + 1) - 1 = 2 * d + 1 := by omega
    have hch := two_mul_choose_two (d + 1)
    simp only [Nat.add_sub_cancel] at hch
    have hch' : 4 * Nat.choose (d + 1) 2 = 2 * ((d + 1) * d) := by
      calc 4 * Nat.choose (d + 1) 2 = 2 * (2 * Nat.choose (d + 1) 2) := by ring
        _ = 2 * ((d + 1) * d) := by rw [hch]
    rw [hsub, hch']
    ring

/-- Quaternionic anti-Hermitian $d \times d$ matrices have real dimension $3d + 4\binom{d}{2}$. -/
@[simp, grind =]
theorem finrank_quatAntiHermitianSubspace (d : ℕ) :
    Module.finrank ℝ (quatAntiHermitianSubspace d) = 3 * d + 4 * Nat.choose d 2 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (quatHermitianSubspace d)
  rw [← quatAntiHermitianSubspace_eq_orthogonal d, finrank_quatHermitianSubspace,
    finrank_quatMatSpace] at hsum
  have hch := two_mul_choose_two d
  have hdd : d * (d - 1) + d = d ^ 2 := by
    rcases d with _ | d
    · simp
    · simp; ring
  omega

/-- Closed-form dimension $\dim_{\mathbb{R}} \mathcal{A}_d(\mathbb{H}) = d(2d + 1)$. -/
theorem finrank_quatAntiHermitianSubspace_eq_mul (d : ℕ) :
    Module.finrank ℝ (quatAntiHermitianSubspace d) = d * (2 * d + 1) := by
  rw [finrank_quatAntiHermitianSubspace]
  rcases d with _ | d
  · simp
  · have hch := two_mul_choose_two (d + 1)
    simp only [Nat.add_sub_cancel] at hch
    have hch' : 4 * Nat.choose (d + 1) 2 = 2 * ((d + 1) * d) := by
      calc 4 * Nat.choose (d + 1) 2 = 2 * (2 * Nat.choose (d + 1) 2) := by ring
        _ = 2 * ((d + 1) * d) := by rw [hch]
    rw [hch']
    ring

/-- Dimension sum identity $\dim \mathcal{H}_d(\mathbb{H}) + \dim \mathcal{A}_d(\mathbb{H}) = 4d^2$.
-/
theorem finrank_quatHermitian_add_antiHermitian (d : ℕ) :
    Module.finrank ℝ (quatHermitianSubspace d) + Module.finrank ℝ (quatAntiHermitianSubspace d) =
      4 * d ^ 2 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal (quatHermitianSubspace d)
  rwa [← quatAntiHermitianSubspace_eq_orthogonal d, finrank_quatMatSpace] at hsum

end HermitianOrthogonal

/-! ### 5. Pure-Quaternion Rank-One Subspace $S(x)$ and Orthogonal Basis (`L1095-L1121`) -/

section PureSubspace

/-- Rank-one quaternionic matrix $x z x^* \in \mathbb{H}^{d \times d}$ with $(i, j)$ entry
$x_i z \overline{x_j}$. -/
def quatRankOne {d : ℕ} (x : QSpace d) (z : ℍ[ℝ]) : QuatMatSpace d :=
  ⟨Matrix.of fun i j ↦ x i * z * star (x j)⟩

theorem quatRankOne_def {d : ℕ} (x : QSpace d) (z : ℍ[ℝ]) :
    quatRankOne x z = ⟨Matrix.of fun i j ↦ x i * z * star (x j)⟩ := by rfl

@[simp, grind =]
theorem quatRankOne_toMatrix_apply {d : ℕ} (x : QSpace d) (z : ℍ[ℝ]) (i j : Fin d) :
    (quatRankOne x z).toMatrix i j = x i * z * star (x j) := by rfl

@[simp, grind =]
theorem quatRankOne_zero {d : ℕ} (x : QSpace d) : quatRankOne x 0 = 0 := by
  refine QuatMatSpace.ext (Matrix.ext fun i j ↦ ?_)
  simp

/-- Additivity of $z \mapsto x z x^*$. -/
theorem quatRankOne_add {d : ℕ} (x : QSpace d) (z₁ z₂ : ℍ[ℝ]) :
    quatRankOne x (z₁ + z₂) = quatRankOne x z₁ + quatRankOne x z₂ := by
  refine QuatMatSpace.ext (Matrix.ext fun i j ↦ ?_)
  simp [mul_add, add_mul]

/-- Real scalar homogeneity of $z \mapsto x z x^*$. -/
theorem quatRankOne_smul {d : ℕ} (x : QSpace d) (r : ℝ) (z : ℍ[ℝ]) :
    quatRankOne x (r • z) = r • quatRankOne x z := by
  refine QuatMatSpace.ext (Matrix.ext fun i j ↦ ?_)
  simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- Conjugate transpose identity $(x z x^*)^* = x \overline{z} x^*$. -/
@[simp, grind =]
theorem quatRankOne_conjTranspose {d : ℕ} (x : QSpace d) (z : ℍ[ℝ]) :
    (quatRankOne x z).toMatrixᴴ = (quatRankOne x (star z)).toMatrix := by
  refine Matrix.ext fun i j ↦ ?_
  simp [Matrix.conjTranspose_apply, star_mul, mul_assoc]

/-- Whenever $\mathrm{Re}(z) = 0$, $x z x^*$ is anti-Hermitian. -/
theorem quatRankOne_mem_antiHermitian {d : ℕ} (x : QSpace d) {z : ℍ[ℝ]} (hz : z.re = 0) :
    quatRankOne x z ∈ quatAntiHermitianSubspace d := by
  rw [mem_quatAntiHermitianSubspace_iff, quatRankOne_conjTranspose]
  have hstar : star z = -z := by ext <;> simp [hz]
  rw [hstar]
  refine Matrix.ext fun i j ↦ ?_
  simp

/-- The real subspace $S(x) := \{x z x^* \mid z \in \mathbb{H},~\mathrm{Re}\, z = 0\}$ of
$\mathbb{H}^{d \times d}$. -/
def quatPureSubspace {d : ℕ} (x : QSpace d) : Submodule ℝ (QuatMatSpace d) where
  carrier := {A : QuatMatSpace d | ∃ z : ℍ[ℝ], z.re = 0 ∧ A = quatRankOne x z}
  zero_mem' := ⟨0, by simp, (quatRankOne_zero x).symm⟩
  add_mem' := fun ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩ ↦
    ⟨z₁ + z₂, by simp [hz₁, hz₂], by rw [h₁, h₂, quatRankOne_add]⟩
  smul_mem' := fun r _ ⟨z, hz, h⟩ ↦
    ⟨r • z, by simp [hz], by rw [h, quatRankOne_smul]⟩

theorem mem_quatPureSubspace_iff {d : ℕ} {x : QSpace d} {A : QuatMatSpace d} :
    A ∈ quatPureSubspace x ↔ ∃ z : ℍ[ℝ], z.re = 0 ∧ A = quatRankOne x z := Iff.rfl

/-- $S(x)$ is contained in the anti-Hermitian subspace `quatAntiHermitianSubspace d`. -/
theorem quatPureSubspace_le_antiHermitian {d : ℕ} (x : QSpace d) :
    quatPureSubspace x ≤ quatAntiHermitianSubspace d := by
  rintro _ ⟨z, hz, rfl⟩
  exact quatRankOne_mem_antiHermitian x hz

/-- $S(x)$ viewed as a real subspace of the $d(2d + 1)$-dimensional anti-Hermitian space
`quatAntiHermitianSubspace d`. -/
def quatPureAntiHermSubspace {d : ℕ} (x : QSpace d) :
    Submodule ℝ (quatAntiHermitianSubspace d) :=
  (quatPureSubspace x).comap (quatAntiHermitianSubspace d).subtype

@[simp, grind =]
theorem mem_quatPureAntiHermSubspace_iff {d : ℕ} {x : QSpace d}
    {B : quatAntiHermitianSubspace d} :
    B ∈ quatPureAntiHermSubspace x ↔ (B : QuatMatSpace d) ∈ quatPureSubspace x := by rfl

/-- Quaternionic inner-product trace identity:
$\langle x u x^*, y v y^* \rangle = \mathrm{Re}(\overline{u} (x^* y) v (y^* x))$. -/
theorem inner_quatRankOne {d : ℕ} (x y : QSpace d) (u v : ℍ[ℝ]) :
    inner ℝ (quatRankOne x u) (quatRankOne y v) =
      (star u * quatVecInner x y * v * star (quatVecInner x y)).re := by
  rw [QuatMatSpace.inner_eq_re_trace, quatRankOne_conjTranspose]
  let L : Matrix (Fin d) (Fin 1) ℍ[ℝ] := Matrix.of fun i _ ↦ x i
  let R : Matrix (Fin 1) (Fin d) ℍ[ℝ] :=
    Matrix.of fun _ j ↦ star u * quatVecInner x y * v * star (y j)
  have hLR : (quatRankOne x (star u)).toMatrix * (quatRankOne y v).toMatrix = L * R := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.mul_apply, quatRankOne_toMatrix_apply, L, R, Matrix.of_apply,
      Fin.sum_univ_one, quatVecInner_def, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have hRL : (R * L).trace = star u * quatVecInner x y * v * star (quatVecInner x y) := by
    rw [star_quatVecInner]
    simp only [Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply, Matrix.mul_apply, R, L,
      Matrix.of_apply]
    rw [quatVecInner_def (x := y) (y := x), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_assoc]
  rw [hLR, lem_quat_re_trace_mul_comm, hRL]

/-- Standard imaginary unit quaternions $\mathrm{i}, \mathrm{j}, \mathrm{k}$ indexed by `Fin 3`. -/
def quatImagUnit (a : Fin 3) : ℍ[ℝ] :=
  Quaternion.pureOfVec (Pi.single a 1)

theorem quatImagUnit_def (a : Fin 3) :
    quatImagUnit a = Quaternion.pureOfVec (Pi.single a 1) := by rfl

@[simp, grind =]
theorem quatImagUnit_re (a : Fin 3) : (quatImagUnit a).re = 0 :=
  Quaternion.pureOfVec_re _

/-- Orthogonality of $\{x \mathrm{i} x^*, x \mathrm{j} x^*, x \mathrm{k} x^*\}$:
$\langle x u_a x^*, x u_b x^* \rangle = \|x\|^4 \delta_{ab}$. -/
theorem inner_quatRankOne_imagUnit {d : ℕ} (x : QSpace d) (a b : Fin 3) :
    inner ℝ (quatRankOne x (quatImagUnit a)) (quatRankOne x (quatImagUnit b)) =
      if a = b then ‖x‖ ^ 4 else 0 := by
  rw [inner_quatRankOne, quatVecInner_self]
  have hcomm_gen : ∀ (c : ℝ) (p q : ℍ[ℝ]),
      p * (c : ℍ[ℝ]) * q * star (c : ℍ[ℝ]) = (c ^ 2) • (p * q) := by
    intro c p q
    ext <;> simp <;> ring
  have hcomm : star (quatImagUnit a) * ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) * quatImagUnit b *
        star ((‖x‖ ^ 2 : ℝ) : ℍ[ℝ]) =
      (‖x‖ ^ 4 : ℝ) • (star (quatImagUnit a) * quatImagUnit b) := by
    rw [hcomm_gen (‖x‖ ^ 2)]
    congr 1
    ring
  rw [hcomm]
  simp only [QuaternionAlgebra.re_smul, smul_eq_mul]
  have hunit : (star (quatImagUnit a) * quatImagUnit b).re = if a = b then 1 else 0 := by
    fin_cases a <;> fin_cases b <;> simp [quatImagUnit_def, Quaternion.pureOfVec_def]
  rw [hunit]
  split_ifs <;> ring

private def quatPureGenAntiHerm {d : ℕ} (x : QSpace d) (a : Fin 3) :
    quatPureAntiHermSubspace x :=
  ⟨⟨quatRankOne x (quatImagUnit a), quatRankOne_mem_antiHermitian x (quatImagUnit_re a)⟩,
    ⟨quatImagUnit a, quatImagUnit_re a, rfl⟩⟩

private lemma span_quatPureGenAntiHerm {d : ℕ} (x : QSpace d) :
    ⊤ ≤ Submodule.span ℝ (Set.range (quatPureGenAntiHerm x)) := by
  rintro ⟨⟨A, hA⟩, ⟨z, hz, hAz⟩⟩ _
  change A = quatRankOne x z at hAz
  subst hAz
  let c : Fin 3 → ℝ := ![z.imI, z.imJ, z.imK]
  have hz_eq : z = ∑ a : Fin 3, c a • quatImagUnit a := by
    ext <;> simp [c, Fin.sum_univ_three, hz, quatImagUnit_def, Quaternion.pureOfVec_def]
  have hgen : (⟨⟨quatRankOne x z, hA⟩, ⟨z, hz, rfl⟩⟩ : quatPureAntiHermSubspace x) =
      ∑ a : Fin 3, c a • quatPureGenAntiHerm x a := by
    refine Subtype.ext (Subtype.ext (QuatMatSpace.ext (Matrix.ext fun i j ↦ ?_)))
    change (quatRankOne x z).toMatrix i j = _
    nth_rw 1 [hz_eq]
    simp only [Fin.sum_univ_three, quatRankOne_add, quatRankOne_smul]
    rfl
  rw [hgen]
  exact Submodule.sum_mem _ fun a _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- Canonical orthonormal basis $\{x \mathrm{i} x^*, x \mathrm{j} x^*, x \mathrm{k} x^*\}$ of
$S(x) \le \mathcal{A}_d(\mathbb{H})$ for a unit vector $\|x\| = 1$. -/
def quatPureOrthonormalBasis {d : ℕ} {x : QSpace d} (hx : ‖x‖ = 1) :
    OrthonormalBasis (Fin 3) ℝ (quatPureAntiHermSubspace x) :=
  OrthonormalBasis.mk
    (orthonormal_iff_ite.mpr fun a b ↦ by
      change inner ℝ (quatRankOne x (quatImagUnit a)) (quatRankOne x (quatImagUnit b)) = _
      rw [inner_quatRankOne_imagUnit, hx, one_pow])
    (span_quatPureGenAntiHerm x)

/-- Underlying matrix element of `quatPureOrthonormalBasis hx a`. -/
theorem quatPureOrthonormalBasis_coe_apply {d : ℕ} {x : QSpace d} (hx : ‖x‖ = 1) (a : Fin 3) :
    (((quatPureOrthonormalBasis hx a : quatPureAntiHermSubspace x) : quatAntiHermitianSubspace d) :
      QuatMatSpace d) = quatRankOne x (quatImagUnit a) := by
  simp [quatPureOrthonormalBasis, OrthonormalBasis.coe_mk, quatPureGenAntiHerm]

/-- Orthogonal basis $\{x \mathrm{i} x^*, x \mathrm{j} x^*, x \mathrm{k} x^*\}$ of $S(x)$ for any
nonzero $x \in \mathbb{H}^d \setminus \{0\}$. -/
def quatPureOrthogonalBasis {d : ℕ} {x : QSpace d} (hx : x ≠ 0) :
    Module.Basis (Fin 3) ℝ (quatPureSubspace x) :=
  let v : Fin 3 → quatPureSubspace x :=
    fun a ↦ ⟨quatRankOne x (quatImagUnit a), ⟨quatImagUnit a, quatImagUnit_re a, rfl⟩⟩
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hlin : LinearIndependent ℝ v := by
    refine linearIndependent_iff'.mpr fun s c hc a ha ↦ ?_
    have h0 : inner ℝ (v a) (∑ b ∈ s, c b • v b) = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at h0
    have hterm : ∀ b ∈ s, inner ℝ (v a) (c b • v b) = if a = b then c b * ‖x‖ ^ 4 else 0 := by
      intro b _
      rw [inner_smul_right]
      change c b * inner ℝ (quatRankOne x (quatImagUnit a)) (quatRankOne x (quatImagUnit b)) = _
      rw [inner_quatRankOne_imagUnit]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq s a] at h0
    simp only [ha, ↓reduceIte] at h0
    exact (mul_eq_zero.mp h0).resolve_right (pow_pos hnorm_pos 4).ne'
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨A, ⟨z, hz, hAz⟩⟩ _
    subst hAz
    have hsub := span_quatPureGenAntiHerm x
      (show (⟨⟨quatRankOne x z, quatRankOne_mem_antiHermitian x hz⟩, ⟨z, hz, rfl⟩⟩ :
          quatPureAntiHermSubspace x) ∈ ⊤ from trivial)
    rw [Submodule.mem_span_range_iff_exists_fun] at hsub ⊢
    obtain ⟨c, hc⟩ := hsub
    refine ⟨c, Subtype.ext (QuatMatSpace.ext (Matrix.ext fun i j ↦ ?_))⟩
    have hc' := congrArg (fun u : quatPureAntiHermSubspace x ↦
      ((u : quatAntiHermitianSubspace d) : QuatMatSpace d).toMatrix i j) hc
    simpa [Fin.sum_univ_three, v, quatPureGenAntiHerm] using hc'
  Module.Basis.mk hlin hspan

/-- Underlying matrix element of `quatPureOrthogonalBasis hx a`. -/
theorem quatPureOrthogonalBasis_coe_apply {d : ℕ} {x : QSpace d} (hx : x ≠ 0) (a : Fin 3) :
    (quatPureOrthogonalBasis hx a : QuatMatSpace d) = quatRankOne x (quatImagUnit a) := by
  simp [quatPureOrthogonalBasis]

/-- For every nonzero $x \in \mathbb{H}^d \setminus \{0\}$, $\dim_{\mathbb{R}} S(x) = 3$. -/
theorem finrank_quatPureSubspace {d : ℕ} {x : QSpace d} (hx : x ≠ 0) :
    Module.finrank ℝ (quatPureSubspace x) = 3 := by
  rw [Module.finrank_eq_card_basis (quatPureOrthogonalBasis hx), Fintype.card_fin]

/-- For every nonzero $x \in \mathbb{H}^d \setminus \{0\}$, $S(x)$ as a subspace of
`quatAntiHermitianSubspace d` has real dimension $3$. -/
theorem finrank_quatPureAntiHermSubspace {d : ℕ} {x : QSpace d} (hx : x ≠ 0) :
    Module.finrank ℝ (quatPureAntiHermSubspace x) = 3 := by
  let e : quatPureAntiHermSubspace x ≃ₗ[ℝ] quatPureSubspace x :=
    { toFun := fun u ↦ ⟨(u.1 : QuatMatSpace d), u.2⟩
      invFun := fun v ↦ ⟨⟨v.1, quatPureSubspace_le_antiHermitian x v.2⟩, v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, finrank_quatPureSubspace hx]

end PureSubspace

/-! ### 6. Equi-isoclinic and Tight Fusion Frames (Theorem 24, `L1124-L1179`) -/

section CousinObject

private lemma rotMatrix_real_smul (r : ℝ) (q : ℍ[ℝ]) :
    Quaternion.rotMatrix (r • q) = (r ^ 2) • Quaternion.rotMatrix q := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Quaternion.rotMatrix_def] <;> ring

/-- For unit vectors $x_k \in \mathbb{H}^d$, the cross-Gramian $G_{k\ell}$ between the canonical
orthonormal bases of $S(x_k)$ and $S(x_\ell)$ equals
`Quaternion.rotMatrix (quatVecInner (x k) (x ℓ))`. -/
theorem crossGramian_quatPure_eq_rotMatrix {d n : ℕ} {x : Fin n → QSpace d}
    (hx : ∀ k, ‖x k‖ = 1) (k ℓ : Fin n) :
    crossGramian (fun r ↦ quatPureOrthonormalBasis (hx r)) k ℓ =
      Quaternion.rotMatrix (quatVecInner (x k) (x ℓ)) := by
  ext a b
  rw [crossGramian_apply]
  change inner ℝ (((quatPureOrthonormalBasis (hx k) a : quatPureAntiHermSubspace (x k)) :
      quatAntiHermitianSubspace d) : QuatMatSpace d)
    (((quatPureOrthonormalBasis (hx ℓ) b : quatPureAntiHermSubspace (x ℓ)) :
      quatAntiHermitianSubspace d) : QuatMatSpace d) = _
  rw [quatPureOrthonormalBasis_coe_apply, quatPureOrthonormalBasis_coe_apply, inner_quatRankOne]
  set w := quatVecInner (x k) (x ℓ)
  have hrot : w * quatImagUnit b * star w =
      Quaternion.pureOfVec (Quaternion.rotMatrix w *ᵥ Pi.single b 1) := by
    rw [quatImagUnit_def, Quaternion.pureOfVec_rotMatrix_mulVec]
  have hassoc : star (quatImagUnit a) * w * quatImagUnit b * star w =
      star (quatImagUnit a) * (w * quatImagUnit b * star w) := by simp [mul_assoc]
  rw [hassoc, hrot, quatImagUnit_def]
  fin_cases a <;> fin_cases b <;> simp [Quaternion.pureOfVec_def]

/-- Explicit $\mathrm{SO}(3)$ factorization $G_{k\ell} = |x_k^* x_\ell|^2 Q$ with
$Q \in \mathrm{SO}(3)$ for the cross-Gramian between $S(x_k)$ and $S(x_\ell)$. -/
theorem exists_so3_crossGramian_quatPure {d n : ℕ} {x : Fin n → QSpace d}
    (hx : ∀ k, ‖x k‖ = 1) (k ℓ : Fin n) :
    ∃ Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      crossGramian (fun r ↦ quatPureOrthonormalBasis (hx r)) k ℓ =
        (‖quatVecInner (x k) (x ℓ)‖ ^ 2) • Q := by
  rw [crossGramian_quatPure_eq_rotMatrix hx]
  let w := quatVecInner (x k) (x ℓ)
  by_cases hw : w = 0
  · refine ⟨1, Submonoid.one_mem _, ?_⟩
    have hr0 : Quaternion.rotMatrix (0 : ℍ[ℝ]) = 0 := by
      simpa using rotMatrix_real_smul 0 (1 : ℍ[ℝ])
    simp [w, hw, hr0]
  · have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let z : ℍ[ℝ] := ‖w‖⁻¹ • w
    have hz_normSq : Quaternion.normSq z = 1 := by
      rw [Quaternion.normSq_eq_norm_mul_self, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hnorm_pos.le)]
      field_simp [hnorm_pos.ne']
    refine ⟨Quaternion.rotMatrix z, Quaternion.rotMatrix_mem_specialOrthogonalGroup hz_normSq, ?_⟩
    have hw_eq : w = ‖w‖ • z := by simp [z, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
    exact (congrArg Quaternion.rotMatrix hw_eq).trans (rotMatrix_real_smul ‖w‖ z)

/-- Constant-overlap equi-isoclinic correspondence: if unit vectors $\{x_k\}_{k \in [n]}$ in
$\mathbb{H}^d$ satisfy $|x_k^* x_\ell|^2 = c$ for all $k \neq \ell$, then
$\{S(x_k)\}_{k \in [n]}$ is equi-isoclinic in `quatAntiHermitianSubspace d`. -/
theorem thm_cousin_object_a_of_const_overlap {d n : ℕ} {x : Fin n → QSpace d}
    (hnorm : ∀ k, ‖x k‖ = 1) {c : ℝ}
    (hoverlap : ∀ k ℓ : Fin n, k ≠ ℓ → ‖quatVecInner (x k) (x ℓ)‖ ^ 2 = c) :
    IsEquiIsoclinic 3 (fun k ↦ quatPureAntiHermSubspace (x k)) := by
  rw [isEquiIsoclinic_iff_exists_basis]
  refine ⟨fun k ↦ quatPureOrthonormalBasis (hnorm k), c ^ 2, sq_nonneg c, fun k ℓ hne ↦ ?_⟩
  rw [crossGramian_quatPure_eq_rotMatrix hnorm, Quaternion.rotMatrix_transpose_mul_self,
    Quaternion.normSq_eq_norm_mul_self, ← sq, hoverlap k ℓ hne]

/-- If $\{x_k\}_{k \in [n]}$ in $\mathbb{H}^d$ is equiangular, then $\{S(x_k)\}_{k \in [n]}$ is
equi-isoclinic in `quatAntiHermitianSubspace d`. -/
theorem thm_cousin_object_a {d n : ℕ} {x : Fin n → QSpace d} (hx : IsQuatEquiangular x) :
    IsEquiIsoclinic 3 (fun k ↦ quatPureAntiHermSubspace (x k)) := by
  rcases (isQuatEquiangular_iff_quatVecInner x).mp hx with ⟨hnorm, c, _, hoverlap⟩
  exact thm_cousin_object_a_of_const_overlap hnorm hoverlap

/-- Ambient-space equi-isoclinic correspondence: if $\{x_k\}_{k \in [n]}$ is equiangular in
$\mathbb{H}^d$, then $\{S(x_k)\}_{k \in [n]}$ is equi-isoclinic in $\mathbb{H}^{d \times d}$. -/
theorem thm_cousin_object_a_ambient {d n : ℕ} {x : Fin n → QSpace d}
    (hx : IsQuatEquiangular x) :
    IsEquiIsoclinic 3 (fun k ↦ quatPureSubspace (x k)) := by
  rcases (isQuatEquiangular_iff_quatVecInner x).mp hx with ⟨hnorm, c, _, hoverlap⟩
  rw [isEquiIsoclinic_iff_exists_basis]
  let e : ∀ k : Fin n, quatPureAntiHermSubspace (x k) ≃ₗᵢ[ℝ] quatPureSubspace (x k) :=
    fun k ↦
      { toFun := fun u ↦ ⟨(u.1 : QuatMatSpace d), u.2⟩
        invFun := fun v ↦ ⟨⟨v.1, quatPureSubspace_le_antiHermitian (x k) v.2⟩, v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        norm_map' := fun _ ↦ rfl }
  refine ⟨fun k ↦ (quatPureOrthonormalBasis (hnorm k)).map (e k), c ^ 2, sq_nonneg c,
    fun k ℓ hne ↦ ?_⟩
  have heq : crossGramian (fun r ↦ (quatPureOrthonormalBasis (hnorm r)).map (e r)) k ℓ =
      crossGramian (fun r ↦ quatPureOrthonormalBasis (hnorm r)) k ℓ := by
    ext a b
    simp only [crossGramian_apply, OrthonormalBasis.map_apply]
    rfl
  rw [heq, crossGramian_quatPure_eq_rotMatrix hnorm, Quaternion.rotMatrix_transpose_mul_self,
    Quaternion.normSq_eq_norm_mul_self, ← sq, hoverlap k ℓ hne]

/-- If unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{H}^d$ form a projective $2$-design, then
$\{S(x_k)\}_{k \in [n]}$ forms a tight fusion frame in the $d(2d + 1)$-dimensional
anti-Hermitian space `quatAntiHermitianSubspace d`. -/
theorem thm_cousin_object_b {d n : ℕ} {x : Fin n → QSpace d}
    (hx : IsQuatProjectiveTwoDesign x) :
    IsTightFusionFrame 3 (fun k ↦ quatPureAntiHermSubspace (x k)) := by
  have hd_pos : 0 < d := hx.d_pos
  rcases (isQuatProjectiveTwoDesign_iff_quatVecInner x).mp hx with ⟨hn_pos, hnorm, _, hm2⟩
  rw [isTightFusionFrame_iff_exists_basis]
  have hdim_eq := finrank_quatAntiHermitianSubspace_eq_mul d
  have hdim_pos : 0 < Module.finrank ℝ (quatAntiHermitianSubspace d) := by
    rw [hdim_eq]; exact Nat.mul_pos hd_pos (by omega)
  refine ⟨hn_pos, hdim_pos, fun k ↦ quatPureOrthonormalBasis (hnorm k), ?_⟩
  have hfrob : ∀ k ℓ : Fin n,
      (∑ a : Fin 3, ∑ b : Fin 3,
        (crossGramian (fun r ↦ quatPureOrthonormalBasis (hnorm r)) k ℓ a b) ^ 2) =
        3 * ‖quatVecInner (x k) (x ℓ)‖ ^ 4 := by
    intro k ℓ
    rw [crossGramian_quatPure_eq_rotMatrix hnorm]
    let w := quatVecInner (x k) (x ℓ)
    have htr : (∑ a : Fin 3, ∑ b : Fin 3, (Quaternion.rotMatrix w a b) ^ 2) =
        ((Quaternion.rotMatrix w)ᵀ * Quaternion.rotMatrix w).trace := by
      rw [Matrix.trace, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by
        rw [Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [sq]
    rw [htr, Quaternion.rotMatrix_transpose_mul_self, Quaternion.normSq_eq_norm_mul_self]
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    ring
  simp_rw [hfrob, ← Finset.mul_sum]
  have hmul : (1 / (n : ℝ) ^ 2) * (3 * ∑ k : Fin n, ∑ ℓ : Fin n, ‖quatVecInner (x k) (x ℓ)‖ ^ 4) =
      3 * ((1 / (n : ℝ) ^ 2) * ∑ k : Fin n, ∑ ℓ : Fin n, ‖quatVecInner (x k) (x ℓ)‖ ^ 4) := by ring
  rw [hmul, hm2, hdim_eq]
  push_cast
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd_pos
  field_simp [hdR.ne']
  ring

/-- Combined equi-isoclinic and tight fusion frame correspondence for $\{S(x_k)\}_{k \in [n]}$
arising from unit vectors $\{x_k\}_{k \in [n]}$ in $\mathbb{H}^d$. -/
theorem thm_cousin_object {d n : ℕ} {x : Fin n → QSpace d} :
    (IsQuatEquiangular x → IsEquiIsoclinic 3 (fun k ↦ quatPureAntiHermSubspace (x k))) ∧
      (IsQuatProjectiveTwoDesign x →
        IsTightFusionFrame 3 (fun k ↦ quatPureAntiHermSubspace (x k))) :=
  ⟨thm_cousin_object_a, thm_cousin_object_b⟩

/-- Every tight projective $2$-design $\{x_k\}_{k \in [n]}$ for $\mathbb{H}^d$ has size
$n = d(2d - 1)$ and determines an equi-isoclinic tight fusion frame of $d(2d - 1)$ subspaces of
dimension $3$ in the $d(2d + 1)$-dimensional real Hilbert space `quatAntiHermitianSubspace d`. -/
theorem cor_tight_quat_two_design_fusion_frame {d n : ℕ} {x : Fin n → QSpace d}
    (hx : IsQuatTightProjectiveTwoDesign x) :
    n = d * (2 * d - 1) ∧
      Module.finrank ℝ (quatAntiHermitianSubspace d) = d * (2 * d + 1) ∧
      IsEquiIsoclinic 3 (fun k ↦ quatPureAntiHermSubspace (x k)) ∧
      IsTightFusionFrame 3 (fun k ↦ quatPureAntiHermSubspace (x k)) := by
  rcases (isDivAlgTightProjectiveTwoDesign_iff x).mp hx with ⟨hx_des, hx_eq⟩
  exact ⟨((isQuatTightProjectiveTwoDesign_iff_card_eq x).mp hx).2,
    finrank_quatAntiHermitianSubspace_eq_mul d,
    thm_cousin_object_a hx_eq,
    thm_cousin_object_b hx_des⟩

end CousinObject

/-! ### 7. Explicit $d = 2$ Regular Simplex Realization (`L1179`: $6$ Subspaces in
$\mathbb{R}^{10}$) -/

section SimplexRealization

private lemma quat_re_star_mul_eq_dot (u v : ℍ[ℝ]) :
    (star u * v).re = u.re * v.re + u.imI * v.imI + u.imJ * v.imJ + u.imK * v.imK := by
  simp

/-- Four vertices of a regular tetrahedron on the unit sphere of pure quaternions
$\mathrm{Im}\,\mathbb{H} \cong \mathbb{R}^3$. -/
def quatTetrahedron : Fin 4 → ℍ[ℝ]
  | 0 => (Real.sqrt 3)⁻¹ • ⟨0, 1, 1, 1⟩
  | 1 => (Real.sqrt 3)⁻¹ • ⟨0, 1, -1, -1⟩
  | 2 => (Real.sqrt 3)⁻¹ • ⟨0, -1, 1, -1⟩
  | 3 => (Real.sqrt 3)⁻¹ • ⟨0, -1, -1, 1⟩

theorem quatTetrahedron_def (s : Fin 4) :
    quatTetrahedron s = match s with
      | 0 => (Real.sqrt 3)⁻¹ • ⟨0, 1, 1, 1⟩
      | 1 => (Real.sqrt 3)⁻¹ • ⟨0, 1, -1, -1⟩
      | 2 => (Real.sqrt 3)⁻¹ • ⟨0, -1, 1, -1⟩
      | 3 => (Real.sqrt 3)⁻¹ • ⟨0, -1, -1, 1⟩ := by
  fin_cases s <;> rfl

private lemma quatTetrahedron_re (s : Fin 4) : (quatTetrahedron s).re = 0 := by
  fin_cases s <;> simp [quatTetrahedron]

private lemma quatTetrahedron_star_mul_re (s t : Fin 4) :
    (star (quatTetrahedron s) * quatTetrahedron t).re = if s = t then 1 else -1 / 3 := by
  have hsq : ((Real.sqrt 3)⁻¹ : ℝ) ^ 2 = 1 / 3 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  fin_cases s <;> fin_cases t <;>
    simp [quatTetrahedron] <;>
    nlinarith [hsq]

private lemma star_real_smul (r : ℝ) (q : ℍ[ℝ]) : star (r • q) = r • star q := by
  ext <;> simp

/-- Five vertices of a regular $4$-simplex on the unit sphere $S^3 \subset \mathbb{H}$. -/
def quatFourSimplex : Fin 5 → ℍ[ℝ] :=
  Fin.cons 1 fun s : Fin 4 ↦
    (-1 / 4 : ℝ) • (1 : ℍ[ℝ]) + (Real.sqrt 15 / 4) • quatTetrahedron s

theorem quatFourSimplex_def :
    quatFourSimplex = Fin.cons 1 (fun s : Fin 4 ↦
      (-1 / 4 : ℝ) • (1 : ℍ[ℝ]) + (Real.sqrt 15 / 4) • quatTetrahedron s) := by rfl

private lemma quatFourSimplex_star_mul_re (r₁ r₂ : Fin 5) :
    (star (quatFourSimplex r₁) * quatFourSimplex r₂).re = if r₁ = r₂ then 1 else -1 / 4 := by
  have hsq15 : (Real.sqrt 15 / 4 : ℝ) ^ 2 = 15 / 16 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine Fin.cases ?_ (fun s₁ ↦ ?_) r₁ <;> refine Fin.cases ?_ (fun s₂ ↦ ?_) r₂
  · simp [quatFourSimplex]
  · simp [quatFourSimplex, quatTetrahedron_re, (Fin.succ_ne_zero s₂).symm]
  · simp [quatFourSimplex, quatTetrahedron_re]
  · simp only [quatFourSimplex, Fin.cons_succ, Fin.succ_inj]
    have hexp :
        (star ((-1 / 4 : ℝ) • (1 : ℍ[ℝ]) + (Real.sqrt 15 / 4) • quatTetrahedron s₁) *
            ((-1 / 4 : ℝ) • (1 : ℍ[ℝ]) + (Real.sqrt 15 / 4) • quatTetrahedron s₂)).re =
          (1 / 16 : ℝ) + (Real.sqrt 15 / 4) ^ 2 *
            (star (quatTetrahedron s₁) * quatTetrahedron s₂).re := by
      rw [quat_re_star_mul_eq_dot, quat_re_star_mul_eq_dot]
      simp [quatTetrahedron_re]
      ring
    rw [hexp, hsq15, quatTetrahedron_star_mul_re]
    split_ifs <;> norm_num

private lemma quatFourSimplex_norm_sq (r : Fin 5) : ‖quatFourSimplex r‖ ^ 2 = 1 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, ← Quaternion.re_coe (Quaternion.normSq _),
    ← Quaternion.star_mul_self, quatFourSimplex_star_mul_re]
  simp

/-- Six unit vectors in $\mathbb{H}^2$ corresponding to the vertices of a regular $5$-simplex in
$\mathbb{HP}^1 \cong S^4$, forming an explicit tight projective $2$-design. -/
def quatSimplexTwo : Fin 6 → QSpace 2 :=
  Fin.cons (WithLp.toLp 2 ![1, 0]) fun r : Fin 5 ↦
    WithLp.toLp 2 ![Real.sqrt (2 / 5) • (1 : ℍ[ℝ]), Real.sqrt (3 / 5) • quatFourSimplex r]

theorem quatSimplexTwo_def :
    quatSimplexTwo = Fin.cons (WithLp.toLp 2 ![1, 0]) (fun r : Fin 5 ↦
      WithLp.toLp 2 ![Real.sqrt (2 / 5) • (1 : ℍ[ℝ]), Real.sqrt (3 / 5) • quatFourSimplex r]) := by
  rfl

/-- Every vector in `quatSimplexTwo` has unit $L^2$ norm. -/
theorem norm_quatSimplexTwo (k : Fin 6) : ‖quatSimplexTwo k‖ = 1 := by
  have hsq : ‖quatSimplexTwo k‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    refine Fin.cases ?_ (fun r ↦ ?_) k
    · simp [quatSimplexTwo]
    · simp only [quatSimplexTwo, Fin.cons_succ, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs, mul_pow,
        quatFourSimplex_norm_sq]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      norm_num
  nlinarith [norm_nonneg (quatSimplexTwo k)]

/-- Every distinct pair in `quatSimplexTwo` has squared overlap $|x_k^* x_\ell|^2 = 2 / 5$. -/
theorem quatSimplexTwo_overlap {k ℓ : Fin 6} (hne : k ≠ ℓ) :
    ‖quatVecInner (quatSimplexTwo k) (quatSimplexTwo ℓ)‖ ^ 2 = 2 / 5 := by
  rw [quatVecInner_def, Fin.sum_univ_two]
  revert hne
  refine Fin.cases ?_ (fun r₁ ↦ ?_) k <;> refine Fin.cases ?_ (fun r₂ ↦ ?_) ℓ
  · intro hne
    exact False.elim (hne rfl)
  · intro _
    simp only [quatSimplexTwo, Fin.cons_zero, Fin.cons_succ, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_one, one_mul, star_zero, zero_mul, add_zero,
      norm_smul, norm_one, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by positivity)
  · intro _
    simp only [quatSimplexTwo, Fin.cons_zero, Fin.cons_succ, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_real_smul, star_one, mul_one,
      mul_zero, add_zero, norm_smul, norm_one, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt (by positivity)
  · intro hne
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (congrArg Fin.succ h)
    simp only [quatSimplexTwo, Fin.cons_succ, PiLp.toLp_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hterm1 : star (Real.sqrt (2 / 5) • (1 : ℍ[ℝ])) * (Real.sqrt (2 / 5) • (1 : ℍ[ℝ])) =
        (2 / 5 : ℝ) • (1 : ℍ[ℝ]) := by
      rw [star_real_smul, star_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        one_mul, smul_smul, ← sq, Real.sq_sqrt (by positivity)]
    have hterm2 : star (Real.sqrt (3 / 5) • quatFourSimplex r₁) *
          (Real.sqrt (3 / 5) • quatFourSimplex r₂) =
        (3 / 5 : ℝ) • (star (quatFourSimplex r₁) * quatFourSimplex r₂) := by
      rw [star_real_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul,
        ← sq, Real.sq_sqrt (by positivity)]
    rw [hterm1, hterm2]
    let q := star (quatFourSimplex r₁) * quatFourSimplex r₂
    have hq_re : q.re = -1 / 4 := by
      have h := quatFourSimplex_star_mul_re r₁ r₂
      simpa [q, hr_ne] using h
    have hq_norm : Quaternion.normSq q = 1 := by
      simp only [q, map_mul, Quaternion.normSq_star, Quaternion.normSq_eq_norm_mul_self,
        ← sq, quatFourSimplex_norm_sq]
      norm_num
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self]
    have hnorm_lin : Quaternion.normSq ((2 / 5 : ℝ) • (1 : ℍ[ℝ]) + (3 / 5 : ℝ) • q) =
        (2 / 5 : ℝ) ^ 2 + 2 * (2 / 5) * (3 / 5) * q.re + (3 / 5) ^ 2 * Quaternion.normSq q := by
      simp [Quaternion.normSq_def']
      ring
    rw [hnorm_lin, hq_re, hq_norm]
    norm_num

/-- `quatSimplexTwo` is a tight projective $2$-design for $\mathbb{H}^2$. -/
theorem isQuatTightProjectiveTwoDesign_quatSimplexTwo :
    IsQuatTightProjectiveTwoDesign quatSimplexTwo := by
  refine (isDivAlgTightProjectiveTwoDesign_iff quatSimplexTwo).mpr
    ⟨(isQuatProjectiveTwoDesign_iff_quatVecInner quatSimplexTwo).mpr ?_,
      (isQuatEquiangular_iff_quatVecInner quatSimplexTwo).mpr
        ⟨norm_quatSimplexTwo, 2 / 5, by norm_num, fun _ _ hne ↦ quatSimplexTwo_overlap hne⟩⟩
  have hdiag : ∀ k : Fin 6, ‖quatVecInner (quatSimplexTwo k) (quatSimplexTwo k)‖ ^ 2 = 1 := by
    intro k
    rw [quatVecInner_self, Quaternion.norm_coe, norm_quatSimplexTwo]
    norm_num
  have hpair2 : ∀ k ℓ : Fin 6,
      ‖quatVecInner (quatSimplexTwo k) (quatSimplexTwo ℓ)‖ ^ 2 = if k = ℓ then 1 else 2 / 5 := by
    intro k ℓ
    split_ifs with h
    · subst h; exact hdiag k
    · exact quatSimplexTwo_overlap h
  have hpair4 : ∀ k ℓ : Fin 6,
      ‖quatVecInner (quatSimplexTwo k) (quatSimplexTwo ℓ)‖ ^ 4 =
        if k = ℓ then 1 else 4 / 25 := by
    intro k ℓ
    have h4 : ‖quatVecInner (quatSimplexTwo k) (quatSimplexTwo ℓ)‖ ^ 4 =
        (‖quatVecInner (quatSimplexTwo k) (quatSimplexTwo ℓ)‖ ^ 2) ^ 2 := by ring
    rw [h4, hpair2]
    split_ifs <;> norm_num
  refine ⟨by decide, norm_quatSimplexTwo, ?_, ?_⟩
  · simp_rw [hpair2]
    norm_num [Fin.sum_univ_six]
  · simp_rw [hpair4]
    norm_num [Fin.sum_univ_six]

/-- Explicit family of $6$ subspaces $\{S(x_k)\}_{k \in [6]}$ of dimension $3$ in the
$10$-dimensional real Hilbert space `quatAntiHermitianSubspace 2`. -/
def quatSimplexTwoSubspaces : Fin 6 → Submodule ℝ (quatAntiHermitianSubspace 2) :=
  fun k ↦ quatPureAntiHermSubspace (quatSimplexTwo k)

theorem quatSimplexTwoSubspaces_def (k : Fin 6) :
    quatSimplexTwoSubspaces k = quatPureAntiHermSubspace (quatSimplexTwo k) := by rfl

/-- The $6$ subspaces `quatSimplexTwoSubspaces` have dimension $3$ and form an equi-isoclinic
tight fusion frame in the $10$-dimensional anti-Hermitian space `quatAntiHermitianSubspace 2`. -/
theorem quatSimplexTwo_equiIsoclinic_tightFusionFrame :
    Module.finrank ℝ (quatAntiHermitianSubspace 2) = 10 ∧
      (∀ k, Module.finrank ℝ (quatSimplexTwoSubspaces k) = 3) ∧
      IsEquiIsoclinic 3 quatSimplexTwoSubspaces ∧
      IsTightFusionFrame 3 quatSimplexTwoSubspaces := by
  have hcor := cor_tight_quat_two_design_fusion_frame isQuatTightProjectiveTwoDesign_quatSimplexTwo
  refine ⟨by simp, fun k ↦ ?_, hcor.2.2.1, hcor.2.2.2⟩
  apply finrank_quatPureAntiHermSubspace
  intro h0
  have hn := norm_quatSimplexTwo k
  rw [h0, norm_zero] at hn
  exact zero_ne_one hn

end SimplexRealization

end Papers.arxiv_2101_11756
