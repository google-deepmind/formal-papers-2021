module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Hongying Liu, Yong Xia,
"On Local Minimizers of Quadratically Constrained Nonconvex Homogeneous Quadratic Optimization
with at Most Two Constraints", arXiv:2107.05816 (v2), https://arxiv.org/abs/2107.05816.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_05816.Defs
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Homogenized (TRS) and (GCDT) Counterexamples to Second-Order Necessity

Formalization of the first half of Section 5 of
`HCDT_20200429.tex` (`arXiv:2107.05816v2`):
1. Theorem `\ref{th:trsFL}`: characterization of when homogenized `(TRS)` has a strict global
   minimizer failing the standard second-order sufficient condition
   (`trs_homog_strictGlobalMin_not_ssoc_iff`).
2. Observation 5.2 & Example `\ref{ex:cdt}`: `exCdtStar = !₂[-1, 0, 0]` is a strict local
   non-global minimizer of the inhomogeneous `(GCDT)` instance `\eqref{eq:ex_cdt}` where LICQ
   holds with multipliers `α = 0, β = 5` and strict complementarity / SSOC fail
   (`exCdt_strictLocalNonGlobalMin`, `exCdt_licq_kkt_not_ssoc`,
   `obs52_gcdt_strictLocalNonGlobalMin_not_ssoc`).

## Main declarations

- `Papers.arxiv_2107_05816.trs_homog_strictGlobalMin_not_ssoc_iff`
- `Papers.arxiv_2107_05816.gcdtProgram`, `Papers.arxiv_2107_05816.exCdtQ₀`, `exCdtB₀`,
  `exCdtC₀`, `exCdtObj`, `exCdtQ₁`, `exCdtB₁`, `exCdtC₁`, `exCdtQ₂`, `exCdtB₂`, `exCdtC₂`,
  `exCdtFeasibleSet`, `exCdtStar`, `exCdtProgram`
- `Papers.arxiv_2107_05816.exCdt_strictLocalNonGlobalMin`,
  `Papers.arxiv_2107_05816.exCdt_licq_kkt_not_ssoc`,
  `Papers.arxiv_2107_05816.obs52_gcdt_strictLocalNonGlobalMin_not_ssoc`

## Source correspondence & formalization notes

Formalizes Theorem `\ref{th:trsFL}`, Observation 5.2, and Example `\ref{ex:cdt}` in Section 5
(`arXiv:2107.05816v2`). Note: at `HCDT_20200429.tex:1234`, `q₀(x*) = -13 / 8` rather than `-1`
(omitting `-10 * (1 / 4)² = -5 / 8`); `-13 / 8 > -45 / 8` and non-globality remain valid.
-/

public section

namespace Papers.arxiv_2107_05816

open Filter Matrix Optimization Set
open scoped Topology BigOperators InnerProductSpace

/-! ### 1. Homogenized (TRS): Strict Global Minimizer Failing SSOC -/

section Theorem5_1

private noncomputable def trsInl {n : Type*} (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    EuclideanSpace ℝ n := WithLp.toLp 2 (w.ofLp ∘ Sum.inl)
private noncomputable def trsPair {n : Type*} (y : EuclideanSpace ℝ n) (z : ℝ) :
    EuclideanSpace ℝ (n ⊕ Unit) := WithLp.toLp 2 (Sum.elim y.ofLp (fun _ ↦ z))
private lemma trsPair_trsInl {n : Type*} (w : EuclideanSpace ℝ (n ⊕ Unit)) :
    trsPair (trsInl w) (w (Sum.inr ())) = w := by ext (i | u) <;> [rfl; (cases u; rfl)]
private lemma trsPair_add {n : Type*} (y₁ y₂ : EuclideanSpace ℝ n) (z₁ z₂ : ℝ) :
    trsPair y₁ z₁ + trsPair y₂ z₂ = trsPair (y₁ + y₂) (z₁ + z₂) := by
  ext (i | u) <;> [rfl; (cases u; rfl)]
private lemma trsPair_continuous {n : Type*} (z : ℝ) :
    Continuous (fun y : EuclideanSpace ℝ n ↦ trsPair y z) :=
  (PiLp.continuous_toLp (p := 2) (β := fun _ : n ⊕ Unit ↦ ℝ)).comp (continuous_pi fun k ↦ by
    cases k with | inl i => exact PiLp.continuous_apply 2 _ i | inr _ => exact continuous_const)
private lemma quadForm_trsHomogA₀_trsPair {n : Type*} [Fintype n] (Q : Matrix n n ℝ)
    (b : n → ℝ) (y : EuclideanSpace ℝ n) (z : ℝ) :
    quadForm (trsHomogA₀ Q b) (trsPair y z) = y.ofLp ⬝ᵥ Q *ᵥ y.ofLp + 2 * z * (b ⬝ᵥ y.ofLp) := by
  simpa [trsPair, Function.comp_def] using quadForm_trsHomogA₀ Q b (trsPair y z)
private lemma trsHomogA₁_dot_trsPair {n : Type*} [Fintype n]
    (v y : EuclideanSpace ℝ n) (a z : ℝ) :
    (trsPair v a).ofLp ⬝ᵥ trsHomogA₁ *ᵥ (trsPair y z).ofLp = a * z := by
  have h := quadForm_add trsHomogA₁_isSymm (trsPair y z) (trsPair v a)
  have hr : ∀ (w : EuclideanSpace ℝ n) (c : ℝ),
      (trsPair w c).ofLp (Sum.inr ()) = c := fun _ _ ↦ rfl
  rw [trsPair_add, quadForm_trsHomogA₁, quadForm_trsHomogA₁, quadForm_trsHomogA₁, hr, hr, hr] at h
  linarith
private lemma trsHomogA₂_dot_trsPair {n : Type*} [Fintype n] [DecidableEq n]
    (v y : EuclideanSpace ℝ n) (a z : ℝ) :
    (trsPair v a).ofLp ⬝ᵥ trsHomogA₂ *ᵥ (trsPair y z).ofLp = v.ofLp ⬝ᵥ y.ofLp := by
  have h := quadForm_add trsHomogA₂_isSymm (trsPair y z) (trsPair v a)
  have hl : ∀ (w : EuclideanSpace ℝ n) (c : ℝ), (trsPair w c).ofLp ∘ Sum.inl = w.ofLp :=
    fun _ _ ↦ rfl
  rw [trsPair_add, quadForm_trsHomogA₂, quadForm_trsHomogA₂, quadForm_trsHomogA₂, hl, hl, hl,
    WithLp.ofLp_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_comm y.ofLp v.ofLp] at h
  linarith
private lemma trsHomogA₀_dot_trsPair {n : Type*} [Fintype n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) (v y : EuclideanSpace ℝ n) (a z : ℝ) :
    (trsPair v a).ofLp ⬝ᵥ trsHomogA₀ Q b *ᵥ (trsPair y z).ofLp =
      v.ofLp ⬝ᵥ Q *ᵥ y.ofLp + a * (b ⬝ᵥ y.ofLp) + z * (b ⬝ᵥ v.ofLp) := by
  have h := quadForm_add (trsHomogA₀_isSymm hQ b) (trsPair y z) (trsPair v a)
  rw [trsPair_add, quadForm_trsHomogA₀_trsPair, quadForm_trsHomogA₀_trsPair,
    quadForm_trsHomogA₀_trsPair, WithLp.ofLp_add, mulVec_add, add_dotProduct, dotProduct_add,
    dotProduct_add, dotProduct_add, show y.ofLp ⬝ᵥ Q *ᵥ v.ofLp = v.ofLp ⬝ᵥ Q *ᵥ y.ofLp by
      rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]] at h
  linarith
private lemma mem_qq2FeasibleSet_trsPair_iff {n : Type*} [Fintype n] [DecidableEq n]
    (y : EuclideanSpace ℝ n) (z : ℝ) :
    trsPair y z ∈ qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n)) ↔
      z ^ 2 = 1 ∧ ‖y‖ ^ 2 ≤ 1 := by
  rw [mem_qq2FeasibleSet_trsHomog_iff, ← quadForm_one]
  simp [trsPair, Function.comp_def, quadForm_apply]
private lemma trsHomog_mulVec_trsPair_inl {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) (α β : ℝ) (y : EuclideanSpace ℝ n)
    (z : ℝ) (i : n) :
    ((trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsPair y z).ofLp) (Sum.inl i) =
      (((Q + β • 1) *ᵥ y.ofLp : n → ℝ) + z • b) i := by
  let ei : EuclideanSpace ℝ n := WithLp.toLp 2 (fun j ↦ if j = i then 1 else 0)
  have hlhs : ((trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsPair y z).ofLp)
      (Sum.inl i) = (trsPair ei 0).ofLp ⬝ᵥ
        ((trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsPair y z).ofLp) := by
    simp [trsPair, ei, dotProduct, Fintype.sum_sum_type]
  have hei_dot : ∀ w : n → ℝ, ei.ofLp ⬝ᵥ w = w i := fun w ↦ by simp [ei, dotProduct]
  rw [hlhs, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, trsHomogA₀_dot_trsPair hQ,
    trsHomogA₁_dot_trsPair, trsHomogA₂_dot_trsPair, dotProduct_comm b ei.ofLp, hei_dot, hei_dot,
    hei_dot]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mulVec, smul_mulVec, one_mulVec]; ring
private lemma trsHomog_mulVec_trsPair_inr {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) (α β : ℝ) (y : EuclideanSpace ℝ n) (z : ℝ) :
    ((trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsPair y z).ofLp) (Sum.inr ()) =
      b ⬝ᵥ y.ofLp + α * z := by
  have hlhs : ((trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsPair y z).ofLp)
      (Sum.inr ()) = (trsPair (0 : EuclideanSpace ℝ n) 1).ofLp ⬝ᵥ
        ((trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsPair y z).ofLp) := by
    simp [trsPair, dotProduct, Fintype.sum_sum_type]
  rw [hlhs, add_mulVec, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_add,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, trsHomogA₀_dot_trsPair hQ,
    trsHomogA₁_dot_trsPair, trsHomogA₂_dot_trsPair]
  simp
private lemma trsHomog_quadForm_trsPair {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (b : n → ℝ) (α β : ℝ) (y : EuclideanSpace ℝ n) (z : ℝ) :
    (trsPair y z).ofLp ⬝ᵥ
        (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsPair y z).ofLp =
      y.ofLp ⬝ᵥ (Q + β • 1) *ᵥ y.ofLp + 2 * z * (b ⬝ᵥ y.ofLp) + α * z ^ 2 := by
  rw [← quadForm_apply, quadForm_add_matrix, quadForm_add_matrix, quadForm_smul_matrix,
    quadForm_smul_matrix, quadForm_trsHomogA₀_trsPair, quadForm_trsHomogA₁, quadForm_trsHomogA₂,
    add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  simp [trsPair, Function.comp_def]; ring
private lemma trs_inner_sum_basis {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (S : Finset n) (a : n → ℝ) (y : EuclideanSpace ℝ n) :
    ⟪∑ i ∈ S, a i • hQ.eigenvectorBasis i, y⟫_ℝ =
      ∑ i ∈ S, a i * ⟪hQ.eigenvectorBasis i, y⟫_ℝ := by
  simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
private lemma trs_inner_basis_sum {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (k : n) (S : Finset n) (a : n → ℝ) :
    ⟪hQ.eigenvectorBasis k, ∑ i ∈ S, a i • hQ.eigenvectorBasis i⟫_ℝ =
      if k ∈ S then a k else 0 := by
  simp only [inner_sum, inner_smul_right,
    orthonormal_iff_ite.mp hQ.eigenvectorBasis.orthonormal k, mul_ite, mul_one, mul_zero]
  exact Finset.sum_ite_eq S k a
private lemma ofLp_dotProduct_self {n : Type*} [Fintype n] (y : EuclideanSpace ℝ n) :
    y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
private lemma trs_norm_sq_sum_basis {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (S : Finset n) (a : n → ℝ) :
    ‖∑ i ∈ S, a i • hQ.eigenvectorBasis i‖ ^ 2 = ∑ i ∈ S, a i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, trs_inner_sum_basis]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [trs_inner_basis_sum, ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; ring
private lemma trs_inner_add_smul_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (y : EuclideanSpace ℝ n) (β : ℝ) (i : n) :
    ⟪hQ.eigenvectorBasis i, WithLp.toLp 2 ((Q + β • 1) *ᵥ y.ofLp)⟫_ℝ =
      (hQ.eigenvalues i + β) * ⟪hQ.eigenvectorBasis i, y⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_toLp,
    dotProduct_comm _ (hQ.eigenvectorBasis i).ofLp, dotProduct_mulVec, ← mulVec_transpose,
    ((isHermitian_iff_isSymm.mp hQ).add (isSymm_one.smul β)).eq, add_mulVec, smul_mulVec,
    one_mulVec, hQ.mulVec_eigenvectorBasis i, ← add_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_comm, ← star_trivial (hQ.eigenvectorBasis i).ofLp,
    ← EuclideanSpace.inner_eq_star_dotProduct]
private lemma trs_inner_mul_sum {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (x y : EuclideanSpace ℝ n) :
    ⟪x, y⟫_ℝ = ∑ i : n, ⟪hQ.eigenvectorBasis i, x⟫_ℝ * ⟪hQ.eigenvectorBasis i, y⟫_ℝ := by
  conv_lhs => rw [(hQ.eigenvectorBasis.sum_repr' x).symm]
  exact trs_inner_sum_basis hQ Finset.univ _ y
private lemma trs_eigen_parseval {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (y : EuclideanSpace ℝ n) :
    ‖y‖ ^ 2 = ∑ i : n, ⟪hQ.eigenvectorBasis i, y⟫_ℝ ^ 2 ∧
      ∀ (β : ℝ), y.ofLp ⬝ᵥ (Q + β • 1) *ᵥ y.ofLp =
        ∑ i : n, (hQ.eigenvalues i + β) * ⟪hQ.eigenvectorBasis i, y⟫_ℝ ^ 2 := by
  refine ⟨(congr_arg (fun v ↦ ‖v‖ ^ 2) (hQ.eigenvectorBasis.sum_repr' y)).symm.trans
      (trs_norm_sq_sum_basis hQ Finset.univ _), fun β ↦ ?_⟩
  rw [show y.ofLp ⬝ᵥ (Q + β • 1) *ᵥ y.ofLp = ⟪y, WithLp.toLp 2 ((Q + β • 1) *ᵥ y.ofLp)⟫_ℝ by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm],
    trs_inner_mul_sum hQ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [trs_inner_add_smul_mulVec]; ring
private lemma trs_quad_shift_identity {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) {b : n → ℝ} {yStar y : EuclideanSpace ℝ n}
    {zStar β : ℝ} (hyStar : ‖yStar‖ ^ 2 = 1)
    (hgrad : (Q + β • 1) *ᵥ yStar.ofLp + zStar • b = 0) :
    (y.ofLp ⬝ᵥ Q *ᵥ y.ofLp + 2 * zStar * (b ⬝ᵥ y.ofLp)) -
        (yStar.ofLp ⬝ᵥ Q *ᵥ yStar.ofLp + 2 * zStar * (b ⬝ᵥ yStar.ofLp)) =
      (y - yStar).ofLp ⬝ᵥ (Q + β • 1) *ᵥ (y - yStar).ofLp + β * (1 - ‖y‖ ^ 2) := by
  have hH : (Q + β • (1 : Matrix n n ℝ)).IsSymm := hQ.add (isSymm_one.smul β)
  have hsub := quadForm_sub hH y yStar
  simp only [quadForm_apply, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul, ofLp_dotProduct_self, hyStar, mul_one] at hsub ⊢
  have hdot_symm : ∀ w : EuclideanSpace ℝ n,
      yStar.ofLp ⬝ᵥ (Q + β • 1) *ᵥ w.ofLp = -(zStar * (b ⬝ᵥ w.ofLp)) := fun w ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm,
      eq_neg_of_add_eq_zero_left hgrad, dotProduct_neg, dotProduct_smul, smul_eq_mul,
      dotProduct_comm]
  have h1 := hdot_symm yStar; have h2' := hdot_symm y
  simp only [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    (ofLp_dotProduct_self yStar).trans hyStar, mul_one] at h1 h2'
  linarith

private lemma trs_kkt_of_globalMin {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (b : EuclideanSpace ℝ n)
    {lam₁ : ℝ} (hlam₁_neg : lam₁ < 0) (hi₀ : ∃ i₀ : n, hQ.eigenvalues i₀ = lam₁)
    {wStar : EuclideanSpace ℝ (n ⊕ Unit)}
    (hglob : IsGlobalMinOn (quadForm (trsHomogA₀ Q b.ofLp))
      (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) wStar) :
    wStar (Sum.inr ()) ^ 2 = 1 ∧ ‖trsInl wStar‖ ^ 2 = 1 ∧
      (qq2Program (trsHomogA₀ Q b.ofLp) trsHomogA₁ trsHomogA₂).HasLICQ wStar ∧
      ∃ α β : ℝ, -lam₁ ≤ β ∧
        (trsHomogA₀ Q b.ofLp + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ wStar.ofLp = 0 ∧
        (Q + β • 1).PosSemidef := by
  have hQ_symm : Q.IsSymm := isHermitian_iff_isSymm.mp hQ
  let yStar := trsInl wStar; let zStar := wStar (Sum.inr ())
  have hwStar_eq : wStar = trsPair yStar zStar := (trsPair_trsInl wStar).symm
  have hfeas := hglob.mem; rw [hwStar_eq, mem_qq2FeasibleSet_trsPair_iff] at hfeas
  obtain ⟨hz2, hy2_le⟩ := hfeas
  have hy2_eq : ‖yStar‖ ^ 2 = 1 := by
    by_contra hy_ne
    have hy_lt : ‖yStar‖ < 1 := by
      have : ‖yStar‖ ^ 2 < 1 := lt_of_le_of_ne hy2_le hy_ne; nlinarith [norm_nonneg yStar]
    obtain ⟨i₀, hi₀_eq⟩ := hi₀
    let u₀ := hQ.eigenvectorBasis i₀; let g := Q *ᵥ yStar.ofLp + zStar • b.ofLp
    let v : EuclideanSpace ℝ n := if 0 ≤ g ⬝ᵥ u₀.ofLp then -u₀ else u₀
    have ⟨hv_norm, hv_dir, hv_mul⟩ :
        ‖v‖ = 1 ∧ g ⬝ᵥ v.ofLp ≤ 0 ∧ Q *ᵥ v.ofLp = lam₁ • v.ofLp := by
      have hu₀_n : ‖u₀‖ = 1 := hQ.eigenvectorBasis.orthonormal.1 i₀
      have hu₀_m : Q *ᵥ u₀.ofLp = lam₁ • u₀.ofLp := hi₀_eq ▸ hQ.mulVec_eigenvectorBasis i₀
      dsimp only [v]; split_ifs with h
      · exact ⟨by simp [hu₀_n], by simp [h],
          by rw [WithLp.ofLp_neg, mulVec_neg, hu₀_m, smul_neg]⟩
      · exact ⟨hu₀_n, le_of_not_ge h, hu₀_m⟩
    have hvQv : v.ofLp ⬝ᵥ Q *ᵥ v.ofLp = lam₁ := by
      rw [hv_mul, dotProduct_smul, smul_eq_mul, ofLp_dotProduct_self, hv_norm, one_pow, mul_one]
    let t : ℝ := 1 - ‖yStar‖; have ht_pos : 0 < t := sub_pos.mpr hy_lt
    have hnorm_le : ‖yStar + t • v‖ ≤ 1 := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm]; dsimp [t]; ring)
    have hmin_t := hglob.isMinOn ((mem_qq2FeasibleSet_trsPair_iff (yStar + t • v) zStar).mpr
      ⟨hz2, by nlinarith [norm_nonneg (yStar + t • v)]⟩)
    change quadForm (trsHomogA₀ Q b.ofLp) wStar ≤
      quadForm (trsHomogA₀ Q b.ofLp) (trsPair (yStar + t • v) zStar) at hmin_t
    rw [hwStar_eq, quadForm_trsHomogA₀_trsPair, quadForm_trsHomogA₀_trsPair,
      ← quadForm_apply Q (yStar + t • v), quadForm_add_smul hQ_symm yStar v t] at hmin_t
    have hsub := sub_nonneg.mpr hmin_t; have hcomm := dotProduct_comm v.ofLp (Q *ᵥ yStar.ofLp)
    simp only [quadForm_apply, WithLp.ofLp_add, WithLp.ofLp_smul, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hvQv] at hsub
    have hdiff_nn : 0 ≤ 2 * t * (g ⬝ᵥ v.ofLp) + t ^ 2 * lam₁ := by
      simp only [g, add_dotProduct, smul_dotProduct, smul_eq_mul] at hcomm ⊢
      rw [hcomm] at hsub; linarith
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * t) hv_dir,
      mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) hlam₁_neg]
  have hq2 : quadForm (trsHomogA₂ (n := n)) wStar = 1 := by
    rw [hwStar_eq, quadForm_trsHomogA₂]; exact (ofLp_dotProduct_self yStar).trans hy2_eq
  have hlicq : (qq2Program (trsHomogA₀ Q b.ofLp) trsHomogA₁ trsHomogA₂).HasLICQ wStar := by
    rw [qq2Program_hasLICQ_iff_of_eq (trsHomogA₀ Q b.ofLp) trsHomogA₁_isSymm trsHomogA₂_isSymm
      hq2, Fintype.linearIndependent_iff]; intro c hc
    have hc_dot : ∀ (v : EuclideanSpace ℝ n) (a : ℝ),
        c 0 * (a * zStar) + c 1 * (v.ofLp ⬝ᵥ yStar.ofLp) = 0 := fun v a ↦ by
      have hd := congr_arg ((trsPair v a).ofLp ⬝ᵥ ·) hc
      simp only [Fin.sum_univ_two, dotProduct_add, dotProduct_smul, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, hwStar_eq, trsHomogA₁_dot_trsPair,
        trsHomogA₂_dot_trsPair, dotProduct_zero] at hd
      exact hd
    have hc0 : c 0 = 0 := by
      have h := hc_dot 0 1
      rw [one_mul, WithLp.ofLp_zero, zero_dotProduct, mul_zero, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right fun (h0 : zStar = 0) ↦ by
        rw [h0, zero_pow two_ne_zero] at hz2; norm_num at hz2
    have hc1 : c 1 = 0 := by
      have h := hc_dot yStar 0
      rw [zero_mul, mul_zero, zero_add, ofLp_dotProduct_self, hy2_eq, mul_one] at h; exact h
    intro k; fin_cases k <;> assumption
  obtain ⟨α, β, hβ_nn, hgrad, _, hsec_pos, hsec_zero⟩ :=
    exists_kkt_secondOrder_of_isLocalMinOn_qq2 (trsHomogA₀_isSymm hQ_symm b.ofLp)
      trsHomogA₁_isSymm trsHomogA₂_isSymm hglob.mem hq2 hglob.isLocalMinOn hlicq
  have hgrad_y : (Q + β • 1) *ᵥ yStar.ofLp + zStar • b.ofLp = 0 := by
    ext i; have hi := congr_fun hgrad (Sum.inl i)
    rwa [hwStar_eq, trsHomog_mulVec_trsPair_inl hQ_symm] at hi
  have hpsd : (Q + β • 1).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr (hQ_symm.add (isSymm_one.smul β))) fun u ↦ ?_
    rw [star_trivial]; let v : EuclideanSpace ℝ n := WithLp.toLp 2 u
    change 0 ≤ v.ofLp ⬝ᵥ (Q + β • 1) *ᵥ v.ofLp
    by_cases hv : v.ofLp ⬝ᵥ yStar.ofLp = 0
    · let vp := trsPair v 0
      have hv1 : vp.ofLp ⬝ᵥ trsHomogA₁ *ᵥ wStar.ofLp = 0 := by
        rw [show vp = trsPair v 0 from rfl, hwStar_eq, trsHomogA₁_dot_trsPair, zero_mul]
      have hv2 : vp.ofLp ⬝ᵥ trsHomogA₂ *ᵥ wStar.ofLp = 0 := by
        rw [show vp = trsPair v 0 from rfl, hwStar_eq, trsHomogA₂_dot_trsPair]; exact hv
      have hsec_v := (eq_or_lt_of_le hβ_nn).elim
        (fun h ↦ hsec_zero h.symm vp hv1 hv2.le) (fun h ↦ hsec_pos h vp hv1 hv2)
      rw [trsHomog_quadForm_trsPair] at hsec_v; linarith
    · have hv2_pos :=
        sq_pos_of_pos (norm_pos_iff.mpr fun (h0 : v = 0) ↦ hv (by simp [h0]))
      let s : ℝ := -2 * (v.ofLp ⬝ᵥ yStar.ofLp) / ‖v‖ ^ 2
      have hs_ne : s ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hv) hv2_pos.ne'
      let y := yStar + s • v
      have hy_norm : ‖y‖ ^ 2 = 1 := by
        rw [← quadForm_one, quadForm_add_smul isSymm_one yStar v s, quadForm_one, quadForm_one,
          hy2_eq, one_mulVec]; dsimp [s]; field_simp [hv2_pos.ne']; ring
      have hmin_y :=
        hglob.isMinOn ((mem_qq2FeasibleSet_trsPair_iff y zStar).mpr ⟨hz2, hy_norm.le⟩)
      change quadForm (trsHomogA₀ Q b.ofLp) wStar ≤
        quadForm (trsHomogA₀ Q b.ofLp) (trsPair y zStar) at hmin_y
      rw [hwStar_eq, quadForm_trsHomogA₀_trsPair, quadForm_trsHomogA₀_trsPair] at hmin_y
      have hshift := trs_quad_shift_identity hQ_symm hy2_eq hgrad_y (y := y)
      rw [hy_norm, sub_self, mul_zero, add_zero, show (y - yStar).ofLp = s • v.ofLp by simp [y],
        mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hshift
      nlinarith [mul_self_pos.mpr hs_ne, sub_nonneg.mpr hmin_y]
  refine ⟨hz2, hy2_eq, hlicq, α, β, ?_, hgrad, hpsd⟩
  obtain ⟨i₀, hi₀_eq⟩ := hi₀
  have hnn := hpsd.dotProduct_mulVec_nonneg (hQ.eigenvectorBasis i₀).ofLp
  rw [star_trivial, (trs_eigen_parseval hQ (hQ.eigenvectorBasis i₀)).2 β] at hnn
  simp only [orthonormal_iff_ite.mp hQ.eigenvectorBasis.orthonormal _ i₀] at hnn
  rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj]) (fun h ↦ by simp at h)] at hnn
  simp only [↓reduceIte, one_pow, mul_one, hi₀_eq] at hnn; linarith

private lemma trs_unique_kkt_beta {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (b : n → ℝ) {yStar : EuclideanSpace ℝ n}
    (hy : ‖yStar‖ ^ 2 = 1) {zStar α β α' β' : ℝ} (hz : zStar ^ 2 = 1)
    (h1 : (trsHomogA₀ Q b + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ (trsPair yStar zStar).ofLp = 0)
    (h2 :
      (trsHomogA₀ Q b + α' • trsHomogA₁ + β' • trsHomogA₂) *ᵥ (trsPair yStar zStar).ofLp = 0) :
    α = α' ∧ β = β' := by
  have hy_ne : yStar ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hy; norm_num at hy
  have hz_ne : zStar ≠ 0 := fun h0 ↦ by rw [h0, sq] at hz; norm_num at hz
  have h_inr1 := congr_fun h1 (Sum.inr ()); have h_inr2 := congr_fun h2 (Sum.inr ())
  rw [trsHomog_mulVec_trsPair_inr hQ] at h_inr1 h_inr2
  refine ⟨sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (α - α') * zStar = 0)).resolve_right
      hz_ne), by_contra fun hne ↦ hy_ne (WithLp.ofLp_injective (p := 2) (funext fun i ↦ ?_))⟩
  have hi1 := congr_fun h1 (Sum.inl i); have hi2 := congr_fun h2 (Sum.inl i)
  rw [trsHomog_mulVec_trsPair_inl hQ] at hi1 hi2
  simp only [add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul] at hi1 hi2
  exact (mul_eq_zero.mp (by linarith : (β - β') * yStar i = 0)).resolve_left (sub_ne_zero.mpr hne)

/-- **Characterization of strict global minimizers of homogenized `(TRS)` failing SSOC**: for a
real Hermitian matrix `Q` with minimal eigenvalue `λ₁ < 0` and vector
`b`, the homogenized trust-region subproblem `\eqref{eq:trs_hcdt}` admits a strict global
minimizer failing the standard second-order sufficient optimality condition (`\eqref{eq:cl_su}`)
if and only if `b` is orthogonal to every `λ₁`-eigenvector and the reduced pseudo-inverse norm on
the strictly larger eigenvalues equals `1`. -/
theorem trs_homog_strictGlobalMin_not_ssoc_iff
    {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.IsHermitian) (b : EuclideanSpace ℝ n)
    (hQ_neg : ∃ i : n, hQ.eigenvalues i < 0) :
    let hne : (Finset.univ : Finset n).Nonempty :=
      Finset.univ_nonempty_iff.mpr (let ⟨i, _⟩ := hQ_neg; ⟨i⟩)
    let lam₁ : ℝ := Finset.univ.inf' hne hQ.eigenvalues
    (∃ wStar : EuclideanSpace ℝ (n ⊕ Unit),
      IsStrictGlobalMinOn (quadForm (trsHomogA₀ Q b.ofLp))
        (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) wStar ∧
      ¬ ∃ α β : ℝ, 0 < β ∧ quadForm (trsHomogA₂ (n := n)) wStar = 1 ∧
        (trsHomogA₀ Q b.ofLp + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ wStar.ofLp = 0 ∧
        ∀ v : EuclideanSpace ℝ (n ⊕ Unit), v ≠ 0 →
          v.ofLp ⬝ᵥ trsHomogA₁ *ᵥ wStar.ofLp = 0 →
          v.ofLp ⬝ᵥ trsHomogA₂ *ᵥ wStar.ofLp = 0 →
          0 < v.ofLp ⬝ᵥ
            (trsHomogA₀ Q b.ofLp + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ v.ofLp) ↔
    (∀ i : n, hQ.eigenvalues i = lam₁ → b.ofLp ⬝ᵥ (hQ.eigenvectorBasis i).ofLp = 0) ∧
      ∑ j ∈ Finset.univ.filter (fun j : n ↦ lam₁ < hQ.eigenvalues j),
        ((b.ofLp ⬝ᵥ (hQ.eigenvectorBasis j).ofLp) / (hQ.eigenvalues j - lam₁)) ^ 2 = 1 := by
  intro hne lam₁
  have hlam₁_neg : lam₁ < 0 := let ⟨i, hi⟩ := hQ_neg
    lt_of_le_of_lt (Finset.inf'_le hQ.eigenvalues (Finset.mem_univ i)) hi
  have hlam₁_le : ∀ i : n, lam₁ ≤ hQ.eigenvalues i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  have hi₀ : ∃ i₀ : n, hQ.eigenvalues i₀ = lam₁ :=
    let ⟨i₀, _, hi₀_eq⟩ := Finset.exists_mem_eq_inf' hne hQ.eigenvalues; ⟨i₀, hi₀_eq.symm⟩
  have hQ_symm : Q.IsSymm := isHermitian_iff_isSymm.mp hQ
  let u := hQ.eigenvectorBasis
  have horth_u : ∀ i j : n, ⟪u i, u j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp hQ.eigenvectorBasis.orthonormal
  have hub : ∀ i : n, b.ofLp ⬝ᵥ (u i).ofLp = ⟪u i, b⟫_ℝ := fun i ↦ by
    rw [← star_trivial (u i).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
  refine ⟨fun h ↦ ?_, fun ⟨hb_orth, hsum_eq⟩ ↦ ?_⟩
  · obtain ⟨wStar, hstrict, hnot_ssoc⟩ := h
    obtain ⟨hz2, hy2, _, α, β, hβ_ge, hgrad, _⟩ :=
      trs_kkt_of_globalMin hQ b hlam₁_neg hi₀ hstrict.isGlobalMinOn
    let yStar := trsInl wStar; let zStar := wStar (Sum.inr ())
    have hz_ne : zStar ≠ 0 := fun h ↦ by
      change wStar (Sum.inr ()) = 0 at h; rw [h, zero_pow two_ne_zero] at hz2; norm_num at hz2
    have hwStar_eq : wStar = trsPair yStar zStar := (trsPair_trsInl wStar).symm
    have hq2 : quadForm (trsHomogA₂ (n := n)) wStar = 1 := by
      rw [hwStar_eq, quadForm_trsHomogA₂]; exact (ofLp_dotProduct_self yStar).trans hy2
    obtain ⟨v, hv_ne, hv1, hv2, hv_le⟩ : ∃ v : EuclideanSpace ℝ (n ⊕ Unit), v ≠ 0 ∧
        v.ofLp ⬝ᵥ trsHomogA₁ *ᵥ wStar.ofLp = 0 ∧ v.ofLp ⬝ᵥ trsHomogA₂ *ᵥ wStar.ofLp = 0 ∧
        v.ofLp ⬝ᵥ (trsHomogA₀ Q b.ofLp + α • trsHomogA₁ + β • trsHomogA₂) *ᵥ v.ofLp ≤ 0 := by
      by_contra hpos; push Not at hpos; exact hnot_ssoc ⟨α, β, by linarith, hq2, hgrad, hpos⟩
    let v₁ := trsInl v
    have hv_inr : v (Sum.inr ()) = 0 := by
      have hv1' := hv1
      rw [← trsPair_trsInl v, hwStar_eq, trsHomogA₁_dot_trsPair] at hv1'
      exact (mul_eq_zero.mp hv1').resolve_right hz_ne
    have hv_eq : v = trsPair v₁ 0 := by ext (i | u') <;> [rfl; (cases u'; exact hv_inr)]
    have hv₁_ne : v₁ ≠ 0 := fun h0 ↦
      hv_ne (by rw [hv_eq, h0]; ext (i | u') <;> [rfl; (cases u'; rfl)])
    have hv₁_le : v₁.ofLp ⬝ᵥ (Q + β • 1) *ᵥ v₁.ofLp ≤ 0 := by
      rw [hv_eq, trsHomog_quadForm_trsPair] at hv_le; simpa using hv_le
    have hβ_eq : β = -lam₁ := by
      by_contra hβ_ne; have hβ_gt := lt_of_le_of_ne hβ_ge (Ne.symm hβ_ne)
      obtain ⟨hv_norm, hv_eval⟩ := trs_eigen_parseval hQ v₁
      have hv_pos := sq_pos_of_pos (norm_pos_iff.mpr hv₁_ne); rw [hv_norm] at hv_pos
      obtain ⟨i, _, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv_pos.ne'
      have hsum_pos : 0 < ∑ j : n, (hQ.eigenvalues j + β) * ⟪u j, v₁⟫_ℝ ^ 2 :=
        Finset.sum_pos' (fun j _ ↦ mul_nonneg (by linarith [hlam₁_le j]) (sq_nonneg _))
          ⟨i, Finset.mem_univ i, mul_pos (by linarith [hlam₁_le i])
            (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi_ne))⟩
      rw [← hv_eval β] at hsum_pos; linarith
    have hgrad_y : (Q + (-lam₁) • 1) *ᵥ yStar.ofLp + zStar • b.ofLp = 0 := by
      ext i; have hi := congr_fun hgrad (Sum.inl i)
      rwa [hwStar_eq, trsHomog_mulVec_trsPair_inl hQ_symm, hβ_eq] at hi
    have hcomp : ∀ i : n,
        (hQ.eigenvalues i - lam₁) * ⟪u i, yStar⟫_ℝ + zStar * ⟪u i, b⟫_ℝ = 0 := fun i ↦ by
      have hdot := congr_arg (fun vec : n → ℝ ↦ ⟪u i, WithLp.toLp 2 vec⟫_ℝ) hgrad_y
      rw [WithLp.toLp_zero, inner_zero_right,
        show WithLp.toLp 2 ((Q + (-lam₁) • 1) *ᵥ yStar.ofLp + zStar • b.ofLp) =
          WithLp.toLp 2 ((Q + (-lam₁) • 1) *ᵥ yStar.ofLp) + zStar • b by ext; rfl,
        inner_add_right, inner_smul_right, trs_inner_add_smul_mulVec] at hdot; linarith
    have hb_orth : ∀ i : n, hQ.eigenvalues i = lam₁ → b.ofLp ⬝ᵥ (u i).ofLp = 0 := fun i hi ↦ by
      have hc := hcomp i; rw [hi, sub_self, zero_mul, zero_add] at hc
      rw [hub i]; exact (mul_eq_zero.mp hc).resolve_left hz_ne
    refine ⟨hb_orth, ?_⟩
    have hy_gt : ∀ j : n, lam₁ < hQ.eigenvalues j →
        ⟪u j, yStar⟫_ℝ ^ 2 = ((b.ofLp ⬝ᵥ (u j).ofLp) / (hQ.eigenvalues j - lam₁)) ^ 2 :=
      fun j hj ↦ by
        have hc := hcomp j
        rw [show ⟪u j, yStar⟫_ℝ = -(zStar * ⟪u j, b⟫_ℝ) / (hQ.eigenvalues j - lam₁) from
          eq_div_of_mul_eq (sub_ne_zero.mpr hj.ne') (by linarith),
          neg_div, neg_sq, div_pow, mul_pow, hz2, one_mul, hub j, div_pow]
    let Imin := Finset.univ.filter (fun i : n ↦ hQ.eigenvalues i = lam₁)
    let Igt := Finset.univ.filter (fun j : n ↦ lam₁ < hQ.eigenvalues j)
    have hsplit_sum : ∑ i : n, ⟪u i, yStar⟫_ℝ ^ 2 =
        (∑ i ∈ Imin, ⟪u i, yStar⟫_ℝ ^ 2) + (∑ j ∈ Igt, ⟪u j, yStar⟫_ℝ ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : n ↦ hQ.eigenvalues i = lam₁)]
      congr 1; refine Finset.sum_congr (by
        ext j; simp only [Igt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ lt_of_le_of_ne (hlam₁_le j) (Ne.symm h), fun h ↦ ne_of_gt h⟩) fun _ _ ↦ rfl
    have hparse := (trs_eigen_parseval hQ yStar).1
    rw [hy2, hsplit_sum, Finset.sum_congr rfl fun j hj ↦ hy_gt j (Finset.mem_filter.mp hj).2]
      at hparse
    by_contra hsum_ne
    have hR_pos : 0 < ∑ i ∈ Imin, ⟪u i, yStar⟫_ℝ ^ 2 := lt_of_le_of_ne
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun h0 ↦ hsum_ne (by linarith)
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr
        (let ⟨i₀, hi₀_eq⟩ := hi₀; ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_eq⟩⟩)))
        with heq1 | hgt1
    · obtain ⟨i₀, hImin_eq⟩ := Finset.card_eq_one.mp heq1.symm
      rw [show Imin = {i₀} from hImin_eq, Finset.sum_singleton] at hR_pos
      have hy_i₀ : ⟪u i₀, yStar⟫_ℝ ≠ 0 := fun h ↦ by rw [h] at hR_pos; norm_num at hR_pos
      obtain ⟨hv_norm, hv_eval⟩ := trs_eigen_parseval hQ v₁; rw [hβ_eq, hv_eval] at hv₁_le
      have hterm_nn : ∀ i : n, 0 ≤ (hQ.eigenvalues i + (-lam₁)) * ⟪u i, v₁⟫_ℝ ^ 2 := fun i ↦
        mul_nonneg (by linarith [hlam₁_le i]) (sq_nonneg _)
      have hv_sum0 := le_antisymm hv₁_le (Finset.sum_nonneg fun i _ ↦ hterm_nn i)
      have hv_gt0 : ∀ j : n, j ≠ i₀ → ⟪u j, v₁⟫_ℝ = 0 := fun j hj ↦ by
        have hj_gt : lam₁ < hQ.eigenvalues j := lt_of_le_of_ne (hlam₁_le j) fun h ↦
          hj (Finset.mem_singleton.mp (hImin_eq ▸
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, h.symm⟩))
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          (fun i _ ↦ hterm_nn i)).mp hv_sum0 j (Finset.mem_univ j))).resolve_left (by linarith))
      have hv_i₀ : ⟪u i₀, v₁⟫_ℝ ≠ 0 := fun h0 ↦ hv₁_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        rw [hv_norm]; exact Finset.sum_eq_zero fun j _ ↦ by
          by_cases hj : j = i₀ <;> [rw [hj, h0]; rw [hv_gt0 j hj]] <;> simp)))
      have hv2_dot : ⟪v₁, yStar⟫_ℝ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
          ← trsHomogA₂_dot_trsPair v₁ yStar 0 zStar, ← hv_eq, ← hwStar_eq]; exact hv2
      rw [trs_inner_mul_sum hQ v₁ yStar, Finset.sum_eq_single i₀
        (fun j _ hj ↦ by rw [hv_gt0 j hj, zero_mul]) (fun h ↦ by simp at h)] at hv2_dot
      rcases mul_eq_zero.mp hv2_dot with h | h <;> [exact hv_i₀ h; exact hy_i₀ h]
    · obtain ⟨i₁, hi₁_mem, i₂, hi₂_mem, hi₁₂⟩ := Finset.one_lt_card.mp hgt1
      have hi₁_eig : hQ.eigenvalues i₁ = lam₁ := (Finset.mem_filter.mp hi₁_mem).2
      have hi₂_eig : hQ.eigenvalues i₂ = lam₁ := (Finset.mem_filter.mp hi₂_mem).2
      let yMin : EuclideanSpace ℝ n := ∑ i ∈ Imin, ⟪u i, yStar⟫_ℝ • u i
      let yGt : EuclideanSpace ℝ n := yStar - yMin
      have hyMin_inner : ∀ k : n, ⟪u k, yMin⟫_ℝ = if k ∈ Imin then ⟪u k, yStar⟫_ℝ else 0 :=
        fun k ↦ trs_inner_basis_sum hQ k Imin _
      have hyMin_norm : ‖yMin‖ ^ 2 = ∑ i ∈ Imin, ⟪u i, yStar⟫_ℝ ^ 2 :=
        trs_norm_sq_sum_basis hQ Imin _
      have hyMin_ne : yMin ≠ 0 := fun h0 ↦ by
        rw [h0, norm_zero, zero_pow two_ne_zero] at hyMin_norm; linarith
      let d₀ : EuclideanSpace ℝ n := if ⟪u i₁, yStar⟫_ℝ = 0 then u i₁
        else (-⟪u i₂, yStar⟫_ℝ) • u i₁ + ⟪u i₁, yStar⟫_ℝ • u i₂
      have hker_u : ∀ i : n, hQ.eigenvalues i = lam₁ → (Q + (-lam₁) • 1) *ᵥ (u i).ofLp = 0 :=
        fun i hi ↦ by
          rw [add_mulVec, smul_mulVec, one_mulVec, hQ.mulVec_eigenvectorBasis i, hi, ← add_smul,
            add_neg_cancel, zero_smul]
      have ⟨hd₀_ne, hd₀_ker, hd₀_inner, hd₀_orth_yStar⟩ : d₀ ≠ 0 ∧
          (Q + (-lam₁) • 1) *ᵥ d₀.ofLp = 0 ∧ (∀ k : n, k ∉ Imin → ⟪u k, d₀⟫_ℝ = 0) ∧
          ⟪d₀, yStar⟫_ℝ = 0 := by
        by_cases h0 : ⟪u i₁, yStar⟫_ℝ = 0
        · have hd₀_eq : d₀ = u i₁ := by dsimp only [d₀]; split_ifs; rfl
          rw [hd₀_eq]
          refine ⟨hQ.eigenvectorBasis.orthonormal.ne_zero i₁,
            hker_u i₁ hi₁_eig, fun k hk ↦ ?_, h0⟩
          rw [horth_u k i₁, ite_eq_right_iff.mpr fun (h : k = i₁) ↦ absurd (h.symm ▸ hi₁_mem) hk]
        · have hd₀_eq : d₀ = (-⟪u i₂, yStar⟫_ℝ) • u i₁ + ⟪u i₁, yStar⟫_ℝ • u i₂ := by
            dsimp only [d₀]; split_ifs; rfl
          rw [hd₀_eq]; refine ⟨?_, ?_, ?_, ?_⟩
          · intro hd0
            have hc2 : ⟪u i₂, (-⟪u i₂, yStar⟫_ℝ) • u i₁ + ⟪u i₁, yStar⟫_ℝ • u i₂⟫_ℝ = 0 := by
              rw [hd0, inner_zero_right]
            rw [inner_add_right, inner_smul_right, inner_smul_right, horth_u i₂ i₁, horth_u i₂ i₂,
              ite_eq_right_iff.mpr fun (h : i₂ = i₁) ↦ absurd h hi₁₂.symm,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_zero, mul_one, zero_add] at hc2
            exact h0 hc2
          · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul,
              hker_u i₁ hi₁_eig, hker_u i₂ hi₂_eig, smul_zero, add_zero]
          · intro k hk
            rw [inner_add_right, inner_smul_right, inner_smul_right, horth_u k i₁, horth_u k i₂,
              ite_eq_right_iff.mpr fun (h : k = i₁) ↦ absurd (h.symm ▸ hi₁_mem) hk,
              ite_eq_right_iff.mpr fun (h : k = i₂) ↦ absurd (h.symm ▸ hi₂_mem) hk,
              mul_zero, mul_zero, add_zero]
          · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      have hd₀_orth_yGt : ⟪d₀, yGt⟫_ℝ = 0 := by
        rw [real_inner_comm, trs_inner_mul_sum hQ yGt d₀]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hk : k ∈ Imin
        · simp only [yGt, inner_sub_right]
          change (⟪u k, yStar⟫_ℝ - ⟪u k, yMin⟫_ℝ) * ⟪u k, d₀⟫_ℝ = 0
          rw [hyMin_inner k, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), sub_self, zero_mul]
        · change ⟪u k, yGt⟫_ℝ * ⟪u k, d₀⟫_ℝ = 0; rw [hd₀_inner k hk, mul_zero]
      have hd₀_orth_yMin : ⟪d₀, yMin⟫_ℝ = 0 := by
        rw [show yMin = yStar - yGt by simp [yGt], inner_sub_right, hd₀_orth_yStar, hd₀_orth_yGt,
          sub_zero]
      let d : EuclideanSpace ℝ n := (‖yMin‖ / ‖d₀‖) • d₀
      have hd_norm : ‖d‖ = ‖yMin‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hd₀_ne)]
      have hd_ker : (Q + (-lam₁) • 1) *ᵥ d.ofLp = 0 := by
        rw [WithLp.ofLp_smul, mulVec_smul, hd₀_ker, smul_zero]
      have hd_orth_yMin : ⟪d, yMin⟫_ℝ = 0 := by rw [inner_smul_left, hd₀_orth_yMin, mul_zero]
      have hd_orth_yGt : ⟪d, yGt⟫_ℝ = 0 := by rw [inner_smul_left, hd₀_orth_yGt, mul_zero]
      have hyMin_orth_yGt : ⟪yMin, yGt⟫_ℝ = 0 := by
        rw [trs_inner_sum_basis]; refine Finset.sum_eq_zero fun k hk ↦ ?_
        simp only [yGt, inner_sub_right]
        change ⟪u k, yStar⟫_ℝ * (⟪u k, yStar⟫_ℝ - ⟪u k, yMin⟫_ℝ) = 0
        rw [hyMin_inner k, ite_eq_left_iff.mpr (fun h ↦ absurd hk h), sub_self, mul_zero]
      let yCurve : ℝ → EuclideanSpace ℝ n := fun t ↦ yGt + (Real.cos t) • yMin + (Real.sin t) • d
      let γ : ℝ → EuclideanSpace ℝ (n ⊕ Unit) := fun t ↦ trsPair (yCurve t) zStar
      have hyCurve_norm : ∀ t : ℝ, ‖yCurve t‖ ^ 2 = 1 := fun t ↦ by
        have hy_split_norm := norm_add_sq_real yGt yMin
        rw [show yGt + yMin = yStar by simp [yGt], hy2, real_inner_comm, hyMin_orth_yGt,
          mul_zero, add_zero] at hy_split_norm
        have h1 := norm_add_sq_real (yGt + (Real.cos t) • yMin) ((Real.sin t) • d)
        have h2 := norm_add_sq_real yGt ((Real.cos t) • yMin)
        simp only [inner_add_left, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm d yGt, hd_orth_yGt,
          real_inner_comm d yMin, hd_orth_yMin, real_inner_comm yMin yGt, hyMin_orth_yGt,
          mul_zero, add_zero, hd_norm] at h1 h2
        nlinarith [Real.cos_sq_add_sin_sq t]
      have hγ_val : ∀ t : ℝ, quadForm (trsHomogA₀ Q b.ofLp) (γ t) =
          quadForm (trsHomogA₀ Q b.ofLp) wStar := fun t ↦ by
        rw [show γ t = trsPair (yCurve t) zStar from rfl, hwStar_eq,
          quadForm_trsHomogA₀_trsPair, quadForm_trsHomogA₀_trsPair, ← sub_eq_zero]
        have hyMin_ker : (Q + (-lam₁) • 1) *ᵥ yMin.ofLp = 0 := by
          simp only [yMin, WithLp.ofLp_sum, WithLp.ofLp_smul, mulVec_sum, mulVec_smul]
          exact Finset.sum_eq_zero fun i hi ↦ by
            rw [hker_u i (Finset.mem_filter.mp hi).2, smul_zero]
        have hsub_ker : (Q + (-lam₁) • 1) *ᵥ (yCurve t - yStar).ofLp = 0 := by
          rw [show (yCurve t - yStar).ofLp = (Real.cos t - 1) • yMin.ofLp + (Real.sin t) • d.ofLp
            by ext k; simp [yCurve, yGt]; ring, mulVec_add, mulVec_smul, mulVec_smul, hyMin_ker,
            hd_ker, smul_zero, smul_zero, add_zero]
        have hshift := trs_quad_shift_identity hQ_symm hy2 hgrad_y (y := yCurve t)
        rw [hyCurve_norm t, sub_self, mul_zero, add_zero, hsub_ker, dotProduct_zero] at hshift
        linarith
      have hγ_ne : ∀ t ∈ Ioo (0 : ℝ) Real.pi, γ t ≠ wStar := fun t ht h_eq ↦ by
        have hy_eq : yCurve t = yStar := by
          simpa [γ, trsInl, hwStar_eq, trsPair] using congr_arg trsInl h_eq
        have hdot : ⟪d, yCurve t - yStar⟫_ℝ = 0 := by rw [hy_eq, sub_self, inner_zero_right]
        rw [show yCurve t - yStar = (Real.cos t - 1) • yMin + (Real.sin t) • d by
            ext k; simp [yCurve, yGt]; ring,
          inner_add_right, inner_smul_right, inner_smul_right, hd_orth_yMin, mul_zero, zero_add,
          real_inner_self_eq_norm_sq, hd_norm] at hdot
        nlinarith [Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2,
          sq_pos_of_pos (norm_pos_iff.mpr hyMin_ne)]
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hstrict.1.2
      have hγ_cont : Continuous γ := (trsPair_continuous zStar).comp
        ((continuous_const.add (Real.continuous_cos.smul continuous_const)).add
          (Real.continuous_sin.smul continuous_const))
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.continuousAt_iff.1 hγ_cont.continuousAt r hr
      let t₀ : ℝ := min (δ / 2) (Real.pi / 2)
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
      have hlt_val := hball (by
        rw [show wStar = γ 0 by simp [γ, yCurve, yGt, hwStar_eq]]; exact hδ_ball (by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)))
        ((mem_qq2FeasibleSet_trsPair_iff _ _).mpr ⟨hz2, (hyCurve_norm t₀).le⟩)
        (hγ_ne t₀ ⟨ht₀_pos, lt_of_le_of_lt (min_le_right _ _) (half_lt_self Real.pi_pos)⟩)
      rw [hγ_val t₀] at hlt_val; exact lt_irrefl _ hlt_val
  · let Igt := Finset.univ.filter (fun j : n ↦ lam₁ < hQ.eigenvalues j)
    let yBar : EuclideanSpace ℝ n := ∑ j ∈ Igt, (-(⟪u j, b⟫_ℝ / (hQ.eigenvalues j - lam₁))) • u j
    let wStar : EuclideanSpace ℝ (n ⊕ Unit) := trsPair yBar 1
    have hyBar_inner : ∀ k : n, ⟪u k, yBar⟫_ℝ =
        if lam₁ < hQ.eigenvalues k then -(⟪u k, b⟫_ℝ / (hQ.eigenvalues k - lam₁)) else 0 :=
      fun k ↦ by rw [trs_inner_basis_sum]; simp [Igt]
    have hyBar_norm : ‖yBar‖ ^ 2 = 1 := by
      rw [trs_norm_sq_sum_basis, ← hsum_eq]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [neg_sq, hub j]
    have hgrad_y : (Q + (-lam₁) • 1) *ᵥ yBar.ofLp + (1 : ℝ) • b.ofLp = 0 := by
      have hall : ∀ k : n,
          ⟪u k, WithLp.toLp 2 ((Q + (-lam₁) • 1) *ᵥ yBar.ofLp) + b⟫_ℝ = 0 := fun k ↦ by
        rw [inner_add_right, trs_inner_add_smul_mulVec, hyBar_inner k]
        rcases eq_or_lt_of_le (hlam₁_le k) with h_eq | h_lt
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [← h_eq]; exact lt_irrefl _)),
            mul_zero, zero_add, ← hub k, hb_orth k h_eq.symm]
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h_lt h)]
          field_simp [sub_ne_zero.mpr h_lt.ne']; ring
      have hrepr :=
        hQ.eigenvectorBasis.sum_repr' (WithLp.toLp 2 ((Q + (-lam₁) • 1) *ᵥ yBar.ofLp) + b)
      simp only [u, hall, zero_smul, Finset.sum_const_zero] at hrepr
      rw [one_smul]; ext j; exact congr_arg (fun v : EuclideanSpace ℝ n ↦ v j) hrepr.symm
    have hwStar_feas : wStar ∈ qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n)) :=
      (mem_qq2FeasibleSet_trsPair_iff _ _).mpr ⟨one_pow 2, hyBar_norm.le⟩
    have hshift_all : ∀ w ∈ qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n)),
        let y' := w (Sum.inr ()) • trsInl w
        quadForm (trsHomogA₀ Q b.ofLp) w - quadForm (trsHomogA₀ Q b.ofLp) wStar =
          (y' - yBar).ofLp ⬝ᵥ (Q + (-lam₁) • 1) *ᵥ (y' - yBar).ofLp +
            (-lam₁) * (1 - ‖y'‖ ^ 2) := fun w hw ↦ by
      dsimp only; have hw_eq : w = trsPair (trsInl w) (w (Sum.inr ())) := (trsPair_trsInl w).symm
      rw [hw_eq, mem_qq2FeasibleSet_trsPair_iff] at hw
      have h1 := quadForm_trsHomogA₀_trsPair Q b.ofLp (trsInl w) (w (Sum.inr ()))
      rw [← hw_eq] at h1
      rw [show quadForm (trsHomogA₀ Q b.ofLp) w =
          (w (Sum.inr ()) • trsInl w).ofLp ⬝ᵥ Q *ᵥ (w (Sum.inr ()) • trsInl w).ofLp +
            2 * (1 : ℝ) * (b.ofLp ⬝ᵥ (w (Sum.inr ()) • trsInl w).ofLp) by
          rw [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul, h1, ← mul_assoc _ (w (Sum.inr ())), ← sq,
            hw.1, one_mul]; ring,
        show wStar = trsPair yBar 1 from rfl, quadForm_trsHomogA₀_trsPair]
      exact trs_quad_shift_identity hQ_symm hyBar_norm hgrad_y (y := w (Sum.inr ()) • trsInl w)
    have hpsd_diff : ∀ v : EuclideanSpace ℝ n, 0 ≤ v.ofLp ⬝ᵥ (Q + (-lam₁) • 1) *ᵥ v.ofLp :=
      fun v ↦ (trs_eigen_parseval hQ v).2 (-lam₁) ▸
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (by linarith [hlam₁_le i]) (sq_nonneg _)
    have hglob : IsGlobalMinOn (quadForm (trsHomogA₀ Q b.ofLp))
        (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) wStar := by
      refine ⟨hwStar_feas, fun w hw ↦ ?_⟩
      have hsh := hshift_all w hw; have hw_eq := (trsPair_trsInl w).symm
      rw [hw_eq, mem_qq2FeasibleSet_trsPair_iff] at hw
      have hy'_norm : ‖w (Sum.inr ()) • trsInl w‖ ^ 2 ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hw.1, one_mul]; exact hw.2
      change quadForm (trsHomogA₀ Q b.ofLp) wStar ≤ quadForm (trsHomogA₀ Q b.ofLp) w
      linarith [hpsd_diff (w (Sum.inr ()) • trsInl w - yBar),
        mul_nonneg (by linarith : 0 ≤ -lam₁)
          (by linarith : 0 ≤ 1 - ‖w (Sum.inr ()) • trsInl w‖ ^ 2)]
    have hstrict_loc : IsStrictLocalMinOn (quadForm (trsHomogA₀ Q b.ofLp))
        (qq2FeasibleSet (trsHomogA₁ (n := n)) (trsHomogA₂ (n := n))) wStar := by
      refine ⟨hwStar_feas, Metric.eventually_nhds_iff.mpr
        ⟨1, zero_lt_one, fun w hdist hw hw_ne ↦ ?_⟩⟩
      have hsh := hshift_all w hw; have hw_eq := (trsPair_trsInl w).symm
      rw [hw_eq, mem_qq2FeasibleSet_trsPair_iff] at hw
      have hz_dist : |w (Sum.inr ()) - 1| < 1 := by
        have hle : |w (Sum.inr ()) - 1| ≤ ‖w - wStar‖ := by
          simpa [wStar, trsPair, Real.norm_eq_abs] using
            PiLp.norm_apply_le (p := 2) (w - wStar) (Sum.inr ())
        rw [dist_eq_norm] at hdist; exact hle.trans_lt hdist
      have hz1 : w (Sum.inr ()) = 1 :=
        (sq_eq_one_iff.mp hw.1).elim id fun hz ↦ by rw [hz] at hz_dist; norm_num at hz_dist
      have hy_ne : trsInl w ≠ yBar := fun h0 ↦ hw_ne (by rw [hw_eq, h0, hz1])
      rw [hz1, one_smul] at hsh
      rcases lt_or_eq_of_le hw.2 with hlt | heq
      · linarith [hpsd_diff (trsInl w - yBar),
          mul_pos (by linarith : 0 < -lam₁) (by linarith : 0 < 1 - ‖trsInl w‖ ^ 2)]
      · have hpos_diff : 0 <
            (trsInl w - yBar).ofLp ⬝ᵥ (Q + (-lam₁) • 1) *ᵥ (trsInl w - yBar).ofLp := by
          by_contra hnot_pos; have h0_diff := le_antisymm (le_of_not_gt hnot_pos) (hpsd_diff _)
          rw [(trs_eigen_parseval hQ (trsInl w - yBar)).2 (-lam₁)] at h0_diff
          have hperp : ⟪yBar, trsInl w - yBar⟫_ℝ = 0 := by
            rw [trs_inner_sum_basis]; refine Finset.sum_eq_zero fun i hi ↦ ?_
            have hti := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg
              (by linarith [hlam₁_le j]) (sq_nonneg _)).mp h0_diff i (Finset.mem_univ i)
            rw [sq_eq_zero_iff.mp ((mul_eq_zero.mp hti).resolve_left
              (by linarith [(Finset.mem_filter.mp hi).2])), mul_zero]
          have hnorm_id := norm_add_sq_real yBar (trsInl w - yBar)
          rw [add_sub_cancel, hperp, mul_zero, add_zero, heq, hyBar_norm] at hnorm_id
          exact hy_ne (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))))
        dsimp only at hsh; rw [heq, sub_self, mul_zero, add_zero] at hsh; linarith
    refine ⟨wStar, ⟨hstrict_loc, hglob.isMinOn⟩, ?_⟩
    rintro ⟨α, β, _, _, hgrad_w, hssoc_w⟩
    have hgrad_self : (trsHomogA₀ Q b.ofLp + (-(b.ofLp ⬝ᵥ yBar.ofLp)) • trsHomogA₁ +
        (-lam₁) • trsHomogA₂) *ᵥ wStar.ofLp = 0 := by
      ext (i | u')
      · rw [show wStar = trsPair yBar 1 from rfl, trsHomog_mulVec_trsPair_inl hQ_symm]
        exact congr_fun hgrad_y i
      · cases u'; rw [show wStar = trsPair yBar 1 from rfl, trsHomog_mulVec_trsPair_inr hQ_symm]
        simp only [Pi.zero_apply]; ring
    have hβ_eq :=
      (trs_unique_kkt_beta hQ_symm b.ofLp hyBar_norm (one_pow 2) hgrad_w hgrad_self).2
    obtain ⟨i₀, hi₀_eq⟩ := hi₀; let v₀ : EuclideanSpace ℝ (n ⊕ Unit) := trsPair (u i₀) 0
    have hv₀2 : v₀.ofLp ⬝ᵥ trsHomogA₂ *ᵥ wStar.ofLp = 0 := by
      rw [show v₀ = trsPair (u i₀) 0 from rfl, show wStar = trsPair yBar 1 from rfl,
        trsHomogA₂_dot_trsPair, dotProduct_comm, ← star_trivial (u i₀).ofLp,
        ← EuclideanSpace.inner_eq_star_dotProduct, hyBar_inner i₀,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by rw [hi₀_eq]; exact lt_irrefl _))]
    have hpos := hssoc_w v₀ (fun h0 ↦ hQ.eigenvectorBasis.orthonormal.ne_zero i₀
        (by ext k; exact congr_arg (fun vec : EuclideanSpace ℝ (n ⊕ Unit) ↦ vec (Sum.inl k)) h0))
      (by rw [show v₀ = trsPair (u i₀) 0 from rfl, show wStar = trsPair yBar 1 from rfl,
        trsHomogA₁_dot_trsPair, zero_mul]) hv₀2
    rw [hβ_eq, show v₀ = trsPair (u i₀) 0 from rfl, trsHomog_quadForm_trsPair] at hpos
    have hev := (trs_eigen_parseval hQ (u i₀)).2 (-lam₁)
    dsimp only [u] at hev horth_u; simp only [horth_u] at hev
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [hj])
      (fun h ↦ absurd (Finset.mem_univ i₀) h), hi₀_eq, add_neg_cancel, zero_mul] at hev
    rw [hev] at hpos; norm_num at hpos

end Theorem5_1

/-! ### 2. Counterexample for (GCDT) (`\label{ex:cdt}`, Observation 5.2 & Example 5.3) -/

section Observation5_2_Example5_3

noncomputable section

/-- Canonical `NonlinearProgram` encoding of `(GCDT)` (`\eqref{eq:gcdt}`): minimize
`x ↦ xᵀ Q₀ x + 2 b₀ᵀ x` subject to `xᵀ Q₁ x + 2 b₁ᵀ x + c₁ ≤ 0` and
`xᵀ Q₂ x + 2 b₂ᵀ x + c₂ ≤ 0`. -/
@[expose] def gcdtProgram {n : Type*} [Fintype n] (Q₀ : Matrix n n ℝ) (b₀ : n → ℝ)
    (Q₁ : Matrix n n ℝ) (b₁ : n → ℝ) (c₁ : ℝ)
    (Q₂ : Matrix n n ℝ) (b₂ : n → ℝ) (c₂ : ℝ) :
    NonlinearProgram (EuclideanSpace ℝ n) Empty (Fin 2) :=
  ⟨gcdtQuad Q₀ b₀ 0, isEmptyElim,
    ![fun x ↦ -gcdtQuad Q₁ b₁ c₁ x, fun x ↦ -gcdtQuad Q₂ b₂ c₂ x]⟩

/-- Objective quadratic matrix `Q₀ = diag(1, 0, -10)` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtQ₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 0, -10]
/-- Objective linear vector `b₀ = (1, 0, -5 / 2)` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtB₀ : Fin 3 → ℝ := ![1, 0, -5 / 2]
/-- Objective constant `-5 / 8` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtC₀ : ℝ := -5 / 8
/-- Objective function `x ↦ x₁² + 2 x₁ - 10 (x₃ + 1 / 4)²` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtObj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x 0 ^ 2 + 2 * x 0 - 10 * (x 2 + 1 / 4) ^ 2
/-- First constraint matrix `Q₁ = I` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtQ₁ : Matrix (Fin 3) (Fin 3) ℝ := 1
/-- First constraint linear vector `b₁ = 0` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtB₁ : Fin 3 → ℝ := 0
/-- First constraint constant `c₁ = -1` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtC₁ : ℝ := -1
/-- Second constraint matrix `Q₂ = 0` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtQ₂ : Matrix (Fin 3) (Fin 3) ℝ := 0
/-- Second constraint linear vector `b₂ = (0, 0, 1 / 2)` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtB₂ : Fin 3 → ℝ := ![0, 0, 1 / 2]
/-- Second constraint constant `c₂ = 0` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtC₂ : ℝ := 0
/-- Feasible set `{x | x₁² + x₂² + x₃² ≤ 1 ∧ x₃ ≤ 0}` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtFeasibleSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  gcdtFeasibleSet exCdtQ₁ exCdtB₁ exCdtC₁ exCdtQ₂ exCdtB₂ exCdtC₂
/-- Strict local non-global minimizer `x* = (-1, 0, 0)` of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtStar : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, 0]
/-- Canonical `NonlinearProgram` representation of `\eqref{eq:ex_cdt}`. -/
@[expose] def exCdtProgram : NonlinearProgram (EuclideanSpace ℝ (Fin 3)) Empty (Fin 2) :=
  ⟨exCdtObj, isEmptyElim, ![fun x ↦ -gcdtQuad exCdtQ₁ exCdtB₁ exCdtC₁ x,
    fun x ↦ -gcdtQuad exCdtQ₂ exCdtB₂ exCdtC₂ x]⟩

end

@[simp, grind =] theorem gcdtProgram_obj {n : Type*} [Fintype n] (Q₀ : Matrix n n ℝ) (b₀ : n → ℝ)
    (Q₁ : Matrix n n ℝ) (b₁ : n → ℝ) (c₁ : ℝ) (Q₂ : Matrix n n ℝ) (b₂ : n → ℝ) (c₂ : ℝ) :
    (gcdtProgram Q₀ b₀ Q₁ b₁ c₁ Q₂ b₂ c₂).obj = gcdtQuad Q₀ b₀ 0 := rfl
theorem gcdtProgram_ineqCon_zero {n : Type*} [Fintype n] (Q₀ : Matrix n n ℝ)
    (b₀ : n → ℝ) (Q₁ : Matrix n n ℝ) (b₁ : n → ℝ) (c₁ : ℝ) (Q₂ : Matrix n n ℝ) (b₂ : n → ℝ)
    (c₂ : ℝ) (x : EuclideanSpace ℝ n) :
    (gcdtProgram Q₀ b₀ Q₁ b₁ c₁ Q₂ b₂ c₂).ineqCon 0 x = -gcdtQuad Q₁ b₁ c₁ x := rfl
theorem gcdtProgram_ineqCon_one {n : Type*} [Fintype n] (Q₀ : Matrix n n ℝ)
    (b₀ : n → ℝ) (Q₁ : Matrix n n ℝ) (b₁ : n → ℝ) (c₁ : ℝ) (Q₂ : Matrix n n ℝ) (b₂ : n → ℝ)
    (c₂ : ℝ) (x : EuclideanSpace ℝ n) :
    (gcdtProgram Q₀ b₀ Q₁ b₁ c₁ Q₂ b₂ c₂).ineqCon 1 x = -gcdtQuad Q₂ b₂ c₂ x := rfl
@[simp] theorem gcdtProgram_feasibleSet {n : Type*} [Fintype n] (Q₀ : Matrix n n ℝ) (b₀ : n → ℝ)
    (Q₁ : Matrix n n ℝ) (b₁ : n → ℝ) (c₁ : ℝ) (Q₂ : Matrix n n ℝ) (b₂ : n → ℝ) (c₂ : ℝ) :
    (gcdtProgram Q₀ b₀ Q₁ b₁ c₁ Q₂ b₂ c₂).feasibleSet = gcdtFeasibleSet Q₁ b₁ c₁ Q₂ b₂ c₂ := by
  ext x
  simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff, gcdtProgram,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, IsEmpty.forall_iff, true_and,
    mem_gcdtFeasibleSet_iff, neg_nonneg]

theorem exCdtObj_apply (x : EuclideanSpace ℝ (Fin 3)) :
    exCdtObj x = x 0 ^ 2 + 2 * x 0 - 10 * (x 2 + 1 / 4) ^ 2 := rfl
theorem exCdtObj_eq_gcdtQuad (x : EuclideanSpace ℝ (Fin 3)) :
    exCdtObj x = gcdtQuad exCdtQ₀ exCdtB₀ exCdtC₀ x := by
  simp [exCdtObj, exCdtQ₀, exCdtB₀, exCdtC₀, gcdtQuad_apply, dotProduct, mulVec_diagonal,
    Fin.sum_univ_three]; ring
theorem mem_exCdtFeasibleSet_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ exCdtFeasibleSet ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ 1 ∧ x 2 ≤ 0 := by
  simp only [exCdtFeasibleSet, mem_gcdtFeasibleSet_iff, gcdtQuad_apply, exCdtQ₁, exCdtB₁, exCdtC₁,
    exCdtQ₂, exCdtB₂, exCdtC₂, dotProduct, Fin.sum_univ_three, one_mulVec, zero_mulVec,
    Pi.zero_apply, mul_zero, zero_add, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, by linarith⟩⟩
@[simp] theorem exCdtProgram_feasibleSet : exCdtProgram.feasibleSet = exCdtFeasibleSet := by
  ext x; simp only [NonlinearProgram.mem_feasibleSet_iff, NonlinearProgram.isFeasible_iff,
    exCdtProgram, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    IsEmpty.forall_iff, true_and, exCdtFeasibleSet, mem_gcdtFeasibleSet_iff, neg_nonneg]

/-- **Strict local non-global minimality in `\eqref{eq:ex_cdt}`**:
`exCdtStar = (-1, 0, 0)` is a strict local non-global minimizer of both `exCdtObj` (achieving
`-13 / 8 > -45 / 8` at `(0, 0, -1)`) and its unshifted `(GCDT)` quadratic part
`gcdtQuad exCdtQ₀ exCdtB₀ 0`. -/
theorem exCdt_strictLocalNonGlobalMin :
    IsStrictLocalNonGlobalMinOn exCdtObj exCdtFeasibleSet exCdtStar ∧
      IsStrictLocalNonGlobalMinOn (gcdtQuad exCdtQ₀ exCdtB₀ 0) exCdtFeasibleSet exCdtStar ∧
      exCdtObj exCdtStar = -13 / 8 ∧ !₂[0, 0, -1] ∈ exCdtFeasibleSet ∧
      exCdtObj !₂[0, 0, -1] = -45 / 8 := by
  have hstar_feas : exCdtStar ∈ exCdtFeasibleSet := by
    rw [mem_exCdtFeasibleSet_iff]; norm_num [exCdtStar]
  have hbetter_feas : (!₂[0, 0, -1] : EuclideanSpace ℝ (Fin 3)) ∈ exCdtFeasibleSet := by
    rw [mem_exCdtFeasibleSet_iff]; norm_num
  have hval_star : exCdtObj exCdtStar = -13 / 8 := by rw [exCdtObj_apply]; norm_num [exCdtStar]
  have hstrict : IsStrictLocalMinOn exCdtObj exCdtFeasibleSet exCdtStar := by
    refine ⟨hstar_feas,
      Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy hfeas hne ↦ ?_⟩⟩
    rw [mem_exCdtFeasibleSet_iff] at hfeas; rw [dist_eq_norm] at hy
    have hy2_gt : -(1 / 2) < y 2 := (abs_lt.mp (by
      simpa [exCdtStar] using (PiLp.norm_apply_le (p := 2) (y - exCdtStar) 2).trans_lt hy)).1
    have hdiff : exCdtObj y - exCdtObj exCdtStar = (y 0 + 1) ^ 2 + (-y 2) * (5 + 10 * y 2) := by
      rw [exCdtObj_apply, hval_star]; ring
    by_cases hy0 : y 0 = -1
    · have hy2_lt : y 2 < 0 := lt_of_le_of_ne hfeas.2 fun hy2_0 ↦ hne (by
        ext i; fin_cases i
        · exact hy0
        · change y 1 = 0; have hs := hfeas.1; rw [hy0, hy2_0] at hs; norm_num at hs; exact hs
        · exact hy2_0)
      nlinarith [hdiff, sq_nonneg (y 0 + 1),
        show 0 < -y 2 by linarith, show 0 < 5 + 10 * y 2 by linarith]
    · nlinarith [hdiff, sq_pos_of_ne_zero (show y 0 + 1 ≠ 0 from fun h ↦ hy0 (by linarith)),
        mul_nonneg (by linarith [hfeas.2] : 0 ≤ -y 2) (by linarith : 0 ≤ 5 + 10 * y 2)]
  have hshift : ∀ x : EuclideanSpace ℝ (Fin 3),
      gcdtQuad exCdtQ₀ exCdtB₀ 0 x = exCdtObj x + 5 / 8 := fun x ↦ by
    rw [exCdtObj_eq_gcdtQuad]; simp [gcdtQuad_apply, exCdtC₀]; ring
  have hstrict_gcdt :
      IsStrictLocalMinOn (gcdtQuad exCdtQ₀ exCdtB₀ 0) exCdtFeasibleSet exCdtStar :=
    ⟨hstar_feas, hstrict.2.mono fun y hy hfeas hne ↦ by
      rw [hshift, hshift]; linarith [hy hfeas hne]⟩
  have hval_better : exCdtObj !₂[0, 0, -1] = -45 / 8 := by rw [exCdtObj_apply]; norm_num
  exact ⟨⟨hstrict, !₂[0, 0, -1], hbetter_feas, by linarith⟩,
    ⟨hstrict_gcdt, !₂[0, 0, -1], hbetter_feas, by rw [hshift, hshift]; linarith⟩,
    hval_star, hbetter_feas, hval_better⟩

/-- **LICQ, multipliers `α = 0, β = 5`, and failure of strict complementarity and SSOC in
`\eqref{eq:ex_cdt}`**:
at `exCdtStar`, `exCdtProgram` satisfies LICQ and admits unique KKT multipliers `(0, 5)`, so
strict complementarity (`0 < α`) and the standard second-order sufficient condition both fail
(with critical direction `!₂[0, 1, 0]`). -/
theorem exCdt_licq_kkt_not_ssoc :
    exCdtProgram.HasLICQ exCdtStar ∧
      exCdtProgram.IsKKTPoint exCdtStar isEmptyElim ![0, 5] ∧
      ¬ exCdtProgram.HasStrictComplementarity exCdtStar ![0, 5] ∧
      ¬ exCdtProgram.HasSSOSC exCdtStar isEmptyElim ![0, 5] ∧
      ∀ μ lam, exCdtProgram.IsKKTPoint exCdtStar μ lam →
        ¬ exCdtProgram.HasStrictComplementarity exCdtStar lam ∧
        ¬ exCdtProgram.HasSSOSC exCdtStar μ lam := by
  have hQ₀_symm : exCdtQ₀.IsSymm := isSymm_diagonal _
  let toD : (Fin 3 → ℝ) → StrongDual ℝ (EuclideanSpace ℝ (Fin 3)) := fun v ↦
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 ((2 : ℝ) • v))
  let L₀ := toD exCdtB₀; let L₂ := toD exCdtB₂
  have htoD : ∀ (v : Fin 3 → ℝ) (y : EuclideanSpace ℝ (Fin 3)),
      toD v y = 2 * (v ⬝ᵥ y.ofLp) := fun v y ↦ by
    simp [toD, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
  have hobj_eq : exCdtProgram.obj = fun y ↦ quadForm exCdtQ₀ y + L₀ y + exCdtC₀ := funext fun y ↦
    by change exCdtObj y = _; rw [exCdtObj_eq_gcdtQuad, gcdtQuad_apply, htoD]; rfl
  have hineq0_eq : exCdtProgram.ineqCon 0 = fun y ↦ 1 - quadForm 1 y := funext fun y ↦ by
    change -gcdtQuad exCdtQ₁ exCdtB₁ exCdtC₁ y = 1 - quadForm 1 y
    simp [gcdtQuad_apply, exCdtQ₁, exCdtB₁, exCdtC₁, quadForm_apply]; ring
  have hineq1_eq : exCdtProgram.ineqCon 1 = fun y ↦ -L₂ y := funext fun y ↦ by
    change -gcdtQuad exCdtQ₂ exCdtB₂ exCdtC₂ y = -L₂ y
    simp [gcdtQuad_apply, exCdtQ₂, exCdtB₂, exCdtC₂, L₂, htoD]
  have hobj_d :
      fderiv ℝ exCdtProgram.obj exCdtStar = fderiv ℝ (quadForm exCdtQ₀) exCdtStar + L₀ := by
    rw [hobj_eq, (((hasFDerivAt_quadForm hQ₀_symm exCdtStar).fun_add L₀.hasFDerivAt).add_const
      exCdtC₀).fderiv, (hasFDerivAt_quadForm hQ₀_symm exCdtStar).fderiv]
  have heval_d0 : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (exCdtProgram.ineqCon 0) exCdtStar v = 2 * v 0 := fun v ↦ by
    rw [hineq0_eq, ((hasFDerivAt_quadForm isSymm_one exCdtStar).const_sub (1 : ℝ)).fderiv,
      neg_apply]; simp [InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, exCdtStar, dotProduct, Fin.sum_univ_three]
  have heval_d1 : ∀ v : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (exCdtProgram.ineqCon 1) exCdtStar v = -v 2 := fun v ↦ by
    rw [hineq1_eq, L₂.hasFDerivAt.fun_neg.fderiv, neg_apply, htoD]
    simp [exCdtB₂, dotProduct, Fin.sum_univ_three]
  have hact0 : (0 : Fin 2) ∈ exCdtProgram.activeSet exCdtStar := by
    rw [NonlinearProgram.mem_activeSet_iff, hineq0_eq]; dsimp only; rw [quadForm_one]
    norm_num [exCdtStar, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs]
  have hact1 : (1 : Fin 2) ∈ exCdtProgram.activeSet exCdtStar := by
    rw [NonlinearProgram.mem_activeSet_iff, hineq1_eq]; dsimp only
    rw [htoD]; simp [exCdtB₂, exCdtStar, dotProduct, Fin.sum_univ_three]
  have hlicq : exCdtProgram.HasLICQ exCdtStar := by
    rw [exCdtProgram.hasLICQ_iff_forall_sum_eq_zero exCdtStar]; intro μ lam _ hsum
    rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add, Fin.sum_univ_two] at hsum
    have h0 := DFunLike.congr_fun hsum !₂[1, 0, 0]
    have h2 := DFunLike.congr_fun hsum !₂[0, 0, 1]
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, heval_d0, heval_d1,
      Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    exact ⟨funext isEmptyElim, funext fun j ↦ by fin_cases j <;> dsimp <;> linarith⟩
  have hstat_eval : ∀ (lam : Fin 2 → ℝ) (v : EuclideanSpace ℝ (Fin 3)),
      (fderiv ℝ exCdtProgram.obj exCdtStar -
        ∑ j : Fin 2, lam j • fderiv ℝ (exCdtProgram.ineqCon j) exCdtStar) v =
      -2 * (lam 0) * v 0 + (lam 1 - 5) * v 2 := fun lam v ↦ by
    simp only [Fin.sum_univ_two, hobj_d, sub_apply, add_apply, smul_apply, smul_eq_mul,
      fderiv_quadForm_apply hQ₀_symm, heval_d0, heval_d1, L₀, htoD]
    simp [exCdtQ₀, exCdtB₀, exCdtStar, dotProduct, mulVec_diagonal, Fin.sum_univ_three]; ring
  have hkkt : exCdtProgram.IsKKTPoint exCdtStar isEmptyElim ![0, 5] := by
    refine ⟨(exCdtProgram.mem_feasibleSet_iff).mp (by
      rw [exCdtProgram_feasibleSet, mem_exCdtFeasibleSet_iff]; norm_num [exCdtStar]),
      fun j ↦ by fin_cases j <;> norm_num, fun j ↦ by fin_cases j <;> simp
        [(exCdtProgram.mem_activeSet_iff).mp hact0, (exCdtProgram.mem_activeSet_iff).mp hact1],
      by rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; ext v; rw [hstat_eval]; simp⟩
  have hnot_sc0 : ¬ exCdtProgram.HasStrictComplementarity exCdtStar ![0, 5] :=
    fun hsc ↦ lt_irrefl (0 : ℝ) (hsc 0 hact0)
  have hnot_ssosc0 : ¬ exCdtProgram.HasSSOSC exCdtStar isEmptyElim ![0, 5] := by
    intro hss
    have hvBar_ker : (!₂[0, 1, 0] : EuclideanSpace ℝ (Fin 3)) ∈
        exCdtProgram.activeKernel exCdtStar := by
      rw [exCdtProgram.mem_activeKernel_iff]; refine ⟨isEmptyElim, fun j _ ↦ ?_⟩
      fin_cases j <;> dsimp <;> [rw [heval_d0]; rw [heval_d1]] <;> norm_num
    have hpos := hss.pos hvBar_ker fun h0 ↦
      one_ne_zero (congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0)
    rw [exCdtProgram.lagrangianSecondDeriv_apply] at hpos; let L_tot := L₀ + (5 : ℝ) • L₂
    have hL_eq : (fun z ↦ exCdtProgram.lagrangian z isEmptyElim ![0, 5]) =
        fun z ↦ quadForm exCdtQ₀ z + L_tot z + exCdtC₀ := funext fun z ↦ by
      simp only [NonlinearProgram.lagrangian_apply, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
        hineq1_eq, hobj_eq, L_tot, add_apply, smul_apply, smul_eq_mul]; ring
    have hfd_fun : (fun z ↦ fderiv ℝ (fun w ↦ exCdtProgram.lagrangian w isEmptyElim ![0, 5]) z) =
        fun z ↦ fderiv ℝ (quadForm exCdtQ₀) z + L_tot := funext fun z ↦ by
      rw [hL_eq, ((hasFDerivAt_quadForm hQ₀_symm z).fun_add
        L_tot.hasFDerivAt |>.add_const exCdtC₀).fderiv, (hasFDerivAt_quadForm hQ₀_symm z).fderiv]
    rw [hfd_fun, fderiv_add_const, fderiv_fderiv_quadForm_apply hQ₀_symm] at hpos
    simp [exCdtQ₀, dotProduct, mulVec_diagonal, Fin.sum_univ_three] at hpos
  refine ⟨hlicq, hkkt, hnot_sc0, hnot_ssosc0, fun μ lam hkkt' ↦ ?_⟩
  have hlam_eq : lam = ![0, 5] := by
    have hstat := hkkt'.stationarity
    rw [Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at hstat
    have h0 := DFunLike.congr_fun hstat !₂[1, 0, 0]
    have h2 := DFunLike.congr_fun hstat !₂[0, 0, 1]
    rw [hstat_eval] at h0 h2
    simp only [zero_apply, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    ext j; fin_cases j <;> dsimp <;> linarith
  have hμ_eq : μ = isEmptyElim := funext isEmptyElim
  subst hlam_eq; subst hμ_eq; exact ⟨hnot_sc0, hnot_ssosc0⟩

/-- **Observation 5.2 (impossibility of extending `(QQ2)` necessity to `(GCDT)`)**:
there exists an instance of `(GCDT)` (`\eqref{eq:gcdt}`) with symmetric matrices `Q₀, Q₁, Q₂`
admitting a strict local non-global minimizer at which LICQ holds and KKT multipliers exist, yet
neither strict complementarity nor the standard second-order sufficient optimality condition
holds. -/
theorem obs52_gcdt_strictLocalNonGlobalMin_not_ssoc :
    ∃ (Q₀ Q₁ Q₂ : Matrix (Fin 3) (Fin 3) ℝ) (b₀ b₁ b₂ : Fin 3 → ℝ) (c₁ c₂ : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 3)),
      Q₀.IsSymm ∧ Q₁.IsSymm ∧ Q₂.IsSymm ∧
      let P := gcdtProgram Q₀ b₀ Q₁ b₁ c₁ Q₂ b₂ c₂
      IsStrictLocalNonGlobalMinOn P.obj P.feasibleSet xStar ∧
      P.HasLICQ xStar ∧
      (∃ μ lam, P.IsKKTPoint xStar μ lam) ∧
      ∀ μ lam, P.IsKKTPoint xStar μ lam →
        ¬ P.HasStrictComplementarity xStar lam ∧ ¬ P.HasSSOSC xStar μ lam := by
  let P₀ := gcdtProgram exCdtQ₀ exCdtB₀ exCdtQ₁ exCdtB₁ exCdtC₁ exCdtQ₂ exCdtB₂ exCdtC₂
  have hobj : P₀.obj = fun x ↦ exCdtProgram.obj x + 5 / 8 := funext fun x ↦ by
    change gcdtQuad exCdtQ₀ exCdtB₀ 0 x = exCdtObj x + 5 / 8
    rw [exCdtObj_eq_gcdtQuad]; simp [gcdtQuad_apply, exCdtC₀]; ring
  have hlag_fderiv : ∀ μ lam y,
      fderiv ℝ (fun z ↦ P₀.lagrangian z μ lam) y =
        fderiv ℝ (fun z ↦ exCdtProgram.lagrangian z μ lam) y := fun μ lam y ↦ by
    have hfun : (fun z ↦ P₀.lagrangian z μ lam) =
        fun z ↦ exCdtProgram.lagrangian z μ lam + 5 / 8 := funext fun z ↦ by
      change P₀.obj z - ∑ i, μ i * P₀.eqCon i z - ∑ j, lam j * P₀.ineqCon j z =
        exCdtProgram.obj z - ∑ i, μ i * exCdtProgram.eqCon i z -
          ∑ j, lam j * exCdtProgram.ineqCon j z + 5 / 8
      rw [hobj]
      have h1 : ∀ i, P₀.eqCon i z = exCdtProgram.eqCon i z := fun _ ↦ rfl
      have h2 : ∀ j, P₀.ineqCon j z = exCdtProgram.ineqCon j z := fun _ ↦ rfl
      simp only [h1, h2]; ring
    rw [hfun, fderiv_add_const]
  have hkkt_iff :
      ∀ μ lam, P₀.IsKKTPoint exCdtStar μ lam ↔ exCdtProgram.IsKKTPoint exCdtStar μ lam :=
    fun μ lam ↦ by
      have hstat_obj : fderiv ℝ P₀.obj exCdtStar = fderiv ℝ exCdtProgram.obj exCdtStar := by
        rw [hobj, fderiv_add_const]
      constructor <;> rintro ⟨hfeas, hnn, hcs, hstat⟩
      · refine ⟨hfeas, hnn, hcs, ?_⟩
        change fderiv ℝ exCdtProgram.obj exCdtStar -
            ∑ i : Empty, μ i • fderiv ℝ (exCdtProgram.eqCon i) exCdtStar -
            ∑ j : Fin 2, lam j • fderiv ℝ (exCdtProgram.ineqCon j) exCdtStar = 0
        rw [← hstat_obj]; exact hstat
      · refine ⟨hfeas, hnn, hcs, ?_⟩
        change fderiv ℝ P₀.obj exCdtStar -
            ∑ i : Empty, μ i • fderiv ℝ (P₀.eqCon i) exCdtStar -
            ∑ j : Fin 2, lam j • fderiv ℝ (P₀.ineqCon j) exCdtStar = 0
        rw [hstat_obj]; exact hstat
  have hlicq : P₀.HasLICQ exCdtStar := by
    rw [P₀.hasLICQ_iff_forall_sum_eq_zero]
    exact (exCdtProgram.hasLICQ_iff_forall_sum_eq_zero exCdtStar).mp exCdt_licq_kkt_not_ssoc.1
  refine ⟨exCdtQ₀, exCdtQ₁, exCdtQ₂, exCdtB₀, exCdtB₁, exCdtB₂, exCdtC₁, exCdtC₂, exCdtStar,
    isSymm_diagonal _, isSymm_one, isSymm_zero, ?_, hlicq,
    ⟨isEmptyElim, ![0, 5], (hkkt_iff _ _).mpr exCdt_licq_kkt_not_ssoc.2.1⟩, fun μ lam hkkt ↦ ?_⟩
  · rw [gcdtProgram_obj, gcdtProgram_feasibleSet]; exact exCdt_strictLocalNonGlobalMin.2.1
  · have h := exCdt_licq_kkt_not_ssoc.2.2.2.2 μ lam ((hkkt_iff μ lam).mp hkkt)
    refine ⟨h.1, fun hss ↦ h.2 fun v hv hvne ↦ ?_⟩
    have hv' : v ∈ P₀.activeKernel exCdtStar := hv
    have hpos := hss.pos hv' hvne
    rw [P₀.lagrangianSecondDeriv_apply,
      show (fun y ↦ fderiv ℝ (fun z ↦ P₀.lagrangian z μ lam) y) =
        fun y ↦ fderiv ℝ (fun z ↦ exCdtProgram.lagrangian z μ lam) y from
        funext (hlag_fderiv μ lam)] at hpos
    rwa [exCdtProgram.lagrangianSecondDeriv_apply]

end Observation5_2_Example5_3

end Papers.arxiv_2107_05816
