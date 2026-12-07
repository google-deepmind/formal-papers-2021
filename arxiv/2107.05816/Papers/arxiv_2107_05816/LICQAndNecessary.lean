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

import Papers.arxiv_2107_05816.SingleConstraint
import PaperLib.Optimization.Conic.FinslerMore
import PaperLib.Optimization.Conic.BrickmanPolyak

/-!
# LICQ and First- and Second-Order Necessary Conditions for Local Non-Global Minimizers of (QQ2)

Formalization of Section 3.2 and Section 4.1 of
`HCDT_20200429.tex` (`arXiv:2107.05816v2`) on `EuclideanSpace ℝ n`:

1. **Indefiniteness of `A₂ - A₁`**: under Slater feasibility
   `HasSlaterQQ2 A₁ A₂` and upper feasibility `HasStrictUpperQQ2 A₁ A₂`, the difference matrix
   `A₂ - A₁` takes both strictly negative and strictly positive quadratic values
   (`exists_quadForm_sub_neg_and_pos`).
2. **Global optimality when LICQ fails**: in dimension `3 ≤ Fintype.card n`
   under Polyak's assumptions `(C1)`–`(C3)`, any local minimizer `x` of `(QQ2)` with
   `quadForm A₂ x = 1` where LICQ fails is globally optimal on `qq2FeasibleSet A₁ A₂`
   (`isGlobalMinOn_of_isLocalMinOn_qq2_of_not_hasLICQ`), proved via the feasible quadratic curve
   `x(t) = (x + t v) / √((x + t v)ᵀ A₁ (x + t v))`, Peng–Yuan's null-cone spanning lemma, the
   homogeneous $\mathcal{S}$-lemma, and Polyak's global optimality theorem.
3. **Regularity at local non-global minimizers**: at any local non-global minimizer `x` of `(QQ2)`
   under `(C1)`–`(C2)`, upper feasibility `(C3)` holds, both constraints bind (`q₁(x) = q₂(x) = 1`),
   and LICQ holds (`hasLICQ_of_isLocalNonGlobalMinOn_qq2`).
4. **Strict complementarity**: every local non-global minimizer of `(QQ2)`
   under `(C1)`–`(C2)` admits KKT multipliers `α ∈ ℝ` and `β > 0`
   (`exists_kkt_strictComplementarity_of_isLocalNonGlobalMinOn_qq2`).
5. **Unique negative eigenvalue of the Lagrangian Hessian and Remark 4.3**:
   at every local non-global minimizer of `(QQ2)`, `A₀ + α • A₁ + β • A₂` is nonnegative on the
   hyperplane `{v | vᵀ (A₂ - A₁) x = 0}` (`tangentHyperplane_nonneg_of_isLocalNonGlobalMinOn_qq2`)
   and has **exactly one** strictly negative eigenvalue
   (`exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2`); at any local minimizer
   (global or non-global), it has **at most one** strictly negative eigenvalue
   (`exists_kkt_atMostOne_negEigenvalue_of_isLocalMinOn_qq2`).
6. **Non-vacuity witness**: explicit `Fin 3` instance of `(QQ2)` exhibiting a strict local
   non-global minimizer satisfying LICQ, strict complementarity `β > 0`, and unique negative
   Lagrangian eigenvalue (`exists_qq2_localNonGlobalMin_witness_fin_three`).

## Main declarations

- `Papers.arxiv_2107_05816.exists_quadForm_sub_neg_and_pos`.
- `Papers.arxiv_2107_05816.isGlobalMinOn_qq2_of_kkt_posSemidef`.
- `Papers.arxiv_2107_05816.isGlobalMinOn_of_isLocalMinOn_qq2_of_not_hasLICQ`.
- `Papers.arxiv_2107_05816.hasLICQ_of_isLocalNonGlobalMinOn_qq2`.
- `Papers.arxiv_2107_05816.exists_kkt_strictComplementarity_of_isLocalNonGlobalMinOn_qq2`.
- `Papers.arxiv_2107_05816.tangentHyperplane_nonneg_of_isLocalNonGlobalMinOn_qq2`.
- `Papers.arxiv_2107_05816.exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2`.
- `Papers.arxiv_2107_05816.exists_kkt_atMostOne_negEigenvalue_of_isLocalMinOn_qq2`.
- `Papers.arxiv_2107_05816.exists_qq2_localNonGlobalMin_witness_fin_three`.

## Source correspondence

Formalizes Section 3.2 (`\label{s3.2}`: Lemma 3.7 `\label{re:indefinite}`, Theorem 3.8
`\label{th:LICQ}`, and the reduction when `\eqref{eq:as2ee}` fails) and Section 4.1
(`\label{s4.1}`: Theorem 4.1 `\label{th:HCDT_l1}`, Theorem 4.2 `\label{th:HCDT_l}`, and
Remark 4.3 at lines 783–791) of `HCDT_20200429.tex`
(`arXiv:2107.05816v2`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2107_05816

/-! ### 1. Neighborhood Quadratic Sign & Spectral Helpers -/

section PrivateHelpers

private lemma quad_poly_nonneg_of_nhds {c₁ c₂ : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ 2 * t * c₁ + t ^ 2 * c₂) : c₁ = 0 ∧ 0 ≤ c₂ := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ 2 * c₁ + t * c₂ := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with
      t ht ht_pos
    have hfac : t * (2 * c₁ + t * c₂) = 2 * t * c₁ + t ^ 2 * c₂ := by ring
    exact nonneg_of_mul_nonneg_right (hfac.symm ▸ ht) ht_pos
  have hneg : ∀ᶠ t : ℝ in 𝓝[<] 0, 2 * c₁ + t * c₂ ≤ 0 := by
    filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin (s := Iio (0 : ℝ))] with
      t ht ht_neg
    have hfac : t * (2 * c₁ + t * c₂) = 2 * t * c₁ + t ^ 2 * c₂ := by ring
    nlinarith [show 0 ≤ t * (2 * c₁ + t * c₂) from hfac.symm ▸ ht,
      show t < 0 from ht_neg]
  have hcont : Continuous fun t : ℝ ↦ 2 * c₁ + t * c₂ :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hc₁_ge : 0 ≤ 2 * c₁ := by
    have htend : Tendsto (fun t : ℝ ↦ 2 * c₁ + t * c₂) (𝓝[>] 0) (𝓝 (2 * c₁)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend hpos
  have hc₁_le : 2 * c₁ ≤ 0 := by
    have htend : Tendsto (fun t : ℝ ↦ 2 * c₁ + t * c₂) (𝓝[<] 0) (𝓝 (2 * c₁)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend hneg
  have hc₁ : c₁ = 0 := by linarith
  refine ⟨hc₁, ?_⟩
  have hsq : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t ^ 2 * c₂ := by
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    simpa [hc₁] using ht
  obtain ⟨r, hr, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hsq
  exact nonneg_of_mul_nonneg_right (hb ⟨half_pos hr, half_lt_self hr⟩)
    (sq_pos_of_pos (half_pos hr))

private lemma quadForm_sub_smul_eq_of_mulVec_eq_zero {n : Type*} [Fintype n]
    {H : Matrix n n ℝ} (hH : H.IsSymm) {x : EuclideanSpace ℝ n} (hx : H *ᵥ x.ofLp = 0)
    (v : EuclideanSpace ℝ n) (c : ℝ) :
    quadForm H (v - c • x) = quadForm H v := by
  rw [quadForm_sub hH v (c • x), quadForm_smul]
  have hHx : quadForm H x = 0 := by rw [quadForm_apply, hx, dotProduct_zero]
  have hcx : (c • x).ofLp ⬝ᵥ H *ᵥ v.ofLp = 0 := by
    rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_mulVec, ← mulVec_transpose, hH.eq, dotProduct_comm, hx, dotProduct_zero, mul_zero]
  rw [hHx, hcx]
  ring

private lemma quadForm_eigenbasis_combo {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.IsHermitian) {i j : n} (hij : i ≠ j) (a₁ a₂ : ℝ) :
    quadForm G (a₁ • hG.eigenvectorBasis i + a₂ • hG.eigenvectorBasis j) =
      a₁ ^ 2 * hG.eigenvalues i + a₂ ^ 2 * hG.eigenvalues j := by
  let b := hG.eigenvectorBasis
  have horth : ∀ p q : n, (b p).ofLp ⬝ᵥ (b q).ofLp = if p = q then 1 else 0 := fun p q ↦ by
    rw [dotProduct_comm, ← star_trivial (b p).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp b.orthonormal p q
  have hGmul : G *ᵥ (a₁ • b i + a₂ • b j).ofLp =
      (a₁ * hG.eigenvalues i) • (b i).ofLp + (a₂ * hG.eigenvalues j) • (b j).ofLp := by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_add, mulVec_smul, mulVec_smul,
      hG.mulVec_eigenvectorBasis i, hG.mulVec_eigenvectorBasis j, smul_smul, smul_smul,
      mul_comm a₁, mul_comm a₂]
  rw [quadForm_apply, hGmul]
  change (a₁ • (b i).ofLp + a₂ • (b j).ofLp) ⬝ᵥ
      ((a₁ * hG.eigenvalues i) • (b i).ofLp + (a₂ * hG.eigenvalues j) • (b j).ofLp) = _
  rw [add_dotProduct, dotProduct_add, dotProduct_add,
    smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    horth i i, horth i j, horth j i, horth j j]
  simp only [↓reduceIte, hij, hij.symm]
  ring

private lemma card_neg_eigenvalues_le_one_of_hyperplane_nonneg
    {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.IsHermitian) (w : n → ℝ)
    (hnonneg : ∀ v : EuclideanSpace ℝ n, v.ofLp ⬝ᵥ w = 0 → 0 ≤ quadForm G v) :
    Fintype.card {i : n // hG.eigenvalues i < 0} ≤ 1 := by
  rw [Fintype.card_le_one_iff]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  by_contra hij_sub
  have hij : i ≠ j := fun h ↦ hij_sub (Subtype.ext h)
  let b := hG.eigenvectorBasis
  let c₁ : ℝ := (b i).ofLp ⬝ᵥ w
  let c₂ : ℝ := (b j).ofLp ⬝ᵥ w
  by_cases hc₁ : c₁ = 0
  · let v : EuclideanSpace ℝ n := (1 : ℝ) • b i + (0 : ℝ) • b j
    have hv_orth : v.ofLp ⬝ᵥ w = 0 := by
      simp [v, c₁, hc₁]
    have hv_ge : 0 ≤ quadForm G v := hnonneg v hv_orth
    have hv_val : quadForm G v = hG.eigenvalues i := by
      rw [quadForm_eigenbasis_combo hG hij]
      ring
    linarith
  · let v : EuclideanSpace ℝ n := c₂ • b i + (-c₁) • b j
    have hv_orth : v.ofLp ⬝ᵥ w = 0 := by
      simp only [v, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
        smul_eq_mul, c₁, c₂]
      ring
    have hv_ge : 0 ≤ quadForm G v := hnonneg v hv_orth
    have hv_val : quadForm G v = c₂ ^ 2 * hG.eigenvalues i + (-c₁) ^ 2 * hG.eigenvalues j :=
      quadForm_eigenbasis_combo hG hij c₂ (-c₁)
    have hterm1 : c₂ ^ 2 * hG.eigenvalues i ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c₂) hi.le
    have hterm2 : (-c₁) ^ 2 * hG.eigenvalues j < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (neg_ne_zero.mpr hc₁)) hj
    linarith

private lemma posSemidef_of_forall_eigenvalues_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG : G.IsHermitian) (hev : ∀ i : n, 0 ≤ hG.eigenvalues i) :
    G.PosSemidef := by
  classical
  let b := hG.eigenvectorBasis
  have horth : ∀ p q : n, (b p).ofLp ⬝ᵥ (b q).ofLp = if p = q then 1 else 0 := fun p q ↦ by
    rw [dotProduct_comm, ← star_trivial (b p).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp b.orthonormal p q
  refine PosSemidef.of_dotProduct_mulVec_nonneg hG fun x ↦ ?_
  rw [star_trivial]
  let xe : EuclideanSpace ℝ n := WithLp.toLp 2 x
  let c : n → ℝ := fun i ↦ ⟪b i, xe⟫_ℝ
  have hx_eq : x = ∑ i : n, c i • (b i).ofLp := by
    have hrepr := congr_arg WithLp.ofLp (b.sum_repr' xe)
    simpa [xe, c, WithLp.ofLp_sum, WithLp.ofLp_smul] using hrepr.symm
  have hGx : G *ᵥ x = ∑ j : n, (c j * hG.eigenvalues j) • (b j).ofLp := by
    rw [hx_eq, mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_smul, hG.mulVec_eigenvectorBasis j, smul_smul, mul_comm]
  have hquad : x ⬝ᵥ G *ᵥ x = ∑ i : n, hG.eigenvalues i * c i ^ 2 := by
    calc x ⬝ᵥ G *ᵥ x
        = (∑ i : n, c i • (b i).ofLp) ⬝ᵥ (∑ j : n, (c j * hG.eigenvalues j) • (b j).ofLp) := by
            conv_lhs => arg 2; rw [hGx]
            conv_lhs => arg 1; rw [hx_eq]
      _ = ∑ i : n, c i * ∑ j : n, (c j * hG.eigenvalues j) * ((b i).ofLp ⬝ᵥ (b j).ofLp) := by
            rw [sum_dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [smul_dotProduct, dotProduct_sum, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul]
      _ = ∑ i : n, c i * (c i * hG.eigenvalues i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [horth i, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
              ↓reduceIte]
      _ = ∑ i : n, hG.eigenvalues i * c i ^ 2 := Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hev i) (sq_nonneg _)

end PrivateHelpers

/-! ### 2. Section 3.2: Indefiniteness of `A₂ - A₁` and LICQ Theorem for (QQ2) -/

section Section3_2
variable {n : Type*} [Fintype n]

/-- **Indefiniteness of `A₂ - A₁`**: under Slater feasibility
`HasSlaterQQ2 A₁ A₂` and strict upper feasibility `HasStrictUpperQQ2 A₁ A₂`, the difference
`A₂ - A₁` is indefinite (takes both strictly negative and strictly positive quadratic values). -/
theorem exists_quadForm_sub_neg_and_pos {A₁ A₂ : Matrix n n ℝ}
    (hSlater : HasSlaterQQ2 A₁ A₂) (hUpper : HasStrictUpperQQ2 A₁ A₂) :
    (∃ u : EuclideanSpace ℝ n, quadForm (A₂ - A₁) u < 0) ∧
      (∃ v : EuclideanSpace ℝ n, 0 < quadForm (A₂ - A₁) v) := by
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hSlater
  obtain ⟨x₁, hx₁₁, hx₁₂⟩ := hUpper
  refine ⟨⟨x₀, ?_⟩, ⟨x₁, ?_⟩⟩
  · rw [quadForm_sub_matrix]; linarith
  · rw [quadForm_sub_matrix]; linarith

/-- **Sufficient KKT + positive-semidefiniteness condition for global optimality in `(QQ2)`**
(Polyak's Theorem 2.5): in dimension `3 ≤ Fintype.card n` under
`HasPencilPosDef A₁ A₂` and `HasSlaterQQ2 A₁ A₂`, a feasible point `x` admitting `α ∈ ℝ` and
`β ≥ 0` with `β * (quadForm A₂ x - 1) = 0`, `(A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0`, and
`(A₀ + α • A₁ + β • A₂).PosSemidef` is a global minimizer of `(QQ2)`. -/
theorem isGlobalMinOn_qq2_of_kkt_posSemidef (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n} (hx : x ∈ qq2FeasibleSet A₁ A₂) {α β : ℝ}
    (hβ : 0 ≤ β) (hcompl : β * (quadForm A₂ x - 1) = 0)
    (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0)
    (hpsd : (A₀ + α • A₁ + β • A₂).PosSemidef) :
    IsGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x := by
  obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hSlater
  have hSlater' : ∃ u₀ : n → ℝ, u₀ ⬝ᵥ A₁ *ᵥ u₀ = 1 ∧ u₀ ⬝ᵥ A₂ *ᵥ u₀ < 1 :=
    ⟨x₀.ofLp, hx₀₁, hx₀₂⟩
  have hiff := Matrix.isGlobalMin_homogQCQP_ineq_iff_of_pencil_posDef hn hA₀ hA₁ hA₂ hPD hSlater'
    x.ofLp
  have hrhs : x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧ x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 1 ∧
      ∃ α' β' : ℝ, 0 ≤ β' ∧ β' * (x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp - 1) = 0 ∧
        (A₀ + α' • A₁ + β' • A₂) *ᵥ x.ofLp = 0 ∧ (A₀ + α' • A₁ + β' • A₂).PosSemidef :=
    ⟨hx.1, hx.2, α, β, hβ, hcompl, hgrad, hpsd⟩
  obtain ⟨_, _, hmin⟩ := hiff.mpr hrhs
  refine ⟨hx, fun y hy ↦ ?_⟩
  change quadForm A₀ x ≤ quadForm A₀ y
  rw [quadForm_apply, quadForm_apply]
  exact hmin y.ofLp hy.1 hy.2

/-- **Global optimality when LICQ fails**:
in dimension `3 ≤ Fintype.card n`, suppose `A₀, A₁, A₂` are symmetric and satisfy
`HasPencilPosDef A₁ A₂`, `HasSlaterQQ2 A₁ A₂`, and `HasStrictUpperQQ2 A₁ A₂`. If `x` is a local
minimizer of `quadForm A₀` on `qq2FeasibleSet A₁ A₂` with `quadForm A₂ x = 1` where LICQ fails,
then `x` is a global minimizer of `(QQ2)`. -/
theorem isGlobalMinOn_of_isLocalMinOn_qq2_of_not_hasLICQ (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    (hUpper : HasStrictUpperQQ2 A₁ A₂) {x : EuclideanSpace ℝ n}
    (hx : x ∈ qq2FeasibleSet A₁ A₂) (hq2 : quadForm A₂ x = 1)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    (hnlicq : ¬ (qq2Program A₀ A₁ A₂).HasLICQ x) :
    IsGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x := by
  have hx1 : quadForm A₁ x = 1 := hx.1
  have hdepen : (A₂ - A₁) *ᵥ x.ofLp = 0 := by
    rw [qq2Program_hasLICQ_iff_of_eq A₀ hA₁ hA₂ hq2, Fintype.not_linearIndependent_iff] at hnlicq
    obtain ⟨c, hsum, k, hck⟩ := hnlicq
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hdot : x.ofLp ⬝ᵥ (c 0 • (A₁ *ᵥ x.ofLp) + c 1 • (A₂ *ᵥ x.ofLp)) = 0 := by
      rw [hsum, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← quadForm_apply, ← quadForm_apply, hx1, hq2, mul_one, mul_one] at hdot
    have hc1_ne : c 1 ≠ 0 := by
      fin_cases k
      · intro hc1_0; apply hck; change c 0 = 0; linarith
      · exact hck
    have hcomb : c 1 • ((A₂ - A₁) *ᵥ x.ofLp) = 0 := by
      have hc0 : c 0 = -c 1 := by linarith
      rw [hc0, neg_smul] at hsum
      rw [sub_mulVec, smul_sub]
      calc c 1 • A₂ *ᵥ x.ofLp - c 1 • A₁ *ᵥ x.ofLp
          = -(c 1 • A₁ *ᵥ x.ofLp) + c 1 • A₂ *ᵥ x.ofLp := by abel
        _ = 0 := hsum
    exact (smul_eq_zero.mp hcomb).resolve_left hc1_ne
  obtain ⟨⟨uNeg, huNeg⟩, ⟨uPos, huPos⟩⟩ := exists_quadForm_sub_neg_and_pos hSlater hUpper
  let w : ℝ := -(quadForm A₀ x)
  let H : Matrix n n ℝ := A₀ + w • A₁
  have hH : H.IsSymm := hA₀.add (hA₁.smul w)
  have hHx : quadForm H x = 0 := by
    rw [quadForm_add_matrix, quadForm_smul_matrix, hx1]; dsimp [w]; ring
  have hcurve : ∀ v : EuclideanSpace ℝ n, quadForm (A₂ - A₁) v ≤ 0 →
      v.ofLp ⬝ᵥ H *ᵥ x.ofLp = 0 ∧ 0 ≤ quadForm H v := by
    intro v hv_le
    let s : ℝ → ℝ := fun t ↦ quadForm A₁ (x + t • v)
    let γ : ℝ → EuclideanSpace ℝ n := fun t ↦ (Real.sqrt (s t))⁻¹ • (x + t • v)
    have hs_cont : Continuous s :=
      (continuous_quadForm A₁).comp (continuous_const.add (continuous_id.smul continuous_const))
    have hs0 : s 0 = 1 := by simpa [s] using hx1
    have hs_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < s t :=
      (hs_cont.tendsto 0).eventually (by rw [hs0]; exact Ioi_mem_nhds zero_lt_one)
    have hγ_feas : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ qq2FeasibleSet A₁ A₂ := by
      filter_upwards [hs_pos] with t hst
      have hq1t : quadForm A₁ (γ t) = 1 := by
        rw [quadForm_smul, inv_pow, Real.sq_sqrt hst.le]
        exact inv_mul_cancel₀ hst.ne'
      have hsub_t : quadForm (A₂ - A₁) (γ t) ≤ 0 := by
        rw [quadForm_smul, inv_pow, Real.sq_sqrt hst.le, quadForm_add_smul (hA₂.sub hA₁) x v t]
        have hqx_sub : quadForm (A₂ - A₁) x = 0 := by rw [quadForm_apply, hdepen, dotProduct_zero]
        have hvx_sub : v.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ x.ofLp = 0 := by rw [hdepen, dotProduct_zero]
        rw [hqx_sub, hvx_sub, mul_zero, zero_add, zero_add]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hst.le)
          (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hv_le)
      have hq2t : quadForm A₂ (γ t) ≤ 1 := by
        rw [quadForm_sub_matrix, hq1t, sub_nonpos] at hsub_t
        exact hsub_t
      exact ⟨hq1t, hq2t⟩
    have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[qq2FeasibleSet A₁ A₂] x) := by
      have hγ_cont : ContinuousAt γ 0 :=
        (hs_cont.sqrt.continuousAt.inv₀ (by rw [hs0]; norm_num)).smul
          (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      have hγ0 : γ 0 = x := by simp [γ, hs0]
      exact tendsto_nhdsWithin_iff.2 ⟨by simpa [hγ0] using hγ_cont.tendsto, hγ_feas⟩
    have hpoly : ∀ᶠ t in 𝓝 (0 : ℝ),
        0 ≤ 2 * t * (v.ofLp ⬝ᵥ H *ᵥ x.ofLp) + t ^ 2 * quadForm H v := by
      filter_upwards [hγ_tend.eventually hmin, hs_pos, hγ_feas] with t ht hst htfeas
      have h0 : quadForm H (γ t) =
          (s t)⁻¹ * (2 * t * (v.ofLp ⬝ᵥ H *ᵥ x.ofLp) + t ^ 2 * quadForm H v) := by
        rw [quadForm_smul, inv_pow, Real.sq_sqrt hst.le, quadForm_add_smul hH x v t, hHx, zero_add]
      have h1 : quadForm H (γ t) = quadForm A₀ (γ t) - quadForm A₀ x := by
        rw [quadForm_add_matrix, quadForm_smul_matrix, htfeas.1]; dsimp [w]; ring
      have hnonneg : 0 ≤ (s t)⁻¹ * (2 * t * (v.ofLp ⬝ᵥ H *ᵥ x.ofLp) + t ^ 2 * quadForm H v) := by
        rw [← h0, h1]; exact sub_nonneg.mpr ht
      exact nonneg_of_mul_nonneg_right hnonneg (inv_pos.mpr hst)
    exact quad_poly_nonneg_of_nhds hpoly
  have hgradH : H *ᵥ x.ofLp = 0 := by
    let φ : (n → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ u ⬝ᵥ H *ᵥ x.ofLp
        map_add' := fun u₁ u₂ ↦ add_dotProduct u₁ u₂ (H *ᵥ x.ofLp)
        map_smul' := fun r u ↦ by simp [smul_dotProduct] }
    have hspan_top : Submodule.span ℝ {u : n → ℝ | u ⬝ᵥ (A₂ - A₁) *ᵥ u = 0} = ⊤ :=
      Matrix.span_quadForm_eq_zero_eq_top (hA₂.sub hA₁) ⟨uPos.ofLp, huPos⟩ ⟨uNeg.ofLp, huNeg⟩
    have hsub_ker : {u : n → ℝ | u ⬝ᵥ (A₂ - A₁) *ᵥ u = 0} ⊆ LinearMap.ker φ := by
      intro u hu
      change φ u = 0
      exact (hcurve (WithLp.toLp 2 u) (le_of_eq hu)).1
    have htop_ker : (⊤ : Submodule ℝ (n → ℝ)) ≤ LinearMap.ker φ := by
      rw [← hspan_top]; exact Submodule.span_le.mpr hsub_ker
    have hself : φ (H *ᵥ x.ofLp) = 0 := htop_ker Submodule.mem_top
    exact dotProduct_self_eq_zero.mp hself
  have hS_infeas : ¬ ∃ u : n → ℝ, u ⬝ᵥ H *ᵥ u < 0 ∧ u ⬝ᵥ (A₂ - A₁) *ᵥ u ≤ 0 := by
    rintro ⟨u, huH, huSub⟩
    have hnn := (hcurve (WithLp.toLp 2 u) huSub).2
    rw [quadForm_apply, WithLp.ofLp_toLp] at hnn
    linarith
  obtain ⟨β, hβ_nn, hβ_psd⟩ :=
    (Matrix.sLemma_homog_not_exists_lt_iff hH (hA₂.sub hA₁) ⟨uNeg.ofLp, huNeg⟩).1 hS_infeas
  let α : ℝ := w - β
  have hG_eq : H + β • (A₂ - A₁) = A₀ + α • A₁ + β • A₂ := by
    ext i j; simp [H, α]; ring
  have hgradG : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0 := by
    rw [← hG_eq, add_mulVec, smul_mulVec, hgradH, hdepen, smul_zero, add_zero]
  have hpsdG : (A₀ + α • A₁ + β • A₂).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_iff_isSymm.mpr ((hA₀.add (hA₁.smul α)).add (hA₂.smul β))) fun u ↦ ?_
    rw [star_trivial, ← hG_eq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      smul_eq_mul]
    exact hβ_psd u
  have hcompl : β * (quadForm A₂ x - 1) = 0 := by rw [hq2, sub_self, mul_zero]
  exact isGlobalMinOn_qq2_of_kkt_posSemidef hn hA₀ hA₁ hA₂ hPD hSlater hx hβ_nn hcompl hgradG hpsdG

/-- Under `HasPencilPosDef A₁ A₂`, `HasSlaterQQ2 A₁ A₂`, and `3 ≤ Fintype.card n`, the existence
of a local non-global minimizer of `(QQ2)` implies strict upper feasibility
`HasStrictUpperQQ2 A₁ A₂`. -/
theorem hasStrictUpperQQ2_of_isLocalNonGlobalMinOn_qq2 {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    HasStrictUpperQQ2 A₁ A₂ := by
  by_contra hnot
  have hset_eq : qq2FeasibleSet A₁ A₂ = qq1FeasibleSet A₁ := by
    ext y
    simp only [mem_qq2FeasibleSet_iff, mem_qq1FeasibleSet_iff, and_iff_left_iff_imp]
    intro hy1
    by_contra hgt
    exact hnot ⟨y, hy1, lt_of_not_ge hgt⟩
  rw [hset_eq] at hx
  exact not_isLocalNonGlobalMinOn_qq1 hA₀ hA₁ x hx

/-- **Regularity and LICQ at local non-global minimizers of `(QQ2)`**:
in dimension `3 ≤ Fintype.card n` under `HasPencilPosDef A₁ A₂` and `HasSlaterQQ2 A₁ A₂`, at any
local non-global minimizer `x` of `(QQ2)`, upper feasibility `HasStrictUpperQQ2 A₁ A₂` holds, both
constraints are binding (`quadForm A₁ x = 1` and `quadForm A₂ x = 1`), and LICQ holds at `x`. -/
theorem hasLICQ_of_isLocalNonGlobalMinOn_qq2 (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    HasStrictUpperQQ2 A₁ A₂ ∧ quadForm A₁ x = 1 ∧ quadForm A₂ x = 1 ∧
      (qq2Program A₀ A₁ A₂).HasLICQ x := by
  have hUpper : HasStrictUpperQQ2 A₁ A₂ := hasStrictUpperQQ2_of_isLocalNonGlobalMinOn_qq2 hA₀ hA₁ hx
  have hq1 : quadForm A₁ x = 1 := hx.mem.1
  have hq2 : quadForm A₂ x = 1 := eq_one_of_isLocalNonGlobalMinOn_qq2 hA₀ hA₁ hx
  refine ⟨hUpper, hq1, hq2, ?_⟩
  by_contra hnlicq
  have hglob := isGlobalMinOn_of_isLocalMinOn_qq2_of_not_hasLICQ hn hA₀ hA₁ hA₂ hPD hSlater hUpper
    hx.mem hq2 hx.isLocalMinOn hnlicq
  rw [isLocalNonGlobalMinOn_iff_not_isMinOn] at hx
  exact hx.2.2 hglob.isMinOn

end Section3_2

/-! ### 3. Section 4.1: Strict Complementarity & Unique Negative Eigenvalue for (QQ2) -/

section Section4_1
variable {n : Type*} [Fintype n]

/-- **Strict complementarity at local non-global minimizers of `(QQ2)`**:
in dimension `3 ≤ Fintype.card n` under `HasPencilPosDef A₁ A₂` and `HasSlaterQQ2 A₁ A₂`, at any
local non-global minimizer `x` of `(QQ2)`, there exist KKT multipliers `α ∈ ℝ` and `β > 0`
satisfying `(A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0` and `quadForm A₂ x = 1`. -/
theorem exists_kkt_strictComplementarity_of_isLocalNonGlobalMinOn_qq2 (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    ∃ α β : ℝ, 0 < β ∧ (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0 ∧ quadForm A₂ x = 1 := by
  obtain ⟨_, hq1, hq2, hlicq⟩ :=
    hasLICQ_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx
  obtain ⟨α, β, hβ_nn, hgrad, _, _, hsec0⟩ :=
    exists_kkt_secondOrder_of_isLocalMinOn_qq2 hA₀ hA₁ hA₂ hx.mem hq2 hx.isLocalMinOn hlicq
  rcases eq_or_lt_of_le hβ_nn with rfl | hβ_pos
  · exfalso
    rw [zero_smul, add_zero] at hgrad hsec0
    have hH : (A₀ + α • A₁).IsSymm := hA₀.add (hA₁.smul α)
    have hhalf : ∀ v : EuclideanSpace ℝ n, v.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ x.ofLp ≤ 0 →
        0 ≤ quadForm (A₀ + α • A₁) v := by
      intro v hv_sub
      let c : ℝ := v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp
      let vbar : EuclideanSpace ℝ n := v - c • x
      have hvbar1 : vbar.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 := by
        have hx1' : x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 := hq1
        rw [show vbar.ofLp = v.ofLp - c • x.ofLp from rfl, sub_dotProduct, smul_dotProduct,
          smul_eq_mul, hx1', mul_one]
        dsimp [c]; ring
      have hvbar2 : vbar.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp ≤ 0 := by
        have hq2' : x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 1 := hq2
        rw [show vbar.ofLp = v.ofLp - c • x.ofLp from rfl, sub_dotProduct, smul_dotProduct,
          smul_eq_mul, hq2', mul_one]
        rw [sub_mulVec, dotProduct_sub] at hv_sub
        dsimp [c]; linarith
      have hvbar_ge := hsec0 rfl vbar hvbar1 hvbar2
      rw [← quadForm_apply, quadForm_sub_smul_eq_of_mulVec_eq_zero hH hgrad v c] at hvbar_ge
      exact hvbar_ge
    have hpsd : (A₀ + α • A₁ + (0 : ℝ) • A₂).PosSemidef := by
      rw [zero_smul, add_zero]
      refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hH) fun u ↦ ?_
      rw [star_trivial]
      let ue : EuclideanSpace ℝ n := WithLp.toLp 2 u
      rcases le_or_gt (ue.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ x.ofLp) 0 with hle | hgt
      · exact hhalf ue hle
      · have hneg_le : (-ue).ofLp ⬝ᵥ (A₂ - A₁) *ᵥ x.ofLp ≤ 0 := by
          rw [WithLp.ofLp_neg, neg_dotProduct]; linarith
        have hge := hhalf (-ue) hneg_le
        rwa [quadForm_neg, quadForm_apply] at hge
    have hgrad0 : (A₀ + α • A₁ + (0 : ℝ) • A₂) *ᵥ x.ofLp = 0 := by
      rw [zero_smul, add_zero]; exact hgrad
    have hglob := isGlobalMinOn_qq2_of_kkt_posSemidef hn hA₀ hA₁ hA₂ hPD hSlater hx.mem
      le_rfl (zero_mul _) hgrad0 hpsd
    rw [isLocalNonGlobalMinOn_iff_not_isMinOn] at hx
    exact hx.2.2 hglob.isMinOn
  · exact ⟨α, β, hβ_pos, hgrad, hq2⟩

/-- **Variational tangent-hyperplane characterization (`\eqref{eq:th4.2}`)**:
at a local non-global minimizer `x` of `(QQ2)` with KKT multipliers `α ∈ ℝ` and `β > 0`, the
Lagrangian Hessian `A₀ + α • A₁ + β • A₂` is positive semidefinite on the hyperplane
`{v | vᵀ (A₂ - A₁) x = 0}`. -/
theorem tangentHyperplane_nonneg_of_isLocalNonGlobalMinOn_qq2 (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    {α β : ℝ} (hβ : 0 < β) (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0) :
    ∀ v : EuclideanSpace ℝ n, v.ofLp ⬝ᵥ (A₂ - A₁) *ᵥ x.ofLp = 0 →
      0 ≤ quadForm (A₀ + α • A₁ + β • A₂) v := by
  obtain ⟨_, hq1, hq2, hlicq⟩ :=
    hasLICQ_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx
  obtain ⟨α', β', _, hgrad', _, hsec_pos, _⟩ :=
    exists_kkt_secondOrder_of_isLocalMinOn_qq2 hA₀ hA₁ hA₂ hx.mem hq2 hx.isLocalMinOn hlicq
  have huniq : α = α' ∧ β = β' := by
    rw [qq2Program_hasLICQ_iff_of_eq A₀ hA₁ hA₂ hq2, Fintype.linearIndependent_iff] at hlicq
    have hdiff : (α - α') • (A₁ *ᵥ x.ofLp) + (β - β') • (A₂ *ᵥ x.ofLp) = 0 := by
      have hsub : ((A₀ + α • A₁ + β • A₂) - (A₀ + α' • A₁ + β' • A₂)) *ᵥ x.ofLp = 0 := by
        rw [sub_mulVec, hgrad, hgrad', sub_self]
      have hmat : (A₀ + α • A₁ + β • A₂) - (A₀ + α' • A₁ + β' • A₂) =
          (α - α') • A₁ + (β - β') • A₂ := by
        ext i j; simp; ring
      rwa [hmat, add_mulVec, smul_mulVec, smul_mulVec] at hsub
    have hc := hlicq ![α - α', β - β'] (by
      rw [Fin.sum_univ_two]; simpa using hdiff)
    have hc0 : α - α' = 0 := hc 0
    have hc1 : β - β' = 0 := hc 1
    exact ⟨sub_eq_zero.mp hc0, sub_eq_zero.mp hc1⟩
  rcases huniq with ⟨rfl, rfl⟩
  have hG_symm : (A₀ + α • A₁ + β • A₂).IsSymm := (hA₀.add (hA₁.smul α)).add (hA₂.smul β)
  intro v hv_sub
  let c : ℝ := v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp
  let vbar : EuclideanSpace ℝ n := v - c • x
  have hvbar1 : vbar.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 := by
    have hx1' : x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 := hq1
    rw [show vbar.ofLp = v.ofLp - c • x.ofLp from rfl, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, hx1', mul_one]
    dsimp [c]; ring
  have hvbar2 : vbar.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 := by
    have hq2' : x.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 1 := hq2
    rw [show vbar.ofLp = v.ofLp - c • x.ofLp from rfl, sub_dotProduct, smul_dotProduct,
      smul_eq_mul, hq2', mul_one]
    rw [sub_mulVec, dotProduct_sub] at hv_sub
    dsimp [c]; linarith
  have hvbar_ge := hsec_pos hβ vbar hvbar1 hvbar2
  rw [← quadForm_apply, quadForm_sub_smul_eq_of_mulVec_eq_zero hG_symm hgrad v c] at hvbar_ge
  exact hvbar_ge

/-- **Unique negative eigenvalue of the Lagrangian Hessian at local non-global minimizers of
`(QQ2)`**: in dimension `3 ≤ Fintype.card n` under `HasPencilPosDef A₁ A₂`
and `HasSlaterQQ2 A₁ A₂`, at every local non-global minimizer `x` of `(QQ2)` there exist `α ∈ ℝ`
and `β > 0` such that `(A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0`, `quadForm A₂ x = 1`, and the
Hermitian matrix `A₀ + α • A₁ + β • A₂` has **exactly one** strictly negative eigenvalue. -/
theorem exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2
    [DecidableEq n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    ∃ α β : ℝ, 0 < β ∧ (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0 ∧ quadForm A₂ x = 1 ∧
      ∀ (hG : (A₀ + α • A₁ + β • A₂).IsHermitian),
        Fintype.card {i : n // hG.eigenvalues i < 0} = 1 := by
  obtain ⟨α, β, hβ, hgrad, hq2⟩ :=
    exists_kkt_strictComplementarity_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx
  refine ⟨α, β, hβ, hgrad, hq2, fun hG ↦ ?_⟩
  have hle_one : Fintype.card {i : n // hG.eigenvalues i < 0} ≤ 1 :=
    card_neg_eigenvalues_le_one_of_hyperplane_nonneg hG ((A₂ - A₁) *ᵥ x.ofLp)
      (tangentHyperplane_nonneg_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx hβ hgrad)
  have hge_one : 1 ≤ Fintype.card {i : n // hG.eigenvalues i < 0} := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, Fintype.card_eq_zero_iff, not_isEmpty_iff]
    by_contra hno_neg
    have hev_nn : ∀ i : n, 0 ≤ hG.eigenvalues i := fun i ↦
      le_of_not_gt fun hi ↦ hno_neg ⟨i, hi⟩
    have hpsd : (A₀ + α • A₁ + β • A₂).PosSemidef :=
      posSemidef_of_forall_eigenvalues_nonneg hG hev_nn
    have hcompl : β * (quadForm A₂ x - 1) = 0 := by rw [hq2, sub_self, mul_zero]
    have hglob := isGlobalMinOn_qq2_of_kkt_posSemidef hn hA₀ hA₁ hA₂ hPD hSlater hx.mem hβ.le
      hcompl hgrad hpsd
    rw [isLocalNonGlobalMinOn_iff_not_isMinOn] at hx
    exact hx.2.2 hglob.isMinOn
  exact le_antisymm hle_one hge_one

/-- **At most one negative eigenvalue at any local minimizer of `(QQ2)`** (Remark 4.3,
`HCDT_20200429.tex:783-791`): in dimension `3 ≤ Fintype.card n` under `HasPencilPosDef A₁ A₂`
and `HasSlaterQQ2 A₁ A₂`, at any local minimizer `x` of `(QQ2)` (whether global or non-global),
there exist `α ∈ ℝ` and `β ≥ 0` satisfying `(A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0`,
`β * (quadForm A₂ x - 1) = 0`, and `Fintype.card {i : n // hG.eigenvalues i < 0} ≤ 1`. -/
theorem exists_kkt_atMostOne_negEigenvalue_of_isLocalMinOn_qq2
    [DecidableEq n] (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n} (hx : x ∈ qq2FeasibleSet A₁ A₂)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    ∃ α β : ℝ, 0 ≤ β ∧ (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0 ∧
      β * (quadForm A₂ x - 1) = 0 ∧
      ∀ (hG : (A₀ + α • A₁ + β • A₂).IsHermitian),
        Fintype.card {i : n // hG.eigenvalues i < 0} ≤ 1 := by
  by_cases hglob : IsMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x
  · obtain ⟨x₀, hx₀₁, hx₀₂⟩ := hSlater
    obtain ⟨_, _, α, β, hβ, hcompl, hgrad, hpsd⟩ :=
      (Matrix.isGlobalMin_homogQCQP_ineq_iff_of_pencil_posDef hn hA₀ hA₁ hA₂ hPD
        ⟨x₀.ofLp, hx₀₁, hx₀₂⟩ x.ofLp).1 ⟨hx.1, hx.2, fun y hy₁ hy₂ ↦
          hglob (show WithLp.toLp 2 y ∈ qq2FeasibleSet A₁ A₂ from ⟨hy₁, hy₂⟩)⟩
    refine ⟨α, β, hβ, hgrad, hcompl, fun hG ↦ ?_⟩
    have hemp : IsEmpty {i : n // hG.eigenvalues i < 0} := by
      refine ⟨fun ⟨i, hi⟩ ↦ ?_⟩
      have hquad_nn : 0 ≤ (hG.eigenvectorBasis i).ofLp ⬝ᵥ
          (A₀ + α • A₁ + β • A₂) *ᵥ (hG.eigenvectorBasis i).ofLp := by
        simpa only [star_trivial] using
          hpsd.dotProduct_mulVec_nonneg (hG.eigenvectorBasis i).ofLp
      have hev_eq : (hG.eigenvectorBasis i).ofLp ⬝ᵥ
          (A₀ + α • A₁ + β • A₂) *ᵥ (hG.eigenvectorBasis i).ofLp = hG.eigenvalues i := by
        rw [hG.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
          ← star_trivial (hG.eigenvectorBasis i).ofLp, ← EuclideanSpace.inner_eq_star_dotProduct]
        have hself : ⟪hG.eigenvectorBasis i,
            WithLp.toLp 2 (star (hG.eigenvectorBasis i).ofLp)⟫_ℝ = 1 := by
          rw [star_trivial, WithLp.toLp_ofLp]
          have h1 := orthonormal_iff_ite.mp hG.eigenvectorBasis.orthonormal i i
          simpa only [↓reduceIte] using h1
        rw [hself, mul_one]
      linarith
    simp
  · have hng : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x := by
      rw [isLocalNonGlobalMinOn_iff_not_isMinOn]; exact ⟨hx, hmin, hglob⟩
    obtain ⟨α, β, hβ, hgrad, hq2, hcard⟩ :=
      exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hng
    exact ⟨α, β, hβ.le, hgrad, by rw [hq2, sub_self, mul_zero], fun hG ↦ (hcard hG).le⟩

end Section4_1

/-! ### 4. Non-Vacuity Witness on `Fin 3` -/

section WitnessFinThree

/-- Concrete `Fin 3` instance of `(QQ2)` (`A₀ = !![-4, 0, 1; 0, 2, 0; 1, 0, 0]`,
`A₁ = diag(0, 0, 1)`, `A₂ = diag(1, 1, 0)`) satisfying Polyak's conditions `(C1)`–`(C3)`, with a
strict local non-global minimizer `x* = !₂[1, 0, 1]` at which LICQ holds, strict complementarity
holds (`α = -1`, `β = 3 > 0`), and `A₀ + α • A₁ + β • A₂` has unique negative eigenvalue `-2`. -/
theorem exists_qq2_localNonGlobalMin_witness_fin_three :
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -4 else if i = 1 ∧ j = 1 then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 0, 1]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 0]
    let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
    A₀.IsSymm ∧ A₁.IsSymm ∧ A₂.IsSymm ∧
      HasPencilPosDef A₁ A₂ ∧ HasSlaterQQ2 A₁ A₂ ∧ HasStrictUpperQQ2 A₁ A₂ ∧
      IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar ∧
      (qq2Program A₀ A₁ A₂).HasLICQ xStar ∧
      ∃ α β : ℝ, 0 < β ∧ (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 ∧
        ∀ (hG : (A₀ + α • A₁ + β • A₂).IsHermitian),
          Fintype.card {i : Fin 3 // hG.eigenvalues i < 0} = 1 := by
  dsimp only
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -4 else if i = 1 ∧ j = 1 then 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 0, 1]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 0]
  let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
  have hA₀ : A₀.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hA₁ : A₁.IsSymm := isSymm_diagonal _
  have hA₂ : A₂.IsSymm := isSymm_diagonal _
  have hPD : HasPencilPosDef A₁ A₂ := by
    refine ⟨1, 1, ?_⟩
    have hsum : (1 : ℝ) • A₁ + (1 : ℝ) • A₂ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂]
    rw [hsum]
    exact Matrix.PosDef.one
  have hSlater : HasSlaterQQ2 A₁ A₂ := by
    refine ⟨!₂[0, 0, 1], ?_, ?_⟩ <;>
      simp [A₁, A₂, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  have hUpper : HasStrictUpperQQ2 A₁ A₂ := by
    refine ⟨!₂[2, 0, 1], ?_, ?_⟩
    · simp [A₁, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
    · simp [A₂, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]; norm_num
  have hx1 : quadForm A₁ xStar = 1 := by
    simp [A₁, xStar, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  have hx2 : quadForm A₂ xStar = 1 := by
    simp [A₂, xStar, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  have hx_feas : xStar ∈ qq2FeasibleSet A₁ A₂ := ⟨hx1, hx2.le⟩
  have hgrad : (A₀ + (-1 : ℝ) • A₁ + (3 : ℝ) • A₂) *ᵥ xStar.ofLp = 0 := by
    ext i; fin_cases i <;> simp [A₀, A₁, A₂, xStar, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hssoc : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
      0 < v.ofLp ⬝ᵥ (A₀ + (-1 : ℝ) • A₁ + (3 : ℝ) • A₂) *ᵥ v.ofLp := by
    intro v hvne hv1 hv2
    have hv2_zero : v 2 = 0 := by
      simpa [A₁, xStar, dotProduct, mulVec_diagonal, Fin.sum_univ_three] using hv1
    have hv0_zero : v 0 = 0 := by
      simpa [A₂, xStar, dotProduct, mulVec_diagonal, Fin.sum_univ_three] using hv2
    have hv1_ne : v 1 ≠ 0 := by
      intro hv1_zero
      apply hvne
      ext i; fin_cases i
      · exact hv0_zero
      · exact hv1_zero
      · exact hv2_zero
    have hval : v.ofLp ⬝ᵥ (A₀ + (-1 : ℝ) • A₁ + (3 : ℝ) • A₂) *ᵥ v.ofLp = 5 * (v 1) ^ 2 := by
      simp [A₀, A₁, A₂, dotProduct, mulVec, Fin.sum_univ_three, hv0_zero, hv2_zero]
      ring
    rw [hval]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hv1_ne)
  have hstrict : IsStrictLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar :=
    isStrictLocalMinOn_qq2_of_ssoc hA₀ hA₁ hA₂ hx_feas hx2 (by norm_num : (0 : ℝ) < 3) hgrad hssoc
  have hbetter : ∃ y ∈ qq2FeasibleSet A₁ A₂, quadForm A₀ y < quadForm A₀ xStar := by
    refine ⟨!₂[-1, 0, 1], ⟨?_, ?_⟩, ?_⟩
    · simp [A₁, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
    · simp [A₂, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
    · simp [A₀, xStar, quadForm_apply, dotProduct, mulVec, Fin.sum_univ_three]; norm_num
  have hng : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar :=
    ⟨hx_feas, hstrict.isLocalMinOn, hbetter⟩
  obtain ⟨_, _, _, hlicq⟩ :=
    hasLICQ_of_isLocalNonGlobalMinOn_qq2 (by decide) hA₀ hA₁ hA₂ hPD hSlater hng
  obtain ⟨α, β, hβ, hgrad', _, hcard⟩ :=
    exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2 (by decide)
      hA₀ hA₁ hA₂ hPD hSlater hng
  refine ⟨hA₀, hA₁, hA₂, hPD, hSlater, hUpper, hng, hlicq, α, β, hβ, hgrad', fun hG ↦ ?_⟩
  convert hcard hG

end WitnessFinThree

end Papers.arxiv_2107_05816
