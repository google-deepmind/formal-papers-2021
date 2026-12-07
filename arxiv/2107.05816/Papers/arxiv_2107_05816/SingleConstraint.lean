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

import PaperLib.Optimization.Conic.FinslerMore

/-!
# Single-Constraint Homogeneous Quadratic Optimization (QQ1) and Applications

Global optimality characterizations and absence of local non-global minimizers for single-constraint
homogeneous quadratically constrained quadratic optimization (`QQ1`) and its immediate consequences
for `(QQ2)`, generalized Rayleigh quotients `(RQ)`, and total least squares `(TLS)`
(`arXiv:2107.05816v2`):

1. **Global optimality for `(QQ1)` (`le:HGTRS-g`)**: a feasible vector `x` is globally optimal for
   `(QQ1)` if and only if there exists `α : ℝ` such that `(A₀ + α • A₁) *ᵥ x = 0` and
   `A₀ + α • A₁ ⪰ 0` (`isGlobalMinOn_qq1_iff`, `isGlobalMinOn_qq1_of_kkt_posSemidef`).
2. **No local non-global minimizer for `(QQ1)` (`th:HGTRS-l`)**: every local minimizer of `(QQ1)`
   admits a multiplier `α` making `A₀ + α • A₁` positive semidefinite and stationary at `x`, and is
   therefore globally optimal (`exists_kkt_posSemidef_of_isLocalMinOn_qq1`,
   `isGlobalMinOn_of_isLocalMinOn_qq1`, `not_isLocalNonGlobalMinOn_qq1`).
3. **Inequality-constrained `(QQ1)` and non-binding `(QQ2)` (`cor:c1p1_ne`, `cor:HGTRS-l`)**:
   every local minimizer of `(QQ1I)` (`q₁(x) ≤ 1`) is globally optimal, and every local minimizer of
   `(QQ2)` with `q₂(x) < 1` is globally optimal (equivalently, `q₂(x) = 1` at every local
   non-global minimizer of `(QQ2)`).
4. **Rayleigh quotient `(RQ)` and total least squares `(TLS)`**: neither the generalized Rayleigh
   quotient problem (`A₁ ≻ 0`, `x ≠ 0`) nor the total least squares problem (in both fractional
   form `tlsObj` and primal perturbation form `tlsPrimalObj`) admits any local non-global minimizer.
5. **Non-vacuity witnesses**: explicit `Fin 3` indefinite `(QQ1)` and `Fin 2` Rayleigh/TLS
   witnesses.

## Main declarations

- `Papers.arxiv_2107_05816.isGlobalMinOn_qq1_iff`,
  `Papers.arxiv_2107_05816.isGlobalMinOn_qq1_of_kkt_posSemidef`.
- `Papers.arxiv_2107_05816.exists_kkt_posSemidef_of_isLocalMinOn_qq1`,
  `Papers.arxiv_2107_05816.isGlobalMinOn_of_isLocalMinOn_qq1`,
  `Papers.arxiv_2107_05816.not_isLocalNonGlobalMinOn_qq1`.
- `Papers.arxiv_2107_05816.isGlobalMinOn_of_isLocalMinOn_qq1Ineq`,
  `Papers.arxiv_2107_05816.not_isLocalNonGlobalMinOn_qq1Ineq`.
- `Papers.arxiv_2107_05816.isGlobalMinOn_of_isLocalMinOn_qq2_of_lt`,
  `Papers.arxiv_2107_05816.eq_one_of_isLocalNonGlobalMinOn_qq2`.
- `Papers.arxiv_2107_05816.isGlobalMinOn_of_isLocalMinOn_rayleighQuotient`,
  `Papers.arxiv_2107_05816.not_isLocalNonGlobalMinOn_rayleighQuotient`.
- `Papers.arxiv_2107_05816.isGlobalMinOn_of_isLocalMinOn_tlsObj`,
  `Papers.arxiv_2107_05816.not_isLocalNonGlobalMinOn_tlsObj`,
  `Papers.arxiv_2107_05816.isGlobalMinOn_of_isLocalMinOn_tlsPrimal`,
  `Papers.arxiv_2107_05816.not_isLocalNonGlobalMinOn_tlsPrimal`.
- `Papers.arxiv_2107_05816.exists_qq1_indefinite_witness_fin_three`,
  `Papers.arxiv_2107_05816.exists_rayleigh_tls_witness_fin_two`.

## Source correspondence

Formalizes Section 3.1 (`\label{sec:qc1qp}`: `\label{le:HGTRS-g}`, and the `\eqref{eq:fhtrs}`
and `\eqref{eq:TLS1}`
corollaries) of `HCDT_20200429.tex` (`arXiv:2107.05816v2`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators

namespace Papers.arxiv_2107_05816

/-! ### 1. Neighborhood Quadratic Sign Helpers -/

section SingleConstraintHelpers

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

end SingleConstraintHelpers

/-! ### 2. Global and Local Optimality for (QQ1), (QQ1I), and Non-Binding (QQ2) -/

section QQ1Results
variable {n : Type*} [Fintype n]

/-- **Global optimality characterization for (QQ1)**:
for symmetric matrices `A₀, A₁`, a point `x` is a global minimizer of `quadForm A₀` over
`qq1FeasibleSet A₁` if and only if `quadForm A₁ x = 1` and there exists `α : ℝ` satisfying
`(A₀ + α • A₁) *ᵥ x.ofLp = 0` and `(A₀ + α • A₁).PosSemidef`. -/
theorem isGlobalMinOn_qq1_iff {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm)
    (x : EuclideanSpace ℝ n) :
    IsGlobalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x ↔
      quadForm A₁ x = 1 ∧ ∃ α : ℝ, (A₀ + α • A₁) *ᵥ x.ofLp = 0 ∧ (A₀ + α • A₁).PosSemidef := by
  have hmore := Matrix.isGlobalMin_quadForm_eq_one_iff hA₀ hA₁ x.ofLp
  have hlhs : IsGlobalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x ↔
      x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 ∧
        ∀ y : n → ℝ, y ⬝ᵥ A₁ *ᵥ y = 1 → x.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp ≤ y ⬝ᵥ A₀ *ᵥ y := by
    rw [isGlobalMinOn_iff, mem_qq1FeasibleSet_iff, quadForm_apply]
    constructor
    · rintro ⟨hx, hmin⟩
      refine ⟨hx, fun y hy ↦ ?_⟩
      have hye := hmin (show WithLp.toLp 2 y ∈ qq1FeasibleSet A₁ by
        rw [mem_qq1FeasibleSet_iff, quadForm_apply]; exact hy)
      simpa [quadForm_apply] using hye
    · rintro ⟨hx, hmin⟩
      refine ⟨hx, fun y hy ↦ ?_⟩
      rw [mem_qq1FeasibleSet_iff, quadForm_apply] at hy
      change quadForm A₀ x ≤ quadForm A₀ y
      rw [quadForm_apply, quadForm_apply]
      exact hmin y.ofLp hy
  rw [hlhs, hmore, quadForm_apply]

/-- Sufficient KKT + positive-semidefiniteness condition for global optimality in `(QQ1)`. -/
theorem isGlobalMinOn_qq1_of_kkt_posSemidef {A₀ A₁ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {x : EuclideanSpace ℝ n}
    (hx : quadForm A₁ x = 1) {α : ℝ}
    (hgrad : (A₀ + α • A₁) *ᵥ x.ofLp = 0) (hpsd : (A₀ + α • A₁).PosSemidef) :
    IsGlobalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x :=
  (isGlobalMinOn_qq1_iff hA₀ hA₁ x).mpr ⟨hx, α, hgrad, hpsd⟩

/-- Every local minimizer `x` of `(QQ1)` admits a KKT multiplier `α : ℝ` such that
`(A₀ + α • A₁) *ᵥ x.ofLp = 0` and `(A₀ + α • A₁).PosSemidef`. -/
theorem exists_kkt_posSemidef_of_isLocalMinOn_qq1 {A₀ A₁ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {x : EuclideanSpace ℝ n}
    (hx : x ∈ qq1FeasibleSet A₁)
    (hmin : IsLocalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x) :
    ∃ α : ℝ, (A₀ + α • A₁) *ᵥ x.ofLp = 0 ∧ (A₀ + α • A₁).PosSemidef := by
  have hx1 : quadForm A₁ x = 1 := (mem_qq1FeasibleSet_iff A₁ x).mp hx
  let α : ℝ := -(quadForm A₀ x)
  let H : Matrix n n ℝ := A₀ + α • A₁
  have hH : H.IsSymm := hA₀.add (hA₁.smul α)
  have hHx : quadForm H x = 0 := by
    rw [quadForm_add_matrix, quadForm_smul_matrix, hx1]; dsimp [α]; ring
  have htan : ∀ v : EuclideanSpace ℝ n, v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 →
      v.ofLp ⬝ᵥ H *ᵥ x.ofLp = 0 ∧ 0 ≤ quadForm H v := by
    intro v hv1
    let d₁ : ℝ := quadForm A₁ v
    let s : ℝ → ℝ := fun t ↦ 1 + t ^ 2 * d₁
    let γ : ℝ → EuclideanSpace ℝ n := fun t ↦ (Real.sqrt (s t))⁻¹ • (x + t • v)
    have hs_cont : Continuous s := continuous_const.add ((continuous_pow 2).mul continuous_const)
    have hs0 : s 0 = 1 := by simp [s]
    have hs_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < s t :=
      (hs_cont.tendsto 0).eventually (by rw [hs0]; exact Ioi_mem_nhds zero_lt_one)
    have hγ_feas : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ qq1FeasibleSet A₁ := by
      filter_upwards [hs_pos] with t hst
      rw [mem_qq1FeasibleSet_iff, quadForm_smul, inv_pow, Real.sq_sqrt hst.le,
        quadForm_add_smul hA₁ x v t, hx1, hv1]
      have hs_eq : 1 + 2 * t * 0 + t ^ 2 * d₁ = s t := by simp [s]
      change (s t)⁻¹ * (1 + 2 * t * 0 + t ^ 2 * d₁) = 1
      rw [hs_eq, inv_mul_cancel₀ hst.ne']
    have hγ_tend : Tendsto γ (𝓝 (0 : ℝ)) (𝓝[qq1FeasibleSet A₁] x) := by
      have hγ_cont : ContinuousAt γ 0 :=
        (hs_cont.sqrt.continuousAt.inv₀ (by rw [hs0]; norm_num)).smul
          (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
      have hγ0 : γ 0 = x := by simp [γ, hs0]
      exact tendsto_nhdsWithin_iff.2 ⟨by simpa [hγ0] using hγ_cont.tendsto, hγ_feas⟩
    have hpoly : ∀ᶠ t in 𝓝 (0 : ℝ),
        0 ≤ 2 * t * (v.ofLp ⬝ᵥ H *ᵥ x.ofLp) + t ^ 2 * quadForm H v := by
      filter_upwards [hγ_tend.eventually hmin, hs_pos, hγ_feas] with t ht hst htfeas
      rw [mem_qq1FeasibleSet_iff] at htfeas
      have h0 : quadForm H (γ t) =
          (s t)⁻¹ * (2 * t * (v.ofLp ⬝ᵥ H *ᵥ x.ofLp) + t ^ 2 * quadForm H v) := by
        rw [quadForm_smul, inv_pow, Real.sq_sqrt hst.le, quadForm_add_smul hH x v t, hHx, zero_add]
      have h1 : quadForm H (γ t) = quadForm A₀ (γ t) - quadForm A₀ x := by
        rw [quadForm_add_matrix, quadForm_smul_matrix, htfeas]; dsimp [α]; ring
      have hnonneg : 0 ≤ (s t)⁻¹ * (2 * t * (v.ofLp ⬝ᵥ H *ᵥ x.ofLp) + t ^ 2 * quadForm H v) := by
        rw [← h0, h1]; exact sub_nonneg.mpr ht
      exact nonneg_of_mul_nonneg_right hnonneg (inv_pos.mpr hst)
    exact quad_poly_nonneg_of_nhds hpoly
  have horth : ∀ y : EuclideanSpace ℝ n,
      y.ofLp ⬝ᵥ H *ᵥ x.ofLp = 0 ∧ 0 ≤ quadForm H y := by
    intro y
    let c : ℝ := y.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp
    let v : EuclideanSpace ℝ n := y - c • x
    have hv1 : v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 := by
      have hx1' : x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 := hx1
      rw [show v.ofLp = y.ofLp - c • x.ofLp from rfl, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, hx1', mul_one]
      dsimp [c]; ring
    obtain ⟨hvH, hvPSD⟩ := htan v hv1
    have hy_split : y = c • x + v := by simp [v]
    have hHx' : x.ofLp ⬝ᵥ H *ᵥ x.ofLp = 0 := hHx
    have hyH : y.ofLp ⬝ᵥ H *ᵥ x.ofLp = 0 := by
      rw [hy_split, WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct,
        smul_eq_mul, hHx', hvH, mul_zero, zero_add]
    refine ⟨hyH, ?_⟩
    rw [hy_split, quadForm_add hH (c • x) v, quadForm_smul, hHx, mul_zero]
    have hv_cx : v.ofLp ⬝ᵥ H *ᵥ (c • x).ofLp = 0 := by
      rw [WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_eq_mul, hvH, mul_zero]
    rw [hv_cx, mul_zero, zero_add, zero_add]
    exact hvPSD
  have hgrad : H *ᵥ x.ofLp = 0 := by
    have hdot := (horth (WithLp.toLp 2 (H *ᵥ x.ofLp))).1
    exact dotProduct_self_eq_zero.mp hdot
  have hPSD : H.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hH) fun u ↦ ?_
    simpa only [star_trivial, quadForm_apply] using (horth (WithLp.toLp 2 u)).2
  exact ⟨α, hgrad, hPSD⟩

/-- **No local non-global minimizer for (QQ1)**:
every local minimizer of `quadForm A₀` on `qq1FeasibleSet A₁` is a global minimizer. -/
theorem isGlobalMinOn_of_isLocalMinOn_qq1 {A₀ A₁ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {x : EuclideanSpace ℝ n}
    (hx : x ∈ qq1FeasibleSet A₁)
    (hmin : IsLocalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x) :
    IsGlobalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x := by
  obtain ⟨α, hgrad, hpsd⟩ := exists_kkt_posSemidef_of_isLocalMinOn_qq1 hA₀ hA₁ hx hmin
  exact isGlobalMinOn_qq1_of_kkt_posSemidef hA₀ hA₁ ((mem_qq1FeasibleSet_iff A₁ x).mp hx) hgrad hpsd

/-- Problem `(QQ1)` has no local non-global minimizers. -/
theorem not_isLocalNonGlobalMinOn_qq1 {A₀ A₁ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (x : EuclideanSpace ℝ n) :
    ¬ IsLocalNonGlobalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x :=
  not_isLocalNonGlobalMinOn_of_forall_isMinOn
    (fun _ hy hmin ↦ isGlobalMinOn_of_isLocalMinOn_qq1 hA₀ hA₁ hy hmin) x

/-- **Inequality-constrained (QQ1)**:
every local minimizer of `quadForm A₀` on `qq1IneqFeasibleSet A₁ = {x | quadForm A₁ x ≤ 1}`
is a global minimizer. -/
theorem isGlobalMinOn_of_isLocalMinOn_qq1Ineq {A₀ A₁ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {x : EuclideanSpace ℝ n}
    (hx : x ∈ qq1IneqFeasibleSet A₁)
    (hmin : IsLocalMinOn (quadForm A₀) (qq1IneqFeasibleSet A₁) x) :
    IsGlobalMinOn (quadForm A₀) (qq1IneqFeasibleSet A₁) x := by
  rw [mem_qq1IneqFeasibleSet_iff] at hx
  rcases lt_or_eq_of_le hx with hlt | heq
  · have hsub : {y : EuclideanSpace ℝ n | quadForm A₁ y < 1} ⊆ qq1IneqFeasibleSet A₁ :=
      fun _ hy ↦ (mem_qq1IneqFeasibleSet_iff A₁ _).mpr (le_of_lt hy)
    have hopen : IsOpen {y : EuclideanSpace ℝ n | quadForm A₁ y < 1} :=
      isOpen_lt (continuous_quadForm A₁) continuous_const
    have hloc : IsLocalMin (quadForm A₀) x := by
      have hnhds : {y : EuclideanSpace ℝ n | quadForm A₁ y < 1} ∈ 𝓝 x := hopen.mem_nhds hlt
      exact IsLocalMinOn.isLocalMin (hmin.filter_mono (nhdsWithin_mono x hsub)) hnhds
    refine ⟨(mem_qq1IneqFeasibleSet_iff A₁ x).mpr hx, fun y _ ↦ ?_⟩
    let v : EuclideanSpace ℝ n := y - x
    have hpoly : ∀ᶠ t : ℝ in 𝓝 0,
        0 ≤ 2 * t * (v.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp) + t ^ 2 * quadForm A₀ v := by
      have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 0) (𝓝 x) := by
        have hc : Continuous fun t : ℝ ↦ x + t • v := by fun_prop
        simpa using hc.tendsto 0
      filter_upwards [htend.eventually hloc] with t ht
      have hsub_eq : quadForm A₀ (x + t • v) - quadForm A₀ x =
          2 * t * (v.ofLp ⬝ᵥ A₀ *ᵥ x.ofLp) + t ^ 2 * quadForm A₀ v := by
        rw [quadForm_add_smul hA₀ x v t]; ring
      rw [← hsub_eq]
      exact sub_nonneg.mpr ht
    obtain ⟨hc1, hc2⟩ := quad_poly_nonneg_of_nhds hpoly
    have hy_eq : y = x + (1 : ℝ) • v := by simp [v]
    change quadForm A₀ x ≤ quadForm A₀ y
    rw [hy_eq, quadForm_add_smul hA₀ x v 1, hc1]
    linarith
  · have hx1 : x ∈ qq1FeasibleSet A₁ := (mem_qq1FeasibleSet_iff A₁ x).mpr heq
    have hmin_eq : IsLocalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x :=
      hmin.filter_mono (nhdsWithin_mono x (qq1FeasibleSet_subset_qq1IneqFeasibleSet A₁))
    obtain ⟨β, hgrad, hpsd⟩ := exists_kkt_posSemidef_of_isLocalMinOn_qq1 hA₀ hA₁ hx1 hmin_eq
    have hq0_nonpos : quadForm A₀ x ≤ 0 := by
      have hline_feas : ∀ t ∈ Ioo (0 : ℝ) 1, ((1 - t) • x) ∈ qq1IneqFeasibleSet A₁ := by
        intro t ht
        rw [mem_qq1IneqFeasibleSet_iff, quadForm_smul, heq, mul_one]
        nlinarith [ht.1, ht.2]
      have htend : Tendsto (fun t : ℝ ↦ (1 - t) • x) (𝓝[>] 0) (𝓝[qq1IneqFeasibleSet A₁] x) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have hc : Continuous fun t : ℝ ↦ (1 - t) • x :=
            (continuous_const.sub continuous_id).smul continuous_const
          simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
          exact hline_feas t ht
      have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t * (t - 2) * quadForm A₀ x := by
        filter_upwards [htend.eventually hmin] with t ht
        have hval : quadForm A₀ ((1 - t) • x) - quadForm A₀ x = t * (t - 2) * quadForm A₀ x := by
          rw [quadForm_smul]; ring
        rw [← hval]
        exact sub_nonneg.mpr ht
      obtain ⟨r, hr, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
      let t₀ : ℝ := min (r / 2) (1 / 2)
      have ht₀_pos : 0 < t₀ := lt_min (half_pos hr) (by norm_num)
      have ht₀_lt_r : t₀ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
      have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_right _ _
      have hneg_fac : t₀ * (t₀ - 2) < 0 := mul_neg_of_pos_of_neg ht₀_pos (by linarith)
      have hprod : 0 ≤ t₀ * (t₀ - 2) * quadForm A₀ x := hb ⟨ht₀_pos, ht₀_lt_r⟩
      nlinarith
    have hβ_nonneg : 0 ≤ β := by
      have hdot : x.ofLp ⬝ᵥ (A₀ + β • A₁) *ᵥ x.ofLp = 0 := by rw [hgrad, dotProduct_zero]
      rw [← quadForm_apply, quadForm_add_matrix, quadForm_smul_matrix, heq, mul_one] at hdot
      linarith
    refine ⟨(mem_qq1IneqFeasibleSet_iff A₁ x).mpr hx, fun y hy ↦ ?_⟩
    rw [mem_qq1IneqFeasibleSet_iff] at hy
    have hnonneg : 0 ≤ quadForm (A₀ + β • A₁) y := quadForm_nonneg_of_posSemidef hpsd y
    rw [quadForm_add_matrix, quadForm_smul_matrix] at hnonneg
    have hdot : x.ofLp ⬝ᵥ (A₀ + β • A₁) *ᵥ x.ofLp = 0 := by rw [hgrad, dotProduct_zero]
    rw [← quadForm_apply, quadForm_add_matrix, quadForm_smul_matrix, heq, mul_one] at hdot
    change quadForm A₀ x ≤ quadForm A₀ y
    nlinarith [mul_le_mul_of_nonneg_left hy hβ_nonneg]

/-- Problem `(QQ1I)` (`q₁(x) ≤ 1`) has no local non-global minimizers. -/
theorem not_isLocalNonGlobalMinOn_qq1Ineq {A₀ A₁ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (x : EuclideanSpace ℝ n) :
    ¬ IsLocalNonGlobalMinOn (quadForm A₀) (qq1IneqFeasibleSet A₁) x :=
  not_isLocalNonGlobalMinOn_of_forall_isMinOn
    (fun _ hy hmin ↦ isGlobalMinOn_of_isLocalMinOn_qq1Ineq hA₀ hA₁ hy hmin) x

/-- **Non-binding local minimizer of (QQ2)**:
if `x` is a local minimizer of `(QQ2)` with `quadForm A₂ x < 1`, then `x` is a global minimizer
of `(QQ2)`. -/
theorem isGlobalMinOn_of_isLocalMinOn_qq2_of_lt {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {x : EuclideanSpace ℝ n}
    (hx : x ∈ qq2FeasibleSet A₁ A₂) (hlt : quadForm A₂ x < 1)
    (hmin : IsLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    IsGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x := by
  have hU_mem : {y : EuclideanSpace ℝ n | quadForm A₂ y < 1} ∈ 𝓝 x :=
    (isOpen_lt (continuous_quadForm A₂) continuous_const).mem_nhds hlt
  have hsub : {y : EuclideanSpace ℝ n | quadForm A₂ y < 1} ∩ qq1FeasibleSet A₁ ⊆
      qq2FeasibleSet A₁ A₂ := fun _ ⟨hy2, hy1⟩ ↦ ⟨hy1, hy2.le⟩
  have hnhds_eq : 𝓝[qq1FeasibleSet A₁] x =
      𝓝[{y : EuclideanSpace ℝ n | quadForm A₂ y < 1} ∩ qq1FeasibleSet A₁] x :=
    (nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hU_mem)).symm
  have hmin1 : IsLocalMinOn (quadForm A₀) (qq1FeasibleSet A₁) x :=
    hmin.filter_mono (hnhds_eq ▸ nhdsWithin_mono x hsub)
  have hglob1 := isGlobalMinOn_of_isLocalMinOn_qq1 hA₀ hA₁
    (qq2FeasibleSet_subset_qq1FeasibleSet A₁ A₂ hx) hmin1
  exact ⟨hx, fun y hy ↦ hglob1.isMinOn (qq2FeasibleSet_subset_qq1FeasibleSet A₁ A₂ hy)⟩

/-- At every local non-global minimizer of `(QQ2)`, the inequality constraint `q₂(x) ≤ 1` is
binding (`q₂(x) = 1`). -/
theorem eq_one_of_isLocalNonGlobalMinOn_qq2 {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    quadForm A₂ x = 1 := by
  have hle : quadForm A₂ x ≤ 1 := (mem_qq2FeasibleSet_iff A₁ A₂ x).mp hx.mem |>.2
  rcases lt_or_eq_of_le hle with hlt | heq
  · exfalso
    have hglob := isGlobalMinOn_of_isLocalMinOn_qq2_of_lt hA₀ hA₁ hx.mem hlt hx.isLocalMinOn
    rw [isLocalNonGlobalMinOn_iff_not_isMinOn] at hx
    exact hx.2.2 hglob.isMinOn
  · exact heq

end QQ1Results

/-! ### 3. Applications to Rayleigh Quotient (RQ) and Total Least Squares (TLS) -/

section RayleighAndTLS

/-- **No local non-global minimizer for the Rayleigh quotient problem** (`\eqref{eq:fhtrs}`):
when `A₀` is symmetric and `A₁` is positive definite, every local minimizer `x ≠ 0` of
`rayleighQuotient A₀ A₁` on `{y | y ≠ 0}` is globally optimal on `{y | y ≠ 0}`. -/
theorem isGlobalMinOn_of_isLocalMinOn_rayleighQuotient {n : Type*} [Fintype n]
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.PosDef)
    {x : EuclideanSpace ℝ n} (hx : x ≠ 0)
    (hmin : IsLocalMinOn (rayleighQuotient A₀ A₁) {y | y ≠ 0} x) :
    IsGlobalMinOn (rayleighQuotient A₀ A₁) {y | y ≠ 0} x := by
  have hA₁_symm : A₁.IsSymm := isHermitian_iff_isSymm.mp hA₁.1
  have hq1_pos : 0 < quadForm A₁ x := quadForm_pos_of_posDef hA₁ hx
  let s : ℝ := Real.sqrt (quadForm A₁ x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hq1_pos
  let yStar : EuclideanSpace ℝ n := s⁻¹ • x
  have hyStar_feas : yStar ∈ qq1FeasibleSet A₁ := by
    rw [mem_qq1FeasibleSet_iff, quadForm_smul, inv_pow, Real.sq_sqrt hq1_pos.le]
    exact inv_mul_cancel₀ hq1_pos.ne'
  have hφ_tend : Tendsto (fun y : EuclideanSpace ℝ n ↦ s • y) (𝓝[qq1FeasibleSet A₁] yStar)
      (𝓝[{z : EuclideanSpace ℝ n | z ≠ 0}] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun y : EuclideanSpace ℝ n ↦ s • y := by fun_prop
      have h0 : s • yStar = x := by
        dsimp [yStar]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
      simpa [h0] using (hc.tendsto yStar).mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun y hy ↦ ?_
      rw [mem_qq1FeasibleSet_iff] at hy
      intro hsy
      have hqy : quadForm A₁ (s • y) = 0 := by rw [hsy, quadForm_zero]
      rw [quadForm_smul, hy, mul_one] at hqy
      exact hs_pos.ne' (sq_eq_zero_iff.mp hqy)
  have hmin_y : IsLocalMinOn (quadForm A₀) (qq1FeasibleSet A₁) yStar := by
    have hev := hφ_tend.eventually hmin
    have hx_val : rayleighQuotient A₀ A₁ x = quadForm A₀ yStar := by
      rw [show x = s • yStar from by
        dsimp [yStar]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul],
        rayleighQuotient_smul A₀ A₁ hs_pos.ne' yStar, rayleighQuotient_apply,
        (mem_qq1FeasibleSet_iff A₁ yStar).mp hyStar_feas, div_one]
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hy_feas
    rw [mem_qq1FeasibleSet_iff] at hy_feas
    have hy_val : rayleighQuotient A₀ A₁ (s • y) = quadForm A₀ y := by
      rw [rayleighQuotient_smul A₀ A₁ hs_pos.ne' y, rayleighQuotient_apply, hy_feas, div_one]
    linarith
  have hglob_y := isGlobalMinOn_of_isLocalMinOn_qq1 hA₀ hA₁_symm hyStar_feas hmin_y
  refine ⟨hx, fun z hz ↦ ?_⟩
  have hqz_pos : 0 < quadForm A₁ z := quadForm_pos_of_posDef hA₁ hz
  let tz : ℝ := Real.sqrt (quadForm A₁ z)
  have htz_pos : 0 < tz := Real.sqrt_pos.mpr hqz_pos
  let yz : EuclideanSpace ℝ n := tz⁻¹ • z
  have hyz_feas : yz ∈ qq1FeasibleSet A₁ := by
    rw [mem_qq1FeasibleSet_iff, quadForm_smul, inv_pow, Real.sq_sqrt hqz_pos.le]
    exact inv_mul_cancel₀ hqz_pos.ne'
  have hx_val : rayleighQuotient A₀ A₁ x = quadForm A₀ yStar := by
    rw [show x = s • yStar from by
      dsimp [yStar]; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul],
      rayleighQuotient_smul A₀ A₁ hs_pos.ne' yStar, rayleighQuotient_apply,
      (mem_qq1FeasibleSet_iff A₁ yStar).mp hyStar_feas, div_one]
  have hz_val : rayleighQuotient A₀ A₁ z = quadForm A₀ yz := by
    rw [show z = tz • yz from by
      dsimp [yz]; rw [smul_smul, mul_inv_cancel₀ htz_pos.ne', one_smul],
      rayleighQuotient_smul A₀ A₁ htz_pos.ne' yz, rayleighQuotient_apply,
      (mem_qq1FeasibleSet_iff A₁ yz).mp hyz_feas, div_one]
  change rayleighQuotient A₀ A₁ x ≤ rayleighQuotient A₀ A₁ z
  rw [hx_val, hz_val]
  exact hglob_y.isMinOn hyz_feas

/-- The generalized Rayleigh quotient problem (`\eqref{eq:fhtrs}`) with `A₁ ≻ 0` has no local
non-global minimizers. -/
theorem not_isLocalNonGlobalMinOn_rayleighQuotient {n : Type*} [Fintype n]
    {A₀ A₁ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.PosDef) (x : EuclideanSpace ℝ n) :
    ¬ IsLocalNonGlobalMinOn (rayleighQuotient A₀ A₁) {y | y ≠ 0} x :=
  not_isLocalNonGlobalMinOn_of_forall_isMinOn
    (fun _ hx hmin ↦ isGlobalMinOn_of_isLocalMinOn_rayleighQuotient hA₀ hA₁ hx hmin) x

/-- **No local non-global minimizer for fractional (TLS)** (`\eqref{eq:TLS1}`):
every local minimizer of `tlsObj A b` on `Set.univ` is globally optimal. -/
theorem isGlobalMinOn_of_isLocalMinOn_tlsObj {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {x : EuclideanSpace ℝ n} (hmin : IsLocalMinOn (tlsObj A b) Set.univ x) :
    IsGlobalMinOn (tlsObj A b) Set.univ x := by
  let wStar : EuclideanSpace ℝ (n ⊕ Unit) := charnesCooper x
  let S : Set (EuclideanSpace ℝ (n ⊕ Unit)) := qq1FeasibleSet (tlsHomogA₁ (n := n))
  have hwStar_mem : wStar ∈ S := by
    rw [mem_qq1FeasibleSet_iff, quadForm_tlsHomogA₁]
    exact charnesCooper_norm_sq x
  have hwStar_z_pos : 0 < wStar (Sum.inr ()) := charnesCooper_inr_pos x
  have hinv_cont : ContinuousAt (charnesCooperInv (n := n)) wStar :=
    continuousAt_charnesCooperInv hwStar_z_pos.ne'
  have hinv_tend : Tendsto (charnesCooperInv (n := n)) (𝓝[S] wStar) (𝓝[Set.univ] x) := by
    rw [nhdsWithin_univ]
    have h0 : charnesCooperInv wStar = x := charnesCooperInv_charnesCooper x
    exact (h0 ▸ hinv_cont.tendsto).mono_left nhdsWithin_le_nhds
  have hz_ne : ∀ᶠ w : EuclideanSpace ℝ (n ⊕ Unit) in 𝓝[S] wStar, w (Sum.inr ()) ≠ 0 := by
    have hz_open : IsOpen {w : EuclideanSpace ℝ (n ⊕ Unit) | w (Sum.inr ()) ≠ 0} :=
      isOpen_ne.preimage (PiLp.continuous_apply 2 _ (Sum.inr ()))
    exact nhdsWithin_le_nhds (hz_open.mem_nhds hwStar_z_pos.ne')
  have hmin_w : IsLocalMinOn (quadForm (tlsHomogA₀ A b)) S wStar := by
    filter_upwards [hinv_tend.eventually hmin, hz_ne, self_mem_nhdsWithin] with
      w htw hwz hw_mem
    have hwnorm : ‖w‖ ^ 2 = 1 := by
      have hw1 : quadForm (tlsHomogA₁ (n := n)) w = 1 := (mem_qq1FeasibleSet_iff _ w).mp hw_mem
      rwa [quadForm_tlsHomogA₁] at hw1
    rw [quadForm_tlsHomogA₀_eq_tlsObj_charnesCooperInv A b hwnorm hwz]
    rw [quadForm_tlsHomogA₀_charnesCooper A b x]
    exact htw
  have hglob_w := isGlobalMinOn_of_isLocalMinOn_qq1 (tlsHomogA₀_isSymm A b)
    (tlsHomogA₁_isSymm (n := n)) hwStar_mem hmin_w
  refine ⟨mem_univ x, fun y _ ↦ ?_⟩
  have hcy_mem : charnesCooper y ∈ S := by
    rw [mem_qq1FeasibleSet_iff, quadForm_tlsHomogA₁]
    exact charnesCooper_norm_sq y
  have hle : quadForm (tlsHomogA₀ A b) wStar ≤ quadForm (tlsHomogA₀ A b) (charnesCooper y) :=
    hglob_w.isMinOn hcy_mem
  rw [quadForm_tlsHomogA₀_charnesCooper A b x, quadForm_tlsHomogA₀_charnesCooper A b y] at hle
  exact hle

/-- The fractional total least squares problem `tlsObj A b` has no local non-global minimizers. -/
theorem not_isLocalNonGlobalMinOn_tlsObj {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ¬ IsLocalNonGlobalMinOn (tlsObj A b) Set.univ x :=
  not_isLocalNonGlobalMinOn_of_forall_isMinOn
    (fun _ _ hmin ↦ isGlobalMinOn_of_isLocalMinOn_tlsObj A b hmin) x

/-- **No local non-global minimizer for primal (TLS)** (`\eqref{eq:TLS1}`):
every local minimizer `(E, r, x)` of `‖E‖_F² + ‖r‖²` subject to `(A + E) x = b + r` is
globally optimal. -/
theorem isGlobalMinOn_of_isLocalMinOn_tlsPrimal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    {p : Matrix m n ℝ × EuclideanSpace ℝ m × EuclideanSpace ℝ n}
    (hp : p ∈ tlsPrimalFeasibleSet A b)
    (hmin : IsLocalMinOn (fun q ↦ tlsPrimalObj q.1 q.2.1) (tlsPrimalFeasibleSet A b) p) :
    IsGlobalMinOn (fun q ↦ tlsPrimalObj q.1 q.2.1) (tlsPrimalFeasibleSet A b) p := by
  rcases p with ⟨E, rv, x⟩
  let E₀ : Matrix m n ℝ := tlsOptMatrix A b x
  let r₀ : EuclideanSpace ℝ m := tlsOptVec A b x
  let seg : ℝ → Matrix m n ℝ × EuclideanSpace ℝ m × EuclideanSpace ℝ n :=
    fun t ↦ ((1 - t) • E + t • E₀, (1 - t) • rv + t • r₀, x)
  have hseg_feas : ∀ t : ℝ, seg t ∈ tlsPrimalFeasibleSet A b := fun t ↦ by
    rw [mem_tlsPrimalFeasibleSet_iff]
    have hfeas1 : (A + E).toEuclideanLin x = b + rv :=
      (mem_tlsPrimalFeasibleSet_iff A b E rv x).mp hp
    have hfeas0 : (A + E₀).toEuclideanLin x = b + r₀ :=
      (mem_tlsPrimalFeasibleSet_iff A b E₀ r₀ x).mp
        (tlsOptMatrix_mem_tlsPrimalFeasibleSet A b x)
    have hA_eq : A + ((1 - t) • E + t • E₀) = (1 - t) • (A + E) + t • (A + E₀) := by
      ext i j; simp; ring
    rw [hA_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hfeas1, hfeas0]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hseg_tend : Tendsto seg (𝓝 (0 : ℝ)) (𝓝[tlsPrimalFeasibleSet A b] (E, rv, x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hseg_feas⟩
    have hcont1 : Continuous fun t : ℝ ↦ (1 - t) • E + t • E₀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ by
        change Continuous fun t : ℝ ↦ (1 - t) * E i j + t * E₀ i j
        fun_prop
    have hcont2 : Continuous fun t : ℝ ↦ (1 - t) • rv + t • r₀ :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    have hcont : Continuous seg := hcont1.prodMk (hcont2.prodMk continuous_const)
    have h0 : seg 0 = (E, rv, x) := by ext <;> simp [seg]
    simpa [h0] using hcont.tendsto 0
  have hdiff_zero : tlsPrimalObj (E - E₀) (rv - r₀) = 0 := by
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 ≤ ((1 - t) ^ 2 - 1) * tlsPrimalObj (E - E₀) (rv - r₀) := by
      filter_upwards [(hseg_tend.mono_left nhdsWithin_le_nhds).eventually hmin] with t ht
      have hdecomp_t := tlsPrimalObj_eq_tlsObj_add A b (hseg_feas t)
      have hdecomp_0 := tlsPrimalObj_eq_tlsObj_add A b hp
      have hE_diff : (1 - t) • E + t • E₀ - E₀ = (1 - t) • (E - E₀) := by
        ext i j; simp; ring
      have hr_diff : (1 - t) • rv + t • r₀ - r₀ = (1 - t) • (rv - r₀) := by
        ext i; simp; ring
      have hscale : tlsPrimalObj ((1 - t) • (E - E₀)) ((1 - t) • (rv - r₀)) =
          (1 - t) ^ 2 * tlsPrimalObj (E - E₀) (rv - r₀) := by
        rw [tlsPrimalObj_apply, tlsPrimalObj_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        ring
      change tlsPrimalObj E rv ≤ tlsPrimalObj ((1 - t) • E + t • E₀) ((1 - t) • rv + t • r₀)
        at ht
      rw [hdecomp_t, hE_diff, hr_diff, hscale, hdecomp_0] at ht
      linarith
    obtain ⟨r, hr, hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
    let t₀ : ℝ := min (r / 2) (1 / 2)
    have ht₀_pos : 0 < t₀ := lt_min (half_pos hr) (by norm_num)
    have ht₀_lt_r : t₀ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    have ht₀_le_half : t₀ ≤ 1 / 2 := min_le_right _ _
    have hfac_neg : (1 - t₀) ^ 2 - 1 < 0 := by nlinarith
    have hle0 : tlsPrimalObj (E - E₀) (rv - r₀) ≤ 0 :=
      nonpos_of_mul_nonneg_right (hb ⟨ht₀_pos, ht₀_lt_r⟩) hfac_neg
    have hge0 : 0 ≤ tlsPrimalObj (E - E₀) (rv - r₀) := by rw [tlsPrimalObj_apply]; positivity
    exact le_antisymm hle0 hge0
  have hE_eq : E = E₀ := by
    rw [tlsPrimalObj_apply] at hdiff_zero
    have hsum0 : ∑ i : m, ∑ j : n, ((E - E₀) i j) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg ‖rv - r₀‖])
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hij : ∀ i j, (E - E₀) i j = 0 := fun i j ↦ by
      have hi : ∑ j' : n, ((E - E₀) i j') ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
      have hj : ((E - E₀) i j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hj
    ext i j; exact sub_eq_zero.mp (hij i j)
  have hr_eq : rv = r₀ := by
    rw [tlsPrimalObj_apply] at hdiff_zero
    have hsum0 : 0 ≤ ∑ i : m, ∑ j : n, ((E - E₀) i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hnorm0 : ‖rv - r₀‖ ^ 2 = 0 := by linarith [sq_nonneg ‖rv - r₀‖]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
  let opt : EuclideanSpace ℝ n → Matrix m n ℝ × EuclideanSpace ℝ m × EuclideanSpace ℝ n :=
    fun y ↦ (tlsOptMatrix A b y, tlsOptVec A b y, y)
  have hopt_tend : Tendsto opt (𝓝[Set.univ] x) (𝓝[tlsPrimalFeasibleSet A b] (E, rv, x)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun y ↦
      tlsOptMatrix_mem_tlsPrimalFeasibleSet A b y⟩
    rw [nhdsWithin_univ]
    have hcont : Continuous opt :=
      (continuous_tlsOptMatrix A b).prodMk ((continuous_tlsOptVec A b).prodMk continuous_id)
    have hx_eq : opt x = (E, rv, x) := by simp [opt, hE_eq, hr_eq, E₀, r₀]
    simpa [hx_eq] using hcont.tendsto x
  have heq_x : tlsPrimalObj E rv = tlsObj A b x := by
    rw [hE_eq, hr_eq]; exact tlsPrimalObj_tlsOpt A b x
  have hmin_x : IsLocalMinOn (tlsObj A b) Set.univ x := by
    filter_upwards [hopt_tend.eventually hmin] with y hy
    change tlsPrimalObj E rv ≤ tlsPrimalObj (tlsOptMatrix A b y) (tlsOptVec A b y) at hy
    rw [heq_x, tlsPrimalObj_tlsOpt] at hy
    exact hy
  have hglob_x := isGlobalMinOn_of_isLocalMinOn_tlsObj A b hmin_x
  refine ⟨hp, fun q hq ↦ ?_⟩
  rcases q with ⟨E', r', y⟩
  change tlsPrimalObj E rv ≤ tlsPrimalObj E' r'
  rw [heq_x]
  exact le_trans (hglob_x.isMinOn (mem_univ y)) (tlsObj_le_tlsPrimalObj A b hq)

/-- The primal total least squares problem (`\eqref{eq:TLS1}`) has no local non-global
minimizers. -/
theorem not_isLocalNonGlobalMinOn_tlsPrimal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (b : EuclideanSpace ℝ m)
    (p : Matrix m n ℝ × EuclideanSpace ℝ m × EuclideanSpace ℝ n) :
    ¬ IsLocalNonGlobalMinOn (fun q ↦ tlsPrimalObj q.1 q.2.1) (tlsPrimalFeasibleSet A b) p :=
  not_isLocalNonGlobalMinOn_of_forall_isMinOn
    (fun _ hp hmin ↦ isGlobalMinOn_of_isLocalMinOn_tlsPrimal A b hp hmin) p

end RayleighAndTLS

/-! ### 4. Non-Vacuity Witnesses -/

section SingleConstraintWitnesses

/-- Concrete indefinite `Fin 3` witness for `(QQ1)` optimality (`isGlobalMinOn_qq1_iff`
and `isGlobalMinOn_of_isLocalMinOn_qq1`): both `A₀ = diag(1, 2, -1)` and
`A₁ = diag(1, 1, -1)` are indefinite, and `x* = !₂[1, 0, 0]` is globally optimal with multiplier
`α = -1` (`A₀ - A₁ = diag(0, 1, 0) ⪰ 0`). -/
theorem exists_qq1_indefinite_witness_fin_three :
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, -1]
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
    let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
    A₀.IsSymm ∧ A₁.IsSymm ∧
      (∃ u : EuclideanSpace ℝ (Fin 3), quadForm A₁ u < 0) ∧
      (∃ v : EuclideanSpace ℝ (Fin 3), 0 < quadForm A₁ v) ∧
      IsGlobalMinOn (quadForm A₀) (qq1FeasibleSet A₁) xStar ∧
      ¬ IsLocalNonGlobalMinOn (quadForm A₀) (qq1FeasibleSet A₁) xStar := by
  dsimp only
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 2, -1]
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
  let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 0]
  have hA₀ : A₀.IsSymm := isSymm_diagonal _
  have hA₁ : A₁.IsSymm := isSymm_diagonal _
  have hneg : ∃ u : EuclideanSpace ℝ (Fin 3), quadForm A₁ u < 0 :=
    ⟨!₂[0, 0, 1], by simp [A₁, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]⟩
  have hpos : ∃ v : EuclideanSpace ℝ (Fin 3), 0 < quadForm A₁ v :=
    ⟨xStar, by simp [A₁, xStar, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]⟩
  have hgrad : (A₀ + (-1 : ℝ) • A₁) *ᵥ xStar.ofLp = 0 := by
    ext i; fin_cases i <;> simp [A₀, A₁, xStar, mulVec_diagonal]
  have hpsd : (A₀ + (-1 : ℝ) • A₁).PosSemidef := by
    have hdiag : A₀ + (-1 : ℝ) • A₁ = diagonal ![0, 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, A₁]; norm_num
    rw [hdiag, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hx1 : quadForm A₁ xStar = 1 := by
    simp [A₁, xStar, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  exact ⟨hA₀, hA₁, hneg, hpos, isGlobalMinOn_qq1_of_kkt_posSemidef hA₀ hA₁ hx1 hgrad hpsd,
    not_isLocalNonGlobalMinOn_qq1 hA₀ hA₁ xStar⟩

/-- Concrete `Fin 2` witness exercising both Rayleigh quotient optimality and primal/fractional
total least squares optimality without local non-global minimizers. -/
theorem exists_rayleigh_tls_witness_fin_two :
    let A₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
    let A₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
    let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    IsGlobalMinOn (rayleighQuotient A₀ A₁) {y | y ≠ 0} x₁ ∧
      IsGlobalMinOn (tlsObj M b) Set.univ x₁ ∧
      ¬ IsLocalNonGlobalMinOn (fun q ↦ tlsPrimalObj q.1 q.2.1)
        (tlsPrimalFeasibleSet M b) (0, 0, x₁) := by
  dsimp only
  let A₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 3]
  let A₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let M : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 1]
  let b : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hA₀ : A₀.IsSymm := isSymm_diagonal _
  have hA₁ : A₁.PosDef := by
    rw [posDef_diagonal_iff]; intro i; fin_cases i <;> norm_num
  have hx₁_ne : x₁ ≠ 0 := by
    intro h; have := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; simp [x₁] at this
  have hloc_rq : IsLocalMinOn (rayleighQuotient A₀ A₁) {y | y ≠ 0} x₁ := by
    refine IsMinOn.isLocalMinOn fun y hy ↦ ?_
    have hq_pos : 0 < quadForm A₁ y := quadForm_pos_of_posDef hA₁ hy
    have h_diff : quadForm A₀ y - quadForm A₁ y = y 1 ^ 2 := by
      simp [A₀, A₁, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring
    have hx₁_val : rayleighQuotient A₀ A₁ x₁ = 1 := by
      simp [A₀, A₁, x₁, rayleighQuotient_apply, quadForm_apply, dotProduct, mulVec_diagonal,
        Fin.sum_univ_two]
    change rayleighQuotient A₀ A₁ x₁ ≤ rayleighQuotient A₀ A₁ y
    rw [hx₁_val, rayleighQuotient_apply, one_le_div hq_pos]
    linarith [sq_nonneg (y 1)]
  have hloc_tls : IsLocalMinOn (tlsObj M b) Set.univ x₁ := by
    refine IsMinOn.isLocalMinOn fun y _ ↦ ?_
    have hMx : M.toEuclideanLin x₁ = b := by
      ext i; fin_cases i <;> simp [M, b, x₁, Matrix.toEuclideanLin, mulVec, dotProduct]
    have h0 : tlsObj M b x₁ = 0 := by
      rw [tlsObj_apply, hMx, sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
    change tlsObj M b x₁ ≤ tlsObj M b y
    rw [h0]; exact tlsObj_nonneg M b y
  exact ⟨isGlobalMinOn_of_isLocalMinOn_rayleighQuotient hA₀ hA₁ hx₁_ne hloc_rq,
    isGlobalMinOn_of_isLocalMinOn_tlsObj M b hloc_tls,
    not_isLocalNonGlobalMinOn_tlsPrimal M b (0, 0, x₁)⟩

end SingleConstraintWitnesses

end Papers.arxiv_2107_05816
