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

import Papers.arxiv_2107_05816.Preliminaries
import Papers.arxiv_2107_05816.LICQAndNecessary
import Papers.arxiv_2107_05816.StrictLocalCurve
import Mathlib.Analysis.Matrix.Spectrum
import PaperLib.Optimization.Conic.FinslerMore
import PaperLib.Optimization.Conic.HomogQCQPConjectures

/-!
# Necessary and Sufficient Conditions for Strict Local Non-Global Minimizers of `(QQ2)`

Formalization of Section 4.2 of
`HCDT_20200429.tex` (`arXiv:2107.05816v2`) on `EuclideanSpace ℝ n`:

1. **Characterization of strict local non-global minimizers of `(QQ2)`**:
   in dimension `3 ≤ Fintype.card n` under Polyak's regularity assumptions `(C1)`–`(C2)`, a point
   `x` is a strict local non-global minimizer of `(QQ2)` if and only if `x` is feasible and there
   exist KKT multipliers `α ∈ ℝ` and `β > 0` satisfying stationarity, active inequality
   `quadForm A₂ x = 1`, indefiniteness `¬ (A₀ + α • A₁ + β • A₂).PosSemidef`, and the standard
   second-order sufficient optimality condition on `{v | vᵀ A₁ x = 0 ∧ vᵀ A₂ x = 0}`
   (`isStrictLocalNonGlobalMinOn_qq2_iff`).
2. **Characterization of non-strict local non-global minimizers**:
   a local non-global minimizer `x` of `(QQ2)` fails to be strict if and only if there exists a
   nonzero critical vector `vBar` orthogonal to `A₁ *ᵥ x` and `A₂ *ᵥ x` in the null cone of both
   the Lagrangian Hessian and `A₂ - A₁`
   (`not_isStrictLocalMinOn_qq2_iff`, `not_isStrictLocalMinOn_qq2_iff_of_kkt`).
3. **Non-vacuity witness**: explicit `Fin 3` instance exhibiting a strict local non-global
   minimizer verified directly via `isStrictLocalNonGlobalMinOn_qq2_iff`
   (`exists_qq2_strictLocalNonGlobalMin_witness_fin_three`).

## Main declarations

- `Papers.arxiv_2107_05816.isStrictLocalNonGlobalMinOn_qq2_iff`
- `Papers.arxiv_2107_05816.not_isStrictLocalMinOn_qq2_iff_of_kkt`
- `Papers.arxiv_2107_05816.not_isStrictLocalMinOn_qq2_iff`
- `Papers.arxiv_2107_05816.exists_qq2_strictLocalNonGlobalMin_witness_fin_three`

## Source correspondence

Formalizes Section 4.2 (`\label{sec:cytjygjx}`: Theorem 4.4 `\label{th:HCDT_l_1}` and
Corollary 4.5 `\label{re:nonst}`) of `HCDT_20200429.tex`
(`arXiv:2107.05816v2`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2107_05816

/-! ### 1. KKT Multiplier Uniqueness and Negative Eigenvalue Helpers -/

section Helpers

private lemma dotProduct_mulVec_comm_symm {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (u v : n → ℝ) : u ⬝ᵥ M *ᵥ v = v ⬝ᵥ M *ᵥ u := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]

private lemma dotProduct_self_eq_norm_sq {n : Type*} [Fintype n] (u : EuclideanSpace ℝ n) :
    u.ofLp ⬝ᵥ u.ofLp = ‖u‖ ^ 2 := by
  have hin : u.ofLp ⬝ᵥ u.ofLp = ⟪u, u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [hin, real_inner_self_eq_norm_sq]

private lemma kkt_multipliers_unique_of_licq {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hx2 : quadForm A₂ x = 1)
    (hlicq : (qq2Program A₀ A₁ A₂).HasLICQ x)
    {α β α' β' : ℝ}
    (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0)
    (hgrad' : (A₀ + α' • A₁ + β' • A₂) *ᵥ x.ofLp = 0) :
    α = α' ∧ β = β' := by
  rw [qq2Program_hasLICQ_iff_of_eq A₀ hA₁ hA₂ hx2, Fintype.linearIndependent_iff] at hlicq
  have hdiff : (α - α') • (A₁ *ᵥ x.ofLp) + (β - β') • (A₂ *ᵥ x.ofLp) = 0 := by
    have hsub : ((A₀ + α • A₁ + β • A₂) - (A₀ + α' • A₁ + β' • A₂)) *ᵥ x.ofLp = 0 := by
      rw [sub_mulVec, hgrad, hgrad', sub_self]
    have hmat : (A₀ + α • A₁ + β • A₂) - (A₀ + α' • A₁ + β' • A₂) =
        (α - α') • A₁ + (β - β') • A₂ := by ext i j; simp; ring
    rwa [hmat, add_mulVec, smul_mulVec, smul_mulVec] at hsub
  have hc := hlicq ![α - α', β - β'] (by rw [Fin.sum_univ_two]; simpa using hdiff)
  exact ⟨sub_eq_zero.mp (hc 0), sub_eq_zero.mp (hc 1)⟩

private lemma kkt_multipliers_unique_of_ssoc_not_psd {n : Type*} [Fintype n]
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {x : EuclideanSpace ℝ n} (hq1 : quadForm A₁ x = 1) (hq2 : quadForm A₂ x = 1)
    {α β : ℝ} (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0)
    (hnot_psd : ¬ (A₀ + α • A₁ + β • A₂).PosSemidef)
    (hssoc : ∀ v : EuclideanSpace ℝ n, v ≠ 0 →
      v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
      0 < v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp)
    {α' β' : ℝ} (hgrad' : (A₀ + α' • A₁ + β' • A₂) *ᵥ x.ofLp = 0) :
    α = α' ∧ β = β' := by
  have hlin : LinearIndependent ℝ ![A₁ *ᵥ x.ofLp, A₂ *ᵥ x.ofLp] := by
    by_contra hnlin
    rw [Fintype.not_linearIndependent_iff] at hnlin
    obtain ⟨c, hsum, k, hck⟩ := hnlin
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hdot : x.ofLp ⬝ᵥ (c 0 • (A₁ *ᵥ x.ofLp) + c 1 • (A₂ *ᵥ x.ofLp)) = 0 := by
      rw [hsum, dotProduct_zero]
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← quadForm_apply, ← quadForm_apply, hq1, hq2, mul_one, mul_one] at hdot
    have hc1 : c 1 ≠ 0 := by
      fin_cases k
      · intro h1; apply hck; change c 0 = 0; linarith
      · exact hck
    have hc0 : c 0 = -c 1 := by linarith
    have hdiff : c 1 • ((A₂ - A₁) *ᵥ x.ofLp) = 0 := by
      rw [hc0, neg_smul] at hsum
      rw [sub_mulVec, smul_sub]
      calc c 1 • A₂ *ᵥ x.ofLp - c 1 • A₁ *ᵥ x.ofLp
          = -(c 1 • A₁ *ᵥ x.ofLp) + c 1 • A₂ *ᵥ x.ofLp := by abel
        _ = 0 := hsum
    have hAeq : A₂ *ᵥ x.ofLp = A₁ *ᵥ x.ofLp :=
      sub_eq_zero.mp (sub_mulVec A₂ A₁ x.ofLp ▸ (smul_eq_zero.mp hdiff).resolve_left hc1)
    let G : Matrix n n ℝ := A₀ + α • A₁ + β • A₂
    have hG_symm : G.IsSymm := (hA₀.add (hA₁.smul α)).add (hA₂.smul β)
    apply hnot_psd
    refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hG_symm) fun u ↦ ?_
    rw [star_trivial]
    let ue : EuclideanSpace ℝ n := WithLp.toLp 2 u
    let s : ℝ := ue.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp
    let v : EuclideanSpace ℝ n := ue - s • x
    have hv1 : v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 := by
      rw [show v.ofLp = ue.ofLp - s • x.ofLp from rfl, sub_dotProduct, smul_dotProduct,
        smul_eq_mul, show x.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 1 from hq1, mul_one]
      dsimp [s]; ring
    have hv2 : v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 := by rwa [hAeq]
    have hv_nn : 0 ≤ quadForm G v := by
      by_cases hv0 : v = 0
      · simp [hv0]
      · exact (hssoc v hv0 hv1 hv2).le
    have hGx : quadForm G x = 0 := by rw [quadForm_apply, hgrad, dotProduct_zero]
    have hGvx : (s • x).ofLp ⬝ᵥ G *ᵥ v.ofLp = 0 := by
      rw [WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul,
        dotProduct_mulVec_comm_symm hG_symm, hgrad, dotProduct_zero, mul_zero]
    have hue_nn : 0 ≤ quadForm G ue := by
      rw [show ue = v + s • x by simp [v], quadForm_add hG_symm v (s • x), quadForm_smul, hGx,
        hGvx]
      linarith
    simpa [ue, quadForm_apply] using hue_nn
  rw [Fintype.linearIndependent_iff] at hlin
  have hdiff : (α - α') • (A₁ *ᵥ x.ofLp) + (β - β') • (A₂ *ᵥ x.ofLp) = 0 := by
    have hsub : ((A₀ + α • A₁ + β • A₂) - (A₀ + α' • A₁ + β' • A₂)) *ᵥ x.ofLp = 0 := by
      rw [sub_mulVec, hgrad, hgrad', sub_self]
    have hmat : (A₀ + α • A₁ + β • A₂) - (A₀ + α' • A₁ + β' • A₂) =
        (α - α') • A₁ + (β - β') • A₂ := by ext i j; simp; ring
    rwa [hmat, add_mulVec, smul_mulVec, smul_mulVec] at hsub
  have hc := hlin ![α - α', β - β'] (by rw [Fin.sum_univ_two]; simpa using hdiff)
  exact ⟨sub_eq_zero.mp (hc 0), sub_eq_zero.mp (hc 1)⟩

private lemma exists_neg_eigenvalue_of_card_one {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG_herm : G.IsHermitian)
    (hcard : Fintype.card {i : n // hG_herm.eigenvalues i < 0} = 1) :
    ∃ i₀ : n, hG_herm.eigenvalues i₀ < 0 := by
  have hne : Nonempty {i : n // hG_herm.eigenvalues i < 0} :=
    Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i₀, hi₀⟩ := hne
  exact ⟨i₀, hi₀⟩

private lemma not_posSemidef_of_card_one {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℝ} (hG_herm : G.IsHermitian)
    (hcard : Fintype.card {i : n // hG_herm.eigenvalues i < 0} = 1) :
    ¬ G.PosSemidef := by
  intro hpsd
  obtain ⟨i₀, hi₀⟩ := exists_neg_eigenvalue_of_card_one hG_herm hcard
  let w : EuclideanSpace ℝ n := hG_herm.eigenvectorBasis i₀
  have hw_norm : ‖w‖ = 1 := hG_herm.eigenvectorBasis.orthonormal.1 i₀
  have hGw : quadForm G w = hG_herm.eigenvalues i₀ := by
    rw [quadForm_apply, hG_herm.mulVec_eigenvectorBasis i₀, dotProduct_smul, smul_eq_mul,
      dotProduct_self_eq_norm_sq, hw_norm, one_pow, mul_one]
  have hnn := quadForm_nonneg_of_posSemidef hpsd w
  linarith

end Helpers

/-! ### 2. Main Theorems: Characterization of Strict and Non-Strict Local Non-Global Minimizers -/

section MainTheorems
variable {n : Type*} [Fintype n]

private lemma not_isStrictLocalMinOn_and_tangent_null {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hn : 3 ≤ Fintype.card n) (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    {α β : ℝ} (hβ : 0 < β) (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0)
    (hstrict : IsStrictLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    ∀ v : EuclideanSpace ℝ n, v ≠ 0 →
      v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
      0 < v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp := by
  classical
  obtain ⟨_, hx1, hx2, hlicq⟩ := hasLICQ_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx
  have htan_sub :=
    tangentHyperplane_nonneg_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx hβ hgrad
  have htan : ∀ u : EuclideanSpace ℝ n,
      u.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → u.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
      0 ≤ quadForm (A₀ + α • A₁ + β • A₂) u := fun u hu1 hu2 ↦
    htan_sub u (by rw [sub_mulVec, dotProduct_sub, hu2, hu1, sub_zero])
  obtain ⟨α', β', _, hgrad', _, hcard⟩ :=
    exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx
  obtain ⟨rfl, rfl⟩ := kkt_multipliers_unique_of_licq hA₁ hA₂ hx2 hlicq hgrad hgrad'
  let G : Matrix n n ℝ := A₀ + α • A₁ + β • A₂
  have hG_herm : G.IsHermitian :=
    isHermitian_iff_isSymm.mpr ((hA₀.add (hA₁.smul α)).add (hA₂.smul β))
  obtain ⟨i₀, hi₀⟩ := exists_neg_eigenvalue_of_card_one hG_herm (hcard hG_herm)
  intro v hv_ne hv1 hv2
  by_contra! hv_le
  have hvG : quadForm G v = 0 := le_antisymm hv_le (htan v hv1 hv2)
  by_cases hdiff : quadForm (A₂ - A₁) v = 0
  · exact Matrix.not_isStrictLocalMinOn_of_tangent_null_curve hA₀ hA₁ hA₂ hx1 hx2 hgrad
      hv_ne hv1 hv2 hvG hdiff hstrict
  · by_cases hGv : G *ᵥ v.ofLp = 0
    · exact not_isLocalMinOn_of_tangent_null_eigenvector_zero hA₀ hA₁ hA₂ hx1 hx2 hx.isLocalMinOn
        hgrad htan_sub hv1 hv2 hGv hdiff hi₀
        (hG_herm.mulVec_eigenvectorBasis i₀) (hG_herm.eigenvectorBasis.orthonormal.1 i₀)
    · exact not_isLocalMinOn_of_tangent_null_eigenvector_ne_zero hA₀ hA₁ hA₂ hPD hx1 hx2
        hx.isLocalMinOn hlicq hgrad htan hv1 hv2 hvG hGv hdiff

/-- **Necessary and sufficient optimality condition for strict local non-global minimizers of
`(QQ2)`**: in dimension `3 ≤ Fintype.card n` under Polyak's regularity
assumptions `HasPencilPosDef A₁ A₂` and `HasSlaterQQ2 A₁ A₂`, a point `x` is a strict local
non-global minimizer of `(QQ2)` if and only if `x` is feasible and there exist KKT multipliers
`α ∈ ℝ` and `β > 0` satisfying `(A₀ + α • A₁ + β • A₂) *ᵥ x = 0`, `quadForm A₂ x = 1`,
`¬ (A₀ + α • A₁ + β • A₂).PosSemidef`, and strict second-order positivity on the tangent subspace
`{v | vᵀ A₁ x = 0 ∧ vᵀ A₂ x = 0}`. -/
theorem isStrictLocalNonGlobalMinOn_qq2_iff (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n} :
    IsStrictLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x ↔
      x ∈ qq2FeasibleSet A₁ A₂ ∧
        ∃ α β : ℝ, 0 < β ∧ (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0 ∧
          quadForm A₂ x = 1 ∧
          ¬ (A₀ + α • A₁ + β • A₂).PosSemidef ∧
          (∀ v : EuclideanSpace ℝ n, v ≠ 0 →
            v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
            0 < v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp) := by
  classical
  constructor
  · intro hx
    have hx_ng : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x :=
      hx.isLocalNonGlobalMinOn
    obtain ⟨α, β, hβ, hgrad, hq2, hcard⟩ :=
      exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx_ng
    let G : Matrix n n ℝ := A₀ + α • A₁ + β • A₂
    have hG_herm : G.IsHermitian :=
      isHermitian_iff_isSymm.mpr ((hA₀.add (hA₁.smul α)).add (hA₂.smul β))
    refine ⟨hx.1.mem, α, β, hβ, hgrad, hq2, not_posSemidef_of_card_one hG_herm (hcard hG_herm),
      not_isStrictLocalMinOn_and_tangent_null hA₀ hA₁ hA₂ hn hPD hSlater hx_ng hβ hgrad hx.1⟩
  · rintro ⟨hx_mem, α, β, hβ, hgrad, hq2, hnot_psd, hssoc⟩
    rw [isStrictLocalNonGlobalMinOn_iff_not_isMinOn]
    refine ⟨isStrictLocalMinOn_qq2_of_ssoc hA₀ hA₁ hA₂ hx_mem hq2 hβ hgrad hssoc, ?_⟩
    intro hmin
    have hglob : IsGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x := ⟨hx_mem, hmin⟩
    obtain ⟨_, _, α', β', _, _, hgrad', hpsd'⟩ :=
      (isGlobalMinOn_qq2_iff_of_hasPencilPosDef hn hA₀ hA₁ hA₂ hPD hSlater x).mp hglob
    obtain ⟨rfl, rfl⟩ := kkt_multipliers_unique_of_ssoc_not_psd hA₀ hA₁ hA₂ hx_mem.1 hq2
      hgrad hnot_psd hssoc hgrad'
    exact hnot_psd hpsd'

/-- **Characterization of non-strict local non-global minimizers for given KKT multipliers**: at
a local non-global minimizer `x` of `(QQ2)` with strict complementarity KKT
multipliers `α ∈ ℝ` and `β > 0`, `x` is not a strict local minimizer if and only if there exists a
nonzero tangent vector `vBar` with `vBarᵀ A₁ x = 0`, `vBarᵀ A₂ x = 0`,
`vBarᵀ (A₀ + α A₁ + β A₂) vBar = 0`, and `quadForm (A₂ - A₁) vBar = 0`. -/
theorem not_isStrictLocalMinOn_qq2_iff_of_kkt (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x)
    {α β : ℝ} (hβ : 0 < β) (hgrad : (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0) :
    ¬ IsStrictLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x ↔
      ∃ vBar : EuclideanSpace ℝ n, vBar ≠ 0 ∧
        vBar.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 ∧ vBar.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 ∧
        vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧
        quadForm (A₂ - A₁) vBar = 0 := by
  classical
  obtain ⟨_, hx1, hx2, hlicq⟩ := hasLICQ_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx
  constructor
  · intro hnot_strict
    have hnot_ssoc : ¬ ∀ v : EuclideanSpace ℝ n, v ≠ 0 →
        v.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
        0 < v.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ v.ofLp := fun hssoc ↦
      hnot_strict (isStrictLocalMinOn_qq2_of_ssoc hA₀ hA₁ hA₂ hx.mem hx2 hβ hgrad hssoc)
    push Not at hnot_ssoc
    obtain ⟨vBar, hv_ne, hv1, hv2, hvG_le⟩ := hnot_ssoc
    have htan_sub :=
      tangentHyperplane_nonneg_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx hβ hgrad
    have htan : ∀ u : EuclideanSpace ℝ n,
        u.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 → u.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 →
        0 ≤ quadForm (A₀ + α • A₁ + β • A₂) u := fun u hu1 hu2 ↦
      htan_sub u (by rw [sub_mulVec, dotProduct_sub, hu2, hu1, sub_zero])
    have hvG : quadForm (A₀ + α • A₁ + β • A₂) vBar = 0 :=
      le_antisymm hvG_le (htan vBar hv1 hv2)
    have hdiff_zero : quadForm (A₂ - A₁) vBar = 0 := by
      by_contra hdiff
      by_cases hGv : (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0
      · obtain ⟨α', β', _, hgrad', _, hcard⟩ :=
          exists_kkt_unique_negEigenvalue_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater
            hx
        obtain ⟨rfl, rfl⟩ := kkt_multipliers_unique_of_licq hA₁ hA₂ hx2 hlicq hgrad hgrad'
        let G : Matrix n n ℝ := A₀ + α • A₁ + β • A₂
        have hG_herm : G.IsHermitian :=
          isHermitian_iff_isSymm.mpr ((hA₀.add (hA₁.smul α)).add (hA₂.smul β))
        obtain ⟨i₀, hi₀⟩ := exists_neg_eigenvalue_of_card_one hG_herm (hcard hG_herm)
        exact not_isLocalMinOn_of_tangent_null_eigenvector_zero hA₀ hA₁ hA₂ hx1 hx2
          hx.isLocalMinOn hgrad htan_sub hv1 hv2 hGv hdiff hi₀
          (hG_herm.mulVec_eigenvectorBasis i₀) (hG_herm.eigenvectorBasis.orthonormal.1 i₀)
      · exact not_isLocalMinOn_of_tangent_null_eigenvector_ne_zero hA₀ hA₁ hA₂ hPD hx1 hx2
          hx.isLocalMinOn hlicq hgrad htan hv1 hv2 hvG hGv hdiff
    exact ⟨vBar, hv_ne, hv1, hv2, hvG, hdiff_zero⟩
  · rintro ⟨vBar, hv_ne, hv1, hv2, hvG, hdiff⟩
    exact Matrix.not_isStrictLocalMinOn_of_tangent_null_curve hA₀ hA₁ hA₂ hx1 hx2 hgrad
      hv_ne hv1 hv2 hvG hdiff

/-- **Characterization of non-strict local non-global minimizers of `(QQ2)`**:
a local non-global minimizer `x` of `(QQ2)` in dimension `3 ≤ Fintype.card n` under Polyak's
assumptions `HasPencilPosDef A₁ A₂` and `HasSlaterQQ2 A₁ A₂` is non-strict if and only if there
exist KKT multipliers `α ∈ ℝ`, `β > 0` and a nonzero tangent vector `vBar` satisfying
`vBarᵀ A₁ x = 0`, `vBarᵀ A₂ x = 0`, `vBarᵀ (A₀ + α A₁ + β A₂) vBar = 0`, and
`quadForm (A₂ - A₁) vBar = 0`. -/
theorem not_isStrictLocalMinOn_qq2_iff (hn : 3 ≤ Fintype.card n)
    {A₀ A₁ A₂ : Matrix n n ℝ} (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    {x : EuclideanSpace ℝ n}
    (hx : IsLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x) :
    ¬ IsStrictLocalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) x ↔
      ∃ α β : ℝ, 0 < β ∧ (A₀ + α • A₁ + β • A₂) *ᵥ x.ofLp = 0 ∧
        ∃ vBar : EuclideanSpace ℝ n, vBar ≠ 0 ∧
          vBar.ofLp ⬝ᵥ A₁ *ᵥ x.ofLp = 0 ∧ vBar.ofLp ⬝ᵥ A₂ *ᵥ x.ofLp = 0 ∧
          vBar.ofLp ⬝ᵥ (A₀ + α • A₁ + β • A₂) *ᵥ vBar.ofLp = 0 ∧
          quadForm (A₂ - A₁) vBar = 0 := by
  constructor
  · intro hnot
    obtain ⟨α, β, hβ, hgrad, _⟩ :=
      exists_kkt_strictComplementarity_of_isLocalNonGlobalMinOn_qq2 hn hA₀ hA₁ hA₂ hPD hSlater hx
    exact ⟨α, β, hβ, hgrad,
      (not_isStrictLocalMinOn_qq2_iff_of_kkt hn hA₀ hA₁ hA₂ hPD hSlater hx hβ hgrad).mp hnot⟩
  · rintro ⟨α, β, hβ, hgrad, hv⟩
    exact (not_isStrictLocalMinOn_qq2_iff_of_kkt hn hA₀ hA₁ hA₂ hPD hSlater hx hβ hgrad).mpr hv

end MainTheorems

/-! ### 3. Non-Vacuity Witness on `Fin 3` -/

section WitnessFinThree

/-- Concrete `Fin 3` instance verifying `isStrictLocalNonGlobalMinOn_qq2_iff`: for
`A₀ = Matrix.of ...` (`x ↦ -4 x₀² + 2 x₁² + 2 x₀ x₂`), `A₁ = diagonal ![0, 0, 1]`, and
`A₂ = diagonal ![1, 1, 0]`, the point `xStar = !₂[1, 0, 1]` satisfies all KKT, indefiniteness, and
second-order sufficient conditions with `(α, β) = (-1, 3)` and is therefore a strict local
non-global minimizer of `(QQ2)`. -/
theorem exists_qq2_strictLocalNonGlobalMin_witness_fin_three :
    let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -4 else if i = 1 ∧ j = 1 then 2
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 0, 1]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 0]
    let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
    A₀.IsSymm ∧ A₁.IsSymm ∧ A₂.IsSymm ∧
      HasPencilPosDef A₁ A₂ ∧ HasSlaterQQ2 A₁ A₂ ∧
      IsStrictLocalNonGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar := by
  dsimp only
  let A₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then -4 else if i = 1 ∧ j = 1 then 2
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 0, 1]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, 0]
  let xStar : EuclideanSpace ℝ (Fin 3) := !₂[1, 0, 1]
  have hA₀ : A₀.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A₀]
  have hA₁ : A₁.IsSymm := isSymm_diagonal _
  have hA₂ : A₂.IsSymm := isSymm_diagonal _
  have hPD : HasPencilPosDef A₁ A₂ := by
    refine ⟨1, 1, ?_⟩
    have hsum : (1 : ℝ) • A₁ + (1 : ℝ) • A₂ = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂]
    rw [hsum]; exact Matrix.PosDef.one
  have hSlater : HasSlaterQQ2 A₁ A₂ := by
    refine ⟨!₂[0, 0, 1], ?_, ?_⟩ <;>
      simp [A₁, A₂, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  have hx1 : quadForm A₁ xStar = 1 := by
    simp [A₁, xStar, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  have hx2 : quadForm A₂ xStar = 1 := by
    simp [A₂, xStar, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  have hgrad : (A₀ + (-1 : ℝ) • A₁ + (3 : ℝ) • A₂) *ᵥ xStar.ofLp = 0 := by
    ext i; fin_cases i <;> simp [A₀, A₁, A₂, xStar, mulVec, dotProduct, Fin.sum_univ_three]
    norm_num
  have hnot_psd : ¬ (A₀ + (-1 : ℝ) • A₁ + (3 : ℝ) • A₂).PosSemidef := by
    intro hpsd
    have h0 := quadForm_nonneg_of_posSemidef hpsd (!₂[1, 0, 0])
    simp [A₀, A₁, A₂, quadForm_apply, dotProduct, mulVec, Fin.sum_univ_three] at h0
    norm_num at h0
  have hssoc : ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      v.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 0 → v.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 0 →
      0 < v.ofLp ⬝ᵥ (A₀ + (-1 : ℝ) • A₁ + (3 : ℝ) • A₂) *ᵥ v.ofLp := by
    intro v hvne hv1 hv2
    have hv2_zero : v 2 = 0 := by
      simpa [A₁, xStar, dotProduct, mulVec_diagonal, Fin.sum_univ_three] using hv1
    have hv0_zero : v 0 = 0 := by
      simpa [A₂, xStar, dotProduct, mulVec_diagonal, Fin.sum_univ_three] using hv2
    have hv1_ne : v 1 ≠ 0 := by
      intro hv1_zero; apply hvne; ext i; fin_cases i <;> assumption
    have hval : v.ofLp ⬝ᵥ (A₀ + (-1 : ℝ) • A₁ + (3 : ℝ) • A₂) *ᵥ v.ofLp = 5 * (v 1) ^ 2 := by
      simp [A₀, A₁, A₂, dotProduct, mulVec, Fin.sum_univ_three, hv0_zero, hv2_zero]; ring
    rw [hval]; exact mul_pos (by norm_num) (sq_pos_of_ne_zero hv1_ne)
  refine ⟨hA₀, hA₁, hA₂, hPD, hSlater, ?_⟩
  exact (isStrictLocalNonGlobalMinOn_qq2_iff (by decide) hA₀ hA₁ hA₂ hPD hSlater).mpr
    ⟨⟨hx1, hx2.le⟩, -1, 3, by norm_num, hgrad, hx2, hnot_psd, hssoc⟩

end WitnessFinThree

end Papers.arxiv_2107_05816
