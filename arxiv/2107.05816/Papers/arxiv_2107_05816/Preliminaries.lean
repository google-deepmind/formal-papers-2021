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

import PaperLib.Optimization.Conic.BrickmanPolyak
import PaperLib.Optimization.Conic.FinslerMore
import Papers.arxiv_2107_05816.SingleConstraint

/-!
# Preliminaries and Compactness Characterizations for (QQ2)

Formalization of Section 2 of `HCDT_20200429.tex`
(`arXiv:2107.05816v2`), bridging the conic-optimization prerequisites onto `EuclideanSpace ℝ n`
and establishing the exact compactness characterizations for `(QQ2)` and `(QQ2ee)`:

1. **Conic and quadratic-form prerequisites (Lemmas 2.1–2.3, Theorems 2.4–2.7)**:
   - `span_quadForm_eq_zero_eq_top`: the null cone of an indefinite symmetric matrix spans
     `EuclideanSpace ℝ n`.
   - `finsler_iff`: Finsler's lemma on `EuclideanSpace ℝ n`.
   - `s_lemma_inhomog_iff` and `s_lemma_homog_iff`: Yakubovich's $\mathcal{S}$-lemma for
     inhomogeneous (`gcdtQuad`) and homogeneous (`quadForm`) quadratic functions.
   - `isGlobalMinOn_inhomogQuad_eq_zero_iff`: Moré's global optimality characterization for
     generalized trust-region problems.
   - `isGlobalMinOn_qq2_iff_of_hasPencilPosDef`, `isGlobalMinOn_qq2_iff_of_hasTriplePosDef`, and
     `isGlobalMinOn_qq2Eq_iff`: Polyak's global optimality characterizations for `(QQ2)` and
     `(QQ2ee)`.
2. **Compactness characterizations (`\label{rem:PolyakB}`, Theorem 2.8)**:
   - `isCompact_qq2EqFeasibleSet_iff`: in dimension `3 ≤ Fintype.card n`, when nonempty,
     `qq2EqFeasibleSet A₁ A₂` is compact if and only if `HasPencilPosDef A₁ A₂`.
   - `isCompact_qq2FeasibleSet_iff`: in dimension `3 ≤ Fintype.card n`, when nonempty,
     `qq2FeasibleSet A₁ A₂` is compact if and only if `∃ μ : ℝ, (μ • A₁ + A₂).PosDef`.
3. **Non-vacuity witness**: explicit `Fin 3` witness `exists_compact_qq2_witness_fin_three`
   verifying both compactness equivalences on indefinite/semidefinite constraint matrices.

## Main declarations

- `Papers.arxiv_2107_05816.span_quadForm_eq_zero_eq_top`
- `Papers.arxiv_2107_05816.finsler_iff`
- `Papers.arxiv_2107_05816.s_lemma_inhomog_iff`
- `Papers.arxiv_2107_05816.s_lemma_homog_iff`
- `Papers.arxiv_2107_05816.isGlobalMinOn_inhomogQuad_eq_zero_iff`
- `Papers.arxiv_2107_05816.isGlobalMinOn_qq2_iff_of_hasPencilPosDef`
- `Papers.arxiv_2107_05816.isGlobalMinOn_qq2_iff_of_hasTriplePosDef`
- `Papers.arxiv_2107_05816.isGlobalMinOn_qq2Eq_iff`
- `Papers.arxiv_2107_05816.isCompact_qq2EqFeasibleSet_of_hasPencilPosDef`
- `Papers.arxiv_2107_05816.isCompact_qq2EqFeasibleSet_iff`
- `Papers.arxiv_2107_05816.isCompact_qq2FeasibleSet_of_posDef`
- `Papers.arxiv_2107_05816.isCompact_qq2FeasibleSet_iff`
- `Papers.arxiv_2107_05816.exists_compact_qq2_witness_fin_three`

## Source correspondence

Formalizes Section 2 (`\label{s:p}`, Lemmas `\ref{le:peng}`–`\ref{le:S-Lemma}`, Theorems
`\ref{th:More}`–`\ref{le:HCDT_ee}`, Remark `\ref{re:ap}`, and Theorem `\ref{rem:PolyakB}`) of
`HCDT_20200429.tex` (`arXiv:2107.05816v2`).

## Formalization Notes

None.
-/

public section

open Filter Matrix Optimization Set
open scoped Topology BigOperators

namespace Papers.arxiv_2107_05816

/-! ### 1. EuclideanSpace Bridges for Section 2 Prerequisites -/

section Section2Prerequisites

/-- **Lemma 2.1 (`\label{le:peng}`, Peng–Yuan 1997, Lemma 3.10)**: if `C` is a real symmetric
indefinite matrix, then `{v : EuclideanSpace ℝ n | quadForm C v = 0}` spans
`EuclideanSpace ℝ n`. -/
theorem span_quadForm_eq_zero_eq_top {n : Type*} [Fintype n] {C : Matrix n n ℝ}
    (hC : C.IsSymm) (hpos : ∃ x : EuclideanSpace ℝ n, 0 < quadForm C x)
    (hneg : ∃ y : EuclideanSpace ℝ n, quadForm C y < 0) :
    Submodule.span ℝ {v : EuclideanSpace ℝ n | quadForm C v = 0} = ⊤ := by
  have hspan := Matrix.span_quadForm_eq_zero_eq_top hC
    (let ⟨x, hx⟩ := hpos; ⟨x.ofLp, hx⟩)
    (let ⟨y, hy⟩ := hneg; ⟨y.ofLp, hy⟩)
  rw [eq_top_iff]
  intro w _
  have hw : w.ofLp ∈ Submodule.span ℝ {v : n → ℝ | v ⬝ᵥ C *ᵥ v = 0} := by
    rw [hspan]; trivial
  have hlift : WithLp.toLp 2 w.ofLp ∈
      Submodule.span ℝ {v : EuclideanSpace ℝ n | quadForm C v = 0} := by
    refine Submodule.span_induction (fun v hv ↦ Submodule.subset_span hv) (zero_mem _)
      (fun u v _ _ hu hv ↦ ?_) (fun a u _ hu ↦ ?_) hw
    · rw [WithLp.toLp_add]; exact add_mem hu hv
    · rw [WithLp.toLp_smul]; exact Submodule.smul_mem _ a hu
  simpa using hlift

/-- **Lemma 2.2 (`\label{thm:F2}`, Finsler's lemma, 1936)**: for real symmetric matrices `A, B`,
strict positivity `0 < quadForm A x` for all nonzero `x` with `quadForm B x = 0` holds if and only
if there exists `μ : ℝ` such that `A + μ • B` is positive definite. -/
theorem finsler_iff {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    (∀ x : EuclideanSpace ℝ n, x ≠ 0 → quadForm B x = 0 → 0 < quadForm A x) ↔
      ∃ μ : ℝ, (A + μ • B).PosDef := by
  rw [← Matrix.finsler_iff hA hB]
  constructor
  · intro h u hu hBu
    exact h (WithLp.toLp 2 u) (fun h0 ↦ hu (congr_arg WithLp.ofLp h0)) hBu
  · intro h x hx hBx
    exact h x.ofLp (fun h0 ↦ hx (by ext i; exact congr_fun h0 i)) hBx

/-- **Lemma 2.3 (`\label{le:S-Lemma}`, inhomogeneous $\mathcal{S}$-lemma, Yakubovich 1971)**:
for symmetric `Q, C` and Slater point `gcdtQuad C d δ x₀ < 0`, the implication
`gcdtQuad C d δ x ≤ 0 → 0 ≤ gcdtQuad Q b γ x` holds for all `x` if and only if there exists `β ≥ 0`
such that `0 ≤ gcdtQuad Q b γ x + β * gcdtQuad C d δ x` for all `x`. -/
theorem s_lemma_inhomog_iff {n : Type*} [Fintype n] {Q C : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hC : C.IsSymm) {b d : n → ℝ} {γ δ : ℝ}
    (hSlater : ∃ x₀ : EuclideanSpace ℝ n, gcdtQuad C d δ x₀ < 0) :
    (∀ x : EuclideanSpace ℝ n, gcdtQuad C d δ x ≤ 0 → 0 ≤ gcdtQuad Q b γ x) ↔
      ∃ β : ℝ, 0 ≤ β ∧
        ∀ x : EuclideanSpace ℝ n, 0 ≤ gcdtQuad Q b γ x + β * gcdtQuad C d δ x := by
  have hSlater' : ∃ x₀ : n → ℝ, Matrix.inhomogQuad C d δ x₀ < 0 :=
    let ⟨x₀, hx₀⟩ := hSlater; ⟨x₀.ofLp, by rw [Matrix.inhomogQuad_apply]; exact hx₀⟩
  have hlhs : (∀ x : EuclideanSpace ℝ n, gcdtQuad C d δ x ≤ 0 → 0 ≤ gcdtQuad Q b γ x) ↔
      ¬ ∃ x : n → ℝ, Matrix.inhomogQuad Q b γ x < 0 ∧ Matrix.inhomogQuad C d δ x ≤ 0 := by
    simp only [Matrix.inhomogQuad_apply]
    constructor
    · rintro h ⟨x, hlt, hx⟩
      have h1 := h (WithLp.toLp 2 x) hx
      rw [gcdtQuad_apply, WithLp.ofLp_toLp] at h1
      linarith
    · intro h x hx
      by_contra! hlt
      exact h ⟨x.ofLp, hlt, hx⟩
  rw [hlhs, Matrix.sLemma_inhomog_not_exists_lt_iff hQ hC hSlater']
  simp only [Matrix.inhomogQuad_apply]
  refine exists_congr fun β ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x ↦ h x.ofLp, fun h u ↦ h (WithLp.toLp 2 u)⟩

/-- **Lemma 2.3 (`\label{le:S-Lemma}`, homogeneous $\mathcal{S}$-lemma)**:
for symmetric `A, B` and Slater point `quadForm B x₀ < 0`, `quadForm B x ≤ 0 → 0 ≤ quadForm A x`
holds for all `x` if and only if there exists `β ≥ 0` such that
`0 ≤ quadForm A x + β * quadForm B x` for all `x`. -/
theorem s_lemma_homog_iff {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm)
    (hSlater : ∃ x₀ : EuclideanSpace ℝ n, quadForm B x₀ < 0) :
    (∀ x : EuclideanSpace ℝ n, quadForm B x ≤ 0 → 0 ≤ quadForm A x) ↔
      ∃ β : ℝ, 0 ≤ β ∧ ∀ x : EuclideanSpace ℝ n, 0 ≤ quadForm A x + β * quadForm B x := by
  have hSlater' : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ B *ᵥ x₀ < 0 :=
    let ⟨x₀, hx₀⟩ := hSlater; ⟨x₀.ofLp, hx₀⟩
  have hlhs : (∀ x : EuclideanSpace ℝ n, quadForm B x ≤ 0 → 0 ≤ quadForm A x) ↔
      ¬ ∃ x : n → ℝ, x ⬝ᵥ A *ᵥ x < 0 ∧ x ⬝ᵥ B *ᵥ x ≤ 0 := by
    constructor
    · rintro h ⟨x, hlt, hx⟩
      have h1 := h (WithLp.toLp 2 x) hx
      rw [quadForm_apply] at h1
      linarith
    · intro h x hx
      by_contra! hlt
      exact h ⟨x.ofLp, hlt, hx⟩
  rw [hlhs, Matrix.sLemma_homog_not_exists_lt_iff hA hB hSlater']
  refine exists_congr fun β ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun h x ↦ h x.ofLp, fun h u ↦ h (WithLp.toLp 2 u)⟩

/-- **Theorem 2.4 (`\label{th:More}`, Moré 1993, Theorem 3.2)**:
for symmetric `Q, C` with `C ≠ 0` and indefinite constraint `gcdtQuad C d δ` taking both negative
and positive values, `xStar` is a global minimizer of `gcdtQuad Q b γ` on
`{x | gcdtQuad C d δ x = 0}` if and only if `gcdtQuad C d δ xStar = 0` and there exists `α : ℝ`
satisfying KKT stationarity `(Q + α • C) *ᵥ xStar.ofLp + (b + α • d) = 0` and
`(Q + α • C).PosSemidef`. -/
theorem isGlobalMinOn_inhomogQuad_eq_zero_iff {n : Type*} [Fintype n]
    {Q C : Matrix n n ℝ} (hQ : Q.IsSymm) (hC : C.IsSymm) {b d : n → ℝ} {γ δ : ℝ}
    (hCne : C ≠ 0) (hlt : ∃ x₀ : EuclideanSpace ℝ n, gcdtQuad C d δ x₀ < 0)
    (hgt : ∃ x₁ : EuclideanSpace ℝ n, 0 < gcdtQuad C d δ x₁)
    (xStar : EuclideanSpace ℝ n) :
    IsGlobalMinOn (gcdtQuad Q b γ) {x | gcdtQuad C d δ x = 0} xStar ↔
      gcdtQuad C d δ xStar = 0 ∧
        ∃ α : ℝ, (Q + α • C) *ᵥ xStar.ofLp + (b + α • d) = 0 ∧ (Q + α • C).PosSemidef := by
  have hlt' : ∃ x₀ : n → ℝ, Matrix.inhomogQuad C d δ x₀ < 0 :=
    let ⟨x₀, hx₀⟩ := hlt; ⟨x₀.ofLp, by rw [Matrix.inhomogQuad_apply]; exact hx₀⟩
  have hgt' : ∃ x₁ : n → ℝ, 0 < Matrix.inhomogQuad C d δ x₁ :=
    let ⟨x₁, hx₁⟩ := hgt; ⟨x₁.ofLp, by rw [Matrix.inhomogQuad_apply]; exact hx₁⟩
  have hlhs : IsGlobalMinOn (gcdtQuad Q b γ) {x | gcdtQuad C d δ x = 0} xStar ↔
      Matrix.inhomogQuad C d δ xStar.ofLp = 0 ∧
        ∀ x : n → ℝ, Matrix.inhomogQuad C d δ x = 0 →
          Matrix.inhomogQuad Q b γ xStar.ofLp ≤ Matrix.inhomogQuad Q b γ x := by
    rw [isGlobalMinOn_iff, mem_ofPred_eq]
    simp only [Matrix.inhomogQuad_apply]
    refine and_congr_right fun _ ↦ ?_
    exact ⟨fun h u hu ↦ h hu, fun h x hx ↦ h x.ofLp hx⟩
  rw [hlhs, Matrix.isGlobalMin_inhomogQuad_eq_zero_iff hQ hC hCne hlt' hgt' xStar.ofLp]
  simp only [Matrix.inhomogQuad_apply, gcdtQuad_apply]

/-- **Theorem 2.5 (`\label{le:HCDT_g2}`, Polyak 1998, Theorem 6.1)**:
in dimension `3 ≤ Fintype.card n`, under `HasPencilPosDef A₁ A₂` (`\eqref{eq:PolyakA2}`) and
`HasSlaterQQ2 A₁ A₂` (`\eqref{eq:PolyakA1}`), `xStar` is a global minimizer of `(QQ2)` if and only
if `xStar` is feasible and there exist multipliers `α : ℝ` and `β ≥ 0` satisfying KKT
stationarity, complementarity `β * (quadForm A₂ xStar - 1) = 0`, and
`(A₀ + α • A₁ + β • A₂).PosSemidef`. -/
theorem isGlobalMinOn_qq2_iff_of_hasPencilPosDef {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasPencilPosDef A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    (xStar : EuclideanSpace ℝ n) :
    IsGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar ↔
      quadForm A₁ xStar = 1 ∧ quadForm A₂ xStar ≤ 1 ∧
        ∃ α β : ℝ, 0 ≤ β ∧ β * (quadForm A₂ xStar - 1) = 0 ∧
          (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 ∧ (A₀ + α • A₁ + β • A₂).PosSemidef := by
  have hSlater' : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 1 :=
    let ⟨x₀, h1, h2⟩ := hSlater; ⟨x₀.ofLp, h1, h2⟩
  have hlhs : IsGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar ↔
      xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 ∧ xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp ≤ 1 ∧
        ∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x ≤ 1 →
          xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp ≤ x ⬝ᵥ A₀ *ᵥ x := by
    rw [isGlobalMinOn_iff, mem_qq2FeasibleSet_iff, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun h u hu1 hu2 ↦ h ⟨hu1, hu2⟩, fun h x hx ↦ h x.ofLp hx.1 hx.2⟩
  rw [hlhs, Matrix.isGlobalMin_homogQCQP_ineq_iff_of_pencil_posDef hn hA₀ hA₁ hA₂ hPD hSlater'
    xStar.ofLp]
  rfl

/-- **Remark 2.6**: Polyak's global optimality characterization for `(QQ2)`
continues to hold when `HasPencilPosDef A₁ A₂` is weakened to `HasTriplePosDef A₀ A₁ A₂`
(`\eqref{eq:A1A22}`). -/
theorem isGlobalMinOn_qq2_iff_of_hasTriplePosDef {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasTriplePosDef A₀ A₁ A₂) (hSlater : HasSlaterQQ2 A₁ A₂)
    (xStar : EuclideanSpace ℝ n) :
    IsGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar ↔
      quadForm A₁ xStar = 1 ∧ quadForm A₂ xStar ≤ 1 ∧
        ∃ α β : ℝ, 0 ≤ β ∧ β * (quadForm A₂ xStar - 1) = 0 ∧
          (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 ∧ (A₀ + α • A₁ + β • A₂).PosSemidef := by
  have hSlater' : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 1 :=
    let ⟨x₀, h1, h2⟩ := hSlater; ⟨x₀.ofLp, h1, h2⟩
  have hlhs : IsGlobalMinOn (quadForm A₀) (qq2FeasibleSet A₁ A₂) xStar ↔
      xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 ∧ xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp ≤ 1 ∧
        ∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x ≤ 1 →
          xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp ≤ x ⬝ᵥ A₀ *ᵥ x := by
    rw [isGlobalMinOn_iff, mem_qq2FeasibleSet_iff, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun h u hu1 hu2 ↦ h ⟨hu1, hu2⟩, fun h x hx ↦ h x.ofLp hx.1 hx.2⟩
  rw [hlhs, Matrix.isGlobalMin_homogQCQP_ineq_iff hn hA₀ hA₁ hA₂ hPD hSlater' xStar.ofLp]
  rfl

/-- **Theorem 2.7**: in dimension `3 ≤ Fintype.card n`, under
`HasTriplePosDef A₀ A₁ A₂` (`\eqref{eq:A1A22}`), `HasSlaterQQ2 A₁ A₂` (`\eqref{eq:PolyakA1}`), and
`HasStrictUpperQQ2 A₁ A₂` (`\eqref{eq:as2ee}`), `xStar` is a global minimizer of `(QQ2ee)` if and
only if `xStar` is feasible and there exist multipliers `α, β : ℝ` such that
`(A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0` and `(A₀ + α • A₁ + β • A₂).PosSemidef`. -/
theorem isGlobalMinOn_qq2Eq_iff {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₀ A₁ A₂ : Matrix n n ℝ}
    (hA₀ : A₀.IsSymm) (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hPD : HasTriplePosDef A₀ A₁ A₂) (hSlater₁ : HasSlaterQQ2 A₁ A₂)
    (hSlater₂ : HasStrictUpperQQ2 A₁ A₂) (xStar : EuclideanSpace ℝ n) :
    IsGlobalMinOn (quadForm A₀) (qq2EqFeasibleSet A₁ A₂) xStar ↔
      quadForm A₁ xStar = 1 ∧ quadForm A₂ xStar = 1 ∧
        ∃ α β : ℝ, (A₀ + α • A₁ + β • A₂) *ᵥ xStar.ofLp = 0 ∧
          (A₀ + α • A₁ + β • A₂).PosSemidef := by
  have hSlater₁' : ∃ x₀ : n → ℝ, x₀ ⬝ᵥ A₁ *ᵥ x₀ = 1 ∧ x₀ ⬝ᵥ A₂ *ᵥ x₀ < 1 :=
    let ⟨x₀, h1, h2⟩ := hSlater₁; ⟨x₀.ofLp, h1, h2⟩
  have hSlater₂' : ∃ x₁ : n → ℝ, x₁ ⬝ᵥ A₁ *ᵥ x₁ = 1 ∧ 1 < x₁ ⬝ᵥ A₂ *ᵥ x₁ :=
    let ⟨x₁, h1, h2⟩ := hSlater₂; ⟨x₁.ofLp, h1, h2⟩
  have hlhs : IsGlobalMinOn (quadForm A₀) (qq2EqFeasibleSet A₁ A₂) xStar ↔
      xStar.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp = 1 ∧ xStar.ofLp ⬝ᵥ A₂ *ᵥ xStar.ofLp = 1 ∧
        ∀ x : n → ℝ, x ⬝ᵥ A₁ *ᵥ x = 1 → x ⬝ᵥ A₂ *ᵥ x = 1 →
          xStar.ofLp ⬝ᵥ A₀ *ᵥ xStar.ofLp ≤ x ⬝ᵥ A₀ *ᵥ x := by
    rw [isGlobalMinOn_iff, mem_qq2EqFeasibleSet_iff, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    exact ⟨fun h u hu1 hu2 ↦ h ⟨hu1, hu2⟩, fun h x hx ↦ h x.ofLp hx.1 hx.2⟩
  rw [hlhs, Matrix.isGlobalMin_homogQCQP_eq_iff hn hA₀ hA₁ hA₂ hPD hSlater₁' hSlater₂' xStar.ofLp]
  rfl

end Section2Prerequisites

/-! ### 2. Quadratic Coercivity and Compactness Helpers -/

section CompactnessHelpers

private lemma exists_pos_mul_norm_sq_le_quadForm_of_posDef {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ n, c * ‖x‖ ^ 2 ≤ quadForm S x := by
  classical
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · refine ⟨1, zero_lt_one, fun x ↦ ?_⟩
    have hx0 : x = 0 := by ext i; exact isEmptyElim i
    simp [hx0]
  · obtain ⟨i₀⟩ := hNe
    have hsphere_ne : (Metric.sphere (0 : EuclideanSpace ℝ n) 1).Nonempty :=
      ⟨EuclideanSpace.single i₀ (1 : ℝ), mem_sphere_zero_iff_norm.mpr (by simp)⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ n) 1).exists_isMinOn
        hsphere_ne (continuous_quadForm S).continuousOn
    have hu₀_norm : ‖u₀‖ = 1 := mem_sphere_zero_iff_norm.mp hu₀_mem
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu₀_norm; norm_num at hu₀_norm
    refine ⟨quadForm S u₀, quadForm_pos_of_posDef hS hu₀_ne, fun x ↦ ?_⟩
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u : EuclideanSpace ℝ n := ‖x‖⁻¹ • x
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ n) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne']
      have hle : quadForm S u₀ ≤ quadForm S u := hu₀_min hu_mem
      rw [quadForm_smul, inv_pow] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
      have hcancel : (‖x‖ ^ 2)⁻¹ * quadForm S x * ‖x‖ ^ 2 = quadForm S x := by
        field_simp [hxn.ne']
      linarith

private lemma isCompact_sublevel_quadForm_of_posDef {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.PosDef) (R : ℝ) :
    IsCompact {x : EuclideanSpace ℝ n | quadForm S x ≤ R} := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_quadForm_of_posDef hS
  have hclosed : IsClosed {x : EuclideanSpace ℝ n | quadForm S x ≤ R} :=
    isClosed_le (continuous_quadForm S) continuous_const
  have hbound : Bornology.IsBounded {x : EuclideanSpace ℝ n | quadForm S x ≤ R} := by
    refine isBounded_iff_forall_norm_le.mpr
      ⟨Real.sqrt (max 0 R / c), fun x hx ↦ ?_⟩
    have h1 : c * ‖x‖ ^ 2 ≤ max 0 R := le_trans (hc_le x) (le_trans hx (le_max_right 0 R))
    have h2 : ‖x‖ ^ 2 ≤ max 0 R / c := (le_div_iff₀' hc_pos).mpr h1
    exact Real.le_sqrt_of_sq_le h2
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbound

private lemma posDef_of_neg_one_add_posSemidef {n : Type*} [Finite n] [DecidableEq n]
    (hne : Nonempty n) {M : Matrix n n ℝ} (hM : M.IsSymm) (hPSD : (-1 + M).PosSemidef) :
    M.PosDef := by
  have := Fintype.ofFinite n
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hM) fun u hu ↦ ?_
  have _ := hne
  have hnonneg : 0 ≤ u ⬝ᵥ (-1 + M) *ᵥ u := by
    simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg u
  have heval : u ⬝ᵥ (-1 + M) *ᵥ u = -(u ⬝ᵥ u) + u ⬝ᵥ M *ᵥ u := by
    simp only [add_mulVec, neg_mulVec, one_mulVec, dotProduct_add, dotProduct_neg]
  obtain ⟨i, hi⟩ : ∃ i : n, u i ≠ 0 := by
    by_contra! hall; exact hu (funext hall)
  have huu : 0 < u ⬝ᵥ u :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rw [star_trivial]
  linarith

private lemma mulVec_eq_zero_iff_quadForm_eq_zero_of_posSemidef {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.IsSymm) (hPSD : M.PosSemidef) (x : EuclideanSpace ℝ n) :
    M *ᵥ x.ofLp = 0 ↔ quadForm M x = 0 := by
  constructor
  · intro h0; rw [quadForm_apply, h0, dotProduct_zero]
  · intro hq0
    by_contra hv_ne
    let v : n → ℝ := M *ᵥ x.ofLp
    obtain ⟨i, hi⟩ : ∃ i : n, v i ≠ 0 := by
      by_contra! hall; exact hv_ne (funext hall)
    have hvv : 0 < v ⬝ᵥ v :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    let Q : ℝ := v ⬝ᵥ M *ᵥ v
    have hQ : 0 ≤ Q := by simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg v
    let R : ℝ := v ⬝ᵥ v
    let t : ℝ := -R / (Q + 1)
    have hquad : 0 ≤ (x.ofLp + t • v) ⬝ᵥ M *ᵥ (x.ofLp + t • v) := by
      simpa only [star_trivial] using hPSD.dotProduct_mulVec_nonneg (x.ofLp + t • v)
    have hexp : (x.ofLp + t • v) ⬝ᵥ M *ᵥ (x.ofLp + t • v) =
        quadForm M x + 2 * t * R + t ^ 2 * Q := by
      have hcomm : v ⬝ᵥ M *ᵥ x.ofLp = R := rfl
      have hcomm' : x.ofLp ⬝ᵥ M *ᵥ v = R := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hM.eq, dotProduct_comm]
      simp only [Q, R, quadForm_apply, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, hcomm']
      ring
    have hneg_val : 2 * t * R + t ^ 2 * Q = -(R ^ 2 * (Q + 2)) / (Q + 1) ^ 2 := by
      dsimp [t]; field_simp [show Q + 1 ≠ 0 by linarith]; ring
    rw [hexp, hq0, zero_add, hneg_val] at hquad
    have hlt0 : -(R ^ 2 * (Q + 2)) / (Q + 1) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (by have hR2 := sq_pos_of_pos hvv; nlinarith) (by positivity)
    linarith

private lemma abs_quadForm_le_sum_abs_mul_norm_sq {n : Type*} [Fintype n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    |quadForm A x| ≤ (∑ i : n, ∑ j : n, |A i j|) * ‖x‖ ^ 2 := by
  have hnorm : ∑ k : n, x.ofLp k ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
  have hterm : ∀ i j : n, |A i j * (x.ofLp i * x.ofLp j)| ≤ |A i j| * ‖x‖ ^ 2 := fun i j ↦ by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hij : 2 * |x.ofLp i * x.ofLp j| ≤ x.ofLp i ^ 2 + x.ofLp j ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs (x.ofLp i), sq_abs (x.ofLp j), sq_nonneg (|x.ofLp i| - |x.ofLp j|)]
    have hi_le : x.ofLp i ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hnorm]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hj_le : x.ofLp j ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← hnorm]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    linarith
  have hsum_eq : quadForm A x = ∑ i : n, ∑ j : n, A i j * (x.ofLp i * x.ofLp j) := by
    rw [quadForm_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, Finset.sum_mul]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ hterm i j)

private lemma ray_contradiction_of_null_isotropic {n : Type*} [Fintype n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    {xStar u₀ : EuclideanSpace ℝ n} (hxStar : xStar ∈ qq2EqFeasibleSet A₁ A₂)
    (hdiff_null : (A₂ - A₁) *ᵥ u₀.ofLp = 0) (hu₀_ne : u₀ ≠ 0) (hu₀_q1 : quadForm A₁ u₀ = 0)
    (hbound : Bornology.IsBounded (qq2EqFeasibleSet A₁ A₂)) : False := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hbound
  let R : ℝ := max 0 R₀
  have hR_nonneg : 0 ≤ R := le_max_left 0 R₀
  have hR : ∀ z ∈ qq2EqFeasibleSet A₁ A₂, ‖z‖ ≤ R :=
    fun z hz ↦ le_trans (hR₀ z hz) (le_max_right _ _)
  let D : Matrix n n ℝ := A₂ - A₁
  have hD : D.IsSymm := hA₂.sub hA₁
  have hD_xStar : quadForm D xStar = 0 := by
    rw [show D = A₂ - A₁ from rfl, quadForm_sub_matrix, hxStar.1, hxStar.2, sub_self]
  have hD_u₀ : quadForm D u₀ = 0 := by
    rw [quadForm_apply, hdiff_null, dotProduct_zero]
  have hD_cross : u₀.ofLp ⬝ᵥ D *ᵥ xStar.ofLp = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hD.eq, hdiff_null, zero_dotProduct]
  let c : ℝ := u₀.ofLp ⬝ᵥ A₁ *ᵥ xStar.ofLp
  let σ : ℝ := if 0 ≤ c then 1 else -1
  have hσ_sq : σ ^ 2 = 1 := by by_cases hc : 0 ≤ c <;> simp [σ, hc]
  have hσ_abs : |σ| = 1 := by by_cases hc : 0 ≤ c <;> simp [σ, hc]
  have hσc : σ * c = |c| := by
    by_cases hc : 0 ≤ c
    · simp [σ, hc, abs_of_nonneg hc]
    · push Not at hc; simp [σ, hc.not_ge, abs_of_neg hc]
  have hu₀_norm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let K : ℝ := R ^ 2 * (1 + 2 * |c|)
  have hK_nonneg : 0 ≤ K := by positivity
  let M : ℝ := max 1 ((2 * ‖xStar‖ * ‖u₀‖ + K + 1) / ‖u₀‖ ^ 2)
  have hM_ge_one : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  let s : ℝ := 1 + 2 * (σ * M) * c
  have hs_eq : s = 1 + 2 * |c| * M := by dsimp [s]; linear_combination 2 * M * hσc
  have hs_ge_one : 1 ≤ s := by rw [hs_eq]; nlinarith [abs_nonneg c]
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge_one
  let y : EuclideanSpace ℝ n := xStar + (σ * M) • u₀
  have hy_q1 : quadForm A₁ y = s := by
    rw [show y = xStar + (σ * M) • u₀ from rfl, quadForm_add_smul hA₁ xStar u₀ (σ * M),
      hxStar.1, hu₀_q1]
    dsimp [s, c]; ring
  have hy_D : quadForm D y = 0 := by
    rw [show y = xStar + (σ * M) • u₀ from rfl, quadForm_add_smul hD xStar u₀ (σ * M),
      hD_xStar, hD_cross, hD_u₀]
    ring
  let z : EuclideanSpace ℝ n := (Real.sqrt s)⁻¹ • y
  have hz_mem : z ∈ qq2EqFeasibleSet A₁ A₂ := by
    rw [mem_qq2EqFeasibleSet_iff]
    have hzq1 : quadForm A₁ z = 1 := by
      rw [show z = (Real.sqrt s)⁻¹ • y from rfl, quadForm_smul, inv_pow, Real.sq_sqrt hs_pos.le,
        hy_q1, inv_mul_cancel₀ hs_pos.ne']
    have hzqD : quadForm D z = 0 := by
      rw [show z = (Real.sqrt s)⁻¹ • y from rfl, quadForm_smul, hy_D, mul_zero]
    rw [show D = A₂ - A₁ from rfl, quadForm_sub_matrix] at hzqD
    exact ⟨hzq1, by linarith⟩
  have hz_norm : ‖z‖ ≤ R := hR z hz_mem
  have hy_norm : ‖y‖ ≤ R * Real.sqrt s := by
    have hzn : ‖z‖ = (Real.sqrt s)⁻¹ * ‖y‖ := by
      dsimp [z]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg s))]
    rw [hzn] at hz_norm
    have hmul := mul_le_mul_of_nonneg_left hz_norm (Real.sqrt_nonneg s)
    rwa [mul_inv_cancel_left₀ (Real.sqrt_pos.mpr hs_pos).ne', mul_comm] at hmul
  have hy_lower : M * ‖u₀‖ - ‖xStar‖ ≤ ‖y‖ := by
    have htri : ‖(σ * M) • u₀‖ - ‖xStar‖ ≤ ‖xStar + (σ * M) • u₀‖ := by
      have h1 : ‖(σ * M) • u₀‖ ≤ ‖xStar + (σ * M) • u₀‖ + ‖xStar‖ := by
        calc ‖(σ * M) • u₀‖ = ‖(xStar + (σ * M) • u₀) - xStar‖ := by simp
          _ ≤ ‖xStar + (σ * M) • u₀‖ + ‖xStar‖ := norm_sub_le _ _
      linarith
    have hsmul_norm : ‖(σ * M) • u₀‖ = M * ‖u₀‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, abs_of_pos hM_pos, one_mul]
    linarith
  have hM_quad : 2 * ‖xStar‖ * ‖u₀‖ + K + 1 ≤ M * ‖u₀‖ ^ 2 := by
    have hdiv : (2 * ‖xStar‖ * ‖u₀‖ + K + 1) / ‖u₀‖ ^ 2 ≤ M := le_max_right _ _
    exact (div_le_iff₀ (sq_pos_of_pos hu₀_norm_pos)).mp hdiv
  have hdiff_pos : 0 < M * ‖u₀‖ - ‖xStar‖ := by
    have h1 : 2 * ‖xStar‖ * ‖u₀‖ < M * ‖u₀‖ ^ 2 := by linarith
    nlinarith [norm_nonneg xStar]
  have hsq_le : (M * ‖u₀‖ - ‖xStar‖) ^ 2 ≤ R ^ 2 * s := by
    have hle : M * ‖u₀‖ - ‖xStar‖ ≤ R * Real.sqrt s := le_trans hy_lower hy_norm
    have hsq : (M * ‖u₀‖ - ‖xStar‖) ^ 2 ≤ (R * Real.sqrt s) ^ 2 := by
      nlinarith [mul_nonneg hR_nonneg (Real.sqrt_nonneg s)]
    rw [mul_pow, Real.sq_sqrt hs_pos.le] at hsq
    exact hsq
  have hRs_le : R ^ 2 * s ≤ M * K := by
    rw [hs_eq]
    dsimp [K]
    nlinarith [sq_nonneg R, abs_nonneg c]
  have hbig : M * K < (M * ‖u₀‖ - ‖xStar‖) ^ 2 := by
    have hident : (M * ‖u₀‖ - ‖xStar‖) ^ 2 =
        M * (M * ‖u₀‖ ^ 2 - 2 * ‖xStar‖ * ‖u₀‖) + ‖xStar‖ ^ 2 := by ring
    rw [hident]
    nlinarith [sq_nonneg ‖xStar‖]
  linarith

private lemma exists_posSemidef_sub_and_pencil_posDef_of_not_hasSlaterQQ2 {n : Type*} [Fintype n]
    {A₁ A₂ : Matrix n n ℝ} (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hne : (qq2EqFeasibleSet A₁ A₂).Nonempty)
    (hbound : Bornology.IsBounded (qq2EqFeasibleSet A₁ A₂))
    (hNoSlater : ¬ HasSlaterQQ2 A₁ A₂) :
    (A₂ - A₁).PosSemidef ∧ ∃ μ : ℝ, (A₁ + μ • (A₂ - A₁)).PosDef := by
  have hge1 : ∀ x : EuclideanSpace ℝ n, quadForm A₁ x = 1 → 1 ≤ quadForm A₂ x := by
    intro x hx1
    by_contra! hlt
    exact hNoSlater ⟨x, hx1, hlt⟩
  obtain ⟨xStar, hxStar⟩ := hne
  have hmin1 : IsGlobalMinOn (quadForm A₂) (qq1FeasibleSet A₁) xStar := by
    refine ⟨hxStar.1, fun x hx ↦ ?_⟩
    change quadForm A₂ xStar ≤ quadForm A₂ x
    rw [hxStar.2]
    exact hge1 x hx
  obtain ⟨_, α, hgrad, hpsd⟩ := (isGlobalMinOn_qq1_iff hA₂ hA₁ xStar).mp hmin1
  have hα : α = -1 := by
    have hdot : xStar.ofLp ⬝ᵥ (A₂ + α • A₁) *ᵥ xStar.ofLp = 0 := by rw [hgrad, dotProduct_zero]
    rw [← quadForm_apply, quadForm_add_matrix, quadForm_smul_matrix, hxStar.2, hxStar.1] at hdot
    linarith
  have hdiff_psd : (A₂ - A₁).PosSemidef := by
    have heq : A₂ + α • A₁ = A₂ - A₁ := by rw [hα]; module
    rwa [heq] at hpsd
  have hdiff_symm : (A₂ - A₁).IsSymm := hA₂.sub hA₁
  refine ⟨hdiff_psd, (finsler_iff hA₁ hdiff_symm).mp fun x hx_ne hdiff_x ↦ ?_⟩
  have hdiff_null : (A₂ - A₁) *ᵥ x.ofLp = 0 :=
    (mulVec_eq_zero_iff_quadForm_eq_zero_of_posSemidef hdiff_symm hdiff_psd x).mpr hdiff_x
  by_contra! hq1_le
  rcases lt_or_eq_of_le hq1_le with hq1_lt | hq1_eq
  · let g : ℝ → ℝ := fun θ ↦ quadForm A₁ ((1 - θ) • xStar + θ • x)
    have hg_cont : Continuous g :=
      (continuous_quadForm A₁).comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))
    have hg0 : g 0 = 1 := by
      dsimp [g]; simp only [sub_zero, one_smul, zero_smul, add_zero]; exact hxStar.1
    have hg1 : g 1 < 0 := by simpa [g] using hq1_lt
    obtain ⟨θ₀, hθ₀_mem, hθ₀_eq⟩ := intermediate_value_Icc' (zero_le_one (α := ℝ))
      hg_cont.continuousOn ⟨hg1.le, by linarith⟩
    have hθ₀_ne_one : θ₀ ≠ 1 := by
      intro h1; rw [h1] at hθ₀_eq; linarith
    let u₀ : EuclideanSpace ℝ n := (1 - θ₀) • xStar + θ₀ • x
    have hu₀_null : (A₂ - A₁) *ᵥ u₀.ofLp = 0 := by
      have hxStar_null : (A₂ - A₁) *ᵥ xStar.ofLp = 0 :=
        (mulVec_eq_zero_iff_quadForm_eq_zero_of_posSemidef hdiff_symm hdiff_psd xStar).mpr (by
          rw [quadForm_sub_matrix, hxStar.1, hxStar.2, sub_self])
      simp only [u₀, WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul, hxStar_null,
        hdiff_null, smul_zero, add_zero]
    have hu₀_ne : u₀ ≠ 0 := by
      intro hu0
      have hrel : (1 - θ₀) • xStar = (-θ₀) • x := by
        have hsum : (1 - θ₀) • xStar + θ₀ • x = 0 := hu0
        calc (1 - θ₀) • xStar = ((1 - θ₀) • xStar + θ₀ • x) - θ₀ • x := by simp
          _ = (-θ₀) • x := by rw [hsum, zero_sub, neg_smul]
      have hq_eq : quadForm A₁ ((1 - θ₀) • xStar) = quadForm A₁ ((-θ₀) • x) :=
        congr_arg (quadForm A₁) hrel
      rw [quadForm_smul, hxStar.1, mul_one, quadForm_smul, neg_sq] at hq_eq
      have hpos : 0 < (1 - θ₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hθ₀_ne_one))
      nlinarith [sq_nonneg θ₀]
    exact ray_contradiction_of_null_isotropic hA₁ hA₂ hxStar hu₀_null hu₀_ne hθ₀_eq hbound
  · exact ray_contradiction_of_null_isotropic hA₁ hA₂ hxStar hdiff_null hx_ne hq1_eq hbound

end CompactnessHelpers

/-! ### 3. Compactness Characterizations for (QQ2ee) and (QQ2) (Theorem 2.8) -/

section Theorem28Compactness

/-- Sufficiency direction of **Theorem 2.8(i)**:
if `HasPencilPosDef A₁ A₂`, then `qq2EqFeasibleSet A₁ A₂` is compact. -/
theorem isCompact_qq2EqFeasibleSet_of_hasPencilPosDef {n : Type*} [Fintype n]
    {A₁ A₂ : Matrix n n ℝ} (hPD : HasPencilPosDef A₁ A₂) :
    IsCompact (qq2EqFeasibleSet A₁ A₂) := by
  obtain ⟨μ₁, μ₂, hS⟩ := hPD
  have hsub : qq2EqFeasibleSet A₁ A₂ ⊆
      {x : EuclideanSpace ℝ n | quadForm (μ₁ • A₁ + μ₂ • A₂) x ≤ μ₁ + μ₂} := by
    intro x hx
    rw [mem_ofPred_eq, quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix, hx.1, hx.2]
    linarith
  exact (isCompact_sublevel_quadForm_of_posDef hS (μ₁ + μ₂)).of_isClosed_subset
    (isClosed_qq2EqFeasibleSet A₁ A₂) hsub

/-- **Theorem 2.8(i)**:
in dimension `3 ≤ Fintype.card n`, when `qq2EqFeasibleSet A₁ A₂` is nonempty, it is compact if
and only if `HasPencilPosDef A₁ A₂` (`∃ μ₁ μ₂, (μ₁ • A₁ + μ₂ • A₂).PosDef`). -/
theorem isCompact_qq2EqFeasibleSet_iff {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₁ A₂ : Matrix n n ℝ}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hne : (qq2EqFeasibleSet A₁ A₂).Nonempty) :
    IsCompact (qq2EqFeasibleSet A₁ A₂) ↔ HasPencilPosDef A₁ A₂ := by
  refine ⟨fun hcomp ↦ ?_, isCompact_qq2EqFeasibleSet_of_hasPencilPosDef⟩
  classical
  by_cases hSlater₁ : HasSlaterQQ2 A₁ A₂
  · by_cases hSlater₂ : HasStrictUpperQQ2 A₁ A₂
    · obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
        hcomp.exists_isMinOn hne (continuous_quadForm (-1 : Matrix n n ℝ)).continuousOn
      have hPD_triple : HasTriplePosDef (-1 : Matrix n n ℝ) A₁ A₂ := by
        refine ⟨-1, 0, 0, ?_⟩
        have heq : (-1 : ℝ) • (-1 : Matrix n n ℝ) + (0 : ℝ) • A₁ + (0 : ℝ) • A₂ = 1 := by module
        rw [heq]
        exact Matrix.PosDef.one
      have hglob : IsGlobalMinOn (quadForm (-1 : Matrix n n ℝ)) (qq2EqFeasibleSet A₁ A₂) xStar :=
        ⟨hxStar_mem, hxStar_min⟩
      obtain ⟨_, _, μ₁, μ₂, _, hpsd⟩ :=
        (isGlobalMinOn_qq2Eq_iff hn isSymm_one.neg hA₁ hA₂ hPD_triple hSlater₁ hSlater₂
          xStar).mp hglob
      have hpsd' : (-1 + (μ₁ • A₁ + μ₂ • A₂)).PosSemidef := by
        simpa only [add_assoc] using hpsd
      refine ⟨μ₁, μ₂, posDef_of_neg_one_add_posSemidef (Fintype.card_pos_iff.mp (by omega))
        ?_ hpsd'⟩
      exact (hA₁.smul μ₁).add (hA₂.smul μ₂)
    · let B₂ : Matrix n n ℝ := 2 • A₁ - A₂
      have hB₂ : B₂.IsSymm := (hA₁.smul 2).sub hA₂
      have hB₂q : ∀ x : EuclideanSpace ℝ n, quadForm B₂ x = 2 * quadForm A₁ x - quadForm A₂ x :=
        fun x ↦ by
          simp only [B₂, quadForm_apply, sub_mulVec, two_nsmul, add_mulVec, dotProduct_sub,
            dotProduct_add]
          ring
      have heq_set : qq2EqFeasibleSet A₁ B₂ = qq2EqFeasibleSet A₁ A₂ := by
        ext x
        simp only [mem_qq2EqFeasibleSet_iff, hB₂q]
        constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, by linarith⟩
      have hNoSlaterB₂ : ¬ HasSlaterQQ2 A₁ B₂ := by
        rintro ⟨x₁, hx1, hxB2⟩
        apply hSlater₂
        refine ⟨x₁, hx1, ?_⟩
        rw [hB₂q, hx1] at hxB2
        linarith
      obtain ⟨_, μ, hPD⟩ := exists_posSemidef_sub_and_pencil_posDef_of_not_hasSlaterQQ2 hA₁ hB₂
        (heq_set.symm ▸ hne) (heq_set.symm ▸ hcomp.isBounded) hNoSlaterB₂
      refine ⟨1 + μ, -μ, ?_⟩
      have heq : (1 + μ) • A₁ + (-μ) • A₂ = A₁ + μ • (B₂ - A₁) := by
        dsimp [B₂]
        rw [two_smul]
        module
      rwa [heq]
  · obtain ⟨_, μ, hPD⟩ := exists_posSemidef_sub_and_pencil_posDef_of_not_hasSlaterQQ2 hA₁ hA₂
      hne hcomp.isBounded hSlater₁
    refine ⟨1 - μ, μ, ?_⟩
    have heq : (1 - μ) • A₁ + μ • A₂ = A₁ + μ • (A₂ - A₁) := by module
    rwa [heq]

/-- Sufficiency direction of **Theorem 2.8(ii)**:
if `∃ μ : ℝ, (μ • A₁ + A₂).PosDef`, then `qq2FeasibleSet A₁ A₂` is compact. -/
theorem isCompact_qq2FeasibleSet_of_posDef {n : Type*} [Fintype n]
    {A₁ A₂ : Matrix n n ℝ} (hPD : ∃ μ : ℝ, (μ • A₁ + A₂).PosDef) :
    IsCompact (qq2FeasibleSet A₁ A₂) := by
  obtain ⟨μ, hS⟩ := hPD
  have hsub : qq2FeasibleSet A₁ A₂ ⊆
      {x : EuclideanSpace ℝ n | quadForm (μ • A₁ + A₂) x ≤ μ + 1} := by
    intro x hx
    rw [mem_ofPred_eq, quadForm_add_matrix, quadForm_smul_matrix, hx.1]
    linarith [hx.2]
  exact (isCompact_sublevel_quadForm_of_posDef hS (μ + 1)).of_isClosed_subset
    (isClosed_qq2FeasibleSet A₁ A₂) hsub

/-- **Theorem 2.8(ii)**:
in dimension `3 ≤ Fintype.card n`, when `qq2FeasibleSet A₁ A₂` is nonempty, it is compact if
and only if `∃ μ : ℝ, (μ • A₁ + A₂).PosDef`. -/
theorem isCompact_qq2FeasibleSet_iff {n : Type*} [Fintype n]
    (hn : 3 ≤ Fintype.card n) {A₁ A₂ : Matrix n n ℝ}
    (hA₁ : A₁.IsSymm) (hA₂ : A₂.IsSymm)
    (hne : (qq2FeasibleSet A₁ A₂).Nonempty) :
    IsCompact (qq2FeasibleSet A₁ A₂) ↔ ∃ μ : ℝ, (μ • A₁ + A₂).PosDef := by
  refine ⟨fun hcomp ↦ ?_, isCompact_qq2FeasibleSet_of_posDef⟩
  classical
  by_cases hSlater : HasSlaterQQ2 A₁ A₂
  · obtain ⟨xStar, hxStar_mem, hxStar_min⟩ :=
      hcomp.exists_isMinOn hne (continuous_quadForm (-1 : Matrix n n ℝ)).continuousOn
    have hPD_triple : HasTriplePosDef (-1 : Matrix n n ℝ) A₁ A₂ := by
      refine ⟨-1, 0, 0, ?_⟩
      have heq : (-1 : ℝ) • (-1 : Matrix n n ℝ) + (0 : ℝ) • A₁ + (0 : ℝ) • A₂ = 1 := by module
      rw [heq]
      exact Matrix.PosDef.one
    have hglob : IsGlobalMinOn (quadForm (-1 : Matrix n n ℝ)) (qq2FeasibleSet A₁ A₂) xStar :=
      ⟨hxStar_mem, hxStar_min⟩
    obtain ⟨_, _, μ₁, μ₂, hμ₂_nonneg, _, _, hpsd⟩ :=
      (isGlobalMinOn_qq2_iff_of_hasTriplePosDef hn isSymm_one.neg hA₁ hA₂ hPD_triple hSlater
        xStar).mp hglob
    have hpsd' : (-1 + (μ₁ • A₁ + μ₂ • A₂)).PosSemidef := by
      simpa only [add_assoc] using hpsd
    have hPD_comb : (μ₁ • A₁ + μ₂ • A₂).PosDef :=
      posDef_of_neg_one_add_posSemidef (Fintype.card_pos_iff.mp (by omega))
        ((hA₁.smul μ₁).add (hA₂.smul μ₂)) hpsd'
    rcases lt_or_eq_of_le hμ₂_nonneg with hμ₂_pos | hμ₂_zero
    · refine ⟨μ₁ / μ₂, PosDef.of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr ((hA₁.smul (μ₁ / μ₂)).add hA₂)) fun u hu ↦ ?_⟩
      have hpos := hPD_comb.dotProduct_mulVec_pos hu
      have heq : (μ₁ / μ₂) • A₁ + A₂ = μ₂⁻¹ • (μ₁ • A₁ + μ₂ • A₂) := by
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hμ₂_pos.ne', one_smul, div_eq_inv_mul]
      rw [heq, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hμ₂_pos) hpos
    · have hPD_A₁ : (μ₁ • A₁).PosDef := by
        rwa [← hμ₂_zero, zero_smul, add_zero] at hPD_comb
      obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_norm_sq_le_quadForm_of_posDef hPD_A₁
      let K : ℝ := ∑ i : n, ∑ j : n, |A₂ i j|
      have hK_nonneg : 0 ≤ K :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      let ε : ℝ := c / (K + 1)
      have hε_pos : 0 < ε := div_pos hc_pos (by linarith)
      have hPD_eps : (μ₁ • A₁ + ε • A₂).PosDef := by
        refine PosDef.of_dotProduct_mulVec_pos
          (isHermitian_iff_isSymm.mpr ((hA₁.smul μ₁).add (hA₂.smul ε))) fun u hu ↦ ?_
        let x : EuclideanSpace ℝ n := WithLp.toLp 2 u
        have hx_ne : x ≠ 0 := fun h0 ↦ hu (congr_arg WithLp.ofLp h0)
        have hxn_sq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
        have h1 : c * ‖x‖ ^ 2 ≤ quadForm (μ₁ • A₁) x := hc_le x
        have h2 : -K * ‖x‖ ^ 2 ≤ quadForm A₂ x := by
          have habs := abs_quadForm_le_sum_abs_mul_norm_sq A₂ x
          linarith [(abs_le.mp habs).1]
        have hcomb : 0 < quadForm (μ₁ • A₁ + ε • A₂) x := by
          rw [quadForm_add_matrix, quadForm_smul_matrix, quadForm_smul_matrix]
          have hεK : ε * K = c * K / (K + 1) := by dsimp [ε]; ring
          have hcoeff : 0 < c - ε * K := by
            rw [hεK, sub_pos, div_lt_iff₀ (by linarith)]
            nlinarith
          have hq1 : c * ‖x‖ ^ 2 ≤ μ₁ * quadForm A₁ x := by
            rwa [quadForm_smul_matrix] at h1
          nlinarith [mul_le_mul_of_nonneg_left h2 hε_pos.le]
        simpa [x, quadForm_apply] using hcomb
      refine ⟨μ₁ / ε, PosDef.of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr ((hA₁.smul (μ₁ / ε)).add hA₂)) fun u hu ↦ ?_⟩
      have hpos := hPD_eps.dotProduct_mulVec_pos hu
      have heq : (μ₁ / ε) • A₁ + A₂ = ε⁻¹ • (μ₁ • A₁ + ε • A₂) := by
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul, div_eq_inv_mul]
      rw [heq, smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hε_pos) hpos
  · have heq_set : qq2EqFeasibleSet A₁ A₂ = qq2FeasibleSet A₁ A₂ := by
      ext x
      simp only [mem_qq2EqFeasibleSet_iff, mem_qq2FeasibleSet_iff]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, le_antisymm h2 ?_⟩⟩
      by_contra! hlt
      exact hSlater ⟨x, h1, hlt⟩
    obtain ⟨hdiff_psd, μ₀, hPD₀⟩ := exists_posSemidef_sub_and_pencil_posDef_of_not_hasSlaterQQ2
      hA₁ hA₂ (heq_set ▸ hne) (heq_set ▸ hcomp.isBounded) hSlater
    let lam : ℝ := max 1 (μ₀ + 1)
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hlam_ge : μ₀ ≤ lam := le_trans (by linarith) (le_max_right _ _)
    have hPD_lam : (A₁ + lam • (A₂ - A₁)).PosDef := by
      refine PosDef.of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr (hA₁.add ((hA₂.sub hA₁).smul lam))) fun u hu ↦ ?_
      have hpos0 := hPD₀.dotProduct_mulVec_pos hu
      have hnn := hdiff_psd.dotProduct_mulVec_nonneg u
      have heq : A₁ + lam • (A₂ - A₁) = (A₁ + μ₀ • (A₂ - A₁)) + (lam - μ₀) • (A₂ - A₁) := by
        module
      rw [heq, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hsub_nn : 0 ≤ lam - μ₀ := sub_nonneg.mpr hlam_ge
      nlinarith [show 0 ≤ u ⬝ᵥ (A₂ - A₁) *ᵥ u by simpa only [star_trivial] using hnn]
    refine ⟨(1 - lam) / lam, PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr ((hA₁.smul ((1 - lam) / lam)).add hA₂)) fun u hu ↦ ?_⟩
    have hpos := hPD_lam.dotProduct_mulVec_pos hu
    have heq : ((1 - lam) / lam) • A₁ + A₂ = lam⁻¹ • (A₁ + lam • (A₂ - A₁)) := by
      ext i j; simp; field_simp [hlam_pos.ne']; ring
    rw [heq, smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (inv_pos.mpr hlam_pos) hpos

end Theorem28Compactness

/-! ### 4. Concrete `Fin 3` Compactness Witness -/

section CompactnessWitness

/-- Concrete `Fin 3` witness verifying both parts of Theorem 2.8 (`isCompact_qq2EqFeasibleSet_iff`
and `isCompact_qq2FeasibleSet_iff`): `A₁ = diag(1, 1, -1)` is indefinite and `A₂ = diag(0, 0, 1)`
is positive semidefinite (neither is positive definite), while
`(1 / 2) • A₁ + A₂ = diag(1/2, 1/2, 1/2)` is positive definite and both
`qq2EqFeasibleSet A₁ A₂` and `qq2FeasibleSet A₁ A₂` are nonempty and compact. -/
theorem exists_compact_qq2_witness_fin_three :
    let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
    let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 0, 1]
    A₁.IsSymm ∧ A₂.IsSymm ∧
      (∃ u : EuclideanSpace ℝ (Fin 3), quadForm A₁ u < 0) ∧
      (∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ quadForm A₂ v = 0) ∧
      (qq2EqFeasibleSet A₁ A₂).Nonempty ∧
      (qq2FeasibleSet A₁ A₂).Nonempty ∧
      IsCompact (qq2EqFeasibleSet A₁ A₂) ∧
      IsCompact (qq2FeasibleSet A₁ A₂) := by
  dsimp only
  let A₁ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
  let A₂ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 0, 1]
  let x₀ : EuclideanSpace ℝ (Fin 3) := !₂[Real.sqrt 2, 0, 1]
  have hA₁ : A₁.IsSymm := isSymm_diagonal _
  have hA₂ : A₂.IsSymm := isSymm_diagonal _
  have hneg : ∃ u : EuclideanSpace ℝ (Fin 3), quadForm A₁ u < 0 :=
    ⟨!₂[0, 0, 1], by simp [A₁, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]⟩
  have hzero : ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ quadForm A₂ v = 0 := by
    refine ⟨!₂[1, 0, 0], ?_, ?_⟩
    · intro h
      have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) h
      simp at h0
    · simp [A₂, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  have hx₀_q1 : quadForm A₁ x₀ = 1 := by
    simp only [A₁, x₀, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hsq2 : Real.sqrt 2 * (1 * Real.sqrt 2) = 2 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    linarith
  have hx₀_q2 : quadForm A₂ x₀ = 1 := by
    simp [A₂, x₀, quadForm_apply, dotProduct, mulVec_diagonal, Fin.sum_univ_three]
  have hne_eq : (qq2EqFeasibleSet A₁ A₂).Nonempty := ⟨x₀, hx₀_q1, hx₀_q2⟩
  have hne_ineq : (qq2FeasibleSet A₁ A₂).Nonempty := ⟨x₀, hx₀_q1, hx₀_q2.le⟩
  have hPD : ((1 / 2 : ℝ) • A₁ + A₂).PosDef := by
    have hdiag : (1 / 2 : ℝ) • A₁ + A₂ = diagonal ![1 / 2, 1 / 2, 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₁, A₂]; norm_num
    rw [hdiag, posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hcomp_eq : IsCompact (qq2EqFeasibleSet A₁ A₂) :=
    (isCompact_qq2EqFeasibleSet_iff (by norm_num) hA₁ hA₂ hne_eq).mpr ⟨1 / 2, 1, by simpa using hPD⟩
  have hcomp_ineq : IsCompact (qq2FeasibleSet A₁ A₂) :=
    (isCompact_qq2FeasibleSet_iff (by norm_num) hA₁ hA₂ hne_ineq).mpr ⟨1 / 2, hPD⟩
  exact ⟨hA₁, hA₂, hneg, hzero, hne_eq, hne_ineq, hcomp_eq, hcomp_ineq⟩

end CompactnessWitness

end Papers.arxiv_2107_05816
