module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Prescribing discrete
   Gaussian curvature on polyhedral surfaces", arXiv:2110.12326v1,
   https://arxiv.org/abs/2110.12326v1. Original paper copyright (c) 2021 Xu Xu, Chao Zheng,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Discrete.DiscreteConformal.DiscreteUniformizationCorollaries

/-!
# Combinatorial α-Curvature, BPS Surface Energy, Note 1, and Variational Constraint Sets

This module formalizes Sections 1–2 and the variational constraint sets of Section 3
(eqs. (15)–(17)) of Xu Xu and Chao Zheng, *Prescribing discrete Gaussian curvature on polyhedral
surfaces* (`arXiv:2110.12326v1`): Euclidean discrete uniformization up to scaling and marked
isometry, combinatorial $\alpha$-curvature and its scaling/Gauss–Bonnet/Kazdan–Warner sign
properties, the Bobenko–Pinkall–Springborn surface energy $\mathbb{E}_{\mathcal{T}}$ and its
constant difference with Luo's $\mathbb{F}_{\mathcal{T}}$, the Note 1 non-compactness refutation
and Penner-cone repair of Theorem 2.4, and the exact inequality-constraint sets
$\mathcal{A}, \mathcal{B}, \mathcal{C}$ with `[Nontrivial]` polyhedral surface witnesses.

## Main declarations

- `Papers.arxiv_2110_12326.exists_isDiscreteConformal_prescribed_gaussianCurvature`
- `Papers.arxiv_2110_12326.alphaCurvature`,
  `Papers.arxiv_2110_12326.alphaCurvature_def`,
  `Papers.arxiv_2110_12326.alphaCurvature_apply`,
  `Papers.arxiv_2110_12326.alphaCurvature_eq_iff`,
  `Papers.arxiv_2110_12326.alphaCurvature_eq_of_isMarkedIsometric`
- `Papers.arxiv_2110_12326.alphaCurvature_zero`,
  `Papers.arxiv_2110_12326.alphaCurvature_scale`,
  `Papers.arxiv_2110_12326.alphaCurvature_add_log`,
  `Papers.arxiv_2110_12326.alphaCurvature_scale_add_log`,
  `Papers.arxiv_2110_12326.alphaCurvature_one_add_log`
- `Papers.arxiv_2110_12326.sum_alphaCurvature_mul_exp`,
  `Papers.arxiv_2110_12326.sum_prescribed_alphaCurvature_mul_exp`,
  `Papers.arxiv_2110_12326.sum_prescribed_alphaCurvature_mul_exp_of_isDiscreteConformal`,
  `Papers.arxiv_2110_12326.kazdanWarner_sign_pos_of_eulerChar_pos`,
  `Papers.arxiv_2110_12326.kazdanWarner_sign_change_of_eulerChar_zero`,
  `Papers.arxiv_2110_12326.kazdanWarner_sign_neg_of_eulerChar_neg`
- `Papers.arxiv_2110_12326.bpsVertexScalingBlock_eq_of_sameCycle`,
  `Papers.arxiv_2110_12326.bpsFaceEnergy`,
  `Papers.arxiv_2110_12326.bpsSurfaceEnergy`,
  `Papers.arxiv_2110_12326.bpsSurfaceEnergy_sub_luoSurfaceEnergy_eq_const`,
  `Papers.arxiv_2110_12326.hasFDerivAt_bpsSurfaceEnergy`,
  `Papers.arxiv_2110_12326.bpsSurfaceEnergy_add_const`
- `Papers.arxiv_2110_12326.erratum_glsw_cell_not_compact_polytope`,
  `Papers.arxiv_2110_12326.isPennerPolyhedralCone_not_compact_polytope`,
  `Papers.arxiv_2110_12326.isPennerPolyhedralCone_univ_fin2_not_compact_polytope`,
  `Papers.arxiv_2110_12326.glsw_cell_not_compact_polytope_of_surface`,
  `Papers.arxiv_2110_12326.tetra_glsw_cell_not_compact_polytope_counterexample`
- `Papers.arxiv_2110_12326.constraintSetA`, `Papers.arxiv_2110_12326.constraintSetB`,
  `Papers.arxiv_2110_12326.constraintSetC`,
  `Papers.arxiv_2110_12326.eulerChar_neg_of_mem_constraintSetA`,
  `Papers.arxiv_2110_12326.eulerChar_pos_of_mem_constraintSetB`,
  `Papers.arxiv_2110_12326.eulerChar_neg_of_mem_constraintSetC`,
  `Papers.arxiv_2110_12326.nonempty_of_mem_constraintSetA`,
  `Papers.arxiv_2110_12326.nonempty_of_mem_constraintSetB`,
  `Papers.arxiv_2110_12326.nonempty_of_mem_constraintSetC`
- `Papers.arxiv_2110_12326.tetra_alphaCurvature_and_constraintSetB_witness`,
  `Papers.arxiv_2110_12326.genusTwo_constraintSetA_and_constraintSetC_witness`

## Source correspondence

- Source file: `main.tex`
- Defs. 1.2–1.3:
  `DiscreteConformal.IsDelaunayVertexStep`, `DiscreteConformal.IsDiscreteConformal`
- Thm. 1.4:
  `Papers.arxiv_2110_12326.exists_isDiscreteConformal_prescribed_gaussianCurvature`
- Def. 1.5, Rem. 1, inline $\alpha$-Gauss–Bonnet (line 245), eq. (3),
  and Kazdan–Warner `(a)`–`(c)`:
  `Papers.arxiv_2110_12326.alphaCurvature`,
  `Papers.arxiv_2110_12326.alphaCurvature_add_log`,
  `Papers.arxiv_2110_12326.sum_alphaCurvature_mul_exp`,
  `Papers.arxiv_2110_12326.sum_prescribed_alphaCurvature_mul_exp`,
  `Papers.arxiv_2110_12326.kazdanWarner_sign_pos_of_eulerChar_pos`,
  `Papers.arxiv_2110_12326.kazdanWarner_sign_change_of_eulerChar_zero`,
  `Papers.arxiv_2110_12326.kazdanWarner_sign_neg_of_eulerChar_neg`
- Lem. 2.1, Prop. 2.2 (lines 431–450), eq. (8), and Rem. 3 (lines 515–540):
  `DiscreteConformal.simplyConnectedSpace_vertexScalingAdmissible`,
  `DiscreteConformal.luoTriangleEnergy_eq_neg_integral_along_path`,
  `Papers.arxiv_2110_12326.bpsFaceEnergy`,
  `Papers.arxiv_2110_12326.bpsSurfaceEnergy`,
  `Papers.arxiv_2110_12326.bpsSurfaceEnergy_sub_luoSurfaceEnergy_eq_const`,
  `Papers.arxiv_2110_12326.hasFDerivAt_bpsSurfaceEnergy`
- Thms. 2.3–2.5, Rem. 5, and eq. (14):
  `PaperLib.DiscreteConformal.glsw_discrete_uniformization`,
  `Papers.arxiv_2110_12326.erratum_glsw_cell_not_compact_polytope`,
  `Papers.arxiv_2110_12326.isPennerPolyhedralCone_not_compact_polytope`,
  `Papers.arxiv_2110_12326.isPennerPolyhedralCone_univ_fin2_not_compact_polytope`,
  `Papers.arxiv_2110_12326.glsw_cell_not_compact_polytope_of_surface`,
  `Papers.arxiv_2110_12326.tetra_glsw_cell_not_compact_polytope_counterexample`
- Eqs. (15)–(17): `Papers.arxiv_2110_12326.constraintSetA`,
  `Papers.arxiv_2110_12326.constraintSetB`, `Papers.arxiv_2110_12326.constraintSetC`

## Formalization notes

1. **Theorem 2.4 (line 594)**: `main.tex` states each Delaunay
   cell $\mathcal{A}_{\mathcal{T}_i}$ is *"real analytically diffeomorphic to a closed convex
   polytope in $\mathbb{R}^V$"*. Under standard convex-geometry terminology where a polytope is
   compact, this is false: every nonempty cell is shift-invariant ($u \mapsto u + c\mathbf{1}$),
   hence non-compact and not homeomorphic to any compact $P \subseteq \mathbb{R}^V$
   (`Papers.arxiv_2110_12326.glsw_cell_not_compact_polytope_of_surface`,
   `Papers.arxiv_2110_12326.tetra_glsw_cell_not_compact_polytope_counterexample`,
   `Papers.arxiv_2110_12326.isPennerPolyhedralCone_univ_fin2_not_compact_polytope`); in Penner
   coordinates $z_v = e^{-u_v}$ it is a closed polyhedral cone
   (`DiscreteConformal.IsPennerPolyhedralCone`,
   `Papers.arxiv_2110_12326.isPennerPolyhedralCone_not_compact_polytope`).
2. **Section 2, Remark 3 (lines 519, 529)**: `main.tex` writes
   $h(u_i, u_j, u_j)$ for $h(u_i, u_j, u_k)$ (`DiscreteConformal.bpsVertexScalingBlock`).
-/

public section
noncomputable section

open DiscreteConformal PaperLib.DiscreteConformal Filter HyperbolicSurface Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2110_12326

/-! ### Part 1: Section 1 — Uniformization, Combinatorial α-Curvature, and Kazdan–Warner Signs -/

/-- On a compact, Hausdorff, connected marked surface `(S, embed)` of finite CW type with a
polyhedral metric `g` admitting a geodesic triangulation, every target curvature
`Kbar : V → (-∞, 2π)` satisfying the discrete Gauss–Bonnet identity `∑ v, Kbar v = 2π χ(S)` is
realized by a polyhedral metric `g'` discrete conformal to `g`, uniquely up to positive scaling and
marked isometry. -/
theorem exists_isDiscreteConformal_prescribed_gaussianCurvature
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    {Kbar : V → ℝ} (hK_lt : ∀ v : V, Kbar v < 2 * Real.pi)
    (hGB : ∑ v : V, Kbar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ)) :
    (∃ g' : PolyhedralMetric S embed,
      IsDiscreteConformal g g' ∧ g'.vertexCurvature = Kbar) ∧
    (∀ g₁ g₂ : PolyhedralMetric S embed,
      IsDiscreteConformal g g₁ → IsDiscreteConformal g g₂ →
      g₁.vertexCurvature = Kbar → g₂.vertexCurvature = Kbar →
      ∃ (c : ℝ) (hc : 0 < c), IsMarkedIsometric g₂ (g₁.scale c hc)) := by
  obtain ⟨metricAt, energy, k, cell, refPt, cellTri, _, hdc, hparam, hscale, _, hcover, _, _,
    hcone, _, hcell, _, _, _, _, _, hfderiv, hshift, huniq⟩ :=
    glsw_discrete_uniformization_variational g htri
  refine ⟨?_, fun g₁ g₂ hc₁ hc₂ hK₁ hK₂ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := exists_vertexCurvature_eq_of_kourimska cellTri hcover hcone
      (fun j _ hw ↦ ⟨(hcell j hw).1, (hcell j hw).2.1, (hcell j hw).2.2.2⟩)
      hfderiv hshift Kbar hK_lt hGB
    exact ⟨metricAt u, (hdc u).1, hu⟩
  · obtain ⟨u₁, hiso₁, -⟩ := hparam g₁ hc₁
    obtain ⟨u₂, hiso₂, -⟩ := hparam g₂ hc₂
    have hcurv : (metricAt u₁).vertexCurvature = (metricAt u₂).vertexCurvature := by
      ext v
      rw [← hiso₁.vertexCurvature_eq v, ← hiso₂.vertexCurvature_eq v, hK₁, hK₂]
    obtain ⟨c, rfl⟩ := huniq u₁ u₂ hcurv
    exact ⟨Real.exp c, Real.exp_pos c,
      (hiso₂.trans (hscale u₁ c)).trans (IsMarkedIsometric.scale hiso₁.symm (Real.exp_pos c))⟩

section AlphaCurvature

variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}

/-- Combinatorial $\alpha$-curvature $R_{\alpha, v}(g, u) := K_v(g) / e^{\alpha u_v}$ of a marked
polyhedral metric `g` with discrete conformal factor `u : V → ℝ`. -/
def alphaCurvature
    (g : PolyhedralMetric S embed) (α : ℝ) (u : V → ℝ) (v : V) : ℝ :=
  g.vertexCurvature v / Real.exp (α * u v)

/-- Function-level definitional unfolding of `alphaCurvature`. -/
theorem alphaCurvature_def (g : PolyhedralMetric S embed) (α : ℝ) (u : V → ℝ) :
    alphaCurvature g α u = fun v ↦ g.vertexCurvature v / Real.exp (α * u v) := by rfl

/-- Pointwise evaluation of `alphaCurvature`. -/
@[simp, grind =]
theorem alphaCurvature_apply
    (g : PolyhedralMetric S embed) (α : ℝ) (u : V → ℝ) (v : V) :
    alphaCurvature g α u v = g.vertexCurvature v / Real.exp (α * u v) := by rfl

/-- Prescribing `alphaCurvature g α u = Rbar` is equivalent to
`∀ v, g.vertexCurvature v = Rbar v * Real.exp (α * u v)`. -/
theorem alphaCurvature_eq_iff
    (g : PolyhedralMetric S embed) (α : ℝ) (u Rbar : V → ℝ) :
    alphaCurvature g α u = Rbar ↔
      ∀ v : V, g.vertexCurvature v = Rbar v * Real.exp (α * u v) := by
  rw [funext_iff]
  exact forall_congr' fun v ↦ by
    rw [alphaCurvature_apply, div_eq_iff (Real.exp_pos (α * u v)).ne']

/-- Marked-isometric polyhedral metrics have identical combinatorial $\alpha$-curvatures. -/
theorem alphaCurvature_eq_of_isMarkedIsometric {g₁ g₂ : PolyhedralMetric S embed}
    (h : IsMarkedIsometric g₁ g₂) (α : ℝ) (u : V → ℝ) :
    alphaCurvature g₁ α u = alphaCurvature g₂ α u := by
  ext v; simp [h.vertexCurvature_eq v]

/-- At exponent `α = 0`, `alphaCurvature g 0 u` reduces to classical discrete Gaussian curvature
`g.vertexCurvature`. -/
@[simp, grind =]
theorem alphaCurvature_zero (g : PolyhedralMetric S embed) (u : V → ℝ) :
    alphaCurvature g 0 u = g.vertexCurvature := by ext v; simp

/-- Positive metric rescaling `g.scale c hc` leaves `alphaCurvature` at fixed `u` unchanged. -/
@[simp, grind =]
theorem alphaCurvature_scale
    (g : PolyhedralMetric S embed) (c : ℝ) (hc : 0 < c) (α : ℝ) (u : V → ℝ) :
    alphaCurvature (g.scale c hc) α u = alphaCurvature g α u := by ext v; simp

/-- Under a uniform logarithmic shift $u_v \mapsto u_v + \log \lambda$ (`0 < lam`), combinatorial
$\alpha$-curvature scales homogeneously by $\lambda^{-\alpha}$. -/
theorem alphaCurvature_add_log (g : PolyhedralMetric S embed) (α : ℝ)
    (u : V → ℝ) {lam : ℝ} (hlam : 0 < lam) (v : V) :
    alphaCurvature g α (fun w ↦ u w + Real.log lam) v = lam ^ (-α) * alphaCurvature g α u v := by
  rw [alphaCurvature_apply, alphaCurvature_apply, mul_add,
    Real.exp_add, Real.rpow_def_of_pos hlam, mul_neg, mul_comm (Real.log lam) α, Real.exp_neg,
    div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Combined rescaling `g.scale c hc` and shift `u + log lam` scales `alphaCurvature` by
`lam ^ (-α)`. -/
theorem alphaCurvature_scale_add_log (g : PolyhedralMetric S embed) {c : ℝ}
    (hc : 0 < c) (α : ℝ) (u : V → ℝ) {lam : ℝ} (hlam : 0 < lam) (v : V) :
    alphaCurvature (g.scale c hc) α (fun w ↦ u w + Real.log lam) v =
      lam ^ (-α) * alphaCurvature g α u v := by
  rw [alphaCurvature_scale, alphaCurvature_add_log g α u hlam v]

/-- At exponent `α = 1`, `alphaCurvature g 1 (u + log lam) v = lam⁻¹ * alphaCurvature g 1 u v`,
matching smooth Gaussian curvature scaling $K_{\lambda g} = \lambda^{-1} K_g$. -/
theorem alphaCurvature_one_add_log (g : PolyhedralMetric S embed) (u : V → ℝ)
    {lam : ℝ} (hlam : 0 < lam) (v : V) :
    alphaCurvature g 1 (fun w ↦ u w + Real.log lam) v = lam⁻¹ * alphaCurvature g 1 u v := by
  rw [alphaCurvature_add_log g 1 u hlam v, Real.rpow_neg_one]

/-- Discrete Gauss–Bonnet identity for combinatorial $\alpha$-curvature:
$\sum_{i \in V} R_{\alpha, i}(g', u)\, e^{\alpha u_i} = 2\pi \chi(S)$. -/
theorem sum_alphaCurvature_mul_exp [TauCeti.FiniteCWType S] [Fintype V]
    (g' : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g'))
    (α : ℝ) (u : V → ℝ) :
    ∑ i : V, alphaCurvature g' α u i * Real.exp (α * u i) =
      2 * Real.pi * (TauCeti.eulerChar S : ℝ) := by
  obtain ⟨T⟩ := htri
  have hterm : ∀ i : V, alphaCurvature g' α u i * Real.exp (α * u i) = g'.vertexCurvature i :=
    fun i ↦ by rw [alphaCurvature_apply, div_mul_cancel₀ _ (Real.exp_pos _).ne']
  simp_rw [hterm]
  exact T.sum_vertexCurvature_eq_two_pi_mul_eulerChar

/-- Necessary Gauss–Bonnet constraint $\sum_{i \in V} \overline{R}_i e^{\alpha u_i} = 2\pi \chi(S)$
for prescribed combinatorial $\alpha$-curvature `Rbar` on a triangulated polyhedral metric `g'`. -/
theorem sum_prescribed_alphaCurvature_mul_exp [TauCeti.FiniteCWType S] [Fintype V]
    {g' : PolyhedralMetric S embed} (htri : Nonempty (GeodesicTriangulation g'))
    {α : ℝ} {u Rbar : V → ℝ} (hR : alphaCurvature g' α u = Rbar) :
    ∑ i : V, Rbar i * Real.exp (α * u i) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := by
  rw [← hR]; exact sum_alphaCurvature_mul_exp g' htri α u

/-- Necessary Gauss–Bonnet constraint $\sum_{i \in V} \overline{R}_i e^{\alpha u_i} = 2\pi \chi(S)$
for prescribed combinatorial $\alpha$-curvature across a discrete conformal class
`IsDiscreteConformal g g'`. -/
theorem sum_prescribed_alphaCurvature_mul_exp_of_isDiscreteConformal [TauCeti.FiniteCWType S]
    [Fintype V] {g g' : PolyhedralMetric S embed} (htri : Nonempty (GeodesicTriangulation g))
    (hdc : IsDiscreteConformal g g') {α : ℝ} {u Rbar : V → ℝ}
    (hR : alphaCurvature g' α u = Rbar) :
    ∑ i : V, Rbar i * Real.exp (α * u i) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) :=
  sum_prescribed_alphaCurvature_mul_exp (hdc.nonempty_geodesicTriangulation_iff.mp htri) hR

/-- Discrete Kazdan–Warner necessary sign condition for positive Euler characteristic: when
`0 < χ(S)`, any `Rbar` satisfying $\sum_i \overline{R}_i e^{\alpha u_i} = 2\pi \chi(S)$ is strictly
positive at some vertex. -/
theorem kazdanWarner_sign_pos_of_eulerChar_pos [TauCeti.FiniteCWType S] [Fintype V]
    {α : ℝ} {u Rbar : V → ℝ}
    (hGB : ∑ i : V, Rbar i * Real.exp (α * u i) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ))
    (hχ : 0 < TauCeti.eulerChar S) : ∃ i : V, 0 < Rbar i := by
  by_contra! hle
  have hsum_le : ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle i) (Real.exp_pos _).le
  linarith [mul_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (Int.cast_pos.mpr hχ)]

/-- Discrete Kazdan–Warner necessary sign condition for zero Euler characteristic: when `χ(S) = 0`,
any `Rbar` satisfying $\sum_i \overline{R}_i e^{\alpha u_i} = 2\pi \chi(S)$ either vanishes
identically or changes sign. -/
theorem kazdanWarner_sign_change_of_eulerChar_zero [TauCeti.FiniteCWType S] [Fintype V]
    {α : ℝ} {u Rbar : V → ℝ}
    (hGB : ∑ i : V, Rbar i * Real.exp (α * u i) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ))
    (hχ : TauCeti.eulerChar S = 0) :
    (∀ i : V, Rbar i = 0) ∨ ((∃ i : V, 0 < Rbar i) ∧ (∃ j : V, Rbar j < 0)) := by
  have hsum0 : ∑ i : V, Rbar i * Real.exp (α * u i) = 0 := by simpa [hχ] using hGB
  by_cases hall : ∀ i : V, Rbar i = 0
  · exact Or.inl hall
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    refine Or.inr ⟨?_, ?_⟩
    · by_contra! hle
      have hneg_zero : ∑ i : V, -(Rbar i * Real.exp (α * u i)) = 0 := by
        rw [Finset.sum_neg_distrib, hsum0, neg_zero]
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hle i) (Real.exp_pos _).le)).mp hneg_zero
        i₀ (Finset.mem_univ i₀)
      exact hi₀ ((mul_eq_zero.mp (neg_eq_zero.mp hz)).resolve_right (Real.exp_pos _).ne')
    · by_contra! hge
      have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hge i) (Real.exp_pos _).le).mp hsum0 i₀ (Finset.mem_univ i₀)
      exact hi₀ ((mul_eq_zero.mp hz).resolve_right (Real.exp_pos _).ne')

/-- Discrete Kazdan–Warner necessary sign condition for negative Euler characteristic: when
`χ(S) < 0`, any `Rbar` satisfying $\sum_i \overline{R}_i e^{\alpha u_i} = 2\pi \chi(S)$ is strictly
negative at some vertex. -/
theorem kazdanWarner_sign_neg_of_eulerChar_neg [TauCeti.FiniteCWType S] [Fintype V]
    {α : ℝ} {u Rbar : V → ℝ}
    (hGB : ∑ i : V, Rbar i * Real.exp (α * u i) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ))
    (hχ : TauCeti.eulerChar S < 0) : ∃ i : V, Rbar i < 0 := by
  by_contra! hge
  have hsum_ge : 0 ≤ ∑ i : V, Rbar i * Real.exp (α * u i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hge i) (Real.exp_pos _).le
  linarith [mul_neg_of_pos_of_neg (by positivity : (0 : ℝ) < 2 * Real.pi)
    (Int.cast_lt_zero.mpr hχ)]

end AlphaCurvature

/-! ### Part 2: Section 2 — BPS Surface Energy $\mathbb{E}_{\mathcal{T}}$ and Note 1 -/

private lemma bpsVertexScalingBlock_comp_addRight_one (l u : Fin 3 → ℝ) :
    bpsVertexScalingBlock (l ∘ Equiv.addRight 1) (u ∘ Equiv.addRight 1) =
      bpsVertexScalingBlock l u :=
  bpsVertexScalingBlock_comp_perm l u (Equiv.addRight 1)

private lemma invariant_of_sameCycle_bps {α D : Type*} {σ : Equiv.Perm D} {H : D → α}
    (hσ : ∀ d : D, H (σ d) = H d) {x y : D} (hxy : Equiv.Perm.SameCycle σ x y) :
    H x = H y := by
  obtain ⟨k, rfl⟩ := hxy
  have hnat : ∀ n : ℕ, ∀ d : D, H ((σ ^ n) d) = H d := fun n ↦ by
    induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
  cases k with
  | ofNat n => exact (hnat n x).symm
  | negSucc n =>
    have h1 := hnat (n + 1) ((σ ^ Int.negSucc n) x)
    rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add] at h1
    simpa [Int.negSucc_eq] using h1

section BPSEnergy

variable {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
  {g : PolyhedralMetric S embed}

private lemma dartBpsBlock_facePerm (T : GeodesicTriangulation g) (u : V → ℝ) (d : T.G.D) :
    bpsVertexScalingBlock (T.edgeLen ∘ triOppEdge T.G (T.G.facePerm d))
        (u ∘ T.vertEquiv ∘ triCornerVert T.G (T.G.facePerm d)) =
      bpsVertexScalingBlock (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) := by
  have h1 := T.triOppEdge_comp_shift d 1
  have h2 := T.triCornerVert_comp_shift u d 1
  rw [← triFaceDart_one T.G d, h1, h2]
  exact bpsVertexScalingBlock_comp_addRight_one _ _

/-- Along any `T.G.facePerm`-orbit (face of `T.G`), `bpsVertexScalingBlock` takes the same value at
all three corner darts. -/
theorem bpsVertexScalingBlock_eq_of_sameCycle (T : GeodesicTriangulation g) (u : V → ℝ)
    {x y : T.G.D} (hxy : Equiv.Perm.SameCycle T.G.facePerm x y) :
    bpsVertexScalingBlock (T.edgeLen ∘ triOppEdge T.G x)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G x) =
      bpsVertexScalingBlock (T.edgeLen ∘ triOppEdge T.G y)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G y) :=
  invariant_of_sameCycle_bps
    (H := fun d : T.G.D ↦ bpsVertexScalingBlock (T.edgeLen ∘ triOppEdge T.G d)
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d))
    (dartBpsBlock_facePerm T u) hxy

/-- Single-face Bobenko–Pinkall–Springborn vertex-scaling building block $h_f(u|_f)$ on a face
`f : T.G.Face`, well-defined by cyclic `facePerm`-invariance of `bpsVertexScalingBlock`. -/
def bpsFaceEnergy (T : GeodesicTriangulation g) (f : T.G.Face) (u : V → ℝ) : ℝ :=
  Quotient.liftOn f
    (fun d : T.G.D ↦ bpsVertexScalingBlock (T.edgeLen ∘ triOppEdge T.G d)
      (u ∘ T.vertEquiv ∘ triCornerVert T.G d))
    fun _ _ hxy ↦ bpsVertexScalingBlock_eq_of_sameCycle T u hxy

/-- Definitional unfolding of `bpsFaceEnergy`. -/
theorem bpsFaceEnergy_def (T : GeodesicTriangulation g) (f : T.G.Face) (u : V → ℝ) :
    bpsFaceEnergy T f u =
      Quotient.liftOn f
        (fun d : T.G.D ↦ bpsVertexScalingBlock (T.edgeLen ∘ triOppEdge T.G d)
          (u ∘ T.vertEquiv ∘ triCornerVert T.G d))
        (fun _ _ hxy ↦ bpsVertexScalingBlock_eq_of_sameCycle T u hxy) := by rfl

/-- Evaluation of `bpsFaceEnergy` on the face `T.G.faceOf d` of a dart `d`. -/
@[simp, grind =]
theorem bpsFaceEnergy_faceOf (T : GeodesicTriangulation g) (d : T.G.D) (u : V → ℝ) :
    bpsFaceEnergy T (T.G.faceOf d) u =
      bpsVertexScalingBlock (T.edgeLen ∘ triOppEdge T.G d)
        (u ∘ T.vertEquiv ∘ triCornerVert T.G d) := by
  unfold bpsFaceEnergy; rw [T.G.faceOf_def]; rfl

/-- On `T.IsAdmissible u`, `bpsFaceEnergy T f u` differs from Luo's `T.faceEnergy f u` by the
`u`-independent background constant `bpsFaceEnergy T f 0`. -/
theorem bpsFaceEnergy_sub_faceEnergy (T : GeodesicTriangulation g) (f : T.G.Face)
    {u : V → ℝ} (hu : T.IsAdmissible u) :
    bpsFaceEnergy T f u - T.faceEnergy f u = bpsFaceEnergy T f 0 := by
  obtain ⟨d, rfl⟩ := T.G.faceOf_surjective f
  rw [bpsFaceEnergy_faceOf, T.faceEnergy_faceOf, bpsFaceEnergy_faceOf,
    bpsVertexScalingBlock_sub_luoTriangleEnergy (hu.apply d)]
  have h0 := bpsVertexScalingBlock_sub_luoTriangleEnergy (T.isAdmissible_zero.apply d)
  have hz : (0 : V → ℝ) ∘ T.vertEquiv ∘ triCornerVert T.G d = 0 := rfl
  rw [hz, luoTriangleEnergy_zero, sub_zero] at h0; exact h0.symm

/-- Bobenko–Pinkall–Springborn surface energy
$\mathbb{E}_{\mathcal{T}}(u) := \sum_{f \in F_{\mathcal{T}}} h_f(u|_f) +
2\pi \sum_{v \in V} u_v$. -/
def bpsSurfaceEnergy [Fintype V] (T : GeodesicTriangulation g) (u : V → ℝ) : ℝ :=
  (∑ f : T.G.Face, bpsFaceEnergy T f u) + 2 * Real.pi * ∑ v : V, u v

/-- Definitional unfolding of `bpsSurfaceEnergy`. -/
theorem bpsSurfaceEnergy_def [Fintype V] (T : GeodesicTriangulation g) (u : V → ℝ) :
    bpsSurfaceEnergy T u =
      (∑ f : T.G.Face, bpsFaceEnergy T f u) + 2 * Real.pi * ∑ v : V, u v := by rfl

/-- At `u = 0`, `bpsSurfaceEnergy T 0` equals `∑ f : T.G.Face, bpsFaceEnergy T f 0`. -/
@[simp, grind =]
theorem bpsSurfaceEnergy_zero [Fintype V] (T : GeodesicTriangulation g) :
    bpsSurfaceEnergy T 0 = ∑ f : T.G.Face, bpsFaceEnergy T f 0 := by simp [bpsSurfaceEnergy_def]

/-- On `T.IsAdmissible u`, `bpsSurfaceEnergy T u` and `T.luoSurfaceEnergy u` differ by the
`u`-independent additive constant `bpsSurfaceEnergy T 0`. -/
theorem bpsSurfaceEnergy_sub_luoSurfaceEnergy_eq_const [Fintype V] (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) :
    bpsSurfaceEnergy T u - T.luoSurfaceEnergy u = bpsSurfaceEnergy T 0 := by
  rw [bpsSurfaceEnergy_def, T.luoSurfaceEnergy_def, bpsSurfaceEnergy_zero]
  have hsub : (∑ f : T.G.Face, bpsFaceEnergy T f u) - ∑ f : T.G.Face, T.faceEnergy f u =
      ∑ f : T.G.Face, bpsFaceEnergy T f 0 := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun f _ ↦ bpsFaceEnergy_sub_faceEnergy T f hu
  linarith

/-- First variation of `bpsSurfaceEnergy T` on `T.IsAdmissible u`: the Fréchet derivative of
`bpsSurfaceEnergy T` at `u` has coordinate gradient `T.scaledCurvature u`. -/
theorem hasFDerivAt_bpsSurfaceEnergy [Fintype V] (T : GeodesicTriangulation g)
    {u : V → ℝ} (hu : T.IsAdmissible u) :
    HasFDerivAt (bpsSurfaceEnergy T)
      (∑ v : V, T.scaledCurvature u v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u := by
  have hev : bpsSurfaceEnergy T =ᶠ[𝓝 u] fun w ↦ T.luoSurfaceEnergy w + bpsSurfaceEnergy T 0 := by
    filter_upwards [T.isOpen_admissibleSet.mem_nhds (T.mem_admissibleSet_iff.mpr hu)] with w hw
    linarith [bpsSurfaceEnergy_sub_luoSurfaceEnergy_eq_const T (T.mem_admissibleSet_iff.mp hw)]
  exact ((T.hasFDerivAt_luoSurfaceEnergy hu).add_const
    (bpsSurfaceEnergy T 0)).congr_of_eventuallyEq hev

/-- Uniform shift identity $\mathbb{E}_{\mathcal{T}}(u + t\mathbf{1}) = \mathbb{E}_{\mathcal{T}}(u)
+ 2\pi \chi(S)\, t$ on `T.IsAdmissible u`. -/
theorem bpsSurfaceEnergy_add_const [Fintype V] [TauCeti.FiniteCWType S]
    (T : GeodesicTriangulation g) {u : V → ℝ} (hu : T.IsAdmissible u) (t : ℝ) :
    bpsSurfaceEnergy T (fun v ↦ u v + t) =
      bpsSurfaceEnergy T u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * t := by
  linarith [bpsSurfaceEnergy_sub_luoSurfaceEnergy_eq_const T hu,
    bpsSurfaceEnergy_sub_luoSurfaceEnergy_eq_const T (T.isAdmissible_add_const hu t),
    T.luoSurfaceEnergy_add_const hu t]

end BPSEnergy

/-- Every nonempty subset `A ⊆ (V → ℝ)` (`[Nonempty V]`) invariant under uniform additive shifts
`u ↦ fun v ↦ u v + c` is non-compact and admits no homeomorphism (hence no real-analytic
diffeomorphism) to any compact subset `P ⊆ (V → ℝ)` (in particular, to any compact convex polytope
in `ℝ^V`). -/
theorem erratum_glsw_cell_not_compact_polytope {V : Type*} [Nonempty V] {A : Set (V → ℝ)}
    (hne : A.Nonempty) (hshift : ∀ u ∈ A, ∀ c : ℝ, (fun v ↦ u v + c) ∈ A) :
    ¬ IsCompact A ∧ ∀ (P : Set (V → ℝ)), IsCompact P → IsEmpty (A ≃ₜ P) := by
  refine ⟨not_isCompact_of_nonempty_add_const hne hshift, fun P hP ↦ ?_⟩
  let _ : CompactSpace P := isCompact_iff_compactSpace.mp hP
  exact isEmpty_homeomorph_compact_of_nonempty_add_const hne hshift P

/-- On a finite nonempty vertex set `V`, every nonempty Penner polyhedral cone
`IsPennerPolyhedralCone A` is closed and path-connected, yet non-compact and not homeomorphic to
any compact subset `P ⊆ (V → ℝ)`. -/
theorem isPennerPolyhedralCone_not_compact_polytope {V : Type*} [Finite V] [Nonempty V]
    {A : Set (V → ℝ)} (hA : IsPennerPolyhedralCone A) (hne : A.Nonempty) :
    IsClosed A ∧ IsPathConnected A ∧ ¬ IsCompact A ∧
      ∀ (P : Set (V → ℝ)), IsCompact P → IsEmpty (A ≃ₜ P) := by
  have herr := erratum_glsw_cell_not_compact_polytope hne fun _ hu c ↦ hA.add_const_mem hu c
  exact ⟨hA.isClosed, hA.isPathConnected hne, herr.1, herr.2⟩

/-- Standard Lean axioms `[Nontrivial (Fin 2)]` Penner polyhedral cone counterexample: `Set.univ` on
`Fin 2 → ℝ` is a closed, path-connected Penner polyhedral cone that is non-compact and admits no
homeomorphism to any compact subset `P ⊆ (Fin 2 → ℝ)`. -/
theorem isPennerPolyhedralCone_univ_fin2_not_compact_polytope :
    IsPennerPolyhedralCone (Set.univ : Set (Fin 2 → ℝ)) ∧
      IsClosed (Set.univ : Set (Fin 2 → ℝ)) ∧
      IsPathConnected (Set.univ : Set (Fin 2 → ℝ)) ∧
      ¬ IsCompact (Set.univ : Set (Fin 2 → ℝ)) ∧
      ∀ (P : Set (Fin 2 → ℝ)), IsCompact P →
        IsEmpty ((Set.univ : Set (Fin 2 → ℝ)) ≃ₜ P) := by
  have herr := isPennerPolyhedralCone_not_compact_polytope isPennerPolyhedralCone_univ
    Set.univ_nonempty
  exact ⟨isPennerPolyhedralCone_univ, herr.1, herr.2.1, herr.2.2.1, herr.2.2.2⟩

/-- On any triangulable compact, Hausdorff, connected marked polyhedral surface `(S, embed, g)` of
finite CW type (`[Nonempty V]`), the Gu–Luo–Sun–Wu discrete conformal parameterization `metricAt`
and its finite Delaunay cell decomposition `(cell, refPt, cellTri)` cover `V → ℝ` by `k > 0`
closed, path-connected Penner polyhedral cones with nonempty interior (each tied to its reference
orientation-compatible Delaunay triangulation `cellTri j`), none of which is compact or
homeomorphic to any compact subset `P ⊆ (V → ℝ)`. -/
theorem glsw_cell_not_compact_polytope_of_surface
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
    [TauCeti.FiniteCWType S] {V : Type*} [Finite V] [Nonempty V] {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g)) :
    ∃ (metricAt : (V → ℝ) → PolyhedralMetric S embed) (k : ℕ)
      (cell : Fin k → Set (V → ℝ)) (refPt : Fin k → (V → ℝ))
      (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))),
      metricAt 0 = g ∧
      (∀ u : V → ℝ, IsDiscreteConformal g (metricAt u)) ∧
      (∀ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' →
        ∃! u : V → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
      0 < k ∧ (⋃ j : Fin k, cell j) = Set.univ ∧
      ∀ j : Fin k, refPt j ∈ cell j ∧ (cellTri j).IsDelaunay ∧
        (cellTri j).IsOrientationCompatible ∧
        IsPennerPolyhedralCone (cell j) ∧ (interior (cell j)).Nonempty ∧
        (∀ {u : V → ℝ}, u ∈ cell j →
          (cellTri j).IsAdmissible (u - refPt j) ∧ (cellTri j).IsDelaunayAt (u - refPt j) ∧
          (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j)) ∧
        IsClosed (cell j) ∧ IsPathConnected (cell j) ∧ ¬ IsCompact (cell j) ∧
        ∀ (P : Set (V → ℝ)), IsCompact P → IsEmpty (cell j ≃ₜ P) := by
  let _ := Fintype.ofFinite V
  obtain ⟨metricAt, _, k, cell, refPt, cellTri, h0, hdc, hparam, _, hk, hcov, href, hdel,
    hCone, hint, hcell, _⟩ := glsw_discrete_uniformization_variational g htri
  refine ⟨metricAt, k, cell, refPt, cellTri, h0, fun u ↦ (hdc u).1, hparam, hk, hcov, fun j ↦ ?_⟩
  have herr := isPennerPolyhedralCone_not_compact_polytope (hCone j) ⟨refPt j, href j⟩
  exact ⟨href j, (hdel j).1, (hdel j).2, hCone j, hint j,
    fun hu ↦ ⟨(hcell j hu).1, (hcell j hu).2.1, (hcell j hu).2.2.1⟩,
    herr.1, herr.2.1, herr.2.2.1, herr.2.2.2⟩

/-- Concrete `[Nontrivial tetraRibbonGraph.Vertex]` (`4`-vertex) surface counterexample refuting
compact-polytope Delaunay cells on the canonical regular tetrahedral equilateral polyhedral
surface: every cell in its Gu–Luo–Sun–Wu Delaunay cell cover is a closed, path-connected Penner
polyhedral cone with nonempty interior (tied to its Delaunay triangulation of the tetrahedral
conformal class) that is non-compact and admits no homeomorphism to any compact subset
`P ⊆ (tetraRibbonGraph.Vertex → ℝ)`. -/
theorem tetra_glsw_cell_not_compact_polytope_counterexample :
    let g := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    Nonempty (GeodesicTriangulation g) ∧
    ∃ (metricAt : (tetraRibbonGraph.Vertex → ℝ) →
        PolyhedralMetric
          (TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph)
          (equilateralVertexEmbed isConnected_tetraRibbonGraph))
      (k : ℕ) (cell : Fin k → Set (tetraRibbonGraph.Vertex → ℝ))
      (refPt : Fin k → (tetraRibbonGraph.Vertex → ℝ))
      (cellTri : ∀ j : Fin k, GeodesicTriangulation (metricAt (refPt j))),
      metricAt 0 = g ∧
      (∀ u : tetraRibbonGraph.Vertex → ℝ, IsDiscreteConformal g (metricAt u)) ∧
      (∀ g', IsDiscreteConformal g g' →
        ∃! u : tetraRibbonGraph.Vertex → ℝ, IsMarkedIsometric g' (metricAt u)) ∧
      0 < k ∧ (⋃ j : Fin k, cell j) = Set.univ ∧
      ∀ j : Fin k, refPt j ∈ cell j ∧ (cellTri j).IsDelaunay ∧
        (cellTri j).IsOrientationCompatible ∧
        IsPennerPolyhedralCone (cell j) ∧ (interior (cell j)).Nonempty ∧
        (∀ {u : tetraRibbonGraph.Vertex → ℝ}, u ∈ cell j →
          (cellTri j).IsAdmissible (u - refPt j) ∧ (cellTri j).IsDelaunayAt (u - refPt j) ∧
          (metricAt u).vertexCurvature = (cellTri j).scaledCurvature (u - refPt j)) ∧
        IsClosed (cell j) ∧ IsPathConnected (cell j) ∧ ¬ IsCompact (cell j) ∧
        ∀ (P : Set (tetraRibbonGraph.Vertex → ℝ)), IsCompact P → IsEmpty (cell j ≃ₜ P) := by
  intro g
  have htri : Nonempty (GeodesicTriangulation g) :=
    ⟨equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph⟩
  exact ⟨htri, glsw_cell_not_compact_polytope_of_surface g htri⟩

/-! ### Part 3: Section 3 — Constraint Sets $\mathcal{A}, \mathcal{B}, \mathcal{C}$ -/

/-- Variational inequality constraint set $\mathcal{A}$:
$\{u \in \mathbb{R}^V \mid 0 > \sum_{i \in V} \overline{R}_i e^{\alpha u_i} \ge 2\pi\chi(S),\
\overline{R} \le 0,\ \overline{R} \not\equiv 0\}$. -/
def constraintSetA (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) : Set (V → ℝ) :=
  {u | ∑ i : V, Rbar i * Real.exp (α * u i) < 0 ∧
    2 * Real.pi * (TauCeti.eulerChar S : ℝ) ≤ ∑ i : V, Rbar i * Real.exp (α * u i) ∧
    (∀ i : V, Rbar i ≤ 0) ∧ (∃ i : V, Rbar i ≠ 0)}

/-- Definitional unfolding of `constraintSetA`. -/
theorem constraintSetA_def (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    constraintSetA S α Rbar =
      {u | ∑ i : V, Rbar i * Real.exp (α * u i) < 0 ∧
        2 * Real.pi * (TauCeti.eulerChar S : ℝ) ≤ ∑ i : V, Rbar i * Real.exp (α * u i) ∧
        (∀ i : V, Rbar i ≤ 0) ∧ (∃ i : V, Rbar i ≠ 0)} := by rfl

/-- Variational inequality constraint set $\mathcal{B}$:
$\{u \in \mathbb{R}^V \mid 0 < \sum_{i \in V} \overline{R}_i e^{\alpha u_i} \le 2\pi\chi(S),\
\overline{R} > 0\}$. -/
def constraintSetB (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) : Set (V → ℝ) :=
  {u | 0 < ∑ i : V, Rbar i * Real.exp (α * u i) ∧
    ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ∧
    (∀ i : V, 0 < Rbar i)}

/-- Definitional unfolding of `constraintSetB`. -/
theorem constraintSetB_def (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    constraintSetB S α Rbar =
      {u | 0 < ∑ i : V, Rbar i * Real.exp (α * u i) ∧
        ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ∧
        (∀ i : V, 0 < Rbar i)} := by rfl

/-- Variational inequality constraint set $\mathcal{C}$:
$\{u \in \mathbb{R}^V \mid \sum_{i \in V} \overline{R}_i e^{\alpha u_i} \le 2\pi\chi(S) < 0,\
\overline{R} \le 0,\ \overline{R} \not\equiv 0\}$. -/
def constraintSetC (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) : Set (V → ℝ) :=
  {u | ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ∧
    2 * Real.pi * (TauCeti.eulerChar S : ℝ) < 0 ∧
    (∀ i : V, Rbar i ≤ 0) ∧ (∃ i : V, Rbar i ≠ 0)}

/-- Definitional unfolding of `constraintSetC`. -/
theorem constraintSetC_def (S : Type) [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] (α : ℝ) (Rbar : V → ℝ) :
    constraintSetC S α Rbar =
      {u | ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ∧
        2 * Real.pi * (TauCeti.eulerChar S : ℝ) < 0 ∧
        (∀ i : V, Rbar i ≤ 0) ∧ (∃ i : V, Rbar i ≠ 0)} := by rfl

section ConstraintLemmas

variable {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S] {V : Type*} [Fintype V]
  {α : ℝ} {Rbar u : V → ℝ}

/-- Membership characterization for `constraintSetA`. -/
@[simp, grind =]
theorem mem_constraintSetA :
    u ∈ constraintSetA S α Rbar ↔
      ∑ i : V, Rbar i * Real.exp (α * u i) < 0 ∧
      2 * Real.pi * (TauCeti.eulerChar S : ℝ) ≤ ∑ i : V, Rbar i * Real.exp (α * u i) ∧
      (∀ i : V, Rbar i ≤ 0) ∧ (∃ i : V, Rbar i ≠ 0) := by rfl

/-- Membership characterization for `constraintSetB`. -/
@[simp, grind =]
theorem mem_constraintSetB :
    u ∈ constraintSetB S α Rbar ↔
      0 < ∑ i : V, Rbar i * Real.exp (α * u i) ∧
      ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ∧
      (∀ i : V, 0 < Rbar i) := by rfl

/-- Membership characterization for `constraintSetC`. -/
@[simp, grind =]
theorem mem_constraintSetC :
    u ∈ constraintSetC S α Rbar ↔
      ∑ i : V, Rbar i * Real.exp (α * u i) ≤ 2 * Real.pi * (TauCeti.eulerChar S : ℝ) ∧
      2 * Real.pi * (TauCeti.eulerChar S : ℝ) < 0 ∧
      (∀ i : V, Rbar i ≤ 0) ∧ (∃ i : V, Rbar i ≠ 0) := by rfl

/-- Membership in `constraintSetA S α Rbar` forces `TauCeti.eulerChar S < 0`. -/
theorem eulerChar_neg_of_mem_constraintSetA (hu : u ∈ constraintSetA S α Rbar) :
    TauCeti.eulerChar S < 0 :=
  (Int.cast_lt_zero (R := ℝ)).mp (by nlinarith [lt_of_le_of_lt hu.2.1 hu.1, Real.pi_pos])

/-- Membership in `constraintSetB S α Rbar` forces `0 < TauCeti.eulerChar S`. -/
theorem eulerChar_pos_of_mem_constraintSetB (hu : u ∈ constraintSetB S α Rbar) :
    0 < TauCeti.eulerChar S :=
  (Int.cast_pos (R := ℝ)).mp (by nlinarith [lt_of_lt_of_le hu.1 hu.2.1, Real.pi_pos])

/-- Membership in `constraintSetC S α Rbar` forces `TauCeti.eulerChar S < 0`. -/
theorem eulerChar_neg_of_mem_constraintSetC (hu : u ∈ constraintSetC S α Rbar) :
    TauCeti.eulerChar S < 0 :=
  (Int.cast_lt_zero (R := ℝ)).mp (by nlinarith [hu.2.1, Real.pi_pos])

/-- Membership in `constraintSetA S α Rbar` implies `Nonempty V`. -/
theorem nonempty_of_mem_constraintSetA (hu : u ∈ constraintSetA S α Rbar) : Nonempty V :=
  let ⟨i, _⟩ := hu.2.2.2; ⟨i⟩

/-- Membership in `constraintSetB S α Rbar` implies `Nonempty V`. -/
theorem nonempty_of_mem_constraintSetB (hu : u ∈ constraintSetB S α Rbar) : Nonempty V := by
  by_contra h; rw [not_nonempty_iff] at h; have hpos := hu.1; simp at hpos

/-- Membership in `constraintSetC S α Rbar` implies `Nonempty V`. -/
theorem nonempty_of_mem_constraintSetC (hu : u ∈ constraintSetC S α Rbar) : Nonempty V :=
  let ⟨i, _⟩ := hu.2.2.2; ⟨i⟩

end ConstraintLemmas

/-! ### Part 4: `[Nontrivial]` Witnesses on Equilateral Polyhedral Surfaces -/

/-- `[Nontrivial tetraRibbonGraph.Vertex]` witness ($\chi = 2 > 0$): on the tetrahedral equilateral
polyhedral surface, `alphaCurvature g 1 0` equals `π` at all `4` vertices, `(0 : _ → ℝ)`
belongs to `constraintSetB` for `(α := -1, Rbar := 1)` (`4 ≤ 4π`), and `constraintSetA` is empty. -/
theorem tetra_alphaCurvature_and_constraintSetB_witness :
    let S := TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph
    let g := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    (∀ v : tetraRibbonGraph.Vertex, alphaCurvature g 1 0 v = Real.pi) ∧
    (0 : tetraRibbonGraph.Vertex → ℝ) ∈ constraintSetB S (-1) 1 ∧
    ∀ (α : ℝ) (Rbar : tetraRibbonGraph.Vertex → ℝ), constraintSetA S α Rbar = ∅ := by
  intro S g
  have hχ : TauCeti.eulerChar S = 2 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_tetraRibbonGraph
  have hcard : Fintype.card tetraRibbonGraph.Vertex = 4 := by decide
  have hdeg : ∀ v : tetraRibbonGraph.Vertex, tetraRibbonGraph.vertexDegree v = 3 := fun v ↦ by
    obtain ⟨d, rfl⟩ := tetraRibbonGraph.vertexOf_surjective v; fin_cases d <;> decide
  refine ⟨fun v ↦ ?_, ?_, fun α Rbar ↦ ?_⟩
  · rw [alphaCurvature_apply, Pi.zero_apply, mul_zero, Real.exp_zero, div_one,
      equilateralPolyhedralMetric_vertexCurvature, hdeg v]; push_cast; ring
  · rw [mem_constraintSetB, hχ]
    simp only [Pi.zero_apply, Pi.one_apply, mul_zero, Real.exp_zero, mul_one, Finset.sum_const,
      Finset.card_univ, hcard, nsmul_eq_mul]; push_cast
    exact ⟨by norm_num, by nlinarith [Real.two_le_pi], fun _ ↦ one_pos⟩
  · ext u; simp only [Set.mem_empty_iff_false, iff_false]
    exact fun hu ↦ by have hneg := eulerChar_neg_of_mem_constraintSetA hu; omega

/-- `[Nontrivial genusTwoTriRibbonGraph.Vertex]` witness ($\chi = -2 < 0$): on the genus-`2`
equilateral polyhedral surface (`2` vertices), `0` belongs to `constraintSetA` for `(α := 1,
Rbar := -1)` and not to `constraintSetC` for `Rbar := -1`, whereas `0 ∈ constraintSetC` for
`Rbar := fun _ ↦ -3π`. -/
theorem genusTwo_constraintSetA_and_constraintSetC_witness :
    let S := TauCeti.EquilateralSurface genusTwoTriRibbonGraph isConnected_genusTwoTriRibbonGraph
    (0 : genusTwoTriRibbonGraph.Vertex → ℝ) ∈
      constraintSetA S 1 (fun _ : genusTwoTriRibbonGraph.Vertex ↦ (-1 : ℝ)) ∧
    (0 : genusTwoTriRibbonGraph.Vertex → ℝ) ∉
      constraintSetC S 1 (fun _ : genusTwoTriRibbonGraph.Vertex ↦ (-1 : ℝ)) ∧
    (0 : genusTwoTriRibbonGraph.Vertex → ℝ) ∈
      constraintSetC S 1 (fun _ : genusTwoTriRibbonGraph.Vertex ↦ -3 * Real.pi) := by
  intro S
  have hχ : TauCeti.eulerChar S = -2 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_genusTwoTriRibbonGraph
  have hcard : Fintype.card genusTwoTriRibbonGraph.Vertex = 2 := by decide
  let v₀ : genusTwoTriRibbonGraph.Vertex := genusTwoTriRibbonGraph.vertexOf (0 : Fin 24)
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_constraintSetA, hχ]
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one, Finset.sum_const, Finset.card_univ,
      hcard, nsmul_eq_mul]; push_cast
    exact ⟨by norm_num, by nlinarith [Real.two_le_pi], fun _ ↦ by norm_num, ⟨v₀, by norm_num⟩⟩
  · rw [mem_constraintSetC, hχ]
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one, Finset.sum_const, Finset.card_univ,
      hcard, nsmul_eq_mul]; push_cast
    exact fun h ↦ by nlinarith [h.1, Real.two_le_pi]
  · rw [mem_constraintSetC, hχ]
    simp only [Pi.zero_apply, mul_zero, Real.exp_zero, mul_one, Finset.sum_const, Finset.card_univ,
      hcard, nsmul_eq_mul]; push_cast
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos],
      fun _ ↦ by nlinarith [Real.pi_pos], ⟨v₀, by linarith [Real.pi_pos]⟩⟩

end Papers.arxiv_2110_12326

end
