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

public import Papers.arxiv_2110_12326.ConstraintVariational
public import Papers.arxiv_2110_12326.AsymptoticCoercivity

/-!
# Prescribing Combinatorial α-Curvature on Polyhedral Surfaces (Main Theorem)

This module completes the formalization of Xu Xu and Chao Zheng, *Prescribing discrete Gaussian
curvature on polyhedral surfaces* (`arXiv:2110.12326v1`), assembling the variational constraint
reduction (`Papers.arxiv_2110_12326.ConstraintVariational`) and Kouřimská asymptotic energy
coercivity and uniqueness theory (`Papers.arxiv_2110_12326.AsymptoticCoercivity`) to establish
all four regimes of the discrete Kazdan–Warner prescribed combinatorial $\alpha$-curvature theorem:

1. **Canonical Gu–Luo–Sun–Wu conformal parameterization and global convex energy**:
   `Papers.arxiv_2110_12326.glswMetricAt` and `Papers.arxiv_2110_12326.glswEnergy`, with
   their complete discrete-conformal, marked-isometry, scaling, $C^2$ convexity, Fréchet-gradient,
   shift-law, subsequential-coercivity, and constrained-minimization API on
   $\mathcal{A}, \mathcal{B}, \mathcal{C}$.
2. **Variational proof engine (under standard Lean axioms)**:
   `Papers.arxiv_2110_12326.exists_alphaCurvature_of_pennerCover`, proving existence and
   uniqueness for the nonlinear regimes ($\chi(S) > 0, \alpha < 0, \overline{R} > 0$ and
   $\chi(S) < 0, \alpha \neq 0, \overline{R} \le 0, \overline{R} \not\equiv 0$) directly from
   Penner–Delaunay cone-cover and convex potential hypotheses with zero external megatheorems.
3. **Full four-regime prescribed combinatorial $\alpha$-curvature theorem and constant-curvature
   specialization**: per-case existence and uniqueness theorems across $\chi(S) > 0$, $\chi(S) < 0$,
   $\chi(S) = 0$, and $\alpha = 0$, the unified four-regime theorems
   `Papers.arxiv_2110_12326.exists_prescribed_alphaCurvature_main_theorem` and
   `Papers.arxiv_2110_12326.exists_isDiscreteConformal_prescribed_alphaCurvature`, and the
   constant $\alpha$-curvature theorem `Papers.arxiv_2110_12326.exists_constant_alphaCurvature`.
4. **Multi-vertex `[Nontrivial]` positive and negative Kazdan–Warner witnesses**: concrete
   existence/uniqueness witnesses and sign-obstruction refutations across the tetrahedral
   ($\chi = 2$), genus-$2$ ($\chi = -2$), and $(4, 8)$-toroidal ($\chi = 0$) equilateral polyhedral
   surfaces.

## Main declarations

- `Papers.arxiv_2110_12326.glswMetricAt`, `Papers.arxiv_2110_12326.glswMetricAt_def`,
  `Papers.arxiv_2110_12326.glswMetricAt_zero`,
  `Papers.arxiv_2110_12326.isDiscreteConformal_glswMetricAt`,
  `Papers.arxiv_2110_12326.exists_isDelaunay_glswMetricAt`,
  `Papers.arxiv_2110_12326.existsUnique_isMarkedIsometric_glswMetricAt`,
  `Papers.arxiv_2110_12326.isMarkedIsometric_glswMetricAt_add_const`,
  `Papers.arxiv_2110_12326.contDiff_vertexCurvature_glswMetricAt`,
  `Papers.arxiv_2110_12326.exists_glswMetricAt_vertexCurvature`,
  `Papers.arxiv_2110_12326.eq_add_const_of_glswMetricAt_vertexCurvature_eq`
- `Papers.arxiv_2110_12326.glswEnergy`, `Papers.arxiv_2110_12326.glswEnergy_def`,
  `Papers.arxiv_2110_12326.contDiff_glswEnergy`,
  `Papers.arxiv_2110_12326.convexOn_glswEnergy`,
  `Papers.arxiv_2110_12326.strictConvexOn_glswEnergy`,
  `Papers.arxiv_2110_12326.glswEnergy_zero`,
  `Papers.arxiv_2110_12326.hasFDerivAt_glswEnergy`,
  `Papers.arxiv_2110_12326.glswEnergy_add_const`,
  `Papers.arxiv_2110_12326.exists_subseq_glswEnergy_tendsto_atTop`,
  `Papers.arxiv_2110_12326.exists_isMinOn_glswEnergy_constraintSetA`,
  `Papers.arxiv_2110_12326.exists_isMinOn_glswEnergy_constraintSetB`,
  `Papers.arxiv_2110_12326.exists_isMinOn_glswEnergy_constraintSetC`
- `Papers.arxiv_2110_12326.exists_alphaCurvature_of_pennerCover`
- `Papers.arxiv_2110_12326.existsUnique_alphaCurvature_pos_eulerChar`,
  `Papers.arxiv_2110_12326.isMarkedIsometric_of_alphaCurvature_pos_eulerChar`,
  `Papers.arxiv_2110_12326.exists_alphaCurvature_neg_eulerChar`,
  `Papers.arxiv_2110_12326.existsUnique_alphaCurvature_neg_eulerChar_of_pos`,
  `Papers.arxiv_2110_12326.exists_alphaCurvature_zero_eulerChar`,
  `Papers.arxiv_2110_12326.exists_alphaCurvature_zero_alpha`,
  `Papers.arxiv_2110_12326.exists_prescribed_alphaCurvature_main_theorem`,
  `Papers.arxiv_2110_12326.exists_isDiscreteConformal_prescribed_alphaCurvature`,
  `Papers.arxiv_2110_12326.exists_constant_alphaCurvature`
- `Papers.arxiv_2110_12326.tetra_main_theorem_case1_witness`,
  `Papers.arxiv_2110_12326.genusTwo_main_theorem_case2_witness`,
  `Papers.arxiv_2110_12326.torus_main_theorem_case3_witness`,
  `Papers.arxiv_2110_12326.tetra_main_theorem_case4_witness`

## Source correspondence

- Specification file: `main.tex`
- Section 1:
  - Theorem 1.4:
    `Papers.arxiv_2110_12326.exists_glswMetricAt_vertexCurvature`,
    `Papers.arxiv_2110_12326.eq_add_const_of_glswMetricAt_vertexCurvature_eq`,
    `Papers.arxiv_2110_12326.exists_alphaCurvature_zero_alpha`
  - Question 1.6 and Kazdan–Warner conditions `(a)`–`(c)`:
    `Papers.arxiv_2110_12326.tetra_main_theorem_case1_witness`,
    `Papers.arxiv_2110_12326.genusTwo_main_theorem_case2_witness`,
    `Papers.arxiv_2110_12326.torus_main_theorem_case3_witness`,
    `Papers.arxiv_2110_12326.tetra_main_theorem_case4_witness`
  - Theorem 1.7 (lines 269–278):
    `Papers.arxiv_2110_12326.exists_alphaCurvature_of_pennerCover`,
    `Papers.arxiv_2110_12326.existsUnique_alphaCurvature_pos_eulerChar`,
    `Papers.arxiv_2110_12326.isMarkedIsometric_of_alphaCurvature_pos_eulerChar`,
    `Papers.arxiv_2110_12326.exists_alphaCurvature_neg_eulerChar`,
    `Papers.arxiv_2110_12326.existsUnique_alphaCurvature_neg_eulerChar_of_pos`,
    `Papers.arxiv_2110_12326.exists_alphaCurvature_zero_eulerChar`,
    `Papers.arxiv_2110_12326.exists_alphaCurvature_zero_alpha`,
    `Papers.arxiv_2110_12326.exists_prescribed_alphaCurvature_main_theorem`,
    `Papers.arxiv_2110_12326.exists_isDiscreteConformal_prescribed_alphaCurvature`
  - Section 1 Remark 2 (lines 280–290, constant $\overline{R}$ and $\alpha \overline{R} \le 0$
    uniqueness):
    `Papers.arxiv_2110_12326.exists_constant_alphaCurvature`,
    `Papers.arxiv_2110_12326.existsUnique_alphaCurvature_pos_eulerChar`,
    `Papers.arxiv_2110_12326.existsUnique_alphaCurvature_neg_eulerChar_of_pos`
- Section 2:
  - Theorem 2.3, Theorem 2.5, Remark 5, and eq. (14):
    `Papers.arxiv_2110_12326.glswMetricAt`, `Papers.arxiv_2110_12326.glswEnergy`,
    `Papers.arxiv_2110_12326.glswMetricAt_zero`,
    `Papers.arxiv_2110_12326.isDiscreteConformal_glswMetricAt`,
    `Papers.arxiv_2110_12326.exists_isDelaunay_glswMetricAt`,
    `Papers.arxiv_2110_12326.existsUnique_isMarkedIsometric_glswMetricAt`,
    `Papers.arxiv_2110_12326.isMarkedIsometric_glswMetricAt_add_const`,
    `Papers.arxiv_2110_12326.contDiff_vertexCurvature_glswMetricAt`,
    `Papers.arxiv_2110_12326.contDiff_glswEnergy`,
    `Papers.arxiv_2110_12326.convexOn_glswEnergy`,
    `Papers.arxiv_2110_12326.strictConvexOn_glswEnergy`,
    `Papers.arxiv_2110_12326.glswEnergy_zero`,
    `Papers.arxiv_2110_12326.hasFDerivAt_glswEnergy`,
    `Papers.arxiv_2110_12326.glswEnergy_add_const`
- Sections 3–4:
  - Theorem 3.3, Theorem 4.1, and Theorem 4.2:
    `Papers.arxiv_2110_12326.exists_subseq_glswEnergy_tendsto_atTop`,
    `Papers.arxiv_2110_12326.exists_isMinOn_glswEnergy_constraintSetA`,
    `Papers.arxiv_2110_12326.exists_isMinOn_glswEnergy_constraintSetB`,
    `Papers.arxiv_2110_12326.exists_isMinOn_glswEnergy_constraintSetC`

## Formalization notes

None.
-/

public section
noncomputable section

open DiscreteConformal PaperLib.DiscreteConformal Filter Metric Real Set Topology
open scoped ContDiff

namespace Papers.arxiv_2110_12326

/-! ### Part 1: Canonical Gu–Luo–Sun–Wu Parameterization and Global Convex Energy -/

section GLSWParameterization

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
  [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}

/-- Canonical Gu–Luo–Sun–Wu discrete conformal parameterization `(V → ℝ) → PolyhedralMetric S embed`
associated to a triangulable marked polyhedral metric `g`. -/
def glswMetricAt (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    (u : V → ℝ) : PolyhedralMetric S embed :=
  (glsw_discrete_uniformization_variational g htri).choose u

/-- Definitional unfolding of `glswMetricAt`. -/
theorem glswMetricAt_def (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (u : V → ℝ) :
    glswMetricAt g htri u = (glsw_discrete_uniformization_variational g htri).choose u := by rfl

/-- Canonical Gu–Luo–Sun–Wu global $C^2$ convex variational energy `(V → ℝ) → ℝ` associated to a
triangulable marked polyhedral metric `g`. -/
def glswEnergy (g : PolyhedralMetric S embed) (htri : Nonempty (GeodesicTriangulation g))
    (u : V → ℝ) : ℝ :=
  (glsw_discrete_uniformization_variational g htri).choose_spec.choose u

/-- Definitional unfolding of `glswEnergy`. -/
theorem glswEnergy_def (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (u : V → ℝ) :
    glswEnergy g htri u =
      (glsw_discrete_uniformization_variational g htri).choose_spec.choose u := by rfl

private lemma glsw_core_props (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) :
    glswMetricAt g htri 0 = g ∧
    (∀ u : V → ℝ, IsDiscreteConformal g (glswMetricAt g htri u) ∧
      ∃ T : GeodesicTriangulation (glswMetricAt g htri u), T.IsDelaunay ∧
        T.IsOrientationCompatible) ∧
    (∀ g' : PolyhedralMetric S embed, IsDiscreteConformal g g' →
      ∃! u : V → ℝ, IsMarkedIsometric g' (glswMetricAt g htri u)) ∧
    (∀ (u : V → ℝ) (c : ℝ),
      IsMarkedIsometric (glswMetricAt g htri (fun v ↦ u v + c))
        ((glswMetricAt g htri u).scale (Real.exp c) (Real.exp_pos c))) ∧
    ContDiff ℝ 1 (fun u : V → ℝ ↦ (glswMetricAt g htri u).vertexCurvature) ∧
    ContDiff ℝ 2 (glswEnergy g htri) ∧
    ConvexOn ℝ Set.univ (glswEnergy g htri) ∧
    StrictConvexOn ℝ {u : V → ℝ | ∑ v : V, u v = 0} (glswEnergy g htri) ∧
    glswEnergy g htri 0 = 0 ∧
    (∀ u : V → ℝ, HasFDerivAt (glswEnergy g htri)
      (∑ v : V, (glswMetricAt g htri u).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u) ∧
    (∀ (u : V → ℝ) (c : ℝ),
      glswEnergy g htri (fun v ↦ u v + c) =
        glswEnergy g htri u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c) ∧
    (∀ Kstar : V → ℝ, (∀ v : V, Kstar v < 2 * Real.pi) →
      ∑ v : V, Kstar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) →
      ∃ u : V → ℝ, (glswMetricAt g htri u).vertexCurvature = Kstar) ∧
    (∀ u₁ u₂ : V → ℝ,
      (glswMetricAt g htri u₁).vertexCurvature = (glswMetricAt g htri u₂).vertexCurvature →
      ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c) := by
  obtain ⟨_, _, _, cellTri, h0, hdc, hparam, hscale, _, hcover, _, _, hcone, _, hcell, hc1, hc2,
    hconv, hsconv, he0, hfderiv, hshift, huniq⟩ :=
    (glsw_discrete_uniformization_variational g htri).choose_spec.choose_spec
  refine ⟨h0, hdc, hparam, hscale, hc1, hc2, hconv, hsconv, he0, hfderiv, hshift, ?_, huniq⟩
  intro Kstar hK_lt hGB
  exact exists_vertexCurvature_eq_of_kourimska cellTri hcover hcone
    (fun j _ hw ↦ ⟨(hcell j hw).1, (hcell j hw).2.1, (hcell j hw).2.2.2⟩)
    hfderiv hshift Kstar hK_lt hGB

/-- At `u = 0`, `glswMetricAt g htri 0` recovers the background polyhedral metric `g`. -/
@[simp, grind =]
theorem glswMetricAt_zero (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) :
    glswMetricAt g htri 0 = g :=
  (glsw_core_props g htri).1

/-- Every metric `glswMetricAt g htri u` in the canonical conformal parameterization is discrete
conformal to `g`. -/
theorem isDiscreteConformal_glswMetricAt (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (u : V → ℝ) :
    IsDiscreteConformal g (glswMetricAt g htri u) :=
  ((glsw_core_props g htri).2.1 u).1

/-- Every metric `glswMetricAt g htri u` admits a Delaunay geodesic triangulation. -/
theorem exists_isDelaunay_glswMetricAt (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (u : V → ℝ) :
    ∃ T : GeodesicTriangulation (glswMetricAt g htri u), T.IsDelaunay :=
  let ⟨T, hdel, _⟩ := ((glsw_core_props g htri).2.1 u).2
  ⟨T, hdel⟩

/-- Every polyhedral metric `g'` discrete conformal to `g` is marked-isometric to
`glswMetricAt g htri u` for a unique conformal factor `u : V → ℝ`. -/
theorem existsUnique_isMarkedIsometric_glswMetricAt (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {g' : PolyhedralMetric S embed}
    (hdc : IsDiscreteConformal g g') :
    ∃! u : V → ℝ, IsMarkedIsometric g' (glswMetricAt g htri u) :=
  (glsw_core_props g htri).2.2.1 g' hdc

/-- Shifting a conformal factor by a uniform constant `c : ℝ` rescales `glswMetricAt g htri u` by
`Real.exp c` up to marked isometry. -/
theorem isMarkedIsometric_glswMetricAt_add_const (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (u : V → ℝ) (c : ℝ) :
    IsMarkedIsometric (glswMetricAt g htri (fun v ↦ u v + c))
      ((glswMetricAt g htri u).scale (Real.exp c) (Real.exp_pos c)) :=
  (glsw_core_props g htri).2.2.2.1 u c

/-- The discrete Gaussian curvature map `u ↦ (glswMetricAt g htri u).vertexCurvature` is $C^1$ on
`V → ℝ`. -/
theorem contDiff_vertexCurvature_glswMetricAt (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) :
    ContDiff ℝ 1 (fun u : V → ℝ ↦ (glswMetricAt g htri u).vertexCurvature) :=
  (glsw_core_props g htri).2.2.2.2.1

/-- The global variational potential `glswEnergy g htri` is $C^2$ on `V → ℝ`. -/
theorem contDiff_glswEnergy (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) :
    ContDiff ℝ 2 (glswEnergy g htri) :=
  (glsw_core_props g htri).2.2.2.2.2.1

/-- The global variational potential `glswEnergy g htri` is convex on `Set.univ`. -/
theorem convexOn_glswEnergy (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) :
    ConvexOn ℝ Set.univ (glswEnergy g htri) :=
  (glsw_core_props g htri).2.2.2.2.2.2.1

/-- The global variational potential `glswEnergy g htri` is strictly convex on the zero-mean
hyperplane `{u : V → ℝ | ∑ v : V, u v = 0}`. -/
theorem strictConvexOn_glswEnergy (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) :
    StrictConvexOn ℝ {u : V → ℝ | ∑ v : V, u v = 0} (glswEnergy g htri) :=
  (glsw_core_props g htri).2.2.2.2.2.2.2.1

/-- At `u = 0`, `glswEnergy g htri 0 = 0`. -/
@[simp, grind =]
theorem glswEnergy_zero (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) :
    glswEnergy g htri 0 = 0 :=
  (glsw_core_props g htri).2.2.2.2.2.2.2.2.1

/-- At every `u : V → ℝ`, the Fréchet derivative of `glswEnergy g htri` has coordinates given by
`(glswMetricAt g htri u).vertexCurvature`. -/
theorem hasFDerivAt_glswEnergy (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (u : V → ℝ) :
    HasFDerivAt (glswEnergy g htri)
      (∑ v : V, (glswMetricAt g htri u).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) u :=
  (glsw_core_props g htri).2.2.2.2.2.2.2.2.2.1 u

/-- Uniform shift identity `glswEnergy g htri (u + c) = glswEnergy g htri u + 2π χ(S) c`. -/
theorem glswEnergy_add_const (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (u : V → ℝ) (c : ℝ) :
    glswEnergy g htri (fun v ↦ u v + c) =
      glswEnergy g htri u + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c :=
  (glsw_core_props g htri).2.2.2.2.2.2.2.2.2.2.1 u c

/-- Every target curvature `Kstar : V → (-∞, 2π)` satisfying `∑ v, Kstar v = 2π χ(S)` is realized
as `(glswMetricAt g htri u).vertexCurvature` for some `u : V → ℝ`. -/
theorem exists_glswMetricAt_vertexCurvature (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {Kstar : V → ℝ}
    (hK_lt : ∀ v : V, Kstar v < 2 * Real.pi)
    (hGB : ∑ v : V, Kstar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ)) :
    ∃ u : V → ℝ, (glswMetricAt g htri u).vertexCurvature = Kstar :=
  (glsw_core_props g htri).2.2.2.2.2.2.2.2.2.2.2.1 Kstar hK_lt hGB

/-- Any two conformal factors `u₁, u₂ : V → ℝ` with equal discrete Gaussian curvature under
`glswMetricAt g htri` differ by a uniform additive constant. -/
theorem eq_add_const_of_glswMetricAt_vertexCurvature_eq (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {u₁ u₂ : V → ℝ}
    (hK : (glswMetricAt g htri u₁).vertexCurvature = (glswMetricAt g htri u₂).vertexCurvature) :
    ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c :=
  (glsw_core_props g htri).2.2.2.2.2.2.2.2.2.2.2.2 u₁ u₂ hK

/-- Along every unbounded sequence `u : ℕ → V → ℝ` in `constraintSetA S α Rbar` (`0 < α`),
`constraintSetB S α Rbar` (`α < 0`), or `constraintSetC S α Rbar` (`α < 0`), there exists a
strictly monotone subsequence `φ` along which `glswEnergy g htri` diverges to `+∞`. -/
theorem exists_subseq_glswEnergy_tendsto_atTop (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {α : ℝ} {Rbar : V → ℝ} {u : ℕ → V → ℝ}
    (hunb : ¬ Bornology.IsBounded (Set.range u))
    (hcases : (0 < α ∧ ∀ n : ℕ, u n ∈ constraintSetA S α Rbar) ∨
      (α < 0 ∧ ∀ n : ℕ, u n ∈ constraintSetB S α Rbar) ∨
      (α < 0 ∧ ∀ n : ℕ, u n ∈ constraintSetC S α Rbar)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun m ↦ glswEnergy g htri (u (φ m))) atTop atTop := by
  obtain ⟨_, _, _, cellTri, _, _, _, _, _, hcover, _, _, hcone, _, hcell, _, _, _, _, _, _,
    hshift, _⟩ := (glsw_discrete_uniformization_variational g htri).choose_spec.choose_spec
  exact exists_subseq_energy_tendsto_atTop_of_pennerCover cellTri hcover hcone
    (fun j _ hw ↦ ⟨(hcell j hw).1, (hcell j hw).2.1, (hcell j hw).2.2.2⟩) hshift hunb hcases

/-- When `eulerChar S < 0`, `0 < α`, `Rbar ≤ 0`, and `Rbar ≢ 0`, `glswEnergy g htri` attains a
global minimum on `constraintSetA S α Rbar`. -/
theorem exists_isMinOn_glswEnergy_constraintSetA (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (hχ : TauCeti.eulerChar S < 0)
    {α : ℝ} (hα : 0 < α) {Rbar : V → ℝ} (hR_le : ∀ v : V, Rbar v ≤ 0)
    (hR_ne : ∃ v : V, Rbar v ≠ 0) :
    ∃ u ∈ constraintSetA S α Rbar, IsMinOn (glswEnergy g htri) (constraintSetA S α Rbar) u :=
  exists_isMinOn_of_subseq_tendsto_atTop (isClosed_constraintSetA S α Rbar)
    (nonempty_and_not_isBounded_constraintSetA hχ hα.ne' hR_le hR_ne).1
    (contDiff_glswEnergy g htri).continuous.continuousOn fun _ hseq hunb ↦
      exists_subseq_glswEnergy_tendsto_atTop g htri hunb (Or.inl ⟨hα, hseq⟩)

/-- When `0 < eulerChar S`, `α < 0`, and `0 < Rbar v` for all `v : V`, `glswEnergy g htri` attains
a global minimum on `constraintSetB S α Rbar`. -/
theorem exists_isMinOn_glswEnergy_constraintSetB (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (hχ : 0 < TauCeti.eulerChar S)
    {α : ℝ} (hα : α < 0) {Rbar : V → ℝ} (hR_pos : ∀ v : V, 0 < Rbar v) :
    ∃ u ∈ constraintSetB S α Rbar, IsMinOn (glswEnergy g htri) (constraintSetB S α Rbar) u :=
  exists_isMinOn_of_subseq_tendsto_atTop (isClosed_constraintSetB S α Rbar)
    (nonempty_and_not_isBounded_constraintSetB hχ hα.ne hR_pos).1
    (contDiff_glswEnergy g htri).continuous.continuousOn fun _ hseq hunb ↦
      exists_subseq_glswEnergy_tendsto_atTop g htri hunb (Or.inr (Or.inl ⟨hα, hseq⟩))

/-- When `eulerChar S < 0`, `α < 0`, `Rbar ≤ 0`, and `Rbar ≢ 0`, `glswEnergy g htri` attains a
global minimum on `constraintSetC S α Rbar`. -/
theorem exists_isMinOn_glswEnergy_constraintSetC (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (hχ : TauCeti.eulerChar S < 0)
    {α : ℝ} (hα : α < 0) {Rbar : V → ℝ} (hR_le : ∀ v : V, Rbar v ≤ 0)
    (hR_ne : ∃ v : V, Rbar v ≠ 0) :
    ∃ u ∈ constraintSetC S α Rbar, IsMinOn (glswEnergy g htri) (constraintSetC S α Rbar) u :=
  exists_isMinOn_of_subseq_tendsto_atTop (isClosed_constraintSetC S α Rbar)
    (nonempty_and_not_isBounded_constraintSetC hχ hα.ne hR_le hR_ne).1
    (contDiff_glswEnergy g htri).continuous.continuousOn fun _ hseq hunb ↦
      exists_subseq_glswEnergy_tendsto_atTop g htri hunb (Or.inr (Or.inr ⟨hα, hseq⟩))

end GLSWParameterization

/-! ### Part 2: Standard Lean axioms Variational Proof Engine for Nonlinear Prescribed α-Curvature
-/

/-- Standard Lean axioms variational existence and uniqueness engine for prescribed combinatorial
$\alpha$-curvature: given any conformal family `metricAt`, a finite cover of `V → ℝ` by
Penner–Delaunay polyhedral cones `(cell, refPt, cellTri)`, and a potential `energy` convex on
`Set.univ`, strictly convex on `{w | ∑ v, w v = 0}`, satisfying the topological Gauss–Bonnet shift
law, agreeing up to constants with `(cellTri j).luoSurfaceEnergy` on each cone, and having Fréchet
gradient `(metricAt w).vertexCurvature`:
1. when `0 < eulerChar S`, `α < 0`, and `∀ v, 0 < Rbar v`, there exists a unique `u : V → ℝ` with
   `alphaCurvature (metricAt u) α u = Rbar`;
2. when `eulerChar S < 0`, `α ≠ 0`, `∀ v, Rbar v ≤ 0`, and `∃ v, Rbar v ≠ 0`, there exists
   `u ∈ constraintBoundary S α Rbar` with `alphaCurvature (metricAt u) α u = Rbar`, and this `u` is
   unique whenever `0 < α`. -/
theorem exists_alphaCurvature_of_pennerCover
    {S : Type} [TopologicalSpace S] [TauCeti.FiniteCWType S]
    {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}
    {metricAt : (V → ℝ) → PolyhedralMetric S embed}
    {energy : (V → ℝ) → ℝ}
    {k : ℕ} {cell : Fin k → Set (V → ℝ)} {refPt : Fin k → (V → ℝ)}
    {refMetric : Fin k → PolyhedralMetric S embed}
    (cellTri : ∀ j : Fin k, GeodesicTriangulation (refMetric j))
    (hcover : (⋃ j : Fin k, cell j) = Set.univ)
    (hcone : ∀ j : Fin k, IsPennerPolyhedralCone (cell j))
    (hcell : ∀ (j : Fin k) {w : V → ℝ}, w ∈ cell j →
      (cellTri j).IsAdmissible (w - refPt j) ∧
      (cellTri j).IsDelaunayAt (w - refPt j) ∧
      energy w - (cellTri j).luoSurfaceEnergy (w - refPt j) = energy (refPt j))
    (hconv : ConvexOn ℝ Set.univ energy)
    (hsconv : StrictConvexOn ℝ {w : V → ℝ | ∑ v : V, w v = 0} energy)
    (hfderiv : ∀ w : V → ℝ, HasFDerivAt energy
      (∑ v : V, (metricAt w).vertexCurvature v •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) v) w)
    (hshift : ∀ (w : V → ℝ) (c : ℝ),
      energy (fun v ↦ w v + c) = energy w + 2 * Real.pi * (TauCeti.eulerChar S : ℝ) * c) :
    (0 < TauCeti.eulerChar S → ∀ {α : ℝ} {Rbar : V → ℝ},
      α < 0 → (∀ v : V, 0 < Rbar v) →
      ∃! u : V → ℝ, alphaCurvature (metricAt u) α u = Rbar) ∧
    (TauCeti.eulerChar S < 0 → ∀ {α : ℝ} {Rbar : V → ℝ},
      α ≠ 0 → (∀ v : V, Rbar v ≤ 0) → (∃ v : V, Rbar v ≠ 0) →
      (∃ u : V → ℝ, u ∈ constraintBoundary S α Rbar ∧
        alphaCurvature (metricAt u) α u = Rbar) ∧
      (0 < α → ∃! u : V → ℝ, alphaCurvature (metricAt u) α u = Rbar)) := by
  have hcont : Continuous energy :=
    continuous_iff_continuousAt.mpr fun w ↦ (hfderiv w).continuousAt
  refine ⟨fun hχ α Rbar hα hR_pos ↦ ?_, fun hχ α Rbar hα hR_le hR_ne ↦ ?_⟩
  · obtain ⟨u, huB, hmin⟩ := exists_isMinOn_of_subseq_tendsto_atTop
      (isClosed_constraintSetB S α Rbar)
      (nonempty_and_not_isBounded_constraintSetB hχ hα.ne hR_pos).1
      hcont.continuousOn fun _ hseq hunb ↦
        exists_subseq_energy_tendsto_atTop_constraintSetB cellTri hcover hcone hcell hshift hα
          hseq hunb
    obtain ⟨-, huR⟩ := alphaCurvature_eq_of_isMinOn_constraintSetB hshift hα huB hmin (hfderiv u)
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hsign : ∀ v : V, α * Rbar v ≤ 0 :=
      fun v ↦ (mul_neg_of_neg_of_pos hα (hR_pos v)).le
    have hneg : ∃ v : V, α * Rbar v < 0 := ⟨v₀, mul_neg_of_neg_of_pos hα (hR_pos v₀)⟩
    exact ⟨u, huR, fun u' hu' ↦
      eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg hconv hsconv hshift hfderiv hsign hneg
        hu' huR⟩
  · have hex : ∃ u : V → ℝ, u ∈ constraintBoundary S α Rbar ∧
        alphaCurvature (metricAt u) α u = Rbar := by
      rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
      · obtain ⟨u, huC, hmin⟩ := exists_isMinOn_of_subseq_tendsto_atTop
          (isClosed_constraintSetC S α Rbar)
          (nonempty_and_not_isBounded_constraintSetC hχ hα hR_le hR_ne).1
          hcont.continuousOn fun _ hseq hunb ↦
            exists_subseq_energy_tendsto_atTop_constraintSetC cellTri hcover hcone hcell hshift
              hα_neg hseq hunb
        exact ⟨u, alphaCurvature_eq_of_isMinOn_constraintSetC hshift hα_neg huC hmin (hfderiv u)⟩
      · obtain ⟨u, huA, hmin⟩ := exists_isMinOn_of_subseq_tendsto_atTop
          (isClosed_constraintSetA S α Rbar)
          (nonempty_and_not_isBounded_constraintSetA hχ hα hR_le hR_ne).1
          hcont.continuousOn fun _ hseq hunb ↦
            exists_subseq_energy_tendsto_atTop_constraintSetA cellTri hcover hcone hcell hshift
              hα_pos hseq hunb
        exact ⟨u, alphaCurvature_eq_of_isMinOn_constraintSetA hshift hα_pos huA hmin (hfderiv u)⟩
    refine ⟨hex, fun hα_pos ↦ ?_⟩
    obtain ⟨u, -, huR⟩ := hex
    obtain ⟨v₀, hv₀_ne⟩ := hR_ne
    have hsign : ∀ v : V, α * Rbar v ≤ 0 :=
      fun v ↦ mul_nonpos_of_nonneg_of_nonpos hα_pos.le (hR_le v)
    have hneg : ∃ v : V, α * Rbar v < 0 :=
      ⟨v₀, mul_neg_of_pos_of_neg hα_pos (lt_of_le_of_ne (hR_le v₀) hv₀_ne)⟩
    exact ⟨u, huR, fun u' hu' ↦
      eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg hconv hsconv hshift hfderiv hsign hneg
        hu' huR⟩

/-! ### Part 3: Full Four-Regime Prescribed α-Curvature Theorem and Constant Specialization -/

section MainTheorem

variable {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S]
  [TauCeti.FiniteCWType S] {V : Type*} [Fintype V] [Nonempty V] {embed : V ↪ S}

private lemma glsw_alphaCurvature_cases (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) :
    (0 < TauCeti.eulerChar S → ∀ {α : ℝ} {Rbar : V → ℝ},
      α < 0 → (∀ v : V, 0 < Rbar v) →
      ∃! u : V → ℝ, alphaCurvature (glswMetricAt g htri u) α u = Rbar) ∧
    (TauCeti.eulerChar S < 0 → ∀ {α : ℝ} {Rbar : V → ℝ},
      α ≠ 0 → (∀ v : V, Rbar v ≤ 0) → (∃ v : V, Rbar v ≠ 0) →
      (∃ u : V → ℝ, u ∈ constraintBoundary S α Rbar ∧
        alphaCurvature (glswMetricAt g htri u) α u = Rbar) ∧
      (0 < α → ∃! u : V → ℝ, alphaCurvature (glswMetricAt g htri u) α u = Rbar)) := by
  obtain ⟨_, _, _, cellTri, _, _, _, _, _, hcover, _, _, hcone, _, hcell, _, _, hconv, hsconv, _,
    hfderiv, hshift, _⟩ := (glsw_discrete_uniformization_variational g htri).choose_spec.choose_spec
  exact exists_alphaCurvature_of_pennerCover cellTri hcover hcone
    (fun j _ hw ↦ ⟨(hcell j hw).1, (hcell j hw).2.1, (hcell j hw).2.2.2⟩)
    hconv hsconv hfderiv hshift

/-- Positive Euler-characteristic regime: on a compact, Hausdorff, connected marked surface `S` of
positive Euler characteristic `0 < eulerChar S`, for any `α < 0` and strictly positive function
`Rbar : V → ℝ`, there exists a unique conformal factor `u : V → ℝ` such that
`alphaCurvature (glswMetricAt g htri u) α u = Rbar`. -/
theorem existsUnique_alphaCurvature_pos_eulerChar (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (hχ : 0 < TauCeti.eulerChar S)
    {α : ℝ} (hα : α < 0) {Rbar : V → ℝ} (hR_pos : ∀ v : V, 0 < Rbar v) :
    ∃! u : V → ℝ, alphaCurvature (glswMetricAt g htri u) α u = Rbar :=
  (glsw_alphaCurvature_cases g htri).1 hχ hα hR_pos

/-- Metric-level uniqueness in the `α < 0`, `Rbar > 0` regime: if `g₁, g₂` are marked-isometric to
`glswMetricAt g htri u₁` and `glswMetricAt g htri u₂` and satisfy `alphaCurvature g₁ α u₁ = Rbar`
and `alphaCurvature g₂ α u₂ = Rbar`, then `u₁ = u₂` and `IsMarkedIsometric g₁ g₂`. -/
theorem isMarkedIsometric_of_alphaCurvature_pos_eulerChar (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {α : ℝ} (hα : α < 0)
    {Rbar u₁ u₂ : V → ℝ} (hR_pos : ∀ v : V, 0 < Rbar v)
    {g₁ g₂ : PolyhedralMetric S embed}
    (hiso₁ : IsMarkedIsometric g₁ (glswMetricAt g htri u₁))
    (hiso₂ : IsMarkedIsometric g₂ (glswMetricAt g htri u₂))
    (hR₁ : alphaCurvature g₁ α u₁ = Rbar) (hR₂ : alphaCurvature g₂ α u₂ = Rbar) :
    u₁ = u₂ ∧ IsMarkedIsometric g₁ g₂ := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsign : ∀ v : V, α * Rbar v ≤ 0 := fun v ↦ (mul_neg_of_neg_of_pos hα (hR_pos v)).le
  have hneg : ∃ v : V, α * Rbar v < 0 := ⟨v₀, mul_neg_of_neg_of_pos hα (hR_pos v₀)⟩
  have heq : u₁ = u₂ := eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg
    (convexOn_glswEnergy g htri) (strictConvexOn_glswEnergy g htri)
    (glswEnergy_add_const g htri) (hasFDerivAt_glswEnergy g htri) hsign hneg
    ((alphaCurvature_eq_of_isMarkedIsometric hiso₁ α u₁).symm.trans hR₁)
    ((alphaCurvature_eq_of_isMarkedIsometric hiso₂ α u₂).symm.trans hR₂)
  subst heq
  exact ⟨rfl, hiso₁.trans hiso₂.symm⟩

/-- Negative Euler-characteristic regime: when `eulerChar S < 0`, `α ≠ 0`, `Rbar ≤ 0`, and
`Rbar ≢ 0`, there exists a conformal factor `u : V → ℝ` such that `glswMetricAt g htri u` is
discrete conformal to `g`, `u ∈ constraintBoundary S α Rbar`, and
`alphaCurvature (glswMetricAt g htri u) α u = Rbar`. -/
theorem exists_alphaCurvature_neg_eulerChar (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (hχ : TauCeti.eulerChar S < 0)
    {α : ℝ} (hα : α ≠ 0) {Rbar : V → ℝ} (hR_le : ∀ v : V, Rbar v ≤ 0)
    (hR_ne : ∃ v : V, Rbar v ≠ 0) :
    ∃ u : V → ℝ, IsDiscreteConformal g (glswMetricAt g htri u) ∧
      u ∈ constraintBoundary S α Rbar ∧
      alphaCurvature (glswMetricAt g htri u) α u = Rbar := by
  obtain ⟨⟨u, hbdry, hR⟩, -⟩ := (glsw_alphaCurvature_cases g htri).2 hχ hα hR_le hR_ne
  exact ⟨u, isDiscreteConformal_glswMetricAt g htri u, hbdry, hR⟩

/-- Strict coordinate uniqueness in the negative Euler-characteristic regime when `0 < α`: for
`eulerChar S < 0`, `0 < α`, `Rbar ≤ 0`, and `Rbar ≢ 0`, there exists a unique conformal factor
`u : V → ℝ` realizing `alphaCurvature (glswMetricAt g htri u) α u = Rbar`. -/
theorem existsUnique_alphaCurvature_neg_eulerChar_of_pos (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (hχ : TauCeti.eulerChar S < 0)
    {α : ℝ} (hα : 0 < α) {Rbar : V → ℝ} (hR_le : ∀ v : V, Rbar v ≤ 0)
    (hR_ne : ∃ v : V, Rbar v ≠ 0) :
    ∃! u : V → ℝ, alphaCurvature (glswMetricAt g htri u) α u = Rbar :=
  ((glsw_alphaCurvature_cases g htri).2 hχ hα.ne' hR_le hR_ne).2 hα

/-- Zero Euler-characteristic flat regime: when `eulerChar S = 0` and `∀ v, Rbar v = 0`, for any
exponent `α : ℝ` there exists a conformal factor `u : V → ℝ` such that `glswMetricAt g htri u` is
discrete conformal to `g` and `alphaCurvature (glswMetricAt g htri u) α u = Rbar`, uniquely up to
uniform additive shifts. -/
theorem exists_alphaCurvature_zero_eulerChar (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) (hχ : TauCeti.eulerChar S = 0)
    (α : ℝ) {Rbar : V → ℝ} (hR_zero : ∀ v : V, Rbar v = 0) :
    (∃ u : V → ℝ, IsDiscreteConformal g (glswMetricAt g htri u) ∧
      alphaCurvature (glswMetricAt g htri u) α u = Rbar) ∧
    (∀ u₁ u₂ : V → ℝ,
      alphaCurvature (glswMetricAt g htri u₁) α u₁ = Rbar →
      alphaCurvature (glswMetricAt g htri u₂) α u₂ = Rbar →
      ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c) := by
  have hK_lt : ∀ _ : V, (0 : ℝ) < 2 * Real.pi := fun _ ↦ by positivity
  have hGB : ∑ _ : V, (0 : ℝ) = 2 * Real.pi * (TauCeti.eulerChar S : ℝ) := by simp [hχ]
  obtain ⟨u, hu⟩ := exists_glswMetricAt_vertexCurvature g htri hK_lt hGB
  refine ⟨⟨u, isDiscreteConformal_glswMetricAt g htri u, ?_⟩, fun u₁ u₂ hR₁ hR₂ ↦ ?_⟩
  · rw [alphaCurvature_eq_iff]
    intro v
    rw [congrFun hu v, hR_zero v, zero_mul]
  · exact eq_add_const_of_alphaCurvature_eq_of_nonpos (convexOn_glswEnergy g htri)
      (strictConvexOn_glswEnergy g htri) (glswEnergy_add_const g htri)
      (hasFDerivAt_glswEnergy g htri) (fun v ↦ by simp [hR_zero v]) hR₁ hR₂

/-- Classical `α = 0` Gaussian-curvature regime: when `α = 0`, `∀ v, Rbar v < 2π`, and
`∑ v, Rbar v = 2π χ(S)`, there exists `u : V → ℝ` such that `glswMetricAt g htri u` is discrete
conformal to `g` and `alphaCurvature (glswMetricAt g htri u) α u = Rbar`, uniquely up to uniform
additive shifts. -/
theorem exists_alphaCurvature_zero_alpha (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {α : ℝ} (hα : α = 0) {Rbar : V → ℝ}
    (hR_lt : ∀ v : V, Rbar v < 2 * Real.pi)
    (hGB : ∑ v : V, Rbar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ)) :
    (∃ u : V → ℝ, IsDiscreteConformal g (glswMetricAt g htri u) ∧
      alphaCurvature (glswMetricAt g htri u) α u = Rbar) ∧
    (∀ u₁ u₂ : V → ℝ,
      alphaCurvature (glswMetricAt g htri u₁) α u₁ = Rbar →
      alphaCurvature (glswMetricAt g htri u₂) α u₂ = Rbar →
      ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c) := by
  subst hα
  obtain ⟨u, hu⟩ := exists_glswMetricAt_vertexCurvature g htri hR_lt hGB
  refine ⟨⟨u, isDiscreteConformal_glswMetricAt g htri u, ?_⟩, fun u₁ u₂ hR₁ hR₂ ↦ ?_⟩
  · rw [alphaCurvature_zero]; exact hu
  · rw [alphaCurvature_zero] at hR₁ hR₂
    exact eq_add_const_of_glswMetricAt_vertexCurvature_eq g htri (hR₁.trans hR₂.symm)

/-- Discrete Kazdan–Warner prescribed combinatorial $\alpha$-curvature existence theorem across all
four regimes: on a compact, Hausdorff, connected marked polyhedral surface `(S, embed, g)` of finite
CW type admitting a geodesic triangulation, if one of
1. `0 < eulerChar S`, `α < 0`, and `∀ v, 0 < Rbar v`,
2. `eulerChar S < 0`, `α ≠ 0`, `∀ v, Rbar v ≤ 0`, and `∃ v, Rbar v ≠ 0`,
3. `eulerChar S = 0`, `α ≠ 0`, and `∀ v, Rbar v = 0`, or
4. `α = 0`, `∀ v, Rbar v < 2π`, and `∑ v, Rbar v = 2π χ(S)`
holds, then there exists a conformal factor `u : V → ℝ` such that `glswMetricAt g htri u` is
discrete conformal to `g`, `u ∈ constraintBoundary S α Rbar`, and
`alphaCurvature (glswMetricAt g htri u) α u = Rbar`. -/
theorem exists_prescribed_alphaCurvature_main_theorem (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {α : ℝ} {Rbar : V → ℝ}
    (hcases :
      (0 < TauCeti.eulerChar S ∧ α < 0 ∧ ∀ v : V, 0 < Rbar v) ∨
      (TauCeti.eulerChar S < 0 ∧ α ≠ 0 ∧ (∀ v : V, Rbar v ≤ 0) ∧ ∃ v : V, Rbar v ≠ 0) ∨
      (TauCeti.eulerChar S = 0 ∧ α ≠ 0 ∧ ∀ v : V, Rbar v = 0) ∨
      (α = 0 ∧ (∀ v : V, Rbar v < 2 * Real.pi) ∧
        ∑ v : V, Rbar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ))) :
    ∃ u : V → ℝ, IsDiscreteConformal g (glswMetricAt g htri u) ∧
      u ∈ constraintBoundary S α Rbar ∧
      alphaCurvature (glswMetricAt g htri u) α u = Rbar := by
  rcases hcases with ⟨hχ, hα, hR_pos⟩ | ⟨hχ, hα, hR_le, hR_ne⟩ | ⟨hχ, -, hR_zero⟩ |
    ⟨hα, hR_lt, hGB⟩
  · obtain ⟨u, hR, -⟩ := existsUnique_alphaCurvature_pos_eulerChar g htri hχ hα hR_pos
    have hdc := isDiscreteConformal_glswMetricAt g htri u
    exact ⟨u, hdc, mem_constraintBoundary.mpr
      (sum_prescribed_alphaCurvature_mul_exp_of_isDiscreteConformal htri hdc hR), hR⟩
  · exact exists_alphaCurvature_neg_eulerChar g htri hχ hα hR_le hR_ne
  · obtain ⟨⟨u, hdc, hR⟩, -⟩ := exists_alphaCurvature_zero_eulerChar g htri hχ α hR_zero
    exact ⟨u, hdc, mem_constraintBoundary.mpr
      (sum_prescribed_alphaCurvature_mul_exp_of_isDiscreteConformal htri hdc hR), hR⟩
  · obtain ⟨⟨u, hdc, hR⟩, -⟩ := exists_alphaCurvature_zero_alpha g htri hα hR_lt hGB
    exact ⟨u, hdc, mem_constraintBoundary.mpr
      (sum_prescribed_alphaCurvature_mul_exp_of_isDiscreteConformal htri hdc hR), hR⟩

/-- Metric-class formulation of the four-regime prescribed combinatorial $\alpha$-curvature theorem:
under any of the four sufficient conditions, there exist a polyhedral metric `g'` discrete conformal
to `g` and its canonical conformal factor `u : V → ℝ`
(`IsMarkedIsometric g' (glswMetricAt g htri u)`) such that `alphaCurvature g' α u = Rbar`. -/
theorem exists_isDiscreteConformal_prescribed_alphaCurvature (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {α : ℝ} {Rbar : V → ℝ}
    (hcases :
      (0 < TauCeti.eulerChar S ∧ α < 0 ∧ ∀ v : V, 0 < Rbar v) ∨
      (TauCeti.eulerChar S < 0 ∧ α ≠ 0 ∧ (∀ v : V, Rbar v ≤ 0) ∧ ∃ v : V, Rbar v ≠ 0) ∨
      (TauCeti.eulerChar S = 0 ∧ α ≠ 0 ∧ ∀ v : V, Rbar v = 0) ∨
      (α = 0 ∧ (∀ v : V, Rbar v < 2 * Real.pi) ∧
        ∑ v : V, Rbar v = 2 * Real.pi * (TauCeti.eulerChar S : ℝ))) :
    ∃ (g' : PolyhedralMetric S embed) (u : V → ℝ),
      IsDiscreteConformal g g' ∧
      IsMarkedIsometric g' (glswMetricAt g htri u) ∧
      alphaCurvature g' α u = Rbar := by
  obtain ⟨u, hdc, -, hR⟩ := exists_prescribed_alphaCurvature_main_theorem g htri hcases
  exact ⟨glswMetricAt g htri u, u, hdc, IsMarkedIsometric.refl _, hR⟩

/-- Constant prescribed combinatorial $\alpha$-curvature existence and uniqueness: whenever
`(0 < eulerChar S ∧ α < 0 ∧ 0 < c)`, `(eulerChar S < 0 ∧ α ≠ 0 ∧ c < 0)`,
`(eulerChar S = 0 ∧ c = 0)`, or `(α = 0 ∧ c < 2π ∧ |V| * c = 2π χ(S))`, the constant function
`fun _ ↦ c` is realized as `alphaCurvature (glswMetricAt g htri u) α u` inside the discrete
conformal class of `g`, uniquely when `α * c < 0` and uniquely up to uniform additive shifts when
`α * c = 0`. (In particular, for `eulerChar S < 0` and `c < 0`, existence holds for all `α ≠ 0`,
while strict uniqueness holds when `0 < α` so that `α * c < 0`.) -/
theorem exists_constant_alphaCurvature (g : PolyhedralMetric S embed)
    (htri : Nonempty (GeodesicTriangulation g)) {α c : ℝ}
    (hcases :
      (0 < TauCeti.eulerChar S ∧ α < 0 ∧ 0 < c) ∨
      (TauCeti.eulerChar S < 0 ∧ α ≠ 0 ∧ c < 0) ∨
      (TauCeti.eulerChar S = 0 ∧ c = 0) ∨
      (α = 0 ∧ c < 2 * Real.pi ∧
        (Fintype.card V : ℝ) * c = 2 * Real.pi * (TauCeti.eulerChar S : ℝ))) :
    (∃ u : V → ℝ, IsDiscreteConformal g (glswMetricAt g htri u) ∧
      alphaCurvature (glswMetricAt g htri u) α u = fun _ ↦ c) ∧
    (α * c < 0 → ∃! u : V → ℝ,
      alphaCurvature (glswMetricAt g htri u) α u = fun _ ↦ c) ∧
    (α * c = 0 → ∀ u₁ u₂ : V → ℝ,
      alphaCurvature (glswMetricAt g htri u₁) α u₁ = (fun _ ↦ c) →
      alphaCurvature (glswMetricAt g htri u₂) α u₂ = (fun _ ↦ c) →
      ∃ t : ℝ, u₂ = fun v ↦ u₁ v + t) := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hex : ∃ u : V → ℝ, IsDiscreteConformal g (glswMetricAt g htri u) ∧
      alphaCurvature (glswMetricAt g htri u) α u = fun _ ↦ c := by
    rcases hcases with ⟨hχ, hα, hc⟩ | ⟨hχ, hα, hc⟩ | ⟨hχ, rfl⟩ | ⟨hα, hc_lt, hGB⟩
    · obtain ⟨u, hR, -⟩ := existsUnique_alphaCurvature_pos_eulerChar g htri hχ hα (fun _ ↦ hc)
      exact ⟨u, isDiscreteConformal_glswMetricAt g htri u, hR⟩
    · obtain ⟨u, hdc, -, hR⟩ := exists_alphaCurvature_neg_eulerChar g htri hχ hα
        (fun _ ↦ hc.le) ⟨v₀, hc.ne⟩
      exact ⟨u, hdc, hR⟩
    · exact (exists_alphaCurvature_zero_eulerChar g htri hχ α (fun _ ↦ rfl)).1
    · refine (exists_alphaCurvature_zero_alpha g htri hα (fun _ ↦ hc_lt) ?_).1
      simpa [Finset.sum_const, nsmul_eq_mul] using hGB
  refine ⟨hex, fun hneg ↦ ?_, fun hzero u₁ u₂ hR₁ hR₂ ↦ ?_⟩
  · obtain ⟨u, -, hu⟩ := hex
    exact ⟨u, hu, fun u' hu' ↦ eq_of_alphaCurvature_eq_of_nonpos_of_exists_neg
      (convexOn_glswEnergy g htri) (strictConvexOn_glswEnergy g htri)
      (glswEnergy_add_const g htri) (hasFDerivAt_glswEnergy g htri)
      (fun _ ↦ hneg.le) ⟨v₀, hneg⟩ hu' hu⟩
  · exact eq_add_const_of_alphaCurvature_eq_of_nonpos
      (convexOn_glswEnergy g htri) (strictConvexOn_glswEnergy g htri)
      (glswEnergy_add_const g htri) (hasFDerivAt_glswEnergy g htri)
      (fun _ ↦ hzero.le) hR₁ hR₂

end MainTheorem

/-! ### Part 4: `[Nontrivial]` Multi-Vertex Witnesses and Kazdan–Warner Sign Refutations -/

/-- `[Nontrivial tetraRibbonGraph.Vertex]` witness for the positive Euler-characteristic regime
(`4` vertices, `χ = 2 > 0`): for `α = -1` and the non-constant positive target taking value `2` at
`vertexOf 0` and `1` elsewhere, there exists a unique conformal factor realizing `Rbar`, whereas no
discrete-conformal polyhedral metric realizes `fun _ ↦ -1` for any `α : ℝ`. -/
theorem tetra_main_theorem_case1_witness :
    let S := TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph
    let g := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    let htri : Nonempty (GeodesicTriangulation g) :=
      ⟨equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
        isTriangulation_tetraRibbonGraph⟩
    let v₀ : tetraRibbonGraph.Vertex := tetraRibbonGraph.vertexOf (0 : Fin 12)
    let v₁ : tetraRibbonGraph.Vertex := tetraRibbonGraph.vertexOf (3 : Fin 12)
    let Rbar : tetraRibbonGraph.Vertex → ℝ := fun v ↦ if v = v₀ then 2 else 1
    Rbar v₀ ≠ Rbar v₁ ∧
    (∃! u : tetraRibbonGraph.Vertex → ℝ,
      alphaCurvature (glswMetricAt g htri u) (-1) u = Rbar) ∧
    ∀ α : ℝ, ¬ ∃ (g' : PolyhedralMetric S (equilateralVertexEmbed isConnected_tetraRibbonGraph))
      (u : tetraRibbonGraph.Vertex → ℝ),
      IsDiscreteConformal g g' ∧ alphaCurvature g' α u = fun _ ↦ (-1 : ℝ) := by
  intro S g htri v₀ v₁ Rbar
  have hχ : TauCeti.eulerChar S = 2 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_tetraRibbonGraph
  have hχ_pos : 0 < TauCeti.eulerChar S := by rw [hχ]; decide
  have hv₀₁ : v₀ ≠ v₁ := by decide
  refine ⟨?_, ?_, fun α ⟨g', u, hdc, hR⟩ ↦ ?_⟩
  · simp [Rbar, hv₀₁.symm]
  · refine existsUnique_alphaCurvature_pos_eulerChar g htri hχ_pos (by norm_num) fun v ↦ ?_
    dsimp [Rbar]; split_ifs <;> norm_num
  · have hGB := sum_prescribed_alphaCurvature_mul_exp_of_isDiscreteConformal htri hdc hR
    obtain ⟨i, hi⟩ := kazdanWarner_sign_pos_of_eulerChar_pos hGB hχ_pos
    linarith

/-- `[Nontrivial genusTwoTriRibbonGraph.Vertex]` witness for the negative Euler-characteristic
regime (`2` vertices, `χ = -2 < 0`): `fun _ ↦ -1` admits a unique realizing conformal factor at
`α = 1` and a realizing conformal factor on `constraintBoundary` at `α = -1`, whereas no
discrete-conformal polyhedral metric realizes `fun _ ↦ 1` for any `α : ℝ`. -/
theorem genusTwo_main_theorem_case2_witness :
    let S := TauCeti.EquilateralSurface genusTwoTriRibbonGraph isConnected_genusTwoTriRibbonGraph
    let g := equilateralPolyhedralMetric isConnected_genusTwoTriRibbonGraph
      isTriangulation_genusTwoTriRibbonGraph
    let htri : Nonempty (GeodesicTriangulation g) :=
      ⟨equilateralGeodesicTriangulation isConnected_genusTwoTriRibbonGraph
        isTriangulation_genusTwoTriRibbonGraph⟩
    (∃! u : genusTwoTriRibbonGraph.Vertex → ℝ,
      alphaCurvature (glswMetricAt g htri u) 1 u = fun _ ↦ (-1 : ℝ)) ∧
    (∃ u : genusTwoTriRibbonGraph.Vertex → ℝ,
      IsDiscreteConformal g (glswMetricAt g htri u) ∧
      u ∈ constraintBoundary S (-1) (fun _ ↦ (-1 : ℝ)) ∧
      alphaCurvature (glswMetricAt g htri u) (-1) u = fun _ ↦ (-1 : ℝ)) ∧
    ∀ α : ℝ, ¬ ∃ (g' : PolyhedralMetric S
        (equilateralVertexEmbed isConnected_genusTwoTriRibbonGraph))
      (u : genusTwoTriRibbonGraph.Vertex → ℝ),
      IsDiscreteConformal g g' ∧ alphaCurvature g' α u = fun _ ↦ (1 : ℝ) := by
  intro S g htri
  have hχ : TauCeti.eulerChar S = -2 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_genusTwoTriRibbonGraph
  have hχ_neg : TauCeti.eulerChar S < 0 := by rw [hχ]; decide
  let v₀ : genusTwoTriRibbonGraph.Vertex := genusTwoTriRibbonGraph.vertexOf (0 : Fin 24)
  refine ⟨?_, ?_, fun α ⟨g', u, hdc, hR⟩ ↦ ?_⟩
  · exact existsUnique_alphaCurvature_neg_eulerChar_of_pos g htri hχ_neg one_pos
      (fun _ ↦ by norm_num) ⟨v₀, by norm_num⟩
  · exact exists_alphaCurvature_neg_eulerChar g htri hχ_neg (by norm_num)
      (fun _ ↦ by norm_num) ⟨v₀, by norm_num⟩
  · have hGB := sum_prescribed_alphaCurvature_mul_exp_of_isDiscreteConformal htri hdc hR
    obtain ⟨i, hi⟩ := kazdanWarner_sign_neg_of_eulerChar_neg hGB hχ_neg
    linarith

/-- `[Nontrivial torusTriRibbonGraph.Vertex]` witness for the zero Euler-characteristic regime on
the non-flat `(4, 8)`-torus (`2` vertices of degrees `4` and `8`, `χ = 0`): the background
equilateral metric has nonzero `alphaCurvature` (`2π / 3` at `vertexOf 0`), yet admits a
discrete-conformal realization of `0` at `α = 1` unique up to uniform shifts, whereas no
discrete-conformal metric realizes `fun _ ↦ 1` for any `α : ℝ`. -/
theorem torus_main_theorem_case3_witness :
    let S := TauCeti.EquilateralSurface torusTriRibbonGraph isConnected_torusTriRibbonGraph
    let g := equilateralPolyhedralMetric isConnected_torusTriRibbonGraph
      isTriangulation_torusTriRibbonGraph
    let htri : Nonempty (GeodesicTriangulation g) :=
      ⟨equilateralGeodesicTriangulation isConnected_torusTriRibbonGraph
        isTriangulation_torusTriRibbonGraph⟩
    alphaCurvature g 1 0 ≠ 0 ∧
    (∃ u : torusTriRibbonGraph.Vertex → ℝ,
      IsDiscreteConformal g (glswMetricAt g htri u) ∧
      alphaCurvature (glswMetricAt g htri u) 1 u = 0) ∧
    (∀ u₁ u₂ : torusTriRibbonGraph.Vertex → ℝ,
      alphaCurvature (glswMetricAt g htri u₁) 1 u₁ = 0 →
      alphaCurvature (glswMetricAt g htri u₂) 1 u₂ = 0 →
      ∃ c : ℝ, u₂ = fun v ↦ u₁ v + c) ∧
    ∀ α : ℝ, ¬ ∃ (g' : PolyhedralMetric S (equilateralVertexEmbed isConnected_torusTriRibbonGraph))
      (u : torusTriRibbonGraph.Vertex → ℝ),
      IsDiscreteConformal g g' ∧ alphaCurvature g' α u = fun _ ↦ (1 : ℝ) := by
  intro S g htri
  have hχ : TauCeti.eulerChar S = 0 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_torusTriRibbonGraph
  let v₀ : torusTriRibbonGraph.Vertex := torusTriRibbonGraph.vertexOf (0 : Fin 12)
  have hdeg₀ : torusTriRibbonGraph.vertexDegree v₀ = 4 := by decide
  obtain ⟨hex, huniq⟩ := exists_alphaCurvature_zero_eulerChar g htri hχ 1
    (Rbar := 0) (fun _ ↦ rfl)
  refine ⟨fun h0 ↦ ?_, hex, huniq, fun α ⟨g', u, hdc, hR⟩ ↦ ?_⟩
  · have hv₀ := congrFun h0 v₀
    rw [alphaCurvature_apply, Pi.zero_apply, mul_zero, Real.exp_zero, div_one,
      equilateralPolyhedralMetric_vertexCurvature, hdeg₀] at hv₀
    push_cast at hv₀
    linarith [Real.pi_pos]
  · have hGB := sum_prescribed_alphaCurvature_mul_exp_of_isDiscreteConformal htri hdc hR
    rcases kazdanWarner_sign_change_of_eulerChar_zero hGB hχ with hall | ⟨_, ⟨j, hj⟩⟩
    · linarith [hall v₀]
    · linarith

/-- `[Nontrivial tetraRibbonGraph.Vertex]` witness for the `α = 0` regime (`4` vertices, `χ = 2`):
the non-constant target taking values `π / 2`, `3π / 2`, `π`, `π` (`< 2π`, sum `4π`) is realized as
`alphaCurvature (glswMetricAt g htri u) 0 u` uniquely up to uniform shifts, whereas no polyhedral
metric on `S` realizes `fun _ ↦ 2π` at `α = 0`. -/
theorem tetra_main_theorem_case4_witness :
    let S := TauCeti.EquilateralSurface tetraRibbonGraph isConnected_tetraRibbonGraph
    let g := equilateralPolyhedralMetric isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph
    let htri : Nonempty (GeodesicTriangulation g) :=
      ⟨equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
        isTriangulation_tetraRibbonGraph⟩
    let v₀ : tetraRibbonGraph.Vertex := tetraRibbonGraph.vertexOf (0 : Fin 12)
    let v₁ : tetraRibbonGraph.Vertex := tetraRibbonGraph.vertexOf (3 : Fin 12)
    let Rbar : tetraRibbonGraph.Vertex → ℝ :=
      fun v ↦ if v = v₀ then Real.pi / 2 else if v = v₁ then 3 * Real.pi / 2 else Real.pi
    Rbar v₀ ≠ Rbar v₁ ∧
    (∃ u : tetraRibbonGraph.Vertex → ℝ,
      IsDiscreteConformal g (glswMetricAt g htri u) ∧
      alphaCurvature (glswMetricAt g htri u) 0 u = Rbar) ∧
    ¬ ∃ (g' : PolyhedralMetric S (equilateralVertexEmbed isConnected_tetraRibbonGraph))
      (u : tetraRibbonGraph.Vertex → ℝ),
      alphaCurvature g' 0 u = fun _ ↦ 2 * Real.pi := by
  intro S g htri v₀ v₁ Rbar
  have hχ : TauCeti.eulerChar S = 2 :=
    (TauCeti.eulerChar_equilateralSurface _ _).trans eulerChar_tetraRibbonGraph
  have hv₀₁ : v₀ ≠ v₁ := by decide
  have hcard : Fintype.card tetraRibbonGraph.Vertex = 4 := by decide
  refine ⟨?_, ?_, fun ⟨g', u, hR⟩ ↦ ?_⟩
  · have hr₀ : Rbar v₀ = Real.pi / 2 := by simp [Rbar]
    have hr₁ : Rbar v₁ = 3 * Real.pi / 2 := by simp [Rbar, hv₀₁.symm]
    rw [hr₀, hr₁]
    linarith [Real.pi_pos]
  · refine (exists_alphaCurvature_zero_alpha g htri rfl (fun v ↦ ?_) ?_).1
    · dsimp [Rbar]
      split_ifs <;> linarith [Real.pi_pos]
    · rw [hχ, ← Finset.add_sum_erase _ _ (Finset.mem_univ v₀)]
      have hv₁_mem : v₁ ∈ Finset.univ.erase v₀ :=
        Finset.mem_erase.mpr ⟨hv₀₁.symm, Finset.mem_univ v₁⟩
      rw [← Finset.add_sum_erase _ _ hv₁_mem]
      have hrest : ∑ v ∈ (Finset.univ.erase v₀).erase v₁, Rbar v =
          ∑ _ ∈ (Finset.univ.erase v₀).erase v₁, Real.pi := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hv₁' : v ≠ v₁ := (Finset.mem_erase.mp hv).1
        have hv₀' : v ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
        simp [Rbar, hv₀', hv₁']
      have hcard_rest : ((Finset.univ.erase v₀).erase v₁).card = 2 := by
        rw [Finset.card_erase_of_mem hv₁_mem, Finset.card_erase_of_mem (Finset.mem_univ v₀),
          Finset.card_univ, hcard]
      rw [hrest, Finset.sum_const, hcard_rest, nsmul_eq_mul]
      have hr₀ : Rbar v₀ = Real.pi / 2 := by simp [Rbar]
      have hr₁ : Rbar v₁ = 3 * Real.pi / 2 := by simp [Rbar, hv₀₁.symm]
      rw [hr₀, hr₁]; push_cast; ring
  · rw [alphaCurvature_zero] at hR
    have hlt := g'.vertexCurvature_lt_two_pi v₀
    rw [congrFun hR v₀] at hlt
    exact lt_irrefl _ hlt

end Papers.arxiv_2110_12326

end
