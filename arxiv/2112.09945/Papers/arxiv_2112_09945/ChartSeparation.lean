module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štěpán Hudeček and Svatopluk Krýsl,
   "Separation and symmetry on two dimensional manifolds", arXiv:2112.09945 (v2),
   https://arxiv.org/abs/2112.09945. Original paper copyright (c) 2021 Štěpán Hudeček and
   Svatopluk Krýsl, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_09945.ChartCoordRepresentation

import Papers.arxiv_2112_09945.LinearODE

/-!
# Chart Dependence, Operator Invariance, Lemma 2, and Separated Solutions

Formalizes Section 2 (Definitions 1, 2, 4, Remarks, and Lemma 2) of
Štěpán Hudeček and Svatopluk Krýsl, *"Separation and symmetry on two dimensional manifolds"*,
`arXiv:2112.09945v2`.

## Main declarations

* `NotChartDependFirst`, `NotChartDependLast`: chart-coordinate independence on the first or last
  `k` variables (Definition 1), together with degenerate, derivative, and ball-converse criteria
  (Remarks 1–2).
* `IsChartInvariantFirst`, `IsChartInvariantLast`: `g`-invariance of a differential operator with
  respect to a chart `(U, φ)` (Definition 2) and local-constant invariance (Remark).
* `lemma2_exp_chartInvariant`: exponential invariance `D(e^{λ x¹} h) = e^{λ x¹} D'(h)` whenever
  the chart coefficients of `D` do not `φ`-depend on `x¹` (Lemma 2).
* `IsChartSeparated`, `IsChartSeparatedSolution`: `φ`-separated solutions `f = g h` of `D f = 0`
  (Definition 4) and Remarks on zero, constant, and 1-dimensional cases.

## Source correspondence

* Source paper: Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional
  manifolds*, `arXiv:2112.09945v2`.
* Section 2, Definition 1 & Remarks 1–2 (`main.tex`, lines 147–168): `NotChartDependFirst`,
  `NotChartDependLast`, `notChartDependFirst_all`, `notChartDependLast_all`,
  `coordPartial_eq_zero_of_notChartDependFirst`, `coordPartial_eq_zero_of_notChartDependLast`,
  `notChartDependFirst_of_target_eq_ball_of_coordPartial_eq_zero`.
* Section 2, Definition 2 & Remark (`main.tex`, lines 172–184): `IsChartInvariantFirst`,
  `IsChartInvariantLast`, `isChartInvariantFirst_const`.
* Section 2, Lemma 2 (`main.tex`, lines 289–318): `reducedChartDiffOp`,
  `coordDiffOp_chartExpFirst_mul`, `lemma2_exp_chartInvariant`.
* Section 2, Definition 4 & Remarks (`main.tex`, lines 322–340): `IsChartSeparated`,
  `IsChartSeparatedSolution`, `isChartSeparatedSolution_zero`, `isChartSeparatedSolution_const`,
  `not_isChartSeparated_of_dim_one`.
-/

public section

open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2112_09945

section ChartHelpers

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

private noncomputable def chartTargetOpens
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨e.target, e.open_target⟩

private noncomputable def chartPullbackSymm
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (f : SmoothCFun n (chartOpens e)) : SmoothCFun n (chartTargetOpens e) :=
  (⟨fun z ↦ f ⟨e.symm z.1, e.map_target z.2⟩, by
    have hcomp := f.contMDiff.comp (e.toDiffeomorphSourceTarget he).symm.contMDiff
    refine hcomp.congr fun z ↦ ?_
    congr 1
    exact Subtype.ext (e.toDiffeomorphSourceTarget_symm_apply_coe he z).symm⟩ :
    SmoothCFun n (chartTargetOpens e))

@[simp]
private theorem chartPullbackSymm_apply
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (f : SmoothCFun n (chartOpens e)) (z : chartTargetOpens e) :
    chartPullbackSymm e he f z = f ⟨e.symm z.1, e.map_target z.2⟩ := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
private theorem extend_contDiffOn_target (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (g : SmoothCFun n (chartTargetOpens e)) :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val g 0) e.target := by
  rw [← contMDiffOn_iff_contDiffOn]
  intro w hw
  refine ((contMDiffAt_subtype_iff (x := (⟨w, hw⟩ : chartTargetOpens e))).mp ?_).contMDiffWithinAt
  rw [show (fun z : chartTargetOpens e ↦ Function.extend Subtype.val g 0 z) = g from
    Function.extend_comp Subtype.val_injective _ _]
  exact g.contMDiff _

end ChartHelpers

section ChartIndependence

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Definition 1 (first `k` variables).** A smooth function `f ∈ C^∞(U, ℂ)` on a chart domain
`U = chartOpens e` *does not `φ`-depend on the first `k` variables* if `f(x)` depends only on the
remaining coordinates `k ≤ i < n`. -/
@[expose] def NotChartDependFirst (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (f : SmoothCFun n (chartOpens e)) : Prop :=
  ∀ x y : chartOpens e, (∀ i : Fin n, k ≤ (i : ℕ) → e x.1 i = e y.1 i) → f x = f y

/-- **Definition 1 (last `k` variables).** A smooth function `f ∈ C^∞(U, ℂ)` on a chart domain
`U = chartOpens e` *does not `φ`-depend on the last `k` variables* if `f(x)` depends only on the
initial coordinates `i + k < n`. -/
@[expose] def NotChartDependLast (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (f : SmoothCFun n (chartOpens e)) : Prop :=
  ∀ x y : chartOpens e, (∀ i : Fin n, (i : ℕ) + k < n → e x.1 i = e y.1 i) → f x = f y

/-- **Remark 1 to Definition 1 (first `n` variables).** If `f` does not `φ`-depend on the first
`k ≥ n` variables, then `f` is constant on `chartOpens e`. -/
theorem notChartDependFirst_all (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    {k : ℕ} (hk : n ≤ k) {f : SmoothCFun n (chartOpens e)}
    (hf : NotChartDependFirst e k f) (x y : chartOpens e) : f x = f y :=
  hf x y fun i hi ↦ absurd (lt_of_le_of_lt hi i.isLt) (not_lt.mpr hk)

/-- **Remark 1 to Definition 1 (last `n` variables).** If `f` does not `φ`-depend on the last
`k ≥ n` variables, then `f` is constant on `chartOpens e`. -/
theorem notChartDependLast_all (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    {k : ℕ} (hk : n ≤ k) {f : SmoothCFun n (chartOpens e)}
    (hf : NotChartDependLast e k f) (x y : chartOpens e) : f x = f y :=
  hf x y fun _ hi ↦ absurd hi (by omega)

private theorem hasDerivAt_extend_chartPullbackSymm_line
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (f : SmoothCFun n (chartOpens e)) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ e.target)
    (i : Fin n) :
    HasDerivAt
      (fun t : ℝ ↦
        Function.extend Subtype.val (chartPullbackSymm e he f) 0
          (z + t • EuclideanSpace.single i 1))
      (fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f) 0) z
        (EuclideanSpace.single i 1)) 0 := by
  have hd : DifferentiableAt ℝ
      (Function.extend Subtype.val (chartPullbackSymm e he f) 0) z :=
    ((extend_contDiffOn_target e (chartPullbackSymm e he f)).contDiffAt
      (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i 1)).const_add z
  have hd0 : HasFDerivAt
      (Function.extend Subtype.val (chartPullbackSymm e he f) 0)
      (fderiv ℝ (Function.extend Subtype.val (chartPullbackSymm e he f) 0) z)
      (z + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hd.hasFDerivAt
  exact hd0.comp_hasDerivAt (0 : ℝ) hline

/-- **Remark 2 to Definition 1 (first `k` variables).** If `f` does not `φ`-depend on the first `k`
variables, then `∂_{x^i} f = 0` for every `i < k`. -/
theorem coordPartial_eq_zero_of_notChartDependFirst
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {k : ℕ} {f : SmoothCFun n (chartOpens e)} (hf : NotChartDependFirst e k f)
    {i : Fin n} (hi : (i : ℕ) < k) :
    coordPartial e he i f = 0 := by
  ext x
  rw [coordPartial_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
  have hev :
      (fun t : ℝ ↦
        Function.extend Subtype.val (chartPullbackSymm e he f) 0
          (e x.1 + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ : ℝ ↦ f x) := by
    have hcont : Continuous fun t : ℝ ↦ e x.1 + t • EuclideanSpace.single i 1 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : {t : ℝ | e x.1 + t • EuclideanSpace.single i 1 ∈ e.target} ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using e.open_target.mem_nhds hx_tgt)
    filter_upwards [hnhds] with t ht
    rw [Subtype.val_injective.extend_apply (chartPullbackSymm e he f) 0 ⟨_, ht⟩,
      chartPullbackSymm_apply]
    refine hf ⟨e.symm (e x.1 + t • EuclideanSpace.single i 1), e.map_target ht⟩ x fun j hj ↦ ?_
    rw [e.right_inv ht]
    have hij : j ≠ i := fun h ↦ by omega
    simp [hij]
  have hhas := hasDerivAt_extend_chartPullbackSymm_line e he f hx_tgt i
  have hhas0 : HasDerivAt
      (fun t : ℝ ↦
        Function.extend Subtype.val (chartPullbackSymm e he f) 0
          (e x.1 + t • EuclideanSpace.single i 1)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (f x)).congr_of_eventuallyEq hev
  exact hhas.unique hhas0

/-- **Remark 2 to Definition 1 (last `k` variables).** If `f` does not `φ`-depend on the last `k`
variables, then `∂_{x^i} f = 0` for every `i` with `n ≤ i + k`. -/
theorem coordPartial_eq_zero_of_notChartDependLast
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {k : ℕ} {f : SmoothCFun n (chartOpens e)} (hf : NotChartDependLast e k f)
    {i : Fin n} (hi : n ≤ (i : ℕ) + k) :
    coordPartial e he i f = 0 := by
  ext x
  rw [coordPartial_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
  have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
  have hev :
      (fun t : ℝ ↦
        Function.extend Subtype.val (chartPullbackSymm e he f) 0
          (e x.1 + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 (0 : ℝ)]
      (fun _ : ℝ ↦ f x) := by
    have hcont : Continuous fun t : ℝ ↦ e x.1 + t • EuclideanSpace.single i 1 :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hnhds : {t : ℝ | e x.1 + t • EuclideanSpace.single i 1 ∈ e.target} ∈ 𝓝 (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using e.open_target.mem_nhds hx_tgt)
    filter_upwards [hnhds] with t ht
    rw [Subtype.val_injective.extend_apply (chartPullbackSymm e he f) 0 ⟨_, ht⟩,
      chartPullbackSymm_apply]
    refine hf ⟨e.symm (e x.1 + t • EuclideanSpace.single i 1), e.map_target ht⟩ x fun j hj ↦ ?_
    rw [e.right_inv ht]
    have hij : j ≠ i := fun h ↦ by omega
    simp [hij]
  have hhas := hasDerivAt_extend_chartPullbackSymm_line e he f hx_tgt i
  have hhas0 : HasDerivAt
      (fun t : ℝ ↦
        Function.extend Subtype.val (chartPullbackSymm e he f) 0
          (e x.1 + t • EuclideanSpace.single i 1)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (f x)).congr_of_eventuallyEq hev
  exact hhas.unique hhas0

/-- **Converse of Remark 2 on coordinate balls.** If `e.target = Metric.ball z₀ r` and
`∂_{x^i} f = 0` for all `i < k`, then `f` does not `φ`-depend on the first `k` variables. -/
theorem notChartDependFirst_of_target_eq_ball_of_coordPartial_eq_zero
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {z₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (htgt : e.target = Metric.ball z₀ r)
    (k : ℕ) (f : SmoothCFun n (chartOpens e))
    (hderiv : ∀ i : Fin n, (i : ℕ) < k → coordPartial e he i f = 0) :
    NotChartDependFirst e k f := by
  intro x y hagree
  refine eq_of_coordPartial_eq_zero_on_ball e he (htgt ▸ Set.Subset.rfl)
    (fun i : Fin n ↦ (i : ℕ) < k) f
    (fun i hi w _ ↦ by simp [hderiv i hi])
    (htgt ▸ e.map_source x.2) (htgt ▸ e.map_source y.2)
    fun i hi ↦ hagree i (not_lt.mp hi)

/-- Coordinate partial derivatives preserve `NotChartDependFirst`. -/
theorem notChartDependFirst_coordPartial
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (k : ℕ) (i : Fin n) {f : SmoothCFun n (chartOpens e)}
    (hf : NotChartDependFirst e k f) :
    NotChartDependFirst e k (coordPartial e he i f) := by
  intro x y hagree
  rw [coordPartial_apply, coordPartial_apply]
  have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
  have hy_tgt : e y.1 ∈ e.target := e.map_source y.2
  let F := Function.extend Subtype.val (chartPullbackSymm e he f) 0
  have hcont_x : Continuous fun t : ℝ ↦ e x.1 + t • EuclideanSpace.single i 1 :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hcont_y : Continuous fun t : ℝ ↦ e y.1 + t • EuclideanSpace.single i 1 :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev :
      (fun t : ℝ ↦ F (e x.1 + t • EuclideanSpace.single i 1)) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ ↦ F (e y.1 + t • EuclideanSpace.single i 1)) := by
    filter_upwards
      [hcont_x.continuousAt.preimage_mem_nhds (by simpa using e.open_target.mem_nhds hx_tgt),
       hcont_y.continuousAt.preimage_mem_nhds (by simpa using e.open_target.mem_nhds hy_tgt)] with
      t htx hty
    simp only [F]
    rw [Subtype.val_injective.extend_apply (chartPullbackSymm e he f) 0 ⟨_, htx⟩,
      Subtype.val_injective.extend_apply (chartPullbackSymm e he f) 0 ⟨_, hty⟩,
      chartPullbackSymm_apply, chartPullbackSymm_apply]
    refine hf ⟨e.symm (e x.1 + t • EuclideanSpace.single i 1), e.map_target htx⟩
      ⟨e.symm (e y.1 + t • EuclideanSpace.single i 1), e.map_target hty⟩ fun j hj ↦ ?_
    rw [e.right_inv htx, e.right_inv hty]
    simp [hagree j hj]
  have hdx := hasDerivAt_extend_chartPullbackSymm_line e he f hx_tgt i
  have hdy := hasDerivAt_extend_chartPullbackSymm_line e he f hy_tgt i
  exact (hdx.congr_of_eventuallyEq hev.symm).unique hdy

/-- Multi-index coordinate derivatives preserve `NotChartDependFirst`. -/
theorem notChartDependFirst_multiIndexDeriv
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (k : ℕ) (I : Fin n → ℕ) {f : SmoothCFun n (chartOpens e)}
    (hf : NotChartDependFirst e k f) :
    NotChartDependFirst e k
      ((TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) I) f) := by
  have hrec : ∀ (m : ℕ) (J : Fin n → ℕ), ∑ j, J j = m → ∀ g : SmoothCFun n (chartOpens e),
      NotChartDependFirst e k g →
      NotChartDependFirst e k
        ((TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) J) g) := by
    intro m
    induction m with
    | zero =>
      intro J hJ g hg
      have hJ0 : J = 0 := by
        ext j
        exact Nat.eq_zero_of_le_zero
          (hJ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      subst hJ0
      simpa using hg
    | succ m ih =>
      intro J hJ g hg
      have hne : ∃ i ∈ Finset.univ, J i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have : ∑ j, J j = 0 := Finset.sum_eq_zero fun j hj ↦ hcon j hj
        omega
      obtain ⟨i, -, hi⟩ := hne
      let J' : Fin n → ℕ := Function.update J i (J i - 1)
      have hJ_eq : J = J' + Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [J', Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [J', hj]
      have hJ'_sum : ∑ j, J' j = m := by
        have hsum : ∑ j : Fin n, J j =
            ∑ j : Fin n, ((J' + Pi.single i 1 : Fin n → ℕ) j) :=
          Finset.sum_congr rfl fun j _ ↦ congrFun hJ_eq j
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte] at hsum
        omega
      rw [hJ_eq, TauCeti.multiIndexDeriv_add_single, mul_apply_eq_comp, Derivation.coeFn_coe]
      exact ih J' hJ'_sum ((coordPartial e he i) g)
        (notChartDependFirst_coordPartial e he k i hg)
  exact hrec (∑ j, I j) I rfl f hf

/-- **Definition 2 (first `k` variables).** A differential operator `D ∈ DO(U)` is *`g`-invariant*
with respect to `(U, φ)` (for `g` not `φ`-depending on the first `k` variables) if there exists
`D' ∈ DO(U)` such that `D(g h) = g D'(h)` for every `h ∈ C^∞(U, ℂ)` that does not `φ`-depend on
the last `n - k` variables. -/
@[expose] def IsChartInvariantFirst (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : SmoothCFun n (chartOpens e)) (D : DiffOp n (chartOpens e)) : Prop :=
  NotChartDependFirst e k g ∧
    ∃ D' : DiffOp n (chartOpens e),
      ∀ h : SmoothCFun n (chartOpens e), NotChartDependLast e (n - k) h → D.1 (g * h) = g * D'.1 h

/-- **Definition 2 (last `k` variables).** A differential operator `D ∈ DO(U)` is *`g`-invariant*
with respect to `(U, φ)` (for `g` not `φ`-depending on the last `k` variables) if there exists
`D' ∈ DO(U)` such that `D(g h) = g D'(h)` for every `h ∈ C^∞(U, ℂ)` that does not `φ`-depend on
the first `n - k` variables. -/
@[expose] def IsChartInvariantLast (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (k : ℕ)
    (g : SmoothCFun n (chartOpens e)) (D : DiffOp n (chartOpens e)) : Prop :=
  NotChartDependLast e k g ∧
    ∃ D' : DiffOp n (chartOpens e),
      ∀ h : SmoothCFun n (chartOpens e), NotChartDependFirst e (n - k) h → D.1 (g * h) = g * D'.1 h

/-- **Remark to Definition 2.** If `g` is constant (`g = algebraMap ℂ _ c`), then any differential
operator `D` is `g`-invariant with `k = n` and `D' = D`. -/
theorem isChartInvariantFirst_const (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (c : ℂ) (D : DiffOp n (chartOpens e)) :
    IsChartInvariantFirst e n (algebraMap ℂ (SmoothCFun n (chartOpens e)) c) D := by
  refine ⟨fun x y _ ↦ ?_, D, fun h _ ↦ ?_⟩
  · simp [TauCeti.algebraMap_eq_complexSmoothConstants, TauCeti.complexSmoothConstants_apply]
  · rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_smul, smul_mul_assoc, one_mul]

end ChartIndependence

/-! ### Lemma 2: Exponential Invariance `D(e^{λ x¹} h) = e^{λ x¹} D'(h)` -/

section LemmaTwo

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The exponential function `x ↦ exp(λ x¹)` on `chartOpens e`. -/
noncomputable def chartExpFirst
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (lam : ℂ) : SmoothCFun n (chartOpens e) :=
  (⟨fun x : chartOpens e ↦ Complex.exp (lam * coordFun e he ⟨0, hn⟩ x),
    Complex.contDiff_exp.contMDiff.comp
      (contMDiff_const.mul (coordFun e he ⟨0, hn⟩).contMDiff)⟩ :
    SmoothCFun n (chartOpens e))

@[simp]
theorem chartExpFirst_apply
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (lam : ℂ) (x : chartOpens e) :
    chartExpFirst e he hn lam x = Complex.exp (lam * (e x.1 ⟨0, hn⟩ : ℂ)) := by
  unfold chartExpFirst
  rfl

/-- `x ↦ exp(λ x¹)` does not `φ`-depend on the last `n - 1` variables. -/
theorem chartExpFirst_notChartDependLast
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (lam : ℂ) :
    NotChartDependLast e (n - 1) (chartExpFirst e he hn lam) := by
  intro x y hagree
  simp only [chartExpFirst_apply]
  have h0 : e x.1 ⟨0, hn⟩ = e y.1 ⟨0, hn⟩ := hagree ⟨0, hn⟩ (by dsimp only; omega)
  rw [h0]

/-- Differentiating `exp(λ x¹) * h` with respect to `x¹` when `h` does not `φ`-depend on `x¹`
multiplies by `λ`. -/
theorem coordPartial_zero_chartExpFirst_mul
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (lam : ℂ) {h : SmoothCFun n (chartOpens e)}
    (hh : NotChartDependFirst e 1 h) :
    (coordPartial e he ⟨0, hn⟩) (chartExpFirst e he hn lam * h) =
      lam • (chartExpFirst e he hn lam * h) := by
  rw [Derivation.leibniz, coordPartial_eq_zero_of_notChartDependFirst e he hh (by simp),
    smul_zero, zero_add]
  have hg : (coordPartial e he ⟨0, hn⟩) (chartExpFirst e he hn lam) =
      lam • chartExpFirst e he hn lam := by
    ext x
    rw [coordPartial_apply, ContMDiffMap.complex_smul_apply, chartExpFirst_apply]
    change fderiv ℝ (Function.extend Subtype.val
        (chartPullbackSymm e he (chartExpFirst e he hn lam)) 0) (e x.1)
      (EuclideanSpace.single ⟨0, hn⟩ 1) = _
    have hx_tgt : e x.1 ∈ e.target := e.map_source x.2
    have hev :
        Function.extend Subtype.val
            (chartPullbackSymm e he (chartExpFirst e he hn lam)) 0 =ᶠ[𝓝 (e x.1)]
          fun z : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (lam * (z ⟨0, hn⟩ : ℂ)) := by
      filter_upwards [e.open_target.mem_nhds hx_tgt] with z hz
      rw [Subtype.val_injective.extend_apply
            (chartPullbackSymm e he (chartExpFirst e he hn lam)) 0 ⟨z, hz⟩,
        chartPullbackSymm_apply, chartExpFirst_apply, e.right_inv hz]
    rw [hev.fderiv_eq]
    have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ (z ⟨0, hn⟩ : ℂ))
        (Complex.ofRealCLM.comp (EuclideanSpace.proj (⟨0, hn⟩ : Fin n))) (e x.1) :=
      (Complex.ofRealCLM.comp (EuclideanSpace.proj (⟨0, hn⟩ : Fin n))).hasFDerivAt
    have hlin : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ lam * (z ⟨0, hn⟩ : ℂ))
        (lam • (Complex.ofRealCLM.comp (EuclideanSpace.proj (⟨0, hn⟩ : Fin n)))) (e x.1) :=
      hp.const_mul lam
    have hexp : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (lam * (z ⟨0, hn⟩ : ℂ)))
        (Complex.exp (lam * (e x.1 ⟨0, hn⟩ : ℂ)) •
          (lam • (Complex.ofRealCLM.comp (EuclideanSpace.proj (⟨0, hn⟩ : Fin n))))) (e x.1) :=
      (Complex.hasDerivAt_exp _).comp_hasFDerivAt (e x.1) hlin
    rw [hexp.fderiv]
    simp [EuclideanSpace.single, mul_comm]
  rw [hg, smul_eq_mul, mul_smul_comm, mul_comm h]

/-- Iterating `∂_{x¹}` `m` times on `exp(λ x¹) * h` yields `λ^m • (exp(λ x¹) * h)`. -/
theorem pow_coordPartial_zero_chartExpFirst_mul
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (lam : ℂ) {h : SmoothCFun n (chartOpens e)}
    (hh : NotChartDependFirst e 1 h) (m : ℕ) :
    (((coordPartial e he ⟨0, hn⟩).toLinearMap ^ m) (chartExpFirst e he hn lam * h)) =
      (lam ^ m) • (chartExpFirst e he hn lam * h) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, Derivation.coeFn_coe,
      coordPartial_zero_chartExpFirst_mul e he hn lam hh, smul_smul, ← pow_succ]

/-- Derivatives in `x^i` (`i > 0`) commute past `exp(λ x¹)`. -/
theorem coordPartial_pos_chartExpFirst_mul
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (lam : ℂ) {i : Fin n} (hi : 0 < (i : ℕ))
    (h : SmoothCFun n (chartOpens e)) :
    (coordPartial e he i) (chartExpFirst e he hn lam * h) =
      chartExpFirst e he hn lam * (coordPartial e he i) h := by
  rw [Derivation.leibniz]
  have hg0 : (coordPartial e he i) (chartExpFirst e he hn lam) = 0 :=
    coordPartial_eq_zero_of_notChartDependLast e he
      (chartExpFirst_notChartDependLast e he hn lam) (by omega)
  rw [hg0, smul_zero, add_zero, smul_eq_mul]

/-- Multi-index derivatives with zero `x¹`-entry commute past `exp(λ x¹)`. -/
theorem multiIndexDeriv_zero_entry_chartExpFirst_mul
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (lam : ℂ) (J : Fin n → ℕ) (hJ0 : J ⟨0, hn⟩ = 0)
    (h : SmoothCFun n (chartOpens e)) :
    (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) J)
        (chartExpFirst e he hn lam * h) =
      chartExpFirst e he hn lam *
        (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) J) h := by
  have hrec : ∀ (k : ℕ) (K : Fin n → ℕ), ∑ j, K j = k → K ⟨0, hn⟩ = 0 →
      ∀ g : SmoothCFun n (chartOpens e),
        (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) K)
            (chartExpFirst e he hn lam * g) =
          chartExpFirst e he hn lam *
            (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) K) g := by
    intro k
    induction k with
    | zero =>
      intro K hK _ g
      have hK0 : K = 0 := by
        ext j
        exact Nat.eq_zero_of_le_zero
          (hK ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      subst hK0
      simp
    | succ k ih =>
      intro K hK hK0 g
      have hne : ∃ i ∈ Finset.univ, K i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have : ∑ j, K j = 0 := Finset.sum_eq_zero fun j hj ↦ hcon j hj
        omega
      obtain ⟨i, -, hi⟩ := hne
      have hi_pos : 0 < (i : ℕ) := by
        by_contra h0
        have hi0 : i = ⟨0, hn⟩ := Fin.ext (by dsimp only; omega)
        subst hi0
        exact hi hK0
      let K' : Fin n → ℕ := Function.update K i (K i - 1)
      have hK_eq : K = K' + Pi.single i 1 := by
        ext j
        by_cases hj : j = i
        · subst hj
          simp only [K', Pi.add_apply, Function.update_self, Pi.single_eq_same]
          omega
        · simp [K', hj]
      have hK'_sum : ∑ j, K' j = k := by
        have hsum : ∑ j : Fin n, K j =
            ∑ j : Fin n, ((K' + Pi.single i 1 : Fin n → ℕ) j) :=
          Finset.sum_congr rfl fun j _ ↦ congrFun hK_eq j
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte] at hsum
        omega
      have hK'0 : K' ⟨0, hn⟩ = 0 := by
        have hne0 : (⟨0, hn⟩ : Fin n) ≠ i := fun h ↦ by
          have hval : (0 : ℕ) = (i : ℕ) := congrArg Fin.val h
          omega
        simp [K', hne0, hK0]
      rw [hK_eq, TauCeti.multiIndexDeriv_add_single, mul_apply_eq_comp, mul_apply_eq_comp,
        Derivation.coeFn_coe, coordPartial_pos_chartExpFirst_mul e he hn lam hi_pos]
      exact ih K' hK'_sum hK'0 ((coordPartial e he i) g)
  exact hrec (∑ j, J j) J rfl hJ0 h

/-- Full multi-index derivative action on `exp(λ x¹) * h` when `h` does not `φ`-depend on `x¹`:
`∂_I (e^{λ x¹} h) = e^{λ x¹} (λ^{I 0} ∂_{I[0 ↦ 0]} h)`. -/
theorem multiIndexDeriv_chartExpFirst_mul
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (lam : ℂ) (I : Fin n → ℕ) {h : SmoothCFun n (chartOpens e)}
    (hh : NotChartDependFirst e 1 h) :
    (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) I)
        (chartExpFirst e he hn lam * h) =
      chartExpFirst e he hn lam *
        ((lam ^ I ⟨0, hn⟩) •
          (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he)
            (Function.update I ⟨0, hn⟩ 0)) h) := by
  let J : Fin n → ℕ := Function.update I ⟨0, hn⟩ 0
  have hI_eq : I = Pi.single ⟨0, hn⟩ (I ⟨0, hn⟩) + J := by
    ext j
    by_cases hj : j = ⟨0, hn⟩
    · subst hj; simp [J]
    · simp [J, hj]
  conv_lhs =>
    rw [hI_eq, TauCeti.multiIndexDeriv_add, TauCeti.multiIndexDeriv_single, mul_apply_eq_comp,
      multiIndexDeriv_zero_entry_chartExpFirst_mul e he hn lam J (by simp [J]) h]
  have hnot_dep : NotChartDependFirst e 1
      ((TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) J) h) :=
    notChartDependFirst_multiIndexDeriv e he 1 J hh
  rw [pow_coordPartial_zero_chartExpFirst_mul e he hn lam hnot_dep (I ⟨0, hn⟩), ← mul_smul_comm]

/-- The reduced differential operator
`D' = ∑_{J : J 0 = 0} (∑_{m ≤ d - |J|} λ^m f^{J[0 ↦ m]}) ∂_J`
constructed in the proof of Lemma 2. -/
noncomputable def reducedChartDiffOp
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (d : ℕ) (c : (Fin n → ℕ) → SmoothCFun n (chartOpens e))
    (lam : ℂ) : DiffOp n (chartOpens e) :=
  coordDiffOp e he d fun J ↦
    if J ⟨0, hn⟩ = 0 then
      ∑ m ∈ Finset.range (d + 1 - ∑ j, J j), (lam ^ m) • c (Function.update J ⟨0, hn⟩ m)
    else 0

/-- **Exponential intertwining identity (Lemma 2 computation).** For any coordinate differential
operator `D = coordDiffOp e he d c` and any smooth function `h` not `φ`-depending on `x¹`,
`D(e^{λ x¹} h) = e^{λ x¹} (reducedChartDiffOp e he hn d c lam)(h)`. -/
theorem coordDiffOp_chartExpFirst_mul
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (d : ℕ) (c : (Fin n → ℕ) → SmoothCFun n (chartOpens e))
    (lam : ℂ) {h : SmoothCFun n (chartOpens e)} (hh : NotChartDependFirst e 1 h) :
    (coordDiffOp e he d c).1 (chartExpFirst e he hn lam * h) =
      chartExpFirst e he hn lam * (reducedChartDiffOp e he hn d c lam).1 h := by
  ext x
  simp only [coordDiffOp_apply, reducedChartDiffOp, ContMDiffMap.coe_sum, Finset.sum_apply,
    ContMDiffMap.coe_mul, Pi.mul_apply]
  have hsum_lhs :
      ∑ k ∈ Finset.range (d + 1), ∑ I ∈ Finset.univ.piAntidiag k,
        (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) I)
          (chartExpFirst e he hn lam * h) x * c I x =
      chartExpFirst e he hn lam x *
        ∑ k ∈ Finset.range (d + 1), ∑ I ∈ Finset.univ.piAntidiag k,
          (lam ^ I ⟨0, hn⟩ * c I x) *
            (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he)
              (Function.update I ⟨0, hn⟩ 0)) h x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [multiIndexDeriv_chartExpFirst_mul e he hn lam I hh, ContMDiffMap.coe_mul,
      Pi.mul_apply, ContMDiffMap.complex_smul_apply]
    ring
  rw [hsum_lhs]
  congr 1
  let S : Finset (Σ _ : ℕ, Fin n → ℕ) :=
    (Finset.range (d + 1)).sigma fun k ↦ (Finset.univ : Finset (Fin n)).piAntidiag k
  have hL_sigma :
      (∑ k ∈ Finset.range (d + 1), ∑ I ∈ (Finset.univ : Finset (Fin n)).piAntidiag k,
        (lam ^ I ⟨0, hn⟩ * c I x) *
          (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he)
            (Function.update I ⟨0, hn⟩ 0)) h x) =
      ∑ p ∈ S,
        (lam ^ p.2 ⟨0, hn⟩ * c p.2 x) *
          (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he)
            (Function.update p.2 ⟨0, hn⟩ 0)) h x := by
    rw [Finset.sum_sigma]
  have hR_sigma :
      (∑ k ∈ Finset.range (d + 1), ∑ J ∈ (Finset.univ : Finset (Fin n)).piAntidiag k,
        (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) J) h x *
          (if J ⟨0, hn⟩ = 0 then
            ∑ m ∈ Finset.range (d + 1 - ∑ j, J j), (lam ^ m) • c (Function.update J ⟨0, hn⟩ m)
          else 0) x) =
      ∑ q ∈ S,
        (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) q.2) h x *
          (if q.2 ⟨0, hn⟩ = 0 then
            ∑ m ∈ Finset.range (d + 1 - ∑ j, q.2 j), (lam ^ m) • c (Function.update q.2 ⟨0, hn⟩ m)
          else 0) x := by
    rw [Finset.sum_sigma]
  rw [hL_sigma, hR_sigma]
  let proj : (Σ _ : ℕ, (Fin n → ℕ)) → (Σ _ : ℕ, (Fin n → ℕ)) := fun p ↦
    ⟨∑ j, Function.update p.2 ⟨0, hn⟩ 0 j, Function.update p.2 ⟨0, hn⟩ 0⟩
  have hproj_mem : ∀ p ∈ S, proj p ∈ S := by
    intro p hp
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hp ⊢
    refine ⟨?_, rfl, fun _ _ ↦ Finset.mem_univ _⟩
    have hle : ∑ j, Function.update p.2 ⟨0, hn⟩ 0 j ≤ ∑ j, p.2 j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hj : j = ⟨0, hn⟩ <;> simp [hj]
    have hp1 : ∑ j, p.2 j < d + 1 := hp.2.1.trans_lt hp.1
    dsimp only [proj]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hproj_mem]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hq
  by_cases hq0 : q.2 ⟨0, hn⟩ = 0
  · simp only [hq0, ↓reduceIte, ContMDiffMap.coe_sum, Finset.sum_apply,
      ContMDiffMap.complex_smul_apply, Finset.mul_sum]
    refine Finset.sum_nbij'
      (fun p : Σ _ : ℕ, (Fin n → ℕ) ↦ p.2 ⟨0, hn⟩)
      (fun m : ℕ ↦
        ⟨∑ j, Function.update q.2 ⟨0, hn⟩ m j, Function.update q.2 ⟨0, hn⟩ m⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hp
      rw [Finset.mem_range]
      have hproj_eq : Function.update p.2 ⟨0, hn⟩ 0 = q.2 := by
        have := congrArg Sigma.snd hp.2
        simpa [proj] using this
      have hsum_split : ∑ j, p.2 j = p.2 ⟨0, hn⟩ + ∑ j, q.2 j := by
        rw [← hproj_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
        simp only [Function.update_self, zero_add, add_right_inj]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hp1 : ∑ j, p.2 j < d + 1 := hp.1.2.1.trans_lt hp.1.1
      omega
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag]
      have hupd0 : Function.update (Function.update q.2 ⟨0, hn⟩ m) ⟨0, hn⟩ 0 = q.2 := by
        ext j
        by_cases hj : j = ⟨0, hn⟩
        · subst hj; simp [hq0]
        · simp [hj]
      have hsum_m : ∑ j, Function.update q.2 ⟨0, hn⟩ m j = m + ∑ j, q.2 j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
        simp only [Function.update_self, hq0, zero_add, add_right_inj]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      have hq_sum : ∑ j, q.2 j = q.1 := hq.2.1
      refine ⟨⟨by dsimp only; omega, rfl, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      ext
      · simp [proj, hupd0, hq_sum]
      · simp [proj, hupd0]
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range, Finset.mem_piAntidiag] at hp
      have hproj_eq : Function.update p.2 ⟨0, hn⟩ 0 = q.2 := by
        have := congrArg Sigma.snd hp.2
        simpa [proj] using this
      have hp_eq : Function.update q.2 ⟨0, hn⟩ (p.2 ⟨0, hn⟩) = p.2 := by
        rw [← hproj_eq, Function.update_idem, Function.update_eq_self]
      ext
      · dsimp only
        rw [hp_eq, hp.1.2.1]
      · dsimp only
        rw [hp_eq]
    · intro m _
      simp
    · intro p hp
      rw [Finset.mem_filter] at hp
      have hproj_eq : Function.update p.2 ⟨0, hn⟩ 0 = q.2 := by
        have := congrArg Sigma.snd hp.2
        simpa [proj] using this
      have hp_eq : Function.update q.2 ⟨0, hn⟩ (p.2 ⟨0, hn⟩) = p.2 := by
        rw [← hproj_eq, Function.update_idem, Function.update_eq_self]
      rw [hp_eq, hproj_eq, mul_comm]
  · simp only [hq0, ↓reduceIte, ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    have hproj_eq : Function.update p.2 ⟨0, hn⟩ 0 = q.2 := by
      have := congrArg Sigma.snd hp.2
      simpa [proj] using this
    have h0 : q.2 ⟨0, hn⟩ = 0 := by rw [← hproj_eq]; simp
    exact absurd h0 hq0

/-- **Lemma 2.** Let `(U, φ = (x¹, …, xⁿ))` be a chart on `M` with `n ≥ 1` and
`D = ∑_{|I| ≤ d} f^I ∂_I ∈ DO(U)` be a differential operator whose coefficients `f^I` do not
`φ`-depend on the first variable `x¹`. Then for every `λ ∈ ℂ`, `D` is `g`-invariant with respect to
`(U, φ)` for `g(x¹, …, xⁿ) = e^{λ x¹}` (with `k = n - 1` in the last-variables convention of
Definition 2, i.e. `NotChartDependLast e (n - 1) g` and `NotChartDependFirst e 1 h`). -/
theorem lemma2_exp_chartInvariant
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (hn : 0 < n) (d : ℕ) (c : (Fin n → ℕ) → SmoothCFun n (chartOpens e))
    (lam : ℂ) :
    IsChartInvariantLast e (n - 1) (chartExpFirst e he hn lam) (coordDiffOp e he d c) := by
  refine ⟨chartExpFirst_notChartDependLast e he hn lam,
    reducedChartDiffOp e he hn d c lam, fun h hh ↦ ?_⟩
  have hn1 : n - (n - 1) = 1 := by omega
  rw [hn1] at hh
  exact coordDiffOp_chartExpFirst_mul e he hn d c lam hh

end LemmaTwo

/-! ### Definition 4 and Remarks: `φ`-Separated Solutions -/

section DefinitionFour

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- **Definition 4 (product form).** A smooth function `f ∈ C^∞(U, ℂ)` on `U = chartOpens e` is
*`φ`-separated* if there exist an integer `1 ≤ k < n` and functions `g, h ∈ C^∞(U, ℂ)` such that
`f = g * h`, `g` does not `φ`-depend on the first `k` variables, and `h` does not `φ`-depend on
the last `n - k` variables. -/
@[expose] def IsChartSeparated (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (f : SmoothCFun n (chartOpens e)) : Prop :=
  ∃ (k : ℕ) (g h : SmoothCFun n (chartOpens e)),
    1 ≤ k ∧ k < n ∧ NotChartDependFirst e k g ∧ NotChartDependLast e (n - k) h ∧ f = g * h

/-- **Definition 4.** A solution `f ∈ C^∞(U, ℂ)` of `D f = 0` is a *`φ`-separated solution* if
`D f = 0` and `IsChartSeparated e f`. -/
@[expose] def IsChartSeparatedSolution (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (D : DiffOp n (chartOpens e)) (f : SmoothCFun n (chartOpens e)) : Prop :=
  D.1 f = 0 ∧ IsChartSeparated e f

/-- **Remark to Definition 4 (zero solution).** When `n > 1`, `f = 0` is always a `φ`-separated
solution of `D f = 0`. -/
theorem isChartSeparatedSolution_zero (hn : 1 < n)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (D : DiffOp n (chartOpens e)) :
    IsChartSeparatedSolution e D 0 := by
  refine ⟨map_zero D.1, 1, 0, 0, le_rfl, hn, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, ?_⟩
  simp

/-- **Remark to Definition 4 (constant solutions).** When `n > 1` and `D(1) = 0` (no zero-order
term), every constant function is a `φ`-separated solution of `D f = 0`. -/
theorem isChartSeparatedSolution_const (hn : 1 < n)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (D : DiffOp n (chartOpens e)) (hD0 : D.1 1 = 0) (c : ℂ) :
    IsChartSeparatedSolution e D (algebraMap ℂ (SmoothCFun n (chartOpens e)) c) := by
  refine ⟨?_, 1, algebraMap ℂ (SmoothCFun n (chartOpens e)) c, 1, le_rfl, hn, ?_, ?_, ?_⟩
  · rw [Algebra.algebraMap_eq_smul_one, map_smul, hD0, smul_zero]
  · intro x y _
    simp [TauCeti.algebraMap_eq_complexSmoothConstants, TauCeti.complexSmoothConstants_apply]
  · intro x y _
    rfl
  · simp

/-- **Remark to Definition 4 (`n = 1`).** In dimension `n = 1`, no `φ`-separated function exists
because `1 ≤ k < 1` is impossible. -/
theorem not_isChartSeparated_of_dim_one (hn : n = 1)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (f : SmoothCFun n (chartOpens e)) :
    ¬ IsChartSeparated e f := by
  rintro ⟨k, _, _, hk1, hkn, _⟩
  omega

end DefinitionFour

end Papers.arxiv_2112_09945
