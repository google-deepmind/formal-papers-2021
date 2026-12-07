module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štěpán Hudeček and Svatopluk Krýsl,
   "Separation and symmetry on two dimensional manifolds", arXiv:2112.09945 (v2),
   https://arxiv.org/abs/2112.09945. Original paper copyright (c) 2021 Štěpán Hudeček and
   Svatopluk Krýsl, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_09945.DifferentialOperators
public import TauCeti.Geometry.Manifold.DifferentialOperator.Coordinates

import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.ContMDiffMap
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Local Coordinate Representation of Complex Differential Operators on Ball Subcharts

This module establishes the local coordinate expansion of any complex linear differential operator
`D ∈ DiffOp n (chartOpens e)` of order at most `d` on a sufficiently small coordinate ball
`Metric.ball (e x₀) r ⊆ e.target` around any point `x₀ ∈ e.source`, together with chart-restriction
compatibility lemmas and vanishing-derivative constancy along coordinate slices of convex balls.

## Main declarations

* `Papers.arxiv_2112_09945.restrOpen_mem_maximalAtlas`: restricting a chart in the `C^∞` maximal
  atlas to an open subset remains in the `C^∞` maximal atlas.
* `Papers.arxiv_2112_09945.restrictChartFun`,
  `Papers.arxiv_2112_09945.coordPartial_restrictChartFun`,
  `Papers.arxiv_2112_09945.coordDiffOp_restrictChartFun`: compatibility of coordinate partial
  derivatives and coordinate differential operators with restriction to subcharts.
* `Papers.arxiv_2112_09945.exists_ball_eq_coordDiffOp`: local representation of `D` as
  `coordDiffOp e he d c` on a coordinate ball `Metric.ball (e x₀) r ⊆ e.target`.
* `Papers.arxiv_2112_09945.eq_of_coordPartial_eq_zero_on_ball`: vanishing of a subset of
  coordinate partial derivatives on a coordinate ball implies invariance along the corresponding
  coordinate slices.
-/

public section

open Bundle Filter Manifold Topology
open scoped ContDiff Manifold

noncomputable section

namespace Papers.arxiv_2112_09945

section BallChart

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Restricting a chart `e` in the `C^∞` maximal atlas to an open set `V ⊆ M` produces a chart
in the `C^∞` maximal atlas. -/
theorem restrOpen_mem_maximalAtlas [IsManifold (𝓡 n) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {V : Set M} (hV : IsOpen V) :
    e.restrOpen V hV ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
  (e.restrOpen V hV).mem_maximalAtlas_of_contMDiffOn
    ((contMDiffOn_of_mem_maximalAtlas he).mono (by simp))
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono (by
      intro z hz
      exact (e.restrOpen_toPartialEquiv V hV ▸ hz).1))

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
/-- The target of `e.restrOpen V hV` is `e.target ∩ e.symm ⁻¹' V`. -/
theorem restrOpen_target
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    {V : Set M} (hV : IsOpen V) :
    (e.restrOpen V hV).target = e.target ∩ e.symm ⁻¹' V := by
  ext z
  simp [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target]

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
    ContDiffOn ℝ ∞ (Function.extend Subtype.val g 0) e.target :=
  (ContMDiffMap.contMDiffOn_extend (chartTargetOpens e) g 0).contDiffOn

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] in
private theorem extend_differentiableAt_target
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (g : SmoothCFun n (chartTargetOpens e))
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ e.target) :
    DifferentiableAt ℝ (Function.extend Subtype.val g 0) z :=
  ((extend_contDiffOn_target e g).contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)

/-- Restriction of a smooth complex function on `chartOpens e` to
`chartOpens (e.restrOpen V hV)`. -/
def restrictChartFun
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    {V : Set M} (hV : IsOpen V)
    (f : SmoothCFun n (chartOpens e)) :
    SmoothCFun n (chartOpens (e.restrOpen V hV)) :=
  ContMDiffMap.compRightComplexAlgHom
    (⟨Set.inclusion (show chartOpens (e.restrOpen V hV) ≤ chartOpens e from
        fun y hy ↦ ((e.restrOpen_source V hV ▸ hy : y ∈ e.source ∩ V)).1),
      contMDiff_inclusion _⟩ :
      C^∞⟮𝓡 n, chartOpens (e.restrOpen V hV); 𝓡 n, chartOpens e⟯) f

@[simp]
theorem restrictChartFun_apply
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    {V : Set M} (hV : IsOpen V)
    (f : SmoothCFun n (chartOpens e))
    (x : chartOpens (e.restrOpen V hV)) :
    restrictChartFun e hV f x =
      f ⟨x.1, ((e.restrOpen_source V hV ▸ x.2 : x.1 ∈ e.source ∩ V)).1⟩ := by
  rw [restrictChartFun]
  exact DFunLike.congr_fun (ContMDiffMap.compRightComplexAlgHom_apply _ f) x

/-- Coordinate partial derivatives commute with restriction to an open subchart
`e.restrOpen V hV`. -/
theorem coordPartial_restrictChartFun [IsManifold (𝓡 n) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {V : Set M} (hV : IsOpen V) (i : Fin n)
    (f : SmoothCFun n (chartOpens e))
    (x : chartOpens (e.restrOpen V hV)) :
    coordPartial (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV) i
        (restrictChartFun e hV f) x =
      coordPartial e he i f
        ⟨x.1, ((e.restrOpen_source V hV ▸ x.2 : x.1 ∈ e.source ∩ V)).1⟩ := by
  have hx_tgt : (e.restrOpen V hV) x.1 ∈ (e.restrOpen V hV).target :=
    (e.restrOpen V hV).map_source x.2
  have hext :
      Function.extend Subtype.val
          (chartPullbackSymm (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV)
            (restrictChartFun e hV f)) 0 =ᶠ[𝓝 ((e.restrOpen V hV) x.1)]
        Function.extend Subtype.val (chartPullbackSymm e he f) 0 := by
    filter_upwards [(e.restrOpen V hV).open_target.mem_nhds hx_tgt] with w hw
    have hw_e : w ∈ e.target := ((restrOpen_target e hV ▸ hw : w ∈ e.target ∩ e.symm ⁻¹' V)).1
    rw [Subtype.val_injective.extend_apply
          (⇑(chartPullbackSymm (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV)
            (restrictChartFun e hV f))) 0 ⟨w, hw⟩,
      Subtype.val_injective.extend_apply (⇑(chartPullbackSymm e he f)) 0 ⟨w, hw_e⟩]
    simp [chartPullbackSymm_apply]
  rw [coordPartial_apply, coordPartial_apply]
  have hcoe : (e.restrOpen V hV) x.1 = e x.1 := by simp [OpenPartialHomeomorph.coe_restrOpen]
  rw [hcoe] at hext ⊢
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℂ ↦ L (EuclideanSpace.single i 1))
    hext.fderiv_eq

private theorem exists_split_of_sum_eq_succ {n k : ℕ} {J : Fin n → ℕ}
    (hJ : ∑ j, J j = k + 1) :
    ∃ (i : Fin n) (J' : Fin n → ℕ), J = J' + Pi.single i 1 ∧ ∑ j, J' j = k := by
  have hne : ∃ i ∈ Finset.univ, J i ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ j, J j = 0 := Finset.sum_eq_zero fun j hj ↦ h j hj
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
  have hJ'_sum : ∑ j, J' j = k := by
    have hsum : ∑ j : Fin n, J j =
        ∑ j : Fin n, ((J' + Pi.single i 1 : Fin n → ℕ) j) :=
      Finset.sum_congr rfl fun j _ ↦ congrFun hJ_eq j
    simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, ↓reduceIte] at hsum
    omega
  exact ⟨i, J', hJ_eq, hJ'_sum⟩

/-- Iterated coordinate multi-index derivatives commute with restriction to `e.restrOpen V hV`. -/
theorem multiIndexDeriv_coordPartial_restrictChartFun [IsManifold (𝓡 n) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {V : Set M} (hV : IsOpen V) (I : Fin n → ℕ)
    (f : SmoothCFun n (chartOpens e))
    (x : chartOpens (e.restrOpen V hV)) :
    (TauCeti.multiIndexDeriv
        (coordPartial (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV))
        (commute_coordPartial (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV)) I)
      (restrictChartFun e hV f) x =
      (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) I) f
        ⟨x.1, ((e.restrOpen_source V hV ▸ x.2 : x.1 ∈ e.source ∩ V)).1⟩ := by
  have hrec : ∀ (k : ℕ) (J : Fin n → ℕ), ∑ j, J j = k →
      ∀ (g : SmoothCFun n (chartOpens e)) (y : chartOpens (e.restrOpen V hV)),
      (TauCeti.multiIndexDeriv
          (coordPartial (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV))
          (commute_coordPartial (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV)) J)
        (restrictChartFun e hV g) y =
        (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) J) g
          ⟨y.1, ((e.restrOpen_source V hV ▸ y.2 : y.1 ∈ e.source ∩ V)).1⟩ := by
    intro k
    induction k with
    | zero =>
      intro J hJ g y
      have hJ0 : J = 0 := by
        ext j
        exact Nat.eq_zero_of_le_zero
          (hJ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      subst hJ0
      simp
    | succ k ih =>
      intro J hJ g y
      obtain ⟨i, J', hJ_eq, hJ'_sum⟩ := exists_split_of_sum_eq_succ hJ
      rw [hJ_eq, TauCeti.multiIndexDeriv_add_single, TauCeti.multiIndexDeriv_add_single,
        mul_apply_eq_comp, mul_apply_eq_comp, Derivation.coeFn_coe, Derivation.coeFn_coe]
      have h1 : restrictChartFun e hV ((coordPartial e he i) g) =
          (coordPartial (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV) i)
            (restrictChartFun e hV g) := by
        ext z
        rw [restrictChartFun_apply, coordPartial_restrictChartFun]
      rw [← h1]
      exact ih J' hJ'_sum ((coordPartial e he i) g) y
  exact hrec (∑ j, I j) I rfl f x

/-- Coordinate differential operators commute with restriction to `e.restrOpen V hV`. -/
theorem coordDiffOp_restrictChartFun [IsManifold (𝓡 n) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {V : Set M} (hV : IsOpen V) (d : ℕ)
    (c : (Fin n → ℕ) → SmoothCFun n (chartOpens e))
    (f : SmoothCFun n (chartOpens e))
    (x : chartOpens (e.restrOpen V hV)) :
    (coordDiffOp (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV) d
        (fun I ↦ restrictChartFun e hV (c I))).1
      (restrictChartFun e hV f) x =
      (coordDiffOp e he d c).1 f
        ⟨x.1, ((e.restrOpen_source V hV ▸ x.2 : x.1 ∈ e.source ∩ V)).1⟩ := by
  simp only [coordDiffOp_apply, ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul,
    Pi.mul_apply, restrictChartFun_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  rw [multiIndexDeriv_coordPartial_restrictChartFun]

/-! ### Vanishing of coordinate partials on convex balls -/

/-- If `coordPartial e he i f` vanishes on `Metric.ball z₀ r ⊆ e.target` for all directions `i`
satisfying `P i`, then `f` takes the same value at any two points in the ball whose remaining
coordinates `¬ P j` coincide. -/
theorem eq_of_coordPartial_eq_zero_on_ball
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    {z₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hball : Metric.ball z₀ r ⊆ e.target)
    (P : Fin n → Prop) (f : SmoothCFun n (chartOpens e))
    (hderiv : ∀ i, P i → ∀ x : chartOpens e, e x.1 ∈ Metric.ball z₀ r →
      coordPartial e he i f x = 0)
    {y₁ y₂ : chartOpens e}
    (hy₁ : e y₁.1 ∈ Metric.ball z₀ r) (hy₂ : e y₂.1 ∈ Metric.ball z₀ r)
    (hagree : ∀ j, ¬ P j → e y₁.1 j = e y₂.1 j) :
    f y₁ = f y₂ := by
  set w₁ : EuclideanSpace ℝ (Fin n) := e y₁.1
  set w₂ : EuclideanSpace ℝ (Fin n) := e y₂.1
  let F : EuclideanSpace ℝ (Fin n) → ℂ :=
    Function.extend Subtype.val (chartPullbackSymm e he f) 0
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • w₁ + t • w₂
  have hγ_ball : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball z₀ r := fun t ht ↦
    convex_ball z₀ r hy₁ hy₂ (by linarith [ht.1, ht.2]) ht.1 (by ring)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (w₂ - w₁) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • w₁) ((-1 : ℝ) • w₁) t :=
      ((hasDerivAt_id t).const_sub (1 : ℝ)).smul_const w₁
    have h2 : HasDerivAt (fun s : ℝ ↦ s • w₂) ((1 : ℝ) • w₂) t :=
      (hasDerivAt_id t).smul_const w₂
    convert h1.add h2 using 1
    module
  have hcomp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (F ∘ γ) 0 t := by
    intro t ht
    have hF_diff : DifferentiableAt ℝ F (γ t) :=
      extend_differentiableAt_target e (chartPullbackSymm e he f) (hball (hγ_ball t ht))
    have hc := hF_diff.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    convert hc using 1
    have hw_decomp : w₂ - w₁ = ∑ i : Fin n, (w₂ i - w₁ i) • EuclideanSpace.single i 1 := by
      ext j
      simp [Pi.single_apply]
    rw [hw_decomp, map_sum]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    rw [map_smul]
    by_cases hPi : P i
    · have hxt_mem : e.symm (γ t) ∈ e.source := e.map_target (hball (hγ_ball t ht))
      let xt : chartOpens e := ⟨e.symm (γ t), hxt_mem⟩
      have hxt_coord : e xt.1 = γ t := e.right_inv (hball (hγ_ball t ht))
      have hxt_ball : e xt.1 ∈ Metric.ball z₀ r := hxt_coord ▸ hγ_ball t ht
      have hp0 := hderiv i hPi xt hxt_ball
      rw [coordPartial_apply] at hp0
      change fderiv ℝ F (e xt.1) (EuclideanSpace.single i 1) = 0 at hp0
      rw [hxt_coord] at hp0
      rw [hp0, smul_zero]
    · have hij : w₂ i - w₁ i = 0 := sub_eq_zero.mpr (hagree i hPi).symm
      rw [hij, zero_smul]
  have hconst_open : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (F ∘ γ) t = (F ∘ γ) (1 / 2) := by
    intro t ht
    refine isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦
        (hcomp_deriv s (Set.Ioo_subset_Icc_self hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hcomp_deriv s (Set.Ioo_subset_Icc_self hs)).deriv)
      ht ⟨by norm_num, by norm_num⟩
  have hcont_Icc : ContinuousOn (F ∘ γ) (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hcomp_deriv t ht).continuousAt.continuousWithinAt
  have hlim0 : Filter.Tendsto (F ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 ((F ∘ γ) 0)) :=
    (hcont_Icc.continuousWithinAt (Set.left_mem_Icc.mpr zero_le_one)).mono_left
      ((nhdsWithin_le_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))).trans
        (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
  have hlim0' : Filter.Tendsto (F ∘ γ) (𝓝[>] (0 : ℝ)) (𝓝 ((F ∘ γ) (1 / 2))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact (hconst_open s hs).symm)
  have hlim1 : Filter.Tendsto (F ∘ γ) (𝓝[<] (1 : ℝ)) (𝓝 ((F ∘ γ) 1)) :=
    (hcont_Icc.continuousWithinAt (Set.right_mem_Icc.mpr zero_le_one)).mono_left
      ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))).trans
        (nhdsWithin_mono _ Set.Ioo_subset_Icc_self))
  have hlim1' : Filter.Tendsto (F ∘ γ) (𝓝[<] (1 : ℝ)) (𝓝 ((F ∘ γ) (1 / 2))) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with s hs
      exact (hconst_open s hs).symm)
  have h01 : F (γ 0) = F (γ 1) :=
    (tendsto_nhds_unique hlim0 hlim0').trans (tendsto_nhds_unique hlim1 hlim1').symm
  have hγ0 : γ 0 = w₁ := by simp [γ]
  have hγ1 : γ 1 = w₂ := by simp [γ]
  rw [hγ0, hγ1] at h01
  have hFw₁ : F w₁ = f y₁ := by
    have h1 := Subtype.val_injective.extend_apply (chartPullbackSymm e he f) 0
      ⟨w₁, e.map_source y₁.2⟩
    change Function.extend Subtype.val (chartPullbackSymm e he f) 0 w₁ = f y₁
    rw [h1, chartPullbackSymm_apply]
    congr 1
    exact Subtype.ext (e.left_inv y₁.2)
  have hFw₂ : F w₂ = f y₂ := by
    have h2 := Subtype.val_injective.extend_apply (chartPullbackSymm e he f) 0
      ⟨w₂, e.map_source y₂.2⟩
    change Function.extend Subtype.val (chartPullbackSymm e he f) 0 w₂ = f y₂
    rw [h2, chartPullbackSymm_apply]
    congr 1
    exact Subtype.ext (e.left_inv y₂.2)
  rwa [hFw₁, hFw₂] at h01

/-! ### Local coordinate expansion on a ball subchart -/

section EuclideanDiffOp

private abbrev EucCFun (n : ℕ) :=
  C^∞⟮𝓡 n, EuclideanSpace ℝ (Fin n); 𝓘(ℝ, ℂ), ℂ⟯

private abbrev EucRFun (n : ℕ) :=
  C^∞⟮𝓡 n, EuclideanSpace ℝ (Fin n); ℝ⟯

private theorem contMDiff_eucCoordPartial (n : ℕ) (i : Fin n) (u : EucCFun n) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞
      (fun z : EuclideanSpace ℝ (Fin n) ↦ fderiv ℝ u z (EuclideanSpace.single i 1)) :=
  ((u.contMDiff.contDiff.fderiv_right (by simp)).clm_apply contDiff_const).contMDiff

private noncomputable def eucCoordPartial (n : ℕ) (i : Fin n) :
    Derivation ℂ (EucCFun n) (EucCFun n) :=
  Derivation.mk'
    { toFun := fun u ↦
        (⟨fun z ↦ fderiv ℝ u z (EuclideanSpace.single i 1),
          contMDiff_eucCoordPartial n i u⟩ : EucCFun n)
      map_add' := fun u₁ u₂ ↦ by
        ext z
        change fderiv ℝ (⇑u₁ + ⇑u₂) z (EuclideanSpace.single i 1) =
          fderiv ℝ u₁ z (EuclideanSpace.single i 1) + fderiv ℝ u₂ z (EuclideanSpace.single i 1)
        rw [fderiv_add (u₁.contMDiff.contDiff.differentiable (by simp)).differentiableAt
          (u₂.contMDiff.contDiff.differentiable (by simp)).differentiableAt, add_apply]
      map_smul' := fun c u ↦ by
        ext z
        let fu : EucCFun n :=
          ⟨fun w ↦ fderiv ℝ (⇑u) w (EuclideanSpace.single i 1), contMDiff_eucCoordPartial n i u⟩
        change fderiv ℝ (⇑(c • u)) z (EuclideanSpace.single i 1) = (c • fu) z
        rw [ContMDiffMap.complex_smul_apply]
        change fderiv ℝ (⇑(c • u)) z (EuclideanSpace.single i 1) =
          c * fderiv ℝ (⇑u) z (EuclideanSpace.single i 1)
        have hsmul : (⇑(c • u) : EuclideanSpace ℝ (Fin n) → ℂ) = c • ⇑u := by
          ext w
          exact ContMDiffMap.complex_smul_apply c u w
        rw [hsmul,
          fderiv_const_smul (u.contMDiff.contDiff.differentiable (by simp)).differentiableAt,
          smul_apply, smul_eq_mul] }
    fun u₁ u₂ ↦ by
      ext z
      change fderiv ℝ (⇑u₁ * ⇑u₂) z (EuclideanSpace.single i 1) =
        u₁ z * fderiv ℝ u₂ z (EuclideanSpace.single i 1) +
        u₂ z * fderiv ℝ u₁ z (EuclideanSpace.single i 1)
      rw [fderiv_mul (u₁.contMDiff.contDiff.differentiable (by simp)).differentiableAt
        (u₂.contMDiff.contDiff.differentiable (by simp)).differentiableAt,
        add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm (u₂ z)]

private theorem eucCoordPartial_apply (n : ℕ) (i : Fin n) (u : EucCFun n)
    (z : EuclideanSpace ℝ (Fin n)) :
    eucCoordPartial n i u z = fderiv ℝ u z (EuclideanSpace.single i 1) := rfl

private theorem commute_eucCoordPartial (n : ℕ) (i j : Fin n) :
    Commute (eucCoordPartial n i).toLinearMap (eucCoordPartial n j).toLinearMap := by
  ext u z
  rw [mul_apply_eq_comp, mul_apply_eq_comp, Derivation.coeFn_coe, Derivation.coeFn_coe,
    eucCoordPartial_apply, eucCoordPartial_apply]
  have hC2 : ContDiff ℝ 2 (u : EuclideanSpace ℝ (Fin n) → ℂ) :=
    u.contMDiff.contDiff.of_le (by simp)
  have hsym := (hC2.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ)) z :=
    (u.contMDiff.contDiff.fderiv_right (by simp)).differentiable one_ne_zero z
  have h1 : fderiv ℝ (fun w ↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ) w
      (EuclideanSpace.single j 1)) z (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ)) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  have h2 : fderiv ℝ (fun w ↦ fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ) w
      (EuclideanSpace.single i 1)) z (EuclideanSpace.single j 1) =
      fderiv ℝ (fderiv ℝ (u : EuclideanSpace ℝ (Fin n) → ℂ)) z
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  change fderiv ℝ (fun w ↦ fderiv ℝ (⇑u) w (EuclideanSpace.single j 1)) z
      (EuclideanSpace.single i 1) =
    fderiv ℝ (fun w ↦ fderiv ℝ (⇑u) w (EuclideanSpace.single i 1)) z
      (EuclideanSpace.single j 1)
  rw [h1, h2, hsym.eq]

private theorem eucCoordPartial_ofReal (n : ℕ) (i : Fin n) (u : EucRFun n)
    (z : EuclideanSpace ℝ (Fin n)) :
    eucCoordPartial n i (ContMDiffMap.ofReal u) z =
      ((TauCeti.lineDerivation ℝ (EuclideanSpace.basisFun (Fin n) ℝ i) u z : ℝ) : ℂ) := by
  rw [TauCeti.lineDerivation_apply_apply, eucCoordPartial_apply]
  have hcomp : ((ContMDiffMap.ofReal u : EucCFun n) : EuclideanSpace ℝ (Fin n) → ℂ) =
      Complex.ofRealCLM ∘ ⇑u := by
    ext w
    simp [ContMDiffMap.ofReal_apply]
  rw [hcomp, fderiv_comp z Complex.ofRealCLM.differentiableAt
    (u.contMDiff.contDiff.differentiable (by simp)).differentiableAt,
    ContinuousLinearMap.comp_apply, Complex.ofRealCLM.fderiv, Complex.ofRealCLM_apply,
    EuclideanSpace.basisFun_apply]

private theorem eucMultiIndexDeriv_ofReal (n : ℕ) (I : Fin n → ℕ) (u : EucRFun n)
    (z : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.multiIndexDeriv (eucCoordPartial n) (commute_eucCoordPartial n) I)
        (ContMDiffMap.ofReal u) z =
      (((TauCeti.multiIndexDeriv
          (fun i ↦ TauCeti.lineDerivation ℝ (EuclideanSpace.basisFun (Fin n) ℝ i))
          (fun _ _ ↦ TauCeti.commute_lineDerivation _ _) I) u z : ℝ) : ℂ) := by
  have hrec : ∀ (k : ℕ) (J : Fin n → ℕ), ∑ j, J j = k → ∀ (g : EucRFun n) w,
      (TauCeti.multiIndexDeriv (eucCoordPartial n) (commute_eucCoordPartial n) J)
          (ContMDiffMap.ofReal g) w =
        (((TauCeti.multiIndexDeriv
            (fun i ↦ TauCeti.lineDerivation ℝ (EuclideanSpace.basisFun (Fin n) ℝ i))
            (fun _ _ ↦ TauCeti.commute_lineDerivation _ _) J) g w : ℝ) : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro J hJ g w
      have hJ0 : J = 0 := by
        ext j
        exact Nat.eq_zero_of_le_zero
          (hJ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      subst hJ0
      simp
    | succ k ih =>
      intro J hJ g w
      obtain ⟨i, J', hJ_eq, hJ'_sum⟩ := exists_split_of_sum_eq_succ hJ
      rw [hJ_eq, TauCeti.multiIndexDeriv_add_single, TauCeti.multiIndexDeriv_add_single,
        mul_apply_eq_comp, mul_apply_eq_comp, Derivation.coeFn_coe, Derivation.coeFn_coe]
      have h1 : ContMDiffMap.ofReal
            ((TauCeti.lineDerivation ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)) g) =
          (eucCoordPartial n i) (ContMDiffMap.ofReal g) := by
        ext y
        rw [ContMDiffMap.ofReal_apply, eucCoordPartial_ofReal]
      rw [← h1]
      exact ih J' hJ'_sum ((TauCeti.lineDerivation ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)) g) w
  exact hrec (∑ j, I j) I rfl u z

private theorem ofReal_smul_eq {n : ℕ} (r : ℝ) (u : EucRFun n) :
    ContMDiffMap.ofReal (r • u) = (r : ℂ) • ContMDiffMap.ofReal u := by
  ext w
  rw [ContMDiffMap.ofReal_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply]

private noncomputable def rePartLinear {n : ℕ} (Q : Module.End ℂ (EucCFun n)) :
    Module.End ℝ (EucRFun n) where
  toFun u := (Q (ContMDiffMap.ofReal u)).re
  map_add' u₁ u₂ := by simp
  map_smul' r u := by
    ext z
    simp only [RingHom.id_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContMDiffMap.re_apply]
    rw [ofReal_smul_eq, map_smul, ContMDiffMap.complex_smul_apply]
    simp

private noncomputable def imPartLinear {n : ℕ} (Q : Module.End ℂ (EucCFun n)) :
    Module.End ℝ (EucRFun n) where
  toFun u := (Q (ContMDiffMap.ofReal u)).im
  map_add' u₁ u₂ := by simp
  map_smul' r u := by
    ext z
    simp only [RingHom.id_apply, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
      ContMDiffMap.im_apply]
    rw [ofReal_smul_eq, map_smul, ContMDiffMap.complex_smul_apply]
    simp

private theorem eucDiffOp_eq_coordinateOperator {n d : ℕ}
    (P : Module.End ℂ (EucCFun n))
    (hP : P ∈ TauCeti.differentialOperators ℂ (EucCFun n) (EucCFun n) (EucCFun n) d) :
    ∃ c : (Fin n → ℕ) → EucCFun n,
      P = TauCeti.coordinateOperator (eucCoordPartial n) (commute_eucCoordPartial n) d c := by
  let b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hcomm_re_im : ∀ (k : ℕ) (Q : Module.End ℂ (EucCFun n)),
      Q ∈ TauCeti.differentialOperators ℂ (EucCFun n) (EucCFun n) (EucCFun n) k →
      ∀ a : Fin (k + 1) → EucRFun n,
        (List.ofFn fun i ↦ TauCeti.smulCommutator ℝ (a i)).prod (rePartLinear Q) = 0 ∧
        (List.ofFn fun i ↦ TauCeti.smulCommutator ℝ (a i)).prod (imPartLinear Q) = 0 := by
    intro k
    induction k with
    | zero =>
      intro Q hQ a
      constructor <;>
      · ext u z
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          TauCeti.smulCommutator_apply_apply, rePartLinear, imPartLinear, LinearMap.coe_mk,
          AddHom.coe_mk, ContMDiffMap.re_apply, ContMDiffMap.im_apply, ContMDiffMap.coe_sub,
          Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul, LinearMap.zero_apply,
          ContMDiffMap.coe_zero, Pi.zero_apply]
        have hQ0 := TauCeti.mem_differentialOperators_zero_iff.mp hQ
          (ContMDiffMap.ofReal (a 0)) (ContMDiffMap.ofReal u)
        have hof : ContMDiffMap.ofReal (a 0 * u) =
            ContMDiffMap.ofReal (a 0) * ContMDiffMap.ofReal u := map_mul _ _ _
        rw [hof]
        simp only [smul_eq_mul] at hQ0
        rw [hQ0, ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.ofReal_apply]
        simp
    | succ k ih =>
      intro Q hQ a
      let Q' : Module.End ℂ (EucCFun n) :=
        TauCeti.smulCommutator ℂ (ContMDiffMap.ofReal (a (Fin.last (k + 1)))) Q
      have hQ' : Q' ∈ TauCeti.differentialOperators ℂ (EucCFun n) (EucCFun n) (EucCFun n) k :=
        TauCeti.smulCommutator_mem_differentialOperators (R := ℂ) hQ _
      obtain ⟨hih_re, hih_im⟩ := ih Q' hQ' (fun i ↦ a i.castSucc)
      let φ : EucRFun n → Module.End ℝ (Module.End ℝ (EucRFun n)) :=
        fun g ↦ TauCeti.smulCommutator ℝ g
      have hcons : (List.ofFn fun i : Fin (k + 2) ↦ φ (a i)).prod =
          (List.ofFn fun i : Fin (k + 1) ↦ φ (a i.castSucc)).prod *
            φ (a (Fin.last (k + 1))) := by
        rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
      have hcomm_last_re : φ (a (Fin.last (k + 1))) (rePartLinear Q) = rePartLinear Q' := by
        ext u z
        simp only [φ, Q', rePartLinear, TauCeti.smulCommutator_apply_apply, LinearMap.coe_mk,
          AddHom.coe_mk, ContMDiffMap.re_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
          ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul, map_mul, ContMDiffMap.ofReal_apply]
        simp
      have hcomm_last_im : φ (a (Fin.last (k + 1))) (imPartLinear Q) = imPartLinear Q' := by
        ext u z
        simp only [φ, Q', imPartLinear, TauCeti.smulCommutator_apply_apply, LinearMap.coe_mk,
          AddHom.coe_mk, ContMDiffMap.im_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
          ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul, map_mul, ContMDiffMap.ofReal_apply]
        simp
      constructor
      · change (List.ofFn fun i : Fin (k + 2) ↦ φ (a i)).prod (rePartLinear Q) = 0
        rw [hcons, mul_apply_eq_comp, hcomm_last_re]
        exact hih_re
      · change (List.ofFn fun i : Fin (k + 2) ↦ φ (a i)).prod (imPartLinear Q) = 0
        rw [hcons, mul_apply_eq_comp, hcomm_last_im]
        exact hih_im
  have hP_re :
      rePartLinear P ∈ TauCeti.differentialOperators ℝ (EucRFun n) (EucRFun n) (EucRFun n) d :=
    (TauCeti.mem_differentialOperators_iff_forall_list_prod).mpr
      fun a ↦ (hcomm_re_im d P hP a).1
  have hP_im :
      imPartLinear P ∈ TauCeti.differentialOperators ℝ (EucRFun n) (EucRFun n) (EucRFun n) d :=
    (TauCeti.mem_differentialOperators_iff_forall_list_prod).mpr
      fun a ↦ (hcomm_re_im d P hP a).2
  have hre_eq := b.eq_coordinateOperator_coordinateCoeff hP_re
  have him_eq := b.eq_coordinateOperator_coordinateCoeff hP_im
  let c : (Fin n → ℕ) → EucCFun n := fun I ↦
    ContMDiffMap.ofReal (TauCeti.coordinateCoeff b.smoothCoord (rePartLinear P) I) +
      Complex.I • ContMDiffMap.ofReal (TauCeti.coordinateCoeff b.smoothCoord (imPartLinear P) I)
  refine ⟨c, ?_⟩
  ext u z
  have hu : u = ContMDiffMap.ofReal u.re + Complex.I • ContMDiffMap.ofReal u.im :=
    (ContMDiffMap.ofReal_re_add_I_smul_im u).symm
  conv_lhs => rw [hu]
  rw [map_add, map_smul, ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply]
  have hre_val : (P (ContMDiffMap.ofReal u.re)) z =
      ((rePartLinear P u.re z : ℝ) : ℂ) + Complex.I * ((imPartLinear P u.re z : ℝ) : ℂ) := by
    simpa [rePartLinear, imPartLinear, mul_comm] using
      (Complex.re_add_im (P (ContMDiffMap.ofReal u.re) z)).symm
  have him_val : (P (ContMDiffMap.ofReal u.im)) z =
      ((rePartLinear P u.im z : ℝ) : ℂ) + Complex.I * ((imPartLinear P u.im z : ℝ) : ℂ) := by
    simpa [rePartLinear, imPartLinear, mul_comm] using
      (Complex.re_add_im (P (ContMDiffMap.ofReal u.im) z)).symm
  rw [hre_val, him_val, hre_eq, him_eq]
  have hb_coe : ∀ i, b i = EuclideanSpace.basisFun (Fin n) ℝ i := fun _ ↦ rfl
  simp only [hb_coe, TauCeti.coordinateOperator_apply, Finset.sum_apply, ContMDiffMap.coe_sum,
    smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply, c, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  have hu_coord : ∀ I,
      (TauCeti.multiIndexDeriv (eucCoordPartial n) (commute_eucCoordPartial n) I) u z =
        (TauCeti.multiIndexDeriv (eucCoordPartial n) (commute_eucCoordPartial n) I)
            (ContMDiffMap.ofReal u.re) z +
          Complex.I * (TauCeti.multiIndexDeriv (eucCoordPartial n) (commute_eucCoordPartial n) I)
            (ContMDiffMap.ofReal u.im) z := by
    intro I
    conv_lhs => rw [hu]
    rw [LinearMap.map_add, LinearMap.map_smul, ContMDiffMap.coe_add, Pi.add_apply,
      ContMDiffMap.complex_smul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr (M := ℂ) rfl fun I _ ↦ ?_
  rw [hu_coord I, ← eucMultiIndexDeriv_ofReal n I u.re z, ← eucMultiIndexDeriv_ofReal n I u.im z,
    ContMDiffMap.coe_add, Pi.add_apply, ContMDiffMap.complex_smul_apply,
    ContMDiffMap.ofReal_apply, ContMDiffMap.ofReal_apply]
  ring

private theorem contMDiff_eucTargetBumpExtend {n : ℕ}
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {z₀ : EuclideanSpace ℝ (Fin n)}
    (β : SmoothBumpFunction (𝓡 n) z₀) (hβ : tsupport β ⊆ (V : Set _))
    (g : SmoothCFun n V) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞
      (fun z : EuclideanSpace ℝ (Fin n) ↦ (β z : ℂ) * Function.extend Subtype.val g 0 z) := by
  refine contMDiff_of_tsupport fun z hz ↦ ?_
  have hzV : z ∈ (V : Set _) := by
    apply hβ
    refine closure_mono (fun w hw ↦ ?_) hz
    rw [Function.mem_support] at hw ⊢
    intro hβw
    apply hw
    simp [hβw]
  have hgc : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (Function.extend Subtype.val g 0) V :=
    ContMDiffMap.contMDiffOn_extend V g 0
  have hprod : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞
      (fun w : EuclideanSpace ℝ (Fin n) ↦ (β w : ℂ) * Function.extend Subtype.val g 0 w) z :=
    (Complex.ofRealCLM.contMDiff.contMDiffAt.comp z
      (β.contMDiffAt.of_le (mod_cast le_top))).mul
      (hgc.contMDiffAt (V.isOpen.mem_nhds hzV))
  exact hprod

private noncomputable def eucTargetBumpExtend {n : ℕ}
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {z₀ : EuclideanSpace ℝ (Fin n)}
    (β : SmoothBumpFunction (𝓡 n) z₀) (hβ : tsupport β ⊆ (V : Set _))
    (g : SmoothCFun n V) : EucCFun n :=
  ⟨fun z ↦ (β z : ℂ) * Function.extend Subtype.val g 0 z,
    contMDiff_eucTargetBumpExtend β hβ g⟩

private theorem eucTargetBumpExtend_eventuallyEq {n : ℕ}
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {z₀ : EuclideanSpace ℝ (Fin n)}
    (β : SmoothBumpFunction (𝓡 n) z₀) (hβ : tsupport β ⊆ (V : Set _))
    (g : SmoothCFun n V) :
    ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧ z₀ ∈ W ∧
      ∀ z ∈ W, ∃ hzV : z ∈ (V : Set _), eucTargetBumpExtend β hβ g z = g ⟨z, hzV⟩ := by
  obtain ⟨W, hW1, hWo, hz₀W⟩ := _root_.eventually_nhds_iff.mp
    (Filter.inter_mem β.eventuallyEq_one (V.isOpen.mem_nhds
      (hβ (subset_tsupport _ β.c_mem_support))))
  refine ⟨W, hWo, hz₀W, fun z hz ↦ ⟨(hW1 z hz).2, ?_⟩⟩
  change (β z : ℂ) * Function.extend Subtype.val g 0 z = g ⟨z, (hW1 z hz).2⟩
  have hβz : β z = 1 := (hW1 z hz).1
  rw [hβz, Complex.ofReal_one, one_mul,
    Subtype.val_injective.extend_apply g 0 ⟨z, (hW1 z hz).2⟩]

@[simp]
private theorem eucTargetBumpExtend_apply {n : ℕ}
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {z₀ : EuclideanSpace ℝ (Fin n)}
    (β : SmoothBumpFunction (𝓡 n) z₀) (hβ : tsupport β ⊆ (V : Set _))
    (g : SmoothCFun n V) (z : EuclideanSpace ℝ (Fin n)) :
    eucTargetBumpExtend β hβ g z = (β z : ℂ) * Function.extend Subtype.val g 0 z :=
  rfl

private noncomputable def bumpExtendLinear {n : ℕ}
    {V : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {z₀ : EuclideanSpace ℝ (Fin n)}
    (β : SmoothBumpFunction (𝓡 n) z₀) (hβ : tsupport β ⊆ (V : Set _))
    (T : EucCFun n →ₗ[ℂ] SmoothCFun n V) : Module.End ℂ (EucCFun n) where
  toFun u := eucTargetBumpExtend β hβ (T u)
  map_add' u₁ u₂ := by
    ext z
    simp only [eucTargetBumpExtend_apply, ContMDiffMap.coe_add, Pi.add_apply]
    by_cases hz : z ∈ (V : Set _)
    · rw [Subtype.val_injective.extend_apply (T (u₁ + u₂)) 0 ⟨z, hz⟩,
        Subtype.val_injective.extend_apply (T u₁) 0 ⟨z, hz⟩,
        Subtype.val_injective.extend_apply (T u₂) 0 ⟨z, hz⟩,
        map_add, ContMDiffMap.coe_add, Pi.add_apply]
      ring
    · have h0 : β z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hβ h)
      simp [h0]
  map_smul' c u := by
    ext z
    simp only [RingHom.id_apply, ContMDiffMap.complex_smul_apply, eucTargetBumpExtend_apply]
    by_cases hz : z ∈ (V : Set _)
    · rw [Subtype.val_injective.extend_apply (T (c • u)) 0 ⟨z, hz⟩,
        Subtype.val_injective.extend_apply (T u) 0 ⟨z, hz⟩,
        map_smul, ContMDiffMap.complex_smul_apply]
      ring
    · have h0 : β z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hβ h)
      simp [h0]

/-- Any differential operator `D ∈ DiffOp n (chartOpens e)` of order at most `d` coincides on a
sufficiently small coordinate ball `Metric.ball (e x₀) r ⊆ e.target` around `x₀ ∈ e.source` with a
coordinate differential operator `coordDiffOp e he d c`. -/
theorem exists_ball_eq_coordDiffOp [T2Space M] [IsManifold (𝓡 n) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M)
    (x₀ : M) (hx₀ : x₀ ∈ e.source) (D : DiffOp n (chartOpens e))
    {d : ℕ} (hd : D.1 ∈ TauCeti.differentialOperators ℂ (SmoothCFun n (chartOpens e))
      (SmoothCFun n (chartOpens e)) (SmoothCFun n (chartOpens e)) d) :
    ∃ (r : ℝ) (c : (Fin n → ℕ) → SmoothCFun n (chartOpens e)),
      0 < r ∧ Metric.ball (e x₀) r ⊆ e.target ∧
      ∀ (f : SmoothCFun n (chartOpens e)) (x : chartOpens e),
        e x.1 ∈ Metric.ball (e x₀) r →
        D.1 f x = (coordDiffOp e he d c).1 f x := by
  obtain ⟨β, -, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := e x₀)).mem_iff.mp
      (e.open_target.mem_nhds (e.map_source hx₀))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem β.eventuallyEq_one (e.open_target.mem_nhds (e.map_source hx₀)))
  have hchart_cont : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x : chartOpens e ↦ e x.1) := by
    have h1 : ContMDiff (𝓡 n) (𝓡 n) ∞ (fun x : chartOpens e ↦
        ((e.toDiffeomorphSourceTarget he) x : EuclideanSpace ℝ (Fin n))) :=
      contMDiff_subtype_val.comp (e.toDiffeomorphSourceTarget he).contMDiff
    exact h1.congr fun x ↦ (OpenPartialHomeomorph.toDiffeomorphSourceTarget_apply_coe e he x).symm
  let chartMap : C^∞⟮𝓡 n, chartOpens e; 𝓡 n, EuclideanSpace ℝ (Fin n)⟯ :=
    ⟨fun x : chartOpens e ↦ e x.1, hchart_cont⟩
  let pullToChart : EucCFun n →ₐ[ℂ] SmoothCFun n (chartOpens e) :=
    ContMDiffMap.compRightComplexAlgHom chartMap
  have hpull_apply : ∀ (u : EucCFun n) (x : chartOpens e), pullToChart u x = u (e x.1) := by
    intro u x
    rw [ContMDiffMap.compRightComplexAlgHom_apply]
    rfl
  let pushToTarget : SmoothCFun n (chartOpens e) →ₐ[ℂ] SmoothCFun n (chartTargetOpens e) :=
    { toFun := chartPullbackSymm e he
      map_one' := by ext z; rfl
      map_mul' := fun f g ↦ by ext z; rfl
      map_zero' := by ext z; rfl
      map_add' := fun f g ↦ by ext z; rfl
      commutes' := fun c ↦ by
        ext z
        rw [TauCeti.algebraMap_eq_complexSmoothConstants,
          TauCeti.algebraMap_eq_complexSmoothConstants, chartPullbackSymm_apply,
          TauCeti.complexSmoothConstants_apply, TauCeti.complexSmoothConstants_apply] }
  have hpush_pull : ∀ (u : EucCFun n) (z : chartTargetOpens e),
      pushToTarget (pullToChart u) z = u z.1 := by
    intro u z
    change pullToChart u ⟨e.symm z.1, e.map_target z.2⟩ = u z.1
    rw [hpull_apply, e.right_inv z.2]
  have hβ' : tsupport β ⊆ (chartTargetOpens e : Set _) := hβ
  let wrapOp (Q : DiffOp n (chartOpens e)) : Module.End ℂ (EucCFun n) :=
    bumpExtendLinear β hβ' (pushToTarget.toLinearMap.comp (Q.1.comp pullToChart.toLinearMap))
  have hP : wrapOp D ∈ TauCeti.differentialOperators ℂ (EucCFun n) (EucCFun n) (EucCFun n) d := by
    have hcomm : ∀ (k : ℕ) (Q : DiffOp n (chartOpens e)),
        Q.1 ∈ TauCeti.differentialOperators ℂ (SmoothCFun n (chartOpens e))
          (SmoothCFun n (chartOpens e)) (SmoothCFun n (chartOpens e)) k →
        ∀ a : Fin (k + 1) → EucCFun n,
          (List.ofFn fun i ↦ TauCeti.smulCommutator ℂ (a i)).prod (wrapOp Q) = 0 := by
      intro k
      induction k with
      | zero =>
        intro Q hQ a
        ext u z
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
          TauCeti.smulCommutator_apply_apply, wrapOp, bumpExtendLinear, LinearMap.coe_mk,
          AddHom.coe_mk, LinearMap.comp_apply, AlgHom.toLinearMap_apply, eucTargetBumpExtend_apply,
          ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul, Pi.mul_apply, smul_eq_mul,
          LinearMap.zero_apply, ContMDiffMap.coe_zero, Pi.zero_apply]
        by_cases hz : z ∈ e.target
        · rw [Subtype.val_injective.extend_apply (pushToTarget (Q.1 (pullToChart (a 0 * u))))
              0 ⟨z, hz⟩,
            Subtype.val_injective.extend_apply (pushToTarget (Q.1 (pullToChart u)))
              0 ⟨z, hz⟩,
            map_mul]
          have hQ0 := TauCeti.mem_differentialOperators_zero_iff.mp hQ
            (pullToChart (a 0)) (pullToChart u)
          simp only [smul_eq_mul] at hQ0
          rw [hQ0]
          change (β z : ℂ) *
              (chartPullbackSymm e he (pullToChart (a 0) * Q.1 (pullToChart u))) ⟨z, hz⟩ -
            (a 0) z * ((β z : ℂ) * (pushToTarget (Q.1 (pullToChart u))) ⟨z, hz⟩) = 0
          rw [chartPullbackSymm_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
            hpull_apply (a 0), e.right_inv hz]
          change (β z : ℂ) * ((a 0) z * (pushToTarget (Q.1 (pullToChart u))) ⟨z, hz⟩) -
            (a 0) z * ((β z : ℂ) * (pushToTarget (Q.1 (pullToChart u))) ⟨z, hz⟩) = 0
          ring
        · have h0 : β z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hβ h)
          simp [h0]
      | succ k ih =>
        intro Q hQ a
        let Q_comm : DiffOp n (chartOpens e) :=
          Q * leftMulDiffOp (pullToChart (a (Fin.last (k + 1)))) -
            leftMulDiffOp (pullToChart (a (Fin.last (k + 1)))) * Q
        have hQ_comm_eq : Q_comm.1 =
            TauCeti.smulCommutator ℂ (pullToChart (a (Fin.last (k + 1)))) Q.1 := by
          ext u' x'
          rw [TauCeti.smulCommutator_apply_apply]
          simp only [Q_comm, Subalgebra.coe_sub, Subalgebra.coe_mul, LinearMap.sub_apply,
            mul_apply_eq_comp, leftMulDiffOp_apply, smul_eq_mul, ContMDiffMap.coe_sub, Pi.sub_apply]
        let φ : EucCFun n → Module.End ℂ (Module.End ℂ (EucCFun n)) :=
          fun g ↦ TauCeti.smulCommutator ℂ g
        have hcons : (List.ofFn fun i : Fin (k + 2) ↦ φ (a i)).prod =
            (List.ofFn fun i : Fin (k + 1) ↦ φ (a i.castSucc)).prod *
              φ (a (Fin.last (k + 1))) := by
          rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
        have hcomm_last : φ (a (Fin.last (k + 1))) (wrapOp Q) = wrapOp Q_comm := by
          ext u z
          simp only [φ, hQ_comm_eq, wrapOp, bumpExtendLinear, TauCeti.smulCommutator_apply_apply,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
            eucTargetBumpExtend_apply, ContMDiffMap.coe_sub, Pi.sub_apply, ContMDiffMap.coe_mul,
            Pi.mul_apply, smul_eq_mul]
          by_cases hz : z ∈ e.target
          · rw [Subtype.val_injective.extend_apply
                (pushToTarget (Q.1 (pullToChart (a (Fin.last (k + 1)) * u)))) 0 ⟨z, hz⟩,
              Subtype.val_injective.extend_apply
                (pushToTarget (Q.1 (pullToChart u))) 0 ⟨z, hz⟩,
              Subtype.val_injective.extend_apply
                (pushToTarget (Q.1 (pullToChart (a (Fin.last (k + 1))) * pullToChart u) -
                  pullToChart (a (Fin.last (k + 1))) * Q.1 (pullToChart u))) 0 ⟨z, hz⟩,
              map_mul]
            change (β z : ℂ) *
                (chartPullbackSymm e he
                  (Q.1 (pullToChart (a (Fin.last (k + 1))) * pullToChart u))) ⟨z, hz⟩ -
              (a (Fin.last (k + 1))) z *
                ((β z : ℂ) * (chartPullbackSymm e he (Q.1 (pullToChart u))) ⟨z, hz⟩) =
              (β z : ℂ) *
                (chartPullbackSymm e he
                  (Q.1 (pullToChart (a (Fin.last (k + 1))) * pullToChart u) -
                    pullToChart (a (Fin.last (k + 1))) * Q.1 (pullToChart u))) ⟨z, hz⟩
            simp only [chartPullbackSymm_apply, ContMDiffMap.coe_sub, Pi.sub_apply,
              ContMDiffMap.coe_mul, Pi.mul_apply, hpull_apply (a (Fin.last (k + 1))),
              e.right_inv hz]
            ring
          · have h0 : β z = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hz (hβ h)
            simp [h0]
        change (List.ofFn fun i : Fin (k + 2) ↦ φ (a i)).prod (wrapOp Q) = 0
        rw [hcons, mul_apply_eq_comp, hcomm_last]
        exact ih Q_comm
          (hQ_comm_eq ▸ TauCeti.smulCommutator_mem_differentialOperators (R := ℂ) hQ _)
          (fun i ↦ a i.castSucc)
    exact (TauCeti.mem_differentialOperators_iff_forall_list_prod).mpr (hcomm d D hd)
  obtain ⟨c_E, hP_coord⟩ := eucDiffOp_eq_coordinateOperator (wrapOp D) hP
  refine ⟨r, fun I ↦ pullToChart (c_E I), hr_pos, fun z hz ↦ (hr_sub hz).2, fun f x hx ↦ ?_⟩
  obtain ⟨β₂, -, hβ₂⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) (c := e x.1)).mem_iff.mp
      (Metric.isOpen_ball.mem_nhds hx)
  have hβ₂' : tsupport β₂ ⊆ (chartTargetOpens e : Set _) := hβ₂.trans fun z hz ↦ (hr_sub hz).2
  obtain ⟨W₂, hW₂o, hexW₂, hW₂⟩ :=
    eucTargetBumpExtend_eventuallyEq β₂ hβ₂' (pushToTarget f)
  let u : EucCFun n := eucTargetBumpExtend β₂ hβ₂' (pushToTarget f)
  have hPu : wrapOp D u (e x.1) = D.1 (pullToChart u) x := by
    simp only [wrapOp, bumpExtendLinear, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, eucTargetBumpExtend_apply]
    have hβ_one : β (e x.1) = 1 := (hr_sub hx).1
    rw [hβ_one, Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply (pushToTarget (D.1 (pullToChart u)))
        0 ⟨e x.1, e.map_source x.2⟩]
    change (D.1 (pullToChart u)) ⟨e.symm (e x.1), e.map_target (e.map_source x.2)⟩ =
      (D.1 (pullToChart u)) x
    congr 1
    exact Subtype.ext (e.left_inv x.2)
  have hD_u_f : D.1 (pullToChart u) x = D.1 f x := by
    have hsub := diffOp_apply_eq_zero_of_eventuallyEq D (f := pullToChart u - f) (x := x) (by
      have he_cont : Continuous fun y : chartOpens e ↦ e y.1 := e.continuousOn.domRestrict
      have hnhds : {y : chartOpens e | e y.1 ∈ W₂} ∈ 𝓝 x :=
        he_cont.continuousAt.preimage_mem_nhds (hW₂o.mem_nhds hexW₂)
      filter_upwards [hnhds] with y hy
      simp only [ContMDiffMap.coe_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
      obtain ⟨hyV, hy_eq⟩ := hW₂ (e y.1) hy
      rw [hpull_apply u y, hy_eq]
      change f ⟨e.symm (e y.1), e.map_target hyV⟩ = f y
      congr 1
      exact Subtype.ext (e.left_inv y.2))
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
    exact hsub
  have hderiv_match : ∀ (k : ℕ) (J : Fin n → ℕ), ∑ j, J j = k →
      ∀ (u' : EucCFun n) (f' : SmoothCFun n (chartOpens e)),
      (∀ z (hz : z ∈ W₂), ∃ hzV : z ∈ (chartTargetOpens e : Set _),
        u' z = pushToTarget f' ⟨z, hzV⟩) →
      ∀ z (hz : z ∈ W₂),
      (TauCeti.multiIndexDeriv (eucCoordPartial n) (commute_eucCoordPartial n) J) u' z =
        (TauCeti.multiIndexDeriv (coordPartial e he) (commute_coordPartial e he) J) f'
          ⟨e.symm z, e.map_target (hW₂ z hz).1⟩ := by
    intro k
    induction k with
    | zero =>
      intro J hJ u' f' hu' z hz
      have hJ0 : J = 0 := by
        ext j
        exact Nat.eq_zero_of_le_zero
          (hJ ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j))
      subst hJ0
      simp only [TauCeti.multiIndexDeriv_zero, one_apply_eq_self]
      obtain ⟨hzV, hzu'⟩ := hu' z hz
      rw [hzu']
      rfl
    | succ k ih =>
      intro J hJ u' f' hu' z hz
      obtain ⟨i, J', hJ_eq, hJ'_sum⟩ := exists_split_of_sum_eq_succ hJ
      rw [hJ_eq, TauCeti.multiIndexDeriv_add_single, TauCeti.multiIndexDeriv_add_single,
        mul_apply_eq_comp, mul_apply_eq_comp]
      have h1_ev : ∀ w (hw : w ∈ W₂), ∃ hwV : w ∈ (chartTargetOpens e : Set _),
          (eucCoordPartial n i) u' w =
            pushToTarget ((coordPartial e he i) f') ⟨w, hwV⟩ := by
        intro w hw
        obtain ⟨hwV, _⟩ := hu' w hw
        refine ⟨hwV, ?_⟩
        have hext_w : (u' : EuclideanSpace ℝ (Fin n) → ℂ) =ᶠ[𝓝 w]
            Function.extend Subtype.val (chartPullbackSymm e he f') 0 := by
          filter_upwards [hW₂o.mem_nhds hw] with q hq
          obtain ⟨hqV, hqu'⟩ := hu' q hq
          rw [hqu',
            Subtype.val_injective.extend_apply (chartPullbackSymm e he f') 0 ⟨q, hqV⟩]
          rfl
        change fderiv ℝ u' w (EuclideanSpace.single i 1) =
          ((coordPartial e he i) f') ⟨e.symm w, e.map_target hwV⟩
        rw [hext_w.fderiv_eq, coordPartial_apply, e.right_inv hwV]
        rfl
      exact ih J' hJ'_sum ((eucCoordPartial n i) u') ((coordPartial e he i) f') h1_ev z hz
  calc D.1 f x
      = D.1 (pullToChart u) x := hD_u_f.symm
    _ = wrapOp D u (e x.1) := hPu.symm
    _ = (TauCeti.coordinateOperator (eucCoordPartial n) (commute_eucCoordPartial n) d c_E)
          u (e x.1) := by
        rw [hP_coord]
    _ = (coordDiffOp e he d fun I ↦ pullToChart (c_E I)).1 f x := by
        rw [coordDiffOp_apply]
        simp only [TauCeti.coordinateOperator_apply, Finset.sum_apply, ContMDiffMap.coe_sum,
          smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
        have hc_eq : (pullToChart (c_E I)) x = c_E I (e x.1) := hpull_apply (c_E I) x
        have hd_eq := hderiv_match (∑ j, I j) I rfl u f hW₂ (e x.1) hexW₂
        have hx_symm : (⟨e.symm (e x.1), e.map_target (hW₂ (e x.1) hexW₂).1⟩ : chartOpens e) = x :=
          Subtype.ext (e.left_inv x.2)
        rw [hx_symm] at hd_eq
        rw [hc_eq, hd_eq]

end EuclideanDiffOp

end BallChart

end Papers.arxiv_2112_09945
