module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pertti Mattila, "Parabolic rectifiability,
   tangent planes and tangent measures", arXiv:2103.16401 (v4), https://arxiv.org/abs/2103.16401.
   Original paper copyright (c) 2021 Pertti Mattila, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_16401.RectifiabilityDefs
public import Papers.arxiv_2103_16401.SingularHolder

import Mathlib.MeasureTheory.Measure.Prod

/-!
# Weierstrass and Singular-Hölder Vertical Graph Counterexamples

Formalization of Examples 8.1 (`\label{ex}`) and 8.2 (`\label{ex4}`) in Section 8
(`\label{example}`) of Pertti Mattila, *Parabolic rectifiability, tangent planes and tangent
measures* (`arXiv:2103.16401v4`):

1. **Example 8.1 (`\label{ex}`, lines 898–928)**: For $n \ge 1$, the compact vertical
   $(n + 1, 1)$-Lipschitz graph $G$ (`weierstrassGraph`) of `weierstrassHolderFun` over $V_0$ has
   $0 < \mathcal{H}^{n+1}(G) < \infty$, uniform lower $(n + 1)$-Ahlfors regularity, and uniform
   cone/ball separation against all $V \in V(n, n + 1)$, so $G$ admits no parabolic approximate
   tangent $(n + 1)$-plane at any $a \in G$ and is purely LG $(n + 1)$-unrectifiable (not parabolic
   $(n + 1)$-rectifiable).
2. **Example 8.2 (`\label{ex4}`, lines 936–1074)**: For $n \ge 1$, the Borel vertical graph $E$
   (`singularGraph`) of `singularHolderFun` over `singularHolderSet` has
   $0 < \mathcal{H}^{n+1}(E) < \infty$, is vertically parabolic $(n + 1)$-rectifiable, and satisfies
   $\mathcal{H}^{n+1}(E \cap G) = 0$ for every `IsRegularVerticalLipschitzGraph`.

## Source correspondence

* `main.tex` (`arXiv:2103.16401v4`, Section 8 `\label{example}`):
  * Lines 898–928 (`\label{ex}`): `ParabolicSpace.weierstrassGraph`,
    `ParabolicSpace.exists_weierstrassGraph_cone_separation`,
    `ParabolicSpace.not_hasParabolicApproxTangentPlaneAt_weierstrassGraph`,
    `ParabolicSpace.not_isParabolicRectifiable_weierstrassGraph`,
    `ParabolicSpace.exists_lipschitzGraph_not_parabolicRectifiable`.
  * Lines 936–1074 (`\label{ex4}`): `ParabolicSpace.singularGraph`,
    `ParabolicSpace.isParabolicRectifiable_singularGraph`,
    `ParabolicSpace.hausdorffMeasure_singularGraph_inter_eq_zero_of_isRegularVerticalLipschitzGraph`
    (lines 936–1074), and
    `ParabolicSpace.exists_parabolicRectifiable_inter_regularVerticalLipschitzGraph_null`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_16401

open Filter Function LinearMap MeasureTheory Measure Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology RealInnerProductSpace

namespace ParabolicSpace

/-! ### 1. Standard Vertical Coordinate Hyperplane and Vertical Plane Product Measure -/

section VerticalHyperplane
variable {n : ℕ}

private noncomputable def unitVec (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j : Fin n ↦ if j = i then (1 : ℝ) else 0)

@[simp] private lemma unitVec_ofLp (i j : Fin n) :
    (unitVec i).ofLp j = if j = i then 1 else 0 := rfl

private lemma norm_unitVec (i : Fin n) : ‖unitVec i‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have h : ∀ j : Fin n, ‖(unitVec i).ofLp j‖ ^ 2 = if j = i then (1 : ℝ) else 0 := fun j ↦ by
    by_cases hji : j = i <;> simp [hji]
  simp_rw [h]; simp

private lemma inner_unitVec_right (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪y, unitVec i⟫ = y.ofLp i := by
  rw [PiLp.inner_apply]
  have h : ∀ j : Fin n, (unitVec i).ofLp j * y.ofLp j = if j = i then y.ofLp i else 0 :=
    fun j ↦ by by_cases hji : j = i <;> simp [hji]
  simp_rw [RCLike.inner_apply, conj_trivial, h]; simp

/-- The standard vertical coordinate hyperplane
$V_0 = \{p \in \mathbb{P}^n : \forall i : \mathrm{Fin}\, n,\, i.1 = 0 \to p_x(i) = 0\}$. -/
noncomputable def stdVerticalHyperplane (n : ℕ) : Submodule ℝ (ParabolicSpace n) where
  carrier := {p : ParabolicSpace n | ∀ i : Fin n, i.1 = 0 → p.x.ofLp i = 0}
  add_mem' ha hb i hi := by simp [ha i hi, hb i hi]
  zero_mem' _ _ := by simp
  smul_mem' r a ha i hi := by simp [ha i hi]

theorem stdVerticalHyperplane_def (n : ℕ) :
    (stdVerticalHyperplane n : Set (ParabolicSpace n)) =
      {p : ParabolicSpace n | ∀ i : Fin n, i.1 = 0 → p.x.ofLp i = 0} := by rfl

@[simp, grind =] theorem mem_stdVerticalHyperplane {p : ParabolicSpace n} :
    p ∈ stdVerticalHyperplane n ↔ ∀ i : Fin n, i.1 = 0 → p.x.ofLp i = 0 := by rfl

/-- The standard horizontal normal vector $(e_0, 0) \in \mathbb{P}^n$ to `stdVerticalHyperplane n`,
whose $0$-th spatial coordinate is $1$ (when $n \ge 1$) and all other coordinates vanish. -/
noncomputable def stdVerticalNormal (n : ℕ) : ParabolicSpace n :=
  inlLM n (WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then (1 : ℝ) else 0))

theorem stdVerticalNormal_def (n : ℕ) :
    stdVerticalNormal n =
      inlLM n (WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then (1 : ℝ) else 0)) := by rfl

@[simp] theorem stdVerticalNormal_t (n : ℕ) : (stdVerticalNormal n).t = 0 := by rfl

@[simp] theorem stdVerticalNormal_x_ofLp (n : ℕ) (i : Fin n) :
    (stdVerticalNormal n).x.ofLp i = if i.1 = 0 then 1 else 0 := by rfl

private lemma homNorm_smul_stdVerticalNormal_le (c : ℝ) :
    (c • stdVerticalNormal n).homNorm ≤ |c| := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show c • stdVerticalNormal 0 = 0 by ext i; exacts [Fin.elim0 i, by simp], homNorm_zero]
    exact abs_nonneg c
  · have hx : ‖(stdVerticalNormal n).x‖ = 1 := by
      rw [show (stdVerticalNormal n).x = unitVec ⟨0, hn⟩ by ext i; simp [Fin.ext_iff], norm_unitVec]
    rw [homNorm_def, smul_x, smul_t, stdVerticalNormal_t, mul_zero, abs_zero, add_zero,
      Real.sqrt_sq (norm_nonneg _), norm_smul, hx, mul_one, Real.norm_eq_abs]

/-- `stdVerticalNormal n` lies in `orthCompl (stdVerticalHyperplane n)`. -/
theorem stdVerticalNormal_mem_orthCompl (n : ℕ) :
    stdVerticalNormal n ∈ orthCompl (stdVerticalHyperplane n) := by
  rw [mem_orthCompl_iff]; intro q hq
  rw [stdVerticalNormal_t, mul_zero, add_zero, PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i.1 = 0
  · simp [hi, hq i hi]
  · simp [hi]

private lemma orthCompl_stdVerticalHyperplane_eq_span (hn : 1 ≤ n) :
    orthCompl (stdVerticalHyperplane n) = ℝ ∙ stdVerticalNormal n := by
  refine le_antisymm (fun q hq ↦ ?_)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (stdVerticalNormal_mem_orthCompl n))
  rw [mem_orthCompl_iff] at hq
  have hqt : q.t = 0 := by simpa using hq (inrLM n 1) (by intro i _; simp)
  have hqx : ∀ i : Fin n, i.1 ≠ 0 → q.x.ofLp i = 0 := fun i hi ↦ by
    have h0 := hq (inlLM n (unitVec i)) fun j hj ↦ by simp [show j ≠ i from fun h ↦ hi (h ▸ hj)]
    rwa [inlLM_t, zero_mul, add_zero, inlLM_x, real_inner_comm, inner_unitVec_right] at h0
  rw [Submodule.mem_span_singleton]
  refine ⟨q.x.ofLp ⟨0, hn⟩, ?_⟩
  ext i
  · by_cases hi : i.1 = 0
    · cases Fin.ext (a := i) (b := ⟨0, hn⟩) hi; simp
    · simp [hi, hqx i hi]
  · simp [hqt]

/-- For $n \ge 1$, `stdVerticalHyperplane n` is a vertical $(n + 1)$-plane in $\mathbb{P}^n$. -/
theorem isVerticalPlane_stdVerticalHyperplane (hn : 1 ≤ n) :
    IsVerticalPlane n (n + 1) (stdVerticalHyperplane n) := by
  refine ⟨by omega, le_rfl, fun p hp i _ ↦ by simp [mem_verticalAxis.1 hp], ?_⟩
  have hsum := finrank_add_finrank_orthCompl (stdVerticalHyperplane n)
  have hne : stdVerticalNormal n ≠ 0 := fun h ↦
    (zero_ne_one : (0 : ℝ) ≠ 1) (by
      have h0 := congrArg (fun p : ParabolicSpace n ↦ p.x.ofLp ⟨0, hn⟩) h
      simpa using h0.symm)
  rw [orthCompl_stdVerticalHyperplane_eq_span hn, finrank_span_singleton hne] at hsum; omega

/-- For $n \ge 1$, `stdVerticalHyperplane n` is a homogeneous $(n + 1)$-plane in $\mathbb{P}^n$. -/
theorem isHomogeneousPlane_stdVerticalHyperplane (hn : 1 ≤ n) :
    IsHomogeneousPlane n (n + 1) (stdVerticalHyperplane n) :=
  Or.inr (isVerticalPlane_stdVerticalHyperplane hn)

private lemma hausdorffMeasure_singleton_eq_zero {d : ℝ} (hd : 0 < d) (a : ParabolicSpace n) :
    μH[d] ({a} : Set (ParabolicSpace n)) = 0 := by
  simpa [ENNReal.zero_rpow_of_pos hd] using
    (LipschitzWith.const a).hausdorffMeasure_image_le hd.le ({0} : Set (ParabolicSpace n))

private noncomputable def verticalSplitLM (V : Submodule ℝ (ParabolicSpace n)) :
    (spatialSubmodule V × ℝ) →ₗ[ℝ] ParabolicSpace n :=
  (inlLM n).comp ((spatialSubmodule V).subtype.comp (LinearMap.fst ℝ _ _)) +
    (inrLM n).comp (LinearMap.snd ℝ _ _)

@[simp] private lemma verticalSplitLM_x (V : Submodule ℝ (ParabolicSpace n))
    (wt : spatialSubmodule V × ℝ) : (verticalSplitLM V wt).x = wt.1.1 := by simp [verticalSplitLM]

@[simp] private lemma verticalSplitLM_t (V : Submodule ℝ (ParabolicSpace n))
    (wt : spatialSubmodule V × ℝ) : (verticalSplitLM V wt).t = wt.2 := by simp [verticalSplitLM]

private lemma verticalSplitLM_apply (V : Submodule ℝ (ParabolicSpace n))
    (wt : spatialSubmodule V × ℝ) : verticalSplitLM V wt = inlLM n wt.1.1 + inrLM n wt.2 := rfl

private lemma verticalSplitLM_mem {V : Submodule ℝ (ParabolicSpace n)}
    (hTV : verticalAxis n ≤ V) (wt : spatialSubmodule V × ℝ) : verticalSplitLM V wt ∈ V :=
  V.add_mem wt.1.2 (hTV (inrLM_mem_verticalAxis wt.2))

private lemma continuous_verticalSplitLM (V : Submodule ℝ (ParabolicSpace n)) :
    Continuous (verticalSplitLM V) := (verticalSplitLM V).continuous_of_finiteDimensional

private lemma measurableEmbedding_verticalSplitLM (V : Submodule ℝ (ParabolicSpace n)) :
    MeasurableEmbedding (verticalSplitLM V) := by
  let ret : ParabolicSpace n → spatialSubmodule V × ℝ := fun p ↦
    (⟨(spatialSubmodule V).starProjection p.x, (spatialSubmodule V).starProjection_apply_mem p.x⟩,
      p.t)
  have hret : Continuous ret :=
    (((spatialSubmodule V).starProjection.continuous.comp continuous_x).subtype_mk _).prodMk
      continuous_t
  have hleft : LeftInverse ret (verticalSplitLM V) := fun ⟨w, t⟩ ↦
    Prod.ext (Subtype.ext <| by
      change (spatialSubmodule V).starProjection (verticalSplitLM V (w, t)).x = w.1
      rw [verticalSplitLM_x, Submodule.starProjection_eq_self_iff.2 w.2]) (by simp [ret])
  exact (hleft.isClosedEmbedding hret (continuous_verticalSplitLM V)).measurableEmbedding

/-- Up to a positive finite Haar scalar factor, `μH[(n + 1 : ℝ)].restrict V` is the pushforward of
product Lebesgue measure on `spatialSubmodule V × ℝ` along `verticalSplitLM V`. -/
private lemma exists_hausdorffMeasure_restrict_eq_smul_map_prod
    {V : Submodule ℝ (ParabolicSpace n)} (hV : IsVerticalPlane n (n + 1) V) :
    ∃ c : ℝ≥0, 0 < c ∧
      μH[(n + 1 : ℝ)].restrict (V : Set (ParabolicSpace n)) =
        (c : ℝ≥0∞) • Measure.map (verticalSplitLM V)
          ((volume : Measure (spatialSubmodule V)).prod (volume : Measure ℝ)) := by
  let E := spatialSubmodule V × ℝ
  let φ : E →ₗ[ℝ] ParabolicSpace n := verticalSplitLM V
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  have hme : MeasurableEmbedding φ := measurableEmbedding_verticalSplitLM V
  have hx_mem : ∀ p ∈ V, p.x ∈ spatialSubmodule V := fun p hp ↦ by
    rw [mem_spatialSubmodule, show inlLM n p.x = p - inrLM n p.t by ext <;> simp]
    exact V.sub_mem hp (hV.2.2.1 (inrLM_mem_verticalAxis p.t))
  have hran : Set.range φ = (V : Set (ParabolicSpace n)) := by
    ext p; exact ⟨by rintro ⟨wt, rfl⟩; exact verticalSplitLM_mem hV.2.2.1 wt, fun hp ↦
      ⟨(⟨p.x, hx_mem p hp⟩, p.t), by ext <;> dsimp [E, φ] <;> simp⟩⟩
  let ν : Measure E := Measure.comap φ μH[(n + 1 : ℝ)]
  have hmap_ν : Measure.map φ ν = μH[(n + 1 : ℝ)].restrict (V : Set (ParabolicSpace n)) := by
    rw [hme.map_comap, hran]
  let eV : E ≃ₜ V :=
    { toFun := fun wt ↦ ⟨φ wt, verticalSplitLM_mem hV.2.2.1 wt⟩
      invFun := fun q ↦ (⟨q.1.x, hx_mem q.1 q.2⟩, q.1.t)
      left_inv := fun ⟨w, t⟩ ↦ by ext <;> dsimp [E, φ] <;> simp
      right_inv := fun q ↦ Subtype.ext (by ext <;> dsimp [E, φ] <;> simp)
      continuous_toFun := (continuous_verticalSplitLM V).subtype_mk _
      continuous_invFun :=
        ((continuous_x.comp continuous_subtype_val).subtype_mk (fun q ↦ hx_mem q.1 q.2)).prodMk
          (continuous_t.comp continuous_subtype_val) }
  have hhaar_ν : ν.IsAddHaarMeasure :=
    { map_add_left_eq_self := fun u₀ ↦ by
        ext S hS
        rw [Measure.map_apply (measurable_const_add u₀) hS, hme.comap_apply, hme.comap_apply]
        have himg : φ '' ((u₀ + ·) ⁻¹' S) = (-φ u₀ + ·) '' (φ '' S) := by
          ext p; refine ⟨?_, ?_⟩
          · rintro ⟨v, hv, rfl⟩
            exact ⟨φ (u₀ + v), ⟨u₀ + v, hv, rfl⟩,
              by dsimp only; rw [map_add, neg_add_cancel_left]⟩
          · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
            exact ⟨-u₀ + w, by simpa [add_assoc] using hw, by dsimp only; rw [map_add, map_neg]⟩
        rw [himg, (Isometry.of_dist_eq fun a b ↦ dist_add_left (-φ u₀) a b).hausdorffMeasure_image
          (Or.inl (by positivity))]
      lt_top_of_isCompact := fun K hK ↦ by
        rw [hme.comap_apply]
        obtain ⟨R, hR⟩ := (hK.image (continuous_verticalSplitLM V)).isBounded.subset_closedBall
          (0 : ParabolicSpace n)
        refine (measure_mono (t := (V : Set (ParabolicSpace n)) ∩ closedBall 0 (max R 1)) ?_
          ).trans_lt ?_
        · rintro _ ⟨w, hw, rfl⟩; exact ⟨verticalSplitLM_mem hV.2.2.1 w,
            closedBall_subset_closedBall (le_max_left R 1) (hR (mem_image_of_mem φ hw))⟩
        · rw [← hm_cast, hausdorffMeasure_inter_closedBall_eq (Or.inr hV) V.zero_mem
              (by positivity)]
          exact ENNReal.ofReal_lt_top
      open_pos := fun U hU ⟨u₀, hu₀⟩ ↦ by
        rw [hme.comap_apply]
        have hopen : IsOpen ((Subtype.val : V → ParabolicSpace n) ⁻¹' (φ '' U)) := by
          rw [show (Subtype.val : V → ParabolicSpace n) ⁻¹' (φ '' U) = eV '' U by
            ext q; exact ⟨fun ⟨w, hw, hwq⟩ ↦ ⟨w, hw, Subtype.ext hwq⟩,
              fun ⟨w, hw, h⟩ ↦ ⟨w, hw, congrArg Subtype.val h⟩⟩]
          exact eV.isOpenMap U hU
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (eV u₀) ⟨u₀, hu₀, rfl⟩
        refine (lt_of_lt_of_le ?_ (measure_mono
          (s := (V : Set (ParabolicSpace n)) ∩ closedBall (φ u₀) (δ / 2)) fun p hp ↦
            hball (a := ⟨p, hp.1⟩) ((Subtype.dist_eq ⟨p, hp.1⟩ (eV u₀)).trans_lt
              ((mem_closedBall.1 hp.2).trans_lt (half_lt_self hδ))))).ne'
        rw [← hm_cast, hausdorffMeasure_inter_closedBall_eq (Or.inr hV)
          (verticalSplitLM_mem hV.2.2.1 u₀) (half_pos hδ)]
        exact ENNReal.ofReal_pos.2
          (mul_pos (planeBallConst_pos (Or.inr hV)) (pow_pos (half_pos hδ) (n + 1))) }
  let μ₀ : Measure E := (volume : Measure (spatialSubmodule V)).prod (volume : Measure ℝ)
  have hscalar : ∀ {μ : Measure E} [μ.IsAddHaarMeasure],
      ∃ c : ℝ≥0, 0 < c ∧ μ = (c : ℝ≥0∞) • μ₀ := fun {μ} _ ↦
    ⟨addHaarScalarFactor μ μ₀, addHaarScalarFactor_pos_of_isAddHaarMeasure μ μ₀, by
      conv_lhs => rw [isAddLeftInvariant_eq_smul μ μ₀]
      rw [ENNReal.smul_def]⟩
  obtain ⟨c, hc, hν_eq⟩ := @hscalar ν hhaar_ν
  refine ⟨c, hc, ?_⟩
  rw [← hmap_ν, hν_eq, Measure.map_smul _ hme.measurable.aemeasurable]

private lemma mem_coordGraph_iff {T : Set ℝ} {f : ℝ → ℝ} {q : ParabolicSpace n} :
    q ∈ parabolicGraph
        {p : ParabolicSpace n | p ∈ stdVerticalHyperplane n ∧
          (∀ i : Fin n, i.1 ≠ 0 → p.x.ofLp i ∈ Icc 0 1) ∧ p.t ∈ T}
        (fun p ↦ f p.t • stdVerticalNormal n) ↔
      (∀ i : Fin n, i.1 = 0 → q.x.ofLp i = f q.t) ∧
        (∀ i : Fin n, i.1 ≠ 0 → q.x.ofLp i ∈ Icc 0 1) ∧ q.t ∈ T := by
  rw [mem_parabolicGraph]; refine ⟨?_, fun ⟨hq0, hqy, hqt⟩ ↦ ?_⟩
  · rintro ⟨p, ⟨hp0, hpy, hpt⟩, rfl⟩
    have hqt : (p + f p.t • stdVerticalNormal n).t = p.t := by simp
    exact ⟨fun i hi ↦ by simp [hp0 i hi, hi], fun i hi ↦ by simpa [hi] using hpy i hi, by rwa [hqt]⟩
  · let p : ParabolicSpace n :=
      ⟨WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then 0 else q.x.ofLp i), q.t⟩
    refine ⟨p, ⟨fun i hi ↦ by simp [p, hi], fun i hi ↦ by simpa [p, hi] using hqy i hi, hqt⟩, ?_⟩
    ext i; · by_cases hi : i.1 = 0 <;> simp [p, hi, hq0]
    · simp [p]

private lemma lipschitzOnWith_graphMap_of_isParabolicLipschitzGraphFun
    {V : Submodule ℝ (ParabolicSpace n)} {L : ℝ} {A : Set (ParabolicSpace n)}
    {g : ParabolicSpace n → ParabolicSpace n} (hL : 0 ≤ L)
    (hg : IsParabolicLipschitzGraphFun V L A g) :
    LipschitzOnWith (Real.toNNReal (1 + L)) (graphMap g) A :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [Real.coe_toNNReal _ (by positivity), graphMap_apply, graphMap_apply, dist_eq,
      add_sub_add_comm]
    have htri := homNorm_add_le (x - y) (g x - g y)
    rw [← dist_eq, ← dist_eq] at htri
    linarith [(isParabolicLipschitzGraphFun_iff.1 hg).2.2 x hx y hy]

end VerticalHyperplane

/-! ### 2. Example 8.1 (`\label{ex}`): Non-Rectifiable Vertical Lipschitz Graph -/

section ExampleWeierstrass
variable {n : ℕ}

/-- Base cube $A_0 = \{(0, y, t) \in V_0 : y \in [0, 1]^{n-1},\, t \in [0, 1]\}$ in
`stdVerticalHyperplane n` for Example 8.1 (`\label{ex}`). -/
noncomputable def weierstrassGraphDomain (n : ℕ) : Set (ParabolicSpace n) :=
  {p : ParabolicSpace n | p ∈ stdVerticalHyperplane n ∧
    (∀ i : Fin n, i.1 ≠ 0 → p.x.ofLp i ∈ Icc 0 1) ∧ p.t ∈ Icc 0 1}

theorem weierstrassGraphDomain_def (n : ℕ) :
    weierstrassGraphDomain n =
      {p : ParabolicSpace n | p ∈ stdVerticalHyperplane n ∧
        (∀ i : Fin n, i.1 ≠ 0 → p.x.ofLp i ∈ Icc 0 1) ∧ p.t ∈ Icc 0 1} := by rfl

@[simp, grind =] theorem mem_weierstrassGraphDomain {p : ParabolicSpace n} :
    p ∈ weierstrassGraphDomain n ↔
      p ∈ stdVerticalHyperplane n ∧
        (∀ i : Fin n, i.1 ≠ 0 → p.x.ofLp i ∈ Icc 0 1) ∧ p.t ∈ Icc 0 1 := by rfl

/-- Graph function $g_0(p) = (f(p_t), 0, 0)$ of `weierstrassHolderFun` into
`orthCompl (stdVerticalHyperplane n)`. -/
noncomputable def weierstrassGraphFun (n : ℕ) (p : ParabolicSpace n) : ParabolicSpace n :=
  weierstrassHolderFun p.t • stdVerticalNormal n

theorem weierstrassGraphFun_def (n : ℕ) (p : ParabolicSpace n) :
    weierstrassGraphFun n p = weierstrassHolderFun p.t • stdVerticalNormal n := by rfl

/-- The vertical $(n + 1, 1)$-Lipschitz Weierstrass graph
$G = \{(f(t), y, t) \in \mathbb{P}^n : y \in [0, 1]^{n-1},\, t \in [0, 1]\}$ of Example 8.1
(`\label{ex}`). -/
noncomputable def weierstrassGraph (n : ℕ) : Set (ParabolicSpace n) :=
  parabolicGraph (weierstrassGraphDomain n) (weierstrassGraphFun n)

theorem weierstrassGraph_def (n : ℕ) :
    weierstrassGraph n = parabolicGraph (weierstrassGraphDomain n) (weierstrassGraphFun n) := by
  rfl

private lemma weierstrassGraphDomain_subset_closedBall (n : ℕ) :
    weierstrassGraphDomain n ⊆ closedBall (0 : ParabolicSpace n) √((n : ℝ) + 1) := by
  intro p ⟨hp0, hpy, hpt⟩
  rw [mem_closedBall, dist_zero_right, homNorm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hle_i : ∀ i : Fin n, ‖p.x.ofLp i‖ ^ 2 ≤ 1 := fun i ↦ by
    by_cases hi : i.1 = 0
    · simp [hp0 i hi]
    · rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hpy i hi).1, (hpy i hi).2]
  have hsum : (∑ i : Fin n, ‖p.x.ofLp i‖ ^ 2) ≤ (n : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hle_i i).trans_eq (by simp)
  have ht_abs : |p.t| ≤ 1 := by rw [abs_of_nonneg hpt.1]; exact hpt.2
  linarith

private lemma isCompact_weierstrassGraphDomain (n : ℕ) : IsCompact (weierstrassGraphDomain n) := by
  refine (isCompact_closedBall (0 : ParabolicSpace n) √((n : ℝ) + 1)).of_isClosed_subset ?_
    (weierstrassGraphDomain_subset_closedBall n)
  have h2 : IsClosed {p : ParabolicSpace n | ∀ i : Fin n, i.1 ≠ 0 → p.x.ofLp i ∈ Icc 0 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      isClosed_Icc.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_x)
  exact (isClosed_submodule _).inter (h2.inter (isClosed_Icc.preimage continuous_t))

private lemma lipschitzWith_weierstrassGraphFun (n : ℕ) :
    LipschitzWith 1 (weierstrassGraphFun n) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq, dist_eq, weierstrassGraphFun_def,
      weierstrassGraphFun_def, ← sub_smul]
    exact (homNorm_smul_stdVerticalNormal_le _).trans
      ((abs_weierstrassHolderFun_sub_le_sqrt p.t q.t).trans (sqrt_abs_t_le_homNorm (p - q)))

private lemma lipschitzWith_graphMap_weierstrassGraphFun (n : ℕ) :
    LipschitzWith 2 (graphMap (weierstrassGraphFun n)) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by
    have hlip := (lipschitzWith_weierstrassGraphFun n).dist_le_mul p q
    rw [NNReal.coe_one, one_mul] at hlip
    change dist (graphMap (weierstrassGraphFun n) p) (graphMap (weierstrassGraphFun n) q) ≤
      2 * dist p q
    rw [graphMap_apply, graphMap_apply, dist_eq,
      show p + weierstrassGraphFun n p - (q + weierstrassGraphFun n q) =
        (p - q) + (weierstrassGraphFun n p - weierstrassGraphFun n q) by abel]
    have htri := homNorm_add_le (p - q) (weierstrassGraphFun n p - weierstrassGraphFun n q)
    rw [← dist_eq, ← dist_eq] at htri
    linarith

/-- Compactness of `weierstrassGraph n`. -/
theorem isCompact_weierstrassGraph (n : ℕ) : IsCompact (weierstrassGraph n) := by
  rw [weierstrassGraph_def, parabolicGraph_def]
  exact (isCompact_weierstrassGraphDomain n).image
    (lipschitzWith_graphMap_weierstrassGraphFun n).continuous

/-- Borel measurability of `weierstrassGraph n`. -/
theorem measurableSet_weierstrassGraph (n : ℕ) : MeasurableSet (weierstrassGraph n) :=
  (isCompact_weierstrassGraph n).isClosed.measurableSet

/-- `weierstrassGraphFun n` is a $1$-Lipschitz graph function over `stdVerticalHyperplane n`. -/
theorem isParabolicLipschitzGraphFun_weierstrassGraphFun (n : ℕ) :
    IsParabolicLipschitzGraphFun (stdVerticalHyperplane n) 1 (weierstrassGraphDomain n)
      (weierstrassGraphFun n) := by
  rw [isParabolicLipschitzGraphFun_iff]
  refine ⟨fun p hp ↦ hp.1, fun p _ ↦ ?_, fun x _ y _ ↦ ?_⟩
  · rw [weierstrassGraphFun_def]
    exact (orthCompl (stdVerticalHyperplane n)).smul_mem _ (stdVerticalNormal_mem_orthCompl n)
  · simpa using (lipschitzWith_weierstrassGraphFun n).dist_le_mul x y

/-- For $n \ge 1$, `weierstrassGraph n` is a vertical $(n + 1, 1)$-Lipschitz graph. -/
theorem isVerticalLipschitzGraphWith_weierstrassGraph (hn : 1 ≤ n) :
    IsVerticalLipschitzGraphWith n (n + 1) 1 (weierstrassGraph n) := by
  rw [isVerticalLipschitzGraphWith_iff]
  exact ⟨zero_lt_one, stdVerticalHyperplane n, isVerticalPlane_stdVerticalHyperplane hn,
    weierstrassGraphDomain n, weierstrassGraphFun n,
    isParabolicLipschitzGraphFun_weierstrassGraphFun n, weierstrassGraph_def n⟩

/-- For $n \ge 1$, `weierstrassGraph n` is an $(n + 1, 1)$-Lipschitz graph. -/
theorem isLipschitzGraphWith_weierstrassGraph (hn : 1 ≤ n) :
    IsLipschitzGraphWith n (n + 1) 1 (weierstrassGraph n) :=
  isLipschitzGraphWith_iff_or.2 (Or.inr (isVerticalLipschitzGraphWith_weierstrassGraph hn))

/-- Uniform lower $(n + 1)$-Ahlfors regularity of `weierstrassGraph n` at scales
$0 < \rho \le 1$. -/
theorem exists_lower_ahlfors_weierstrassGraph (hn : 1 ≤ n) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p ∈ weierstrassGraph n, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
      ENNReal.ofReal (c₀ * ρ ^ (n + 1)) ≤
        μH[(n + 1 : ℝ)] (weierstrassGraph n ∩ closedBall p ρ) := by
  let V₀ := stdVerticalHyperplane n
  have hV₀ : IsHomogeneousPlane n (n + 1) V₀ := isHomogeneousPlane_stdVerticalHyperplane hn
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  let κ : ℝ := 1 / (6 * √((n : ℝ) + 1))
  have hκ_pos : 0 < κ := by positivity
  let c₀ : ℝ := planeBallConst V₀ (n + 1) * κ ^ (n + 1)
  refine ⟨c₀, mul_pos (planeBallConst_pos hV₀) (pow_pos hκ_pos (n + 1)), fun p hp ρ hρ0 hρ1 ↦ ?_⟩
  rw [weierstrassGraph_def, mem_parabolicGraph] at hp
  obtain ⟨x₀, hx₀, rfl⟩ := hp
  let δ : ℝ := κ * ρ
  have hδ_pos : 0 < δ := mul_pos hκ_pos hρ0
  have hsqrt_ge1 : 1 ≤ √((n : ℝ) + 1) := by simp
  have hδ_le : δ ≤ 1 / 6 := by
    calc δ = ρ / (6 * √((n : ℝ) + 1)) := by dsimp [δ, κ]; ring
      _ ≤ 1 / (6 * 1) := div_le_div₀ zero_le_one hρ1 (by norm_num) (by linarith)
      _ = 1 / 6 := by norm_num
  have hδ2_le : δ ^ 2 ≤ 1 / 36 := by nlinarith
  let zx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦
    if i.1 = 0 then 0 else if x₀.x.ofLp i ≤ 1 / 2 then x₀.x.ofLp i + δ else x₀.x.ofLp i - δ
  let zt : ℝ := if x₀.t ≤ 1 / 2 then x₀.t + δ ^ 2 else x₀.t - δ ^ 2
  let z : ParabolicSpace n := ⟨zx, zt⟩
  have hzV₀ : z ∈ V₀ := fun i hi ↦ by simp [z, zx, hi]
  have hsub_dom : (V₀ : Set (ParabolicSpace n)) ∩ closedBall z δ ⊆
      weierstrassGraphDomain n ∩ closedBall x₀ (ρ / 2) := by
    rintro u ⟨huV₀, huB⟩
    have hdist_uz : (u - z).homNorm ≤ δ := mem_closedBall.1 huB
    refine ⟨⟨huV₀, fun i hi ↦ ?_, ?_⟩, ?_⟩
    · have h1 : ‖u.x.ofLp i - z.x.ofLp i‖ ^ 2 ≤ ‖(u - z).x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (f := fun j : Fin n ↦ ‖(u - z).x.ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have hcoord : |u.x.ofLp i - z.x.ofLp i| ≤ δ := by
        have hsqrt : |u.x.ofLp i - z.x.ofLp i| ≤ ‖(u - z).x‖ := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (norm_nonneg (u - z).x)]
          exact Real.sqrt_le_sqrt (by simpa [Real.norm_eq_abs, sq_abs] using h1)
        exact hsqrt.trans ((norm_x_le_homNorm (u - z)).trans hdist_uz)
      have hx₀_i := hx₀.2.1 i hi
      have hzi : z.x.ofLp i =
          if x₀.x.ofLp i ≤ 1 / 2 then x₀.x.ofLp i + δ else x₀.x.ofLp i - δ := by simp [z, zx, hi]
      rw [hzi] at hcoord
      split_ifs at hcoord with hle <;>
        exact ⟨by linarith [(abs_le.1 hcoord).1, hx₀_i.1],
          by linarith [(abs_le.1 hcoord).2, hx₀_i.2]⟩
    · have ht_diff : |u.t - z.t| ≤ δ ^ 2 :=
        (abs_t_le_homNorm_sq (u - z)).trans (pow_le_pow_left₀ (homNorm_nonneg _) hdist_uz 2)
      have hx₀_t := hx₀.2.2
      dsimp only [z, zt] at ht_diff
      split_ifs at ht_diff with hle <;>
        exact ⟨by linarith [(abs_le.1 ht_diff).1, hx₀_t.1],
          by linarith [(abs_le.1 ht_diff).2, hx₀_t.2]⟩
    · have hzx₀ : dist z x₀ ≤ √((n : ℝ) + 1) * δ := by
        rw [dist_eq, ← Real.sqrt_sq (by positivity : 0 ≤ √((n : ℝ) + 1) * δ), homNorm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
        have hterm : ∀ i : Fin n, ‖(z - x₀).x.ofLp i‖ ^ 2 ≤ δ ^ 2 := fun i ↦ by
          by_cases hi : i.1 = 0
          · simp [z, zx, hi, hx₀.1 i hi, sq_nonneg δ]
          · have hzi : z.x.ofLp i =
                if x₀.x.ofLp i ≤ 1 / 2 then x₀.x.ofLp i + δ else x₀.x.ofLp i - δ := by
              simp [z, zx, hi]
            change |z.x.ofLp i - x₀.x.ofLp i| ^ 2 ≤ δ ^ 2
            rw [hzi]; split_ifs <;> rw [sq_abs] <;> linarith
        have hsum_x : (∑ i : Fin n, ‖(z - x₀).x.ofLp i‖ ^ 2) ≤ (n : ℝ) * δ ^ 2 :=
          (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp)
        have hzt_diff : |(z - x₀).t| = δ ^ 2 := by
          change |zt - x₀.t| = δ ^ 2; dsimp [zt]
          split_ifs <;> simp [abs_of_nonneg (sq_nonneg δ)]
        nlinarith
      rw [mem_closedBall]
      have h2_eq : 2 * √((n : ℝ) + 1) * δ = ρ / 3 := by
        dsimp [δ, κ]; field_simp [(by positivity : √((n : ℝ) + 1) ≠ 0)]; ring
      nlinarith [dist_triangle u z x₀, mem_closedBall.1 huB]
  have hsub_proj : weierstrassGraphDomain n ∩ closedBall x₀ (ρ / 2) ⊆
      proj V₀ '' (weierstrassGraph n ∩ closedBall (x₀ + weierstrassGraphFun n x₀) ρ) := by
    rintro u ⟨huA, huB⟩
    refine ⟨graphMap (weierstrassGraphFun n) u, ⟨?_, ?_⟩,
      ((isParabolicLipschitzGraphFun_weierstrassGraphFun n).proj_graphMap huA).1⟩
    · rw [weierstrassGraph_def, parabolicGraph_def]; exact mem_image_of_mem _ huA
    · rw [mem_closedBall]
      have hlip : dist (graphMap (weierstrassGraphFun n) u)
          (graphMap (weierstrassGraphFun n) x₀) ≤ 2 * dist u x₀ := by
        simpa using (lipschitzWith_graphMap_weierstrassGraphFun n).dist_le_mul u x₀
      have huB' : dist u x₀ ≤ ρ / 2 := mem_closedBall.1 huB
      rw [graphMap_apply (weierstrassGraphFun n) x₀] at hlip; linarith
  have hproj_le := (lipschitzWith_proj hV₀).hausdorffMeasure_image_le
    (d := (n + 1 : ℝ)) (by positivity)
    (weierstrassGraph n ∩ closedBall (x₀ + weierstrassGraphFun n x₀) ρ)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hproj_le
  have hball_eq := hausdorffMeasure_inter_closedBall_eq hV₀ hzV₀ hδ_pos
  rw [hm_cast] at hball_eq
  calc ENNReal.ofReal (c₀ * ρ ^ (n + 1))
      = ENNReal.ofReal (planeBallConst V₀ (n + 1) * δ ^ (n + 1)) := by
          congr 1; dsimp [c₀, δ]; ring
    _ = μH[(n + 1 : ℝ)] ((V₀ : Set (ParabolicSpace n)) ∩ closedBall z δ) := hball_eq.symm
    _ ≤ μH[(n + 1 : ℝ)] (weierstrassGraph n ∩ closedBall (x₀ + weierstrassGraphFun n x₀) ρ) :=
        (measure_mono (hsub_dom.trans hsub_proj)).trans hproj_le

/-- Positivity and finiteness $0 < \mathcal{H}^{n+1}(G) < \infty$ for `weierstrassGraph n`
($n \ge 1$). -/
theorem hausdorffMeasure_weierstrassGraph_pos_and_lt_top (hn : 1 ≤ n) :
    0 < μH[(n + 1 : ℝ)] (weierstrassGraph n) ∧ μH[(n + 1 : ℝ)] (weierstrassGraph n) < ⊤ := by
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  obtain ⟨c₀, hc₀, hlow⟩ := exists_lower_ahlfors_weierstrassGraph hn
  have h0_dom : (0 : ParabolicSpace n) ∈ weierstrassGraphDomain n :=
    ⟨(stdVerticalHyperplane n).zero_mem, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  have h0_G : graphMap (weierstrassGraphFun n) 0 ∈ weierstrassGraph n := by
    rw [weierstrassGraph_def, parabolicGraph_def]; exact mem_image_of_mem _ h0_dom
  refine ⟨lt_of_lt_of_le (by simpa using ENNReal.ofReal_pos.2 hc₀)
    ((hlow _ h0_G 1 zero_lt_one le_rfl).trans (measure_mono inter_subset_left)), ?_⟩
  rw [weierstrassGraph_def, parabolicGraph_def]
  have hlip := (lipschitzWith_graphMap_weierstrassGraphFun n).hausdorffMeasure_image_le
    (d := (n + 1 : ℝ)) (by positivity) (weierstrassGraphDomain n)
  have hsub : weierstrassGraphDomain n ⊆
      (stdVerticalHyperplane n : Set (ParabolicSpace n)) ∩ closedBall 0 √((n : ℝ) + 1) :=
    fun p hp ↦ ⟨hp.1, weierstrassGraphDomain_subset_closedBall n hp⟩
  refine hlip.trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top)
    ((measure_mono hsub).trans_lt ?_))
  rw [← hm_cast, hausdorffMeasure_inter_closedBall_eq (isHomogeneousPlane_stdVerticalHyperplane hn)
    (stdVerticalHyperplane n).zero_mem (by positivity)]
  exact ENNReal.ofReal_lt_top

/-- **Quantitative cone/ball separation for the Weierstrass graph** (Example 8.1 `\label{ex}`,
`main.tex` lines 898–928): for $n \ge 1$, there exist $c > 0$ and $0 < s < 1$ such that for all
$V \in V(n, n + 1)$, $a \in G$, and $0 < r < 1$, there exists $p \in G \cap B(a, r)$ with
$B(p, s r) \subseteq \{q : d(q - a, V) \ge s r\}$ and
$\mathcal{H}^{n+1}(G \cap B(p, s r)) \ge c r^{n+1}$. -/
theorem exists_weierstrassGraph_cone_separation (hn : 1 ≤ n) :
    ∃ c s : ℝ, 0 < c ∧ 0 < s ∧ s < 1 ∧
      ∀ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n (n + 1) V →
        ∀ a ∈ weierstrassGraph n, ∀ r : ℝ, 0 < r → r < 1 →
          ∃ p ∈ weierstrassGraph n ∩ closedBall a r,
            closedBall p (s * r) ⊆
              {q : ParabolicSpace n |
                s * r ≤ Metric.infDist (q - a) (V : Set (ParabolicSpace n))} ∧
            ENNReal.ofReal (c * r ^ (n + 1)) ≤
              μH[(n + 1 : ℝ)] (weierstrassGraph n ∩ closedBall p (s * r)) := by
  obtain ⟨c₀, hc₀, hlow⟩ := exists_lower_ahlfors_weierstrassGraph hn
  have hc_osc := weierstrassHolderConst_pos
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  let s : ℝ := min (weierstrassHolderConst / 16) (1 / (8 * √(n : ℝ)))
  have hs_pos : 0 < s := lt_min (by positivity) (by positivity)
  have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt
    (by rw [weierstrassHolderConst_def]; norm_num)
  let c : ℝ := c₀ * s ^ (n + 1)
  refine ⟨c, s, mul_pos hc₀ (pow_pos hs_pos (n + 1)), hs_pos, hs_lt1,
    fun V hV a ha r hr0 hr1 ↦ ?_⟩
  have hOH : IsHorizontalPlane n 1 (orthCompl V) := by
    have h := hV.isHorizontalPlane_orthCompl
    rwa [show n + 2 - (n + 1) = 1 by omega] at h
  have hdim_sp : finrank ℝ (spatialSubmodule (orthCompl V)) = 1 :=
    (finrank_spatialSubmodule_of_le_horizontal hOH.2.2.1).trans hOH.2.2.2
  have hsp_ne : spatialSubmodule (orthCompl V) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hdim_sp; exact zero_ne_one hdim_sp
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := (Submodule.ne_bot_iff _).1 hsp_ne
  let e : EuclideanSpace ℝ (Fin n) := ‖v₀‖⁻¹ • v₀
  have he_mem : inlLM n e ∈ orthCompl V :=
    (spatialSubmodule (orthCompl V)).smul_mem ‖v₀‖⁻¹ hv₀_mem
  have he_norm : ‖e‖ = 1 := norm_smul_inv_norm hv₀_ne
  have hcs : ∀ u : ParabolicSpace n,
      |⟪e, u.x⟫| ≤ Metric.infDist u (V : Set (ParabolicSpace n)) := fun u ↦ by
    rw [infDist_eq_homNorm_proj_orthCompl (Or.inr hV)]
    have horth := (mem_orthCompl_iff.1 he_mem) (proj V u) (proj_mem V u)
    rw [inlLM_t, mul_zero, add_zero, inlLM_x, real_inner_comm] at horth
    have hdecomp : u.x = (proj V u).x + (proj (orthCompl V) u).x := by
      rw [← add_x, proj_add_proj_orthCompl]
    rw [hdecomp, inner_add_right, horth, zero_add]
    exact (abs_real_inner_le_norm _ _).trans
      (by rw [he_norm, one_mul]; exact norm_x_le_homNorm _)
  have hex_p : ∃ p ∈ weierstrassGraph n ∩ closedBall a r,
      2 * s * r ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n)) := by
    let i₀ : Fin n := ⟨0, hn⟩
    have ha' : a ∈ parabolicGraph (weierstrassGraphDomain n)
        (fun p ↦ weierstrassHolderFun p.t • stdVerticalNormal n) := by
      rwa [← funext (weierstrassGraphFun_def n), ← weierstrassGraph_def]
    obtain ⟨ha0, hay, hat⟩ := mem_coordGraph_iff.1 ha'
    by_cases he0 : 1 / 2 ≤ |e.ofLp i₀|
    · let aI : ℝ := if a.t ≤ 1 / 2 then a.t else a.t - r ^ 2 / 2
      let bI : ℝ := if a.t ≤ 1 / 2 then a.t + r ^ 2 / 2 else a.t
      have hab_eq : bI - aI = r ^ 2 / 2 := by dsimp [aI, bI]; split_ifs <;> ring
      have hab_lt : aI < bI := by linarith [show 0 < r ^ 2 / 2 by positivity]
      have hI_sub : Icc aI bI ⊆ Icc 0 1 := fun t ht ↦ by
        dsimp [aI, bI] at ht; have : r ^ 2 / 2 < 1 / 2 := by nlinarith
        split_ifs at ht <;> exact ⟨by linarith [hat.1, ht.1], by linarith [hat.2, ht.2]⟩
      obtain ⟨t₁, ht₁, t₂, ht₂, hosc⟩ := exists_weierstrassHolderFun_oscillation_gt hab_lt
        (by linarith [(hI_sub ⟨le_rfl, hab_lt.le⟩).1, (hI_sub ⟨hab_lt.le, le_rfl⟩).2])
      have hosc_r : weierstrassHolderConst * (r / 2) <
          |weierstrassHolderFun t₁ - weierstrassHolderFun t₂| :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left
          (hab_eq ▸ Real.sqrt_sq (by positivity : 0 ≤ r / 2) ▸ Real.sqrt_le_sqrt (by nlinarith))
          hc_osc.le) hosc
      have hex_t : ∃ t ∈ Icc aI bI,
          (weierstrassHolderConst / 4) * r ≤
            |weierstrassHolderFun t - weierstrassHolderFun a.t| := by
        by_contra! hall
        have htri := abs_sub_le (weierstrassHolderFun t₁) (weierstrassHolderFun a.t)
          (weierstrassHolderFun t₂)
        rw [abs_sub_comm (weierstrassHolderFun a.t)] at htri
        linarith [hall t₁ ht₁, hall t₂ ht₂]
      obtain ⟨t, htI, ht_lb⟩ := hex_t
      let p : ParabolicSpace n :=
        ⟨WithLp.toLp 2 (fun i : Fin n ↦ if i.1 = 0 then weierstrassHolderFun t else a.x.ofLp i), t⟩
      have hpG : p ∈ weierstrassGraph n := by
        rw [weierstrassGraph_def, funext (weierstrassGraphFun_def n)]
        exact mem_coordGraph_iff.2 ⟨fun i hi ↦ by simp [p, hi],
          fun i hi ↦ by simpa [p, hi] using hay i hi, hI_sub htI⟩
      have ht_dist : |t - a.t| ≤ r ^ 2 / 2 := by
        dsimp [aI, bI] at htI
        split_ifs at htI <;> exact abs_sub_le_iff.2
          ⟨by linarith [htI.1, htI.2], by linarith [htI.1, htI.2]⟩
      have hp_diff : (p - a).x =
          (weierstrassHolderFun t - weierstrassHolderFun a.t) • unitVec i₀ := by
        ext i
        by_cases hi : i.1 = 0
        · have hi0 : i = i₀ := Fin.ext hi
          subst hi0; simp [p, i₀, ha0 i₀ rfl]
        · have hne : i ≠ i₀ := fun h ↦ hi (by simp [h, i₀])
          simp [p, hi, hne]
      have hpB : p ∈ closedBall a r := by
        rw [mem_closedBall, dist_eq, ← Real.sqrt_sq hr0.le, homNorm_def]
        refine Real.sqrt_le_sqrt ?_
        rw [hp_diff, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, sq_abs]
        have hf_sq : (weierstrassHolderFun t - weierstrassHolderFun a.t) ^ 2 ≤ |t - a.t| := by
          rw [← sq_abs (weierstrassHolderFun t - weierstrassHolderFun a.t)]
          exact (pow_le_pow_left₀ (abs_nonneg _)
            (abs_weierstrassHolderFun_sub_le_sqrt t a.t) 2).trans_eq (Real.sq_sqrt (abs_nonneg _))
        change (weierstrassHolderFun t - weierstrassHolderFun a.t) ^ 2 + |t - a.t| ≤ r ^ 2
        linarith
      refine ⟨p, ⟨hpG, hpB⟩, ?_⟩
      have hinner_eq : |⟪e, (p - a).x⟫| =
          |e.ofLp i₀| * |weierstrassHolderFun t - weierstrassHolderFun a.t| := by
        rw [hp_diff, inner_smul_right, inner_unitVec_right, abs_mul, mul_comm]
      calc 2 * s * r
          ≤ 2 * (weierstrassHolderConst / 16) * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le_two)
              hr0.le
        _ = (1 / 2) * ((weierstrassHolderConst / 4) * r) := by ring
        _ ≤ |e.ofLp i₀| * |weierstrassHolderFun t - weierstrassHolderFun a.t| :=
            mul_le_mul he0 ht_lb (by positivity) (abs_nonneg _)
        _ = |⟪e, (p - a).x⟫| := hinner_eq.symm
        _ ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n)) := hcs (p - a)
    · push Not at he0
      have hex_j : ∃ j : Fin n, j ≠ i₀ ∧ 1 / (2 * √(n : ℝ)) < |e.ofLp j| := by
        by_contra! hall
        have he0_sq : ‖e.ofLp i₀‖ ^ 2 < 1 / 4 := by
          rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (e.ofLp i₀)]
        have hj_sq : ∀ j ∈ Finset.univ.erase i₀, ‖e.ofLp j‖ ^ 2 ≤ 1 / (4 * (n : ℝ)) :=
          fun j hj ↦ by
            rw [Real.norm_eq_abs]
            refine (pow_le_pow_left₀ (abs_nonneg _) (hall j (Finset.ne_of_mem_erase hj)) 2).trans_eq
              ?_
            rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hn_pos.le]; norm_num
        have hnorm1 : (∑ i : Fin n, ‖e.ofLp i‖ ^ 2) = 1 := by
          rw [← PiLp.norm_sq_eq_of_L2, he_norm, one_pow]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hnorm1
        have hsum_erase : (∑ j ∈ Finset.univ.erase i₀, ‖e.ofLp j‖ ^ 2) ≤ 1 / 4 := by
          calc (∑ j ∈ Finset.univ.erase i₀, ‖e.ofLp j‖ ^ 2)
              ≤ ((Finset.univ.erase i₀).card : ℝ) * (1 / (4 * (n : ℝ))) := by
                simpa using Finset.sum_le_sum hj_sq
            _ ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) := mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_erase_le.trans_eq (Fintype.card_fin n))
                (by positivity)
            _ = 1 / 4 := by field_simp [hn_pos.ne']
        linarith
      obtain ⟨j, hj_ne, hj_gt⟩ := hex_j
      have hj0 : j.1 ≠ 0 := fun h ↦ hj_ne (Fin.ext h)
      let δ : ℝ := if a.x.ofLp j ≤ 1 / 2 then r / 2 else -(r / 2)
      have hδ_abs : |δ| = r / 2 := by dsimp [δ]; split_ifs <;> simp [abs_of_pos (half_pos hr0)]
      let p : ParabolicSpace n := a + inlLM n (δ • unitVec j)
      have hpG : p ∈ weierstrassGraph n := by
        rw [weierstrassGraph_def, funext (weierstrassGraphFun_def n)]
        refine mem_coordGraph_iff.2 ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, by simp [p, hat]⟩
        · have hij : i ≠ j := fun h ↦ hj0 (h ▸ hi)
          simp [p, hij, ha0 i hi]
        · by_cases hij : i = j
          · subst hij
            have haj := hay i hi
            have hpj : p.x.ofLp i = a.x.ofLp i + δ := by simp [p]
            rw [hpj]; dsimp [δ]
            split_ifs <;> exact ⟨by linarith [haj.1, hr1], by linarith [haj.2, hr1]⟩
          · simpa [p, hij] using hay i hi
      have hpB : p ∈ closedBall a r := by
        rw [mem_closedBall, dist_eq, show p - a = inlLM n (δ • unitVec j) by dsimp [p]; abel,
          homNorm_def, inlLM_x, inlLM_t, abs_zero, add_zero, Real.sqrt_sq (norm_nonneg _),
          norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, hδ_abs]
        linarith
      refine ⟨p, ⟨hpG, hpB⟩, ?_⟩
      have hinner_eq : |⟪e, (p - a).x⟫| = (r / 2) * |e.ofLp j| := by
        rw [show (p - a).x = δ • unitVec j by dsimp [p]; simp, inner_smul_right,
          inner_unitVec_right, abs_mul, hδ_abs]
      calc 2 * s * r
          ≤ 2 * (1 / (8 * √(n : ℝ))) * r :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
              hr0.le
        _ = (r / 2) * (1 / (2 * √(n : ℝ))) := by ring
        _ ≤ (r / 2) * |e.ofLp j| := mul_le_mul_of_nonneg_left hj_gt.le (by positivity)
        _ = |⟪e, (p - a).x⟫| := hinner_eq.symm
        _ ≤ Metric.infDist (p - a) (V : Set (ParabolicSpace n)) := hcs (p - a)
  obtain ⟨p, ⟨hpG, hpB⟩, hp_sep⟩ := hex_p
  refine ⟨p, ⟨hpG, hpB⟩, fun q hq ↦ ?_, ?_⟩
  · rw [mem_ofPred, infDist_eq_homNorm_proj_orthCompl (Or.inr hV)]
    rw [infDist_eq_homNorm_proj_orthCompl (Or.inr hV)] at hp_sep
    have hsplit : proj (orthCompl V) (p - a) =
        proj (orthCompl V) (p - q) + proj (orthCompl V) (q - a) := by
      rw [← map_add]; congr 1; abel
    have htri : (proj (orthCompl V) (p - a)).homNorm ≤
        (proj (orthCompl V) (p - q)).homNorm + (proj (orthCompl V) (q - a)).homNorm :=
      hsplit ▸ homNorm_add_le _ _
    have hlip_pq : (proj (orthCompl V) (p - q)).homNorm ≤ s * r := by
      have h1 := (lipschitzWith_proj_orthCompl (Or.inr hV)).dist_le_mul p q
      rw [NNReal.coe_one, one_mul, dist_eq, dist_eq, ← map_sub] at h1
      exact h1.trans (mem_closedBall'.1 hq)
    linarith
  · have hlb := hlow p hpG (s * r) (mul_pos hs_pos hr0)
      ((mul_le_mul hs_lt1.le hr1.le hr0.le zero_le_one).trans_eq (one_mul 1))
    rwa [show c₀ * (s * r) ^ (n + 1) = c * r ^ (n + 1) by dsimp [c]; ring] at hlb

private lemma exists_cone_complement_measure_lb (hn : 1 ≤ n) :
    ∃ c₁ s : ℝ, 0 < c₁ ∧ 0 < s ∧ s < 1 ∧
      ∀ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n (n + 1) V →
        ∀ a ∈ weierstrassGraph n, ∀ r : ℝ, 0 < r → r < 1 →
          ENNReal.ofReal (c₁ * r ^ (n + 1)) ≤
            μH[(n + 1 : ℝ)]
              ((weierstrassGraph n ∩ closedBall a r) \ parabolicCone a V (s / 2)) := by
  obtain ⟨c, s, hc, hs0, hs1, hsep⟩ := exists_weierstrassGraph_cone_separation hn
  let c₁ : ℝ := c / (2 : ℝ) ^ (n + 1)
  refine ⟨c₁, s, div_pos hc (pow_pos two_pos (n + 1)), hs0, hs1, fun V hV a ha r hr0 hr1 ↦ ?_⟩
  obtain ⟨p, ⟨_, hpB⟩, hball_sep, hmeas_lb⟩ :=
    hsep V hV a ha (r / 2) (half_pos hr0) (by linarith)
  have hsub : weierstrassGraph n ∩ closedBall p (s * (r / 2)) ⊆
      (weierstrassGraph n ∩ closedBall a r) \ parabolicCone a V (s / 2) := by
    rintro q ⟨hqG, hqB⟩
    have hqa : dist q a ≤ r := by
      nlinarith [dist_triangle q p a, mem_closedBall.1 hqB, mem_closedBall.1 hpB]
    refine ⟨⟨hqG, mem_closedBall.2 hqa⟩, fun hcone ↦ ?_⟩
    rw [mem_parabolicCone_iff_infDist (Or.inr hV), ← dist_eq] at hcone
    have hsep_q : s * (r / 2) ≤ Metric.infDist (q - a) (V : Set (ParabolicSpace n)) :=
      mem_ofPred.1 (hball_sep hqB)
    linarith [mul_le_mul_of_nonneg_left hqa (half_pos hs0).le]
  calc ENNReal.ofReal (c₁ * r ^ (n + 1))
      = ENNReal.ofReal (c * (r / 2) ^ (n + 1)) := by congr 1; dsimp [c₁]; rw [div_pow]; ring
    _ ≤ μH[(n + 1 : ℝ)] ((weierstrassGraph n ∩ closedBall a r) \ parabolicCone a V (s / 2)) :=
        hmeas_lb.trans (measure_mono hsub)

/-- At every $a \in G$, `weierstrassGraph n` ($n \ge 1$) has **no** parabolic approximate tangent
$(n + 1)$-plane (`main.tex` line 899). -/
theorem not_hasParabolicApproxTangentPlaneAt_weierstrassGraph (hn : 1 ≤ n)
    {a : ParabolicSpace n} (ha : a ∈ weierstrassGraph n) :
    ¬ HasParabolicApproxTangentPlaneAt n (n + 1) (weierstrassGraph n) a := by
  rw [hasParabolicApproxTangentPlaneAt_iff]
  rintro ⟨V, htan⟩
  obtain ⟨hV_hom, hlim⟩ := isParabolicApproxTangentPlaneAt_iff.1 htan
  have hV : IsVerticalPlane n (n + 1) V := isHomogeneousPlane_succ_iff.1 hV_hom
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  obtain ⟨c₁, s, hc₁, hs0, _, hlb⟩ := exists_cone_complement_measure_lb hn
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal c₁ ≤
        μH[((n + 1 : ℕ) : ℝ)]
          ((weierstrassGraph n ∩ closedBall a r) \ parabolicCone a V (s / 2)) /
          ENNReal.ofReal r ^ (n + 1) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    have h := hlb V hV a ha r hr0 hr1
    rw [← hm_cast, ENNReal.ofReal_mul hc₁.le, ENNReal.ofReal_pow hr0.le] at h
    exact (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ (ENNReal.ofReal_pos.2 hr0).ne'))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).2 h
  exact (ENNReal.ofReal_pos.2 hc₁).not_ge (ge_of_tendsto (hlim (s / 2) (half_pos hs0)) hev)

private lemma hausdorffMeasure_weierstrassGraph_inter_eq_zero_of_lipschitzGraphWith (hn : 1 ≤ n) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ H : Set (ParabolicSpace n),
      IsLipschitzGraphWith n (n + 1) L₀ H →
        μH[(n + 1 : ℝ)] (weierstrassGraph n ∩ H) = 0 := by
  obtain ⟨c₁, s, hc₁, hs0, hs1, hlb⟩ := exists_cone_complement_measure_lb hn
  let L₀ : ℝ := s / 4
  refine ⟨L₀, by positivity, fun H hH ↦ ?_⟩
  by_contra hne
  have hpos : 0 < μH[(n + 1 : ℝ)] (weierstrassGraph n ∩ H) := pos_iff_ne_zero.2 hne
  obtain ⟨V, hH_over⟩ := isLipschitzGraphWith_iff.1 hH
  have hV_hom : IsHomogeneousPlane n (n + 1) V := (isLipschitzGraphOver_iff.1 hH_over).2.1
  have hV : IsVerticalPlane n (n + 1) V := isHomogeneousPlane_succ_iff.1 hV_hom
  let D : Set (ParabolicSpace n) := weierstrassGraph n \ closure H
  have hDm : MeasurableSet D :=
    (measurableSet_weierstrassGraph n).diff isClosed_closure.measurableSet
  have hDfin : μH[(n + 1 : ℝ)] D ≠ ⊤ :=
    ((measure_mono Set.sdiff_subset).trans_lt
      (hausdorffMeasure_weierstrassGraph_pos_and_lt_top hn).2).ne
  have hae := ae_hasParabolicDensity_zero_compl_of_nullMeasurableSet
    (s := (n + 1 : ℝ)) (by positivity) hDm.nullMeasurableSet hDfin
  have hex_a : ∃ a ∈ weierstrassGraph n ∩ H, HasParabolicDensity (n + 1 : ℝ) D a 0 := by
    by_contra! hall
    refine hpos.ne' (measure_mono_null (fun a ha ↦ ?_) hae)
    change ¬ (a ∉ D → HasParabolicDensity (n + 1 : ℝ) D a 0); push Not
    exact ⟨fun ⟨_, hnot⟩ ↦ hnot (subset_closure ha.2), hall a ha⟩
  obtain ⟨a, ⟨haG, haH⟩, hdens⟩ := hex_a
  have hH_sub_cl : H ⊆ closure (parabolicCone a V (3 * s / 8)) := fun q hq ↦ by
    by_cases hqa : q = a
    · subst hqa; rw [closure_parabolicCone_eq hV_hom q (by positivity) (by linarith)]; simp
    · have hemp := parabolicGraph_diff_singleton_subset_parabolicCone hH_over haH
        (show L₀ < 3 * s / 8 by dsimp [L₀]; linarith)
      refine subset_closure (by_contra fun hnot ↦ ?_)
      have hq_in : q ∈ (H \ {a}) \ parabolicCone a V (3 * s / 8) := ⟨⟨hq, hqa⟩, hnot⟩
      rw [hemp] at hq_in; exact hq_in
  have hcl_sub : closure H \ {a} ⊆ parabolicCone a V (s / 2) := by
    rintro q ⟨hq_cl, hqa⟩
    have hq_cone_cl := (closure_minimal hH_sub_cl isClosed_closure) hq_cl
    rw [closure_parabolicCone_eq hV_hom a (by positivity) (by linarith)] at hq_cone_cl
    rw [mem_parabolicCone]
    exact (mem_ofPred.1 hq_cone_cl).trans_lt
      (mul_lt_mul_of_pos_right (by linarith) (homNorm_pos.2 (sub_ne_zero.2 hqa)))
  have hcone_le_D : ∀ r : ℝ,
      μH[(n + 1 : ℝ)] ((weierstrassGraph n ∩ closedBall a r) \ parabolicCone a V (s / 2)) ≤
        μH[(n + 1 : ℝ)] (D ∩ closedBall a r) := fun r ↦ by
    have hinc : (weierstrassGraph n ∩ closedBall a r) \ parabolicCone a V (s / 2) ⊆
        (D ∩ closedBall a r) ∪ {a} := fun q ⟨⟨hqG, hqB⟩, hnot⟩ ↦ by
      by_cases hqa : q = a
      · exact Or.inr hqa
      · exact Or.inl ⟨⟨hqG, fun hqcl ↦ hnot (hcl_sub ⟨hqcl, hqa⟩)⟩, hqB⟩
    exact (measure_mono hinc).trans ((measure_union_le _ _).trans_eq
      (by rw [hausdorffMeasure_singleton_eq_zero (by positivity), add_zero]))
  rw [hasParabolicDensity_iff] at hdens
  let c₂ : ℝ := c₁ / (2 : ℝ) ^ (n + 1)
  have hc₂ : 0 < c₂ := div_pos hc₁ (pow_pos two_pos (n + 1))
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      ENNReal.ofReal c₂ ≤
        μH[(n + 1 : ℝ)] (D ∩ closedBall a r) / ENNReal.ofReal (2 * r) ^ (n + 1 : ℝ) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    have h1 := (hlb V hV a haG r hr0 hr1).trans (hcone_le_D r)
    have h2r_pos : 0 < 2 * r := by positivity
    have hden_eq : ENNReal.ofReal (2 * r) ^ (n + 1 : ℝ) = ENNReal.ofReal ((2 * r) ^ (n + 1)) := by
      rw [← hm_cast, ENNReal.ofReal_rpow_of_pos h2r_pos, Real.rpow_natCast]
    rw [hden_eq]
    refine (ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.2 (pow_pos h2r_pos (n + 1))).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    have hpow_ne : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have halg : c₂ * (2 * r) ^ (n + 1) = c₁ * r ^ (n + 1) := by
      dsimp [c₂]; rw [mul_pow]; field_simp [hpow_ne]
    rwa [← ENNReal.ofReal_mul hc₂.le, halg]
  exact (ENNReal.ofReal_pos.2 hc₂).not_ge (ge_of_tendsto hdens hev)

/-- For $n \ge 1$, `weierstrassGraph n` is purely LG $(n + 1)$-unrectifiable. -/
theorem isPurelyLGUnrectifiable_weierstrassGraph (hn : 1 ≤ n) :
    IsPurelyLGUnrectifiable n (n + 1) (weierstrassGraph n) := by
  rw [isPurelyLGUnrectifiable_iff]
  intro F hF
  obtain ⟨L₀, hL₀, hnull⟩ :=
    hausdorffMeasure_weierstrassGraph_inter_eq_zero_of_lipschitzGraphWith hn
  obtain ⟨_, S, hSc, hSlip, hScov⟩ :=
    isParabolicLipRectifiableWith_iff.1 (isLGRectifiable_iff.1 hF L₀ hL₀)
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  have hsub : weierstrassGraph n ∩ F ⊆ (F \ ⋃₀ S) ∪ ⋃ H ∈ S, (weierstrassGraph n ∩ H) :=
    fun p ⟨hpG, hpF⟩ ↦ by
      by_cases hpS : p ∈ ⋃₀ S
      · obtain ⟨H, hHS, hpH⟩ := hpS; exact Or.inr (mem_iUnion₂.2 ⟨H, hHS, hpG, hpH⟩)
      · exact Or.inl ⟨hpF, hpS⟩
  refine measure_mono_null hsub (measure_union_null hScov ?_)
  exact (measure_biUnion_null_iff hSc).2 fun H hHS ↦ hm_cast.symm ▸ hnull H (hSlip H hHS)

/-- For $n \ge 1$, `weierstrassGraph n` is not LG $(n + 1)$-rectifiable. -/
theorem not_isLGRectifiable_weierstrassGraph (hn : 1 ≤ n) :
    ¬ IsLGRectifiable n (n + 1) (weierstrassGraph n) := fun hrect ↦ by
  have h0 := isPurelyLGUnrectifiable_iff.1 (isPurelyLGUnrectifiable_weierstrassGraph hn)
    (weierstrassGraph n) hrect
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  rw [inter_self, hm_cast] at h0
  exact (hausdorffMeasure_weierstrassGraph_pos_and_lt_top hn).1.ne' h0

/-- For $n \ge 1$, `weierstrassGraph n` is not parabolic $(n + 1)$-rectifiable
(`main.tex` line 899). -/
theorem not_isParabolicRectifiable_weierstrassGraph (hn : 1 ≤ n) :
    ¬ IsParabolicRectifiable n (n + 1) (weierstrassGraph n) := by
  rw [isParabolicRectifiable_iff]; exact not_isLGRectifiable_weierstrassGraph hn

/-- **Example 8.1** (`\label{ex}`, `main.tex` lines 898–900): complete existential statement that
vertical $(n + 1, 1)$-Lipschitz graphs of $1/2$-Hölder functions need not admit approximate tangent
planes or be parabolic $(n + 1)$-rectifiable. -/
theorem exists_lipschitzGraph_not_parabolicRectifiable (hn : 1 ≤ n) :
    ∃ (f : ℝ → ℝ) (c s : ℝ) (G : Set (ParabolicSpace n)),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, |f t - f t'| ≤ √|t - t'|) ∧
      0 < c ∧ 0 < s ∧ s < 1 ∧
      G = parabolicGraph (weierstrassGraphDomain n) (fun p ↦ f p.t • stdVerticalNormal n) ∧
      IsVerticalLipschitzGraphWith n (n + 1) 1 G ∧
      (∀ V : Submodule ℝ (ParabolicSpace n), IsVerticalPlane n (n + 1) V →
        ∀ a ∈ G, ∀ r : ℝ, 0 < r → r < 1 →
          ∃ p ∈ G ∩ closedBall a r,
            closedBall p (s * r) ⊆
              {q : ParabolicSpace n |
                s * r ≤ Metric.infDist (q - a) (V : Set (ParabolicSpace n))} ∧
            ENNReal.ofReal (c * r ^ (n + 1)) ≤
              μH[(n + 1 : ℝ)] (G ∩ closedBall p (s * r))) ∧
      (∀ a ∈ G, ¬ HasParabolicApproxTangentPlaneAt n (n + 1) G a) ∧
      ¬ IsParabolicRectifiable n (n + 1) G := by
  obtain ⟨c, s, hc, hs0, hs1, hsep⟩ := exists_weierstrassGraph_cone_separation hn
  exact ⟨weierstrassHolderFun, c, s, weierstrassGraph n,
    fun t _ t' _ ↦ abs_weierstrassHolderFun_sub_le_sqrt t t',
    hc, hs0, hs1, weierstrassGraph_def n, isVerticalLipschitzGraphWith_weierstrassGraph hn,
    hsep, fun _ ha ↦ not_hasParabolicApproxTangentPlaneAt_weierstrassGraph hn ha,
    not_isParabolicRectifiable_weierstrassGraph hn⟩

end ExampleWeierstrass

/-! ### 3. Example 8.2 (`\label{ex4}`): Parabolic Rectifiable Set Unrectifiable for Regular Graphs
-/

section ExampleSingularHolder
variable {n : ℕ}

/-- Base subset $A_E = \{(0, y, t) \in V_0 : y \in [0, 1]^{n-1},\, t \in A_{\mathrm{sing}}\}$ in
`stdVerticalHyperplane n` for Example 8.2 (`\label{ex4}`). -/
noncomputable def singularGraphDomain (n : ℕ) : Set (ParabolicSpace n) :=
  {p : ParabolicSpace n | p ∈ stdVerticalHyperplane n ∧
    (∀ i : Fin n, i.1 ≠ 0 → p.x.ofLp i ∈ Icc 0 1) ∧ p.t ∈ singularHolderSet}

theorem singularGraphDomain_def (n : ℕ) :
    singularGraphDomain n =
      {p : ParabolicSpace n | p ∈ stdVerticalHyperplane n ∧
        (∀ i : Fin n, i.1 ≠ 0 → p.x.ofLp i ∈ Icc 0 1) ∧ p.t ∈ singularHolderSet} := by rfl

@[simp, grind =] theorem mem_singularGraphDomain {p : ParabolicSpace n} :
    p ∈ singularGraphDomain n ↔
      p ∈ stdVerticalHyperplane n ∧
        (∀ i : Fin n, i.1 ≠ 0 → p.x.ofLp i ∈ Icc 0 1) ∧ p.t ∈ singularHolderSet := by rfl

/-- Graph function $h_E(p) = (f_{\mathrm{sing}}(p_t), 0, 0)$ of `singularHolderFun` into
`orthCompl (stdVerticalHyperplane n)`. -/
noncomputable def singularGraphFun (n : ℕ) (p : ParabolicSpace n) : ParabolicSpace n :=
  singularHolderFun p.t • stdVerticalNormal n

theorem singularGraphFun_def (n : ℕ) (p : ParabolicSpace n) :
    singularGraphFun n p = singularHolderFun p.t • stdVerticalNormal n := by rfl

/-- The parabolic $(n + 1)$-rectifiable vertical graph
$E = \{(f_{\mathrm{sing}}(t), y, t) \in \mathbb{P}^n : y \in [0, 1]^{n-1},\,
t \in A_{\mathrm{sing}}\}$ of Example 8.2 (`\label{ex4}`, `main.tex` line 1064). -/
noncomputable def singularGraph (n : ℕ) : Set (ParabolicSpace n) :=
  parabolicGraph (singularGraphDomain n) (singularGraphFun n)

theorem singularGraph_def (n : ℕ) :
    singularGraph n = parabolicGraph (singularGraphDomain n) (singularGraphFun n) := by rfl

private lemma mem_singularGraph_iff_coords {q : ParabolicSpace n} :
    q ∈ singularGraph n ↔
      (∀ i : Fin n, i.1 = 0 → q.x.ofLp i = singularHolderFun q.t) ∧
        (∀ i : Fin n, i.1 ≠ 0 → q.x.ofLp i ∈ Icc 0 1) ∧ q.t ∈ singularHolderSet := by
  rw [singularGraph_def, funext (singularGraphFun_def n)]
  exact mem_coordGraph_iff

/-- Borel measurability of `singularGraph n`. -/
theorem measurableSet_singularGraph (n : ℕ) : MeasurableSet (singularGraph n) := by
  have heq : singularGraph n =
      (⋂ i : Fin n,
        if i.1 = 0 then {q : ParabolicSpace n | q.x.ofLp i = singularHolderFun q.t}
        else {q : ParabolicSpace n | q.x.ofLp i ∈ Icc 0 1}) ∩
      {q : ParabolicSpace n | q.t ∈ singularHolderSet} := by
    ext q; rw [mem_singularGraph_iff_coords, mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨h0, hne, ht⟩ ↦ ⟨fun i ↦ ?_, ht⟩,
      fun ⟨hall, ht⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_, ht⟩⟩
    · split_ifs with hi
      · exact h0 i hi
      · exact hne i hi
    · simpa [hi] using hall i
    · simpa [hi] using hall i
  rw [heq]
  refine (MeasurableSet.iInter fun i ↦ ?_).inter
    (measurableSet_singularHolderSet.preimage continuous_t.measurable)
  split_ifs
  · exact measurableSet_eq_fun ((PiLp.continuous_apply 2 _ i).comp continuous_x).measurable
      (measurable_singularHolderFun.comp continuous_t.measurable)
  · exact measurableSet_Icc.preimage ((PiLp.continuous_apply 2 _ i).comp continuous_x).measurable

private lemma isParabolicLipschitzGraphFun_singularGraphFun_domain (n : ℕ) :
    IsParabolicLipschitzGraphFun (stdVerticalHyperplane n) 1 (singularGraphDomain n)
      (singularGraphFun n) := by
  rw [isParabolicLipschitzGraphFun_iff]
  refine ⟨fun p hp ↦ hp.1, fun p _ ↦ ?_, fun x hx y hy ↦ ?_⟩
  · rw [singularGraphFun_def]
    exact (orthCompl (stdVerticalHyperplane n)).smul_mem _ (stdVerticalNormal_mem_orthCompl n)
  · rw [one_mul, dist_eq, dist_eq, singularGraphFun_def, singularGraphFun_def, ← sub_smul]
    exact (homNorm_smul_stdVerticalNormal_le _).trans
      ((abs_singularHolderFun_sub_le_sqrt (singularHolderSet_subset_Icc hx.2.2)
        (singularHolderSet_subset_Icc hy.2.2)).trans (sqrt_abs_t_le_homNorm (x - y)))

/-- Positivity and finiteness $0 < \mathcal{H}^{n+1}(E) < \infty$ for `singularGraph n`
($n \ge 1$). -/
theorem hausdorffMeasure_singularGraph_pos_and_lt_top (hn : 1 ≤ n) :
    0 < μH[(n + 1 : ℝ)] (singularGraph n) ∧ μH[(n + 1 : ℝ)] (singularGraph n) < ⊤ := by
  let V₀ := stdVerticalHyperplane n
  have hV₀_vert : IsVerticalPlane n (n + 1) V₀ := isVerticalPlane_stdVerticalHyperplane hn
  have hV₀_hom : IsHomogeneousPlane n (n + 1) V₀ := Or.inr hV₀_vert
  have hsub_dom : singularGraphDomain n ⊆ weierstrassGraphDomain n :=
    fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, singularHolderSet_subset_Icc h3⟩
  have hlip_graph : LipschitzOnWith 2 (graphMap (singularGraphFun n)) (singularGraphDomain n) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      have hg := (isParabolicLipschitzGraphFun_iff.1
        (isParabolicLipschitzGraphFun_singularGraphFun_domain n)).2.2 x hx y hy
      change dist (graphMap (singularGraphFun n) x) (graphMap (singularGraphFun n) y) ≤
        2 * dist x y
      rw [graphMap_apply, graphMap_apply, dist_eq,
        show x + singularGraphFun n x - (y + singularGraphFun n y) =
          (x - y) + (singularGraphFun n x - singularGraphFun n y) by abel]
      have htri := homNorm_add_le (x - y) (singularGraphFun n x - singularGraphFun n y)
      rw [← dist_eq, ← dist_eq] at htri; linarith
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  have hfin : μH[(n + 1 : ℝ)] (singularGraph n) < ⊤ := by
    rw [singularGraph_def, parabolicGraph_def]
    refine (hlip_graph.hausdorffMeasure_image_le (by positivity)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofNat_ne_top) ?_)
    have hsub_ball : singularGraphDomain n ⊆
        (V₀ : Set (ParabolicSpace n)) ∩ closedBall 0 √((n : ℝ) + 1) :=
      fun p hp ↦ ⟨hp.1, weierstrassGraphDomain_subset_closedBall n (hsub_dom hp)⟩
    refine (measure_mono hsub_ball).trans_lt ?_
    rw [← hm_cast, hausdorffMeasure_inter_closedBall_eq hV₀_hom V₀.zero_mem (by positivity)]
    exact ENNReal.ofReal_lt_top
  obtain ⟨c, _, hmeas_eq⟩ := exists_hausdorffMeasure_restrict_eq_smul_map_prod hV₀_vert
  let CubeW : Set (spatialSubmodule V₀) :=
    {w : spatialSubmodule V₀ | ∀ i : Fin n, i.1 ≠ 0 → w.1.ofLp i ∈ Icc 0 1}
  have hAE_meas : MeasurableSet (singularGraphDomain n) := by
    have heq : singularGraphDomain n =
        (V₀ : Set (ParabolicSpace n)) ∩
          ((⋂ i : Fin n, ⋂ _ : i.1 ≠ 0, {p : ParabolicSpace n | p.x.ofLp i ∈ Icc 0 1}) ∩
            {p : ParabolicSpace n | p.t ∈ singularHolderSet}) := by
      ext p; simp [singularGraphDomain_def, V₀]
    rw [heq]
    exact (isClosed_submodule V₀).measurableSet.inter
      ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_Icc.preimage
          ((PiLp.continuous_apply 2 _ i).comp continuous_x).measurable).inter
        (measurableSet_singularHolderSet.preimage continuous_t.measurable))
  have hA0_meas : MeasurableSet (weierstrassGraphDomain n) :=
    (isCompact_weierstrassGraphDomain n).isClosed.measurableSet
  have hpre_AE : verticalSplitLM V₀ ⁻¹' singularGraphDomain n = CubeW ×ˢ singularHolderSet := by
    ext ⟨w, t⟩
    have hw0 : verticalSplitLM V₀ (w, t) ∈ V₀ := verticalSplitLM_mem
      (isVerticalPlane_stdVerticalHyperplane hn).2.2.1 (w, t)
    simp only [mem_preimage, mem_prod, CubeW, mem_ofPred, mem_singularGraphDomain,
      verticalSplitLM_x, verticalSplitLM_t]
    exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨hw0, h1, h2⟩⟩
  have hpre_A0 : verticalSplitLM V₀ ⁻¹' weierstrassGraphDomain n = CubeW ×ˢ Icc 0 1 := by
    ext ⟨w, t⟩
    have hw0 : verticalSplitLM V₀ (w, t) ∈ V₀ := verticalSplitLM_mem
      (isVerticalPlane_stdVerticalHyperplane hn).2.2.1 (w, t)
    simp only [mem_preimage, mem_prod, CubeW, mem_ofPred, mem_weierstrassGraphDomain,
      verticalSplitLM_x, verticalSplitLM_t]
    exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun ⟨h1, h2⟩ ↦ ⟨hw0, h1, h2⟩⟩
  have hAE_sub_V₀ : singularGraphDomain n ⊆ (V₀ : Set (ParabolicSpace n)) := fun _ h ↦ h.1
  have hA0_sub_V₀ : weierstrassGraphDomain n ⊆ (V₀ : Set (ParabolicSpace n)) := fun _ h ↦ h.1
  have hAE_eq_A0 : μH[(n + 1 : ℝ)] (singularGraphDomain n) =
      μH[(n + 1 : ℝ)] (weierstrassGraphDomain n) := by
    have h1 := congr($hmeas_eq (singularGraphDomain n))
    have h2 := congr($hmeas_eq (weierstrassGraphDomain n))
    rw [Measure.restrict_apply hAE_meas, inter_eq_left.2 hAE_sub_V₀, smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_verticalSplitLM V₀).measurable hAE_meas, hpre_AE,
      Measure.prod_prod, volume_singularHolderSet, mul_one] at h1
    rw [Measure.restrict_apply hA0_meas, inter_eq_left.2 hA0_sub_V₀, smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_verticalSplitLM V₀).measurable hA0_meas, hpre_A0,
      Measure.prod_prod, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one] at h2
    exact h1.trans h2.symm
  have hA0_pos : 0 < μH[(n + 1 : ℝ)] (weierstrassGraphDomain n) := by
    by_contra hle
    have h0 : μH[(n + 1 : ℝ)] (weierstrassGraphDomain n) = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hle)
    have hG_le := (lipschitzWith_graphMap_weierstrassGraphFun n).hausdorffMeasure_image_le
      (d := (n + 1 : ℝ)) (by positivity) (weierstrassGraphDomain n)
    rw [← parabolicGraph_def, ← weierstrassGraph_def, h0, mul_zero] at hG_le
    exact (hausdorffMeasure_weierstrassGraph_pos_and_lt_top hn).1.not_ge hG_le
  have hAE_sub_proj : singularGraphDomain n ⊆ proj V₀ '' singularGraph n := fun x hx ↦
    ⟨graphMap (singularGraphFun n) x,
      by rw [singularGraph_def, parabolicGraph_def]; exact mem_image_of_mem _ hx,
      ((isParabolicLipschitzGraphFun_singularGraphFun_domain n).proj_graphMap hx).1⟩
  have hproj_le := (lipschitzWith_proj hV₀_hom).hausdorffMeasure_image_le
    (d := (n + 1 : ℝ)) (by positivity) (singularGraph n)
  rw [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at hproj_le
  exact ⟨(hAE_eq_A0 ▸ hA0_pos).trans_le ((measure_mono hAE_sub_proj).trans hproj_le), hfin⟩

/-- For $n \ge 1$, `singularGraph n` is vertically parabolic $(n + 1)$-rectifiable (`main.tex`
line 1064). -/
theorem isVerticallyParabolicRectifiable_singularGraph (hn : 1 ≤ n) :
    IsVerticallyParabolicRectifiable n (n + 1) (singularGraph n) := by
  rw [isVerticallyParabolicRectifiable_iff, isVerticallyLGRectifiable_iff]
  intro L hL
  obtain ⟨k, hk⟩ := (tendsto_singularHolderScale_atTop.eventually (gt_mem_nhds hL)).exists
  let Akj : ℕ → Set (ParabolicSpace n) := fun j ↦
    {p ∈ singularGraphDomain n | p.t ∈ singularHolderIntervals k j}
  let Gkj : ℕ → Set (ParabolicSpace n) := fun j ↦ parabolicGraph (Akj j) (singularGraphFun n)
  refine ⟨range Gkj, countable_range Gkj, ?_, ?_⟩
  · rintro _ ⟨j, rfl⟩
    rw [isVerticalLipschitzGraphWith_iff]
    refine ⟨hL, stdVerticalHyperplane n, isVerticalPlane_stdVerticalHyperplane hn,
      Akj j, singularGraphFun n, ?_, rfl⟩
    rw [isParabolicLipschitzGraphFun_iff]
    refine ⟨fun p hp ↦ hp.1.1, fun p _ ↦ ?_, fun x hx y hy ↦ ?_⟩
    · rw [singularGraphFun_def]
      exact (orthCompl (stdVerticalHyperplane n)).smul_mem _ (stdVerticalNormal_mem_orthCompl n)
    · rw [dist_eq, dist_eq, singularGraphFun_def, singularGraphFun_def, ← sub_smul]
      exact (homNorm_smul_stdVerticalNormal_le _).trans
        ((abs_singularHolderFun_sub_le_on_interval k j hx.2 hy.2).trans
          ((mul_le_mul_of_nonneg_right hk.le (Real.sqrt_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (sqrt_abs_t_le_homNorm (x - y)) hL.le)))
  · have hcov : singularGraph n \ ⋃₀ range Gkj = ∅ := by
      rw [sdiff_eq_empty]
      intro q hq
      rw [singularGraph_def, mem_parabolicGraph] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      obtain ⟨j, hpj⟩ :=
        mem_iUnion.1 (singularHolderSet_subset_iUnion_singularHolderIntervals k hp.2.2)
      exact ⟨Gkj j, ⟨j, rfl⟩, mem_parabolicGraph.2 ⟨p, ⟨hp, hpj⟩, rfl⟩⟩
    rw [hcov, measure_empty]

/-- For $n \ge 1$, `singularGraph n` is parabolic $(n + 1)$-rectifiable (`main.tex` line 1064). -/
theorem isParabolicRectifiable_singularGraph (hn : 1 ≤ n) :
    IsParabolicRectifiable n (n + 1) (singularGraph n) := by
  rw [isParabolicRectifiable_iff, isLGRectifiable_iff]
  intro L hL
  obtain ⟨S, hSc, hSvert, hScov⟩ :=
    isVerticallyLGRectifiable_iff.1
      (isVerticallyParabolicRectifiable_iff.1 (isVerticallyParabolicRectifiable_singularGraph hn))
      L hL
  exact isParabolicLipRectifiableWith_iff.2
    ⟨hL, S, hSc, fun G hG ↦ isLipschitzGraphWith_iff_or.2 (Or.inr (hSvert G hG)), hScov⟩

/-- **Orthogonality to regular vertical $(n + 1)$-Lipschitz graphs** (Example 8.2 `\label{ex4}`,
`main.tex` lines 1066–1074): for $n \ge 1$ and every regular vertical $(n + 1)$-Lipschitz graph
$G$, $\mathcal{H}^{n+1}(E \cap G) = 0$. -/
theorem hausdorffMeasure_singularGraph_inter_eq_zero_of_isRegularVerticalLipschitzGraph
    (hn : 1 ≤ n) {G : Set (ParabolicSpace n)} (hG : IsRegularVerticalLipschitzGraph n G) :
    μH[(n + 1 : ℝ)] (singularGraph n ∩ G) = 0 := by
  obtain ⟨L, V, A, g, hL, hV, hAm, hgm, hg, rfl, hreg⟩ := isRegularVerticalLipschitzGraph_iff.1 hG
  have hV_hom : IsHomogeneousPlane n (n + 1) V := Or.inr hV
  have hOH : orthCompl V ≤ horizontalHyperplane n := hV.isHorizontalPlane_orthCompl.2.2.1
  have hm_cast : ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) := by push_cast; rfl
  let C : Set (ParabolicSpace n) := A ∩ (fun p ↦ p + g p) ⁻¹' singularGraph n
  have hCm : MeasurableSet C :=
    hAm.inter ((measurableSet_singularGraph n).preimage (measurable_id.add hgm))
  have hC_sub_A : C ⊆ A := inter_subset_left
  have hC_sub_V : C ⊆ (V : Set (ParabolicSpace n)) :=
    hC_sub_A.trans (isParabolicLipschitzGraphFun_iff.1 hg).1
  have hinter_sub : singularGraph n ∩ parabolicGraph A g ⊆ graphMap g '' C := by
    rintro q ⟨hqE, hqG⟩
    obtain ⟨p, hpA, rfl⟩ := mem_parabolicGraph.1 hqG
    exact ⟨p, ⟨hpA, hqE⟩, graphMap_apply g p⟩
  obtain ⟨c_prod, hc_prod, hH_prod⟩ := exists_hausdorffMeasure_restrict_eq_smul_map_prod hV
  have hH_leb := hausdorffMeasure_restrict_eq_smul_planeLebesgue hV_hom
  rw [hm_cast] at hH_leb
  obtain ⟨hLpos, hLtop⟩ := planeLebesgue_inter_unitBall_pos_and_lt_top V
  let c_leb : ℝ≥0∞ := ENNReal.ofReal (planeBallConst V (n + 1) /
    (planeLebesgue V ((V : Set (ParabolicSpace n)) ∩ closedBall 0 1)).toReal)
  have hc_leb_ne0 : c_leb ≠ 0 :=
    (ENNReal.ofReal_pos.2 (div_pos (planeBallConst_pos hV_hom)
      (ENNReal.toReal_pos hLpos.ne' hLtop.ne))).ne'
  have hc_prod_ne0 : (c_prod : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hc_prod.ne'
  let kerFun : ParabolicSpace n × ℝ → ℝ≥0∞ := fun pu ↦
    Set.indicator {q : ParabolicSpace n × ℝ | inlLM n q.1.x + inrLM n q.2 ∈ A}
      (fun q ↦ ENNReal.ofReal
        ((g q.1 - g (inlLM n q.1.x + inrLM n q.2)).homNorm ^ 2 / (q.1.t - q.2) ^ 2)) pu
  have hker_meas : Measurable kerFun := by
    have hinl_cont : Continuous (fun q : ParabolicSpace n × ℝ ↦ inlLM n q.1.x + inrLM n q.2) := by
      have heq : (fun q : ParabolicSpace n × ℝ ↦ inlLM n q.1.x + inrLM n q.2) =
          fun q ↦ ofProd (q.1.x, q.2) := by ext ⟨p, u⟩ <;> simp
      rw [heq]
      exact continuous_ofProd.comp ((continuous_x.comp continuous_fst).prodMk continuous_snd)
    have hnum : Measurable (fun q : ParabolicSpace n × ℝ ↦
        (g q.1 - g (inlLM n q.1.x + inrLM n q.2)).homNorm ^ 2) :=
      (continuous_homNorm.measurable.comp
        ((hgm.comp measurable_fst).sub (hgm.comp hinl_cont.measurable))).pow_const 2
    have hden : Measurable (fun q : ParabolicSpace n × ℝ ↦ (q.1.t - q.2) ^ 2) :=
      ((continuous_t.comp continuous_fst).sub continuous_snd).measurable.pow_const 2
    exact (ENNReal.measurable_ofReal.comp (hnum.div hden)).indicator
      (hAm.preimage hinl_cont.measurable)
  let calderonInt : ParabolicSpace n → ℝ≥0∞ := fun p ↦
    ∫⁻ u in {u : ℝ | inlLM n p.x + inrLM n u ∈ A},
      ENNReal.ofReal ((g p - g (inlLM n p.x + inrLM n u)).homNorm ^ 2 / (p.t - u) ^ 2)
  have hcalderon_eq : ∀ p : ParabolicSpace n, calderonInt p = ∫⁻ u, kerFun (p, u) ∂volume :=
    fun p ↦ by
      have hind : (fun u : ℝ ↦ kerFun (p, u)) =
          Set.indicator {u : ℝ | inlLM n p.x + inrLM n u ∈ A}
            (fun u ↦ ENNReal.ofReal
              ((g p - g (inlLM n p.x + inrLM n u)).homNorm ^ 2 / (p.t - u) ^ 2)) := by
        ext u; by_cases hu : inlLM n p.x + inrLM n u ∈ A <;> simp [kerFun, hu]
      have hslice_m : MeasurableSet {u : ℝ | inlLM n p.x + inrLM n u ∈ A} := by
        have heq : (fun u : ℝ ↦ inlLM n p.x + inrLM n u) = fun u ↦ ofProd (p.x, u) := by
          ext u <;> simp
        have hcont : Continuous (fun u : ℝ ↦ inlLM n p.x + inrLM n u) := by
          rw [heq]; exact continuous_ofProd.comp (continuous_const.prodMk continuous_id)
        exact hAm.preimage hcont.measurable
      rw [hind, lintegral_indicator hslice_m]
  have hcalderon_meas : Measurable calderonInt :=
    funext hcalderon_eq ▸ hker_meas.lintegral_prod_right'
  have hgood_meas : MeasurableSet {p : ParabolicSpace n | p ∈ A → calderonInt p < ⊤} := by
    have heq : {p : ParabolicSpace n | p ∈ A → calderonInt p < ⊤} =
        Aᶜ ∪ (calderonInt ⁻¹' Iio ⊤) := by ext p; simp [imp_iff_not_or]
    exact heq ▸ hAm.compl.union (hcalderon_meas measurableSet_Iio)
  let μ_prod : Measure (spatialSubmodule V × ℝ) :=
    (volume : Measure (spatialSubmodule V)).prod (volume : Measure ℝ)
  have hae_map : ∀ᵐ p ∂Measure.map (verticalSplitLM V) μ_prod, p ∈ A → calderonInt p < ⊤ := by
    have h1 : ∀ᵐ p ∂(c_leb • planeLebesgue V), p ∈ A → calderonInt p < ⊤ := by
      rw [ae_iff, smul_apply, smul_eq_mul, mul_eq_zero, or_iff_right hc_leb_ne0]
      exact ae_iff.1 hreg
    rw [← hH_leb, hH_prod, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
      or_iff_right hc_prod_ne0] at h1
    exact ae_iff.2 h1
  have hae_prod : ∀ᵐ wt ∂μ_prod,
      verticalSplitLM V wt ∈ A → calderonInt (verticalSplitLM V wt) < ⊤ :=
    (ae_map_iff (continuous_verticalSplitLM V).measurable.aemeasurable hgood_meas).1 hae_map
  let D : Set (spatialSubmodule V × ℝ) := verticalSplitLM V ⁻¹' C
  have hDm : MeasurableSet D := hCm.preimage (continuous_verticalSplitLM V).measurable
  let i₀ : Fin n := ⟨0, hn⟩
  have hslice_null : ∀ᵐ w ∂(volume : Measure (spatialSubmodule V)),
      volume (Prod.mk w ⁻¹' D) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with w hw_ae
    let Bw : Set ℝ := Prod.mk w ⁻¹' D
    have hBw_m : MeasurableSet Bw := hDm.preimage measurable_prodMk_left
    have hBw_sub_sing : Bw ⊆ singularHolderSet := fun u hu ↦ by
      have hpC : verticalSplitLM V (w, u) ∈ C := hu
      have hgt0 : (g (verticalSplitLM V (w, u))).t = 0 :=
        hOH ((isParabolicLipschitzGraphFun_iff.1 hg).2.1 _ hpC.1)
      have hqt : (verticalSplitLM V (w, u) + g (verticalSplitLM V (w, u))).t = u := by
        rw [add_t, verticalSplitLM_t, hgt0, add_zero]
      exact hqt ▸ (mem_singularGraph_iff_coords.1 hpC.2).2.2
    have hdiv_top := ae_lintegral_singularHolderFun_div_sq_eq_top_of_subset hBw_m hBw_sub_sing
    rw [ae_restrict_iff' hBw_m] at hdiv_top
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hw_ae, hdiv_top] with t ht_fin ht_top ht_in
    have hp_t : verticalSplitLM V (w, t) ∈ C := ht_in
    have hfin_t : calderonInt (verticalSplitLM V (w, t)) < ⊤ := ht_fin hp_t.1
    have htop_t := ht_top ht_in
    have hBw_sub_A : Bw ⊆ {u : ℝ | inlLM n (verticalSplitLM V (w, t)).x + inrLM n u ∈ A} :=
      fun u hu ↦ by rw [mem_ofPred, verticalSplitLM_x]; exact (hu : verticalSplitLM V (w, u) ∈ C).1
    have hpoint_le : ∀ u ∈ Bw,
        ENNReal.ofReal ((singularHolderFun u - singularHolderFun t) ^ 2 / (u - t) ^ 2) ≤
          ENNReal.ofReal
            ((g (verticalSplitLM V (w, t)) -
              g (inlLM n (verticalSplitLM V (w, t)).x + inrLM n u)).homNorm ^ 2 /
              ((verticalSplitLM V (w, t)).t - u) ^ 2) := fun u hu ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      have hp_u : verticalSplitLM V (w, u) ∈ C := hu
      have hsplit_u : inlLM n (verticalSplitLM V (w, t)).x + inrLM n u =
          verticalSplitLM V (w, u) := by rw [verticalSplitLM_x, verticalSplitLM_apply]
      rw [hsplit_u, verticalSplitLM_t, show (u - t) ^ 2 = (t - u) ^ 2 by ring]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      have hgt0 : (g (verticalSplitLM V (w, t))).t = 0 :=
        hOH ((isParabolicLipschitzGraphFun_iff.1 hg).2.1 _ hp_t.1)
      have hgu0 : (g (verticalSplitLM V (w, u))).t = 0 :=
        hOH ((isParabolicLipschitzGraphFun_iff.1 hg).2.1 _ hp_u.1)
      have hqt_coord := (mem_singularGraph_iff_coords.1 hp_t.2).1 i₀ rfl
      have hqu_coord := (mem_singularGraph_iff_coords.1 hp_u.2).1 i₀ rfl
      rw [add_t, verticalSplitLM_t, hgt0, add_zero, add_x, verticalSplitLM_x] at hqt_coord
      rw [add_t, verticalSplitLM_t, hgu0, add_zero, add_x, verticalSplitLM_x] at hqu_coord
      have hdiff_coord : singularHolderFun u - singularHolderFun t =
          (g (verticalSplitLM V (w, u)) - g (verticalSplitLM V (w, t))).x.ofLp i₀ := by
        change singularHolderFun u - singularHolderFun t =
          (g (verticalSplitLM V (w, u))).x.ofLp i₀ - (g (verticalSplitLM V (w, t))).x.ofLp i₀
        linarith [show (w.1 + (g (verticalSplitLM V (w, t))).x).ofLp i₀ =
            w.1.ofLp i₀ + (g (verticalSplitLM V (w, t))).x.ofLp i₀ from rfl,
          show (w.1 + (g (verticalSplitLM V (w, u))).x).ofLp i₀ =
            w.1.ofLp i₀ + (g (verticalSplitLM V (w, u))).x.ofLp i₀ from rfl]
      have hcoord_sq : ((g (verticalSplitLM V (w, u)) -
          g (verticalSplitLM V (w, t))).x.ofLp i₀) ^ 2 ≤
          ‖(g (verticalSplitLM V (w, u)) - g (verticalSplitLM V (w, t))).x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        simpa [Real.norm_eq_abs, sq_abs] using Finset.single_le_sum
          (f := fun j : Fin n ↦
            ‖(g (verticalSplitLM V (w, u)) - g (verticalSplitLM V (w, t))).x.ofLp j‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
      have hx_le_hom : ‖(g (verticalSplitLM V (w, u)) - g (verticalSplitLM V (w, t))).x‖ ^ 2 ≤
          (g (verticalSplitLM V (w, t)) - g (verticalSplitLM V (w, u))).homNorm ^ 2 := by
        rw [homNorm_sub_comm (g (verticalSplitLM V (w, t))), homNorm_sq]
        linarith [abs_nonneg (g (verticalSplitLM V (w, u)) - g (verticalSplitLM V (w, t))).t]
      rw [hdiff_coord]; exact hcoord_sq.trans hx_le_hom
    have hle_int := (setLIntegral_mono' (μ := volume) hBw_m hpoint_le).trans
      (lintegral_mono_set (μ := volume) hBw_sub_A)
    rw [htop_t] at hle_int
    exact hfin_t.not_ge hle_int
  have hD_null : μ_prod D = 0 := by
    rw [Measure.prod_apply hDm]
    exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hDm)).2 hslice_null
  have hC_null : μH[(n + 1 : ℝ)] C = 0 := by
    have h1 := congr($hH_prod C)
    rw [Measure.restrict_apply hCm, inter_eq_left.2 hC_sub_V, smul_apply, smul_eq_mul,
      Measure.map_apply (continuous_verticalSplitLM V).measurable hCm, hD_null, mul_zero] at h1
    exact h1
  have hlip_g : LipschitzOnWith (Real.toNNReal (1 + L)) (graphMap g) A :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
      rw [Real.coe_toNNReal _ (by positivity), graphMap_apply, graphMap_apply, dist_eq,
        show x + g x - (y + g y) = (x - y) + (g x - g y) by abel]
      have htri := homNorm_add_le (x - y) (g x - g y)
      rw [← dist_eq, ← dist_eq] at htri
      linarith [(isParabolicLipschitzGraphFun_iff.1 hg).2.2 x hx y hy]
  have himg_le := (hlip_g.mono hC_sub_A).hausdorffMeasure_image_le (d := (n + 1 : ℝ))
    (by positivity)
  rw [hC_null, mul_zero] at himg_le
  exact nonpos_iff_eq_zero.1 ((measure_mono hinter_sub).trans himg_le)

/-- **Example 8.2** (`\label{ex4}`, `main.tex` lines 936–938): there exists a Borel-measurable
parabolic $(n + 1)$-rectifiable set $E \subseteq \mathbb{P}^n$ ($n \ge 1$) with
$0 < \mathcal{H}^{n+1}(E) < \infty$ such that $\mathcal{H}^{n+1}(E \cap G) = 0$ for every regular
vertical $(n + 1)$-Lipschitz graph $G$. -/
theorem exists_parabolicRectifiable_inter_regularVerticalLipschitzGraph_null (hn : 1 ≤ n) :
    ∃ E : Set (ParabolicSpace n),
      MeasurableSet E ∧
      IsParabolicRectifiable n (n + 1) E ∧
      0 < μH[(n + 1 : ℝ)] E ∧ μH[(n + 1 : ℝ)] E < ⊤ ∧
      ∀ G : Set (ParabolicSpace n), IsRegularVerticalLipschitzGraph n G →
        μH[(n + 1 : ℝ)] (E ∩ G) = 0 :=
  ⟨singularGraph n, measurableSet_singularGraph n, isParabolicRectifiable_singularGraph hn,
    (hausdorffMeasure_singularGraph_pos_and_lt_top hn).1,
    (hausdorffMeasure_singularGraph_pos_and_lt_top hn).2,
    fun _ hG ↦
      hausdorffMeasure_singularGraph_inter_eq_zero_of_isRegularVerticalLipschitzGraph hn hG⟩

end ExampleSingularHolder

end ParabolicSpace

end Papers.arxiv_2103_16401
