module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armand Gissler, Tim Hoheisel, "A note on
   the K-epigraph", arXiv:2107.00117 (v1), https://arxiv.org/abs/2107.00117. Original paper
   copyright (c) 2021 Armand Gissler, Tim Hoheisel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2107_00117.CompositeConvexity
public import Papers.arxiv_2107_00117.SpectralMapping

/-!
# Formalization Notes Counterexamples and Non-Vacuity Witnesses

This module formalizes four genuine-carrier counterexamples to compiled statements in
`arXiv:2107.00117v1` and two non-vacuity joint-satisfiability witnesses on
`EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

- **Erratum 1** (`main.tex` line 431, Section 2): `horizonCone_Ioo_zero_one`,
  `erratum_add_horizonCone_ne_closure`.
- **Erratum 2** (`main.tex` line 447, Section 2):
  `erratum_lem_l1_reversed_ineq`, `erratum_lem_l1_not_equiv`.
- **Erratum 3** (`main.tex` lines 1202 and 1225, Section 4.2.1,
  Proposition 36 and Corollary 37):
  `erratum3Cone`, `erratum3Map`, `kEpigraph_erratum3_eq_closedConvexHull`,
  `erratum_prop_K_subset_dualCone_hatKF`, `erratum_cor_K_subset_dualCone_self`.
- **Erratum 4** (`main.tex` line 1767, Section 4.4.5, Proposition 53 part a):
  `erratum_prop_spec_polar_sign`.
- **Non-vacuity witnesses** (Sections 2–4.2 and Section 5): `nonnegCone2`, `quadMap2`, `sumFun2`,
  `nonvacuity_kEpigraph_eq_closedConvexHull`, `nonvacuity_composite_convexity_tfae`.

## Source correspondence

- `arXiv:2107.00117v1`, Section 2 (lines 431 and 443–455).
- `arXiv:2107.00117v1`, Section 4.2 (lines 1202–1232,
  Proposition 36 and Corollary 37).
- `arXiv:2107.00117v1`, Section 4.4.5 (line 1767, Proposition 53 part a).
- `arXiv:2107.00117v1`, Sections 2–4.2 and Section 5 (joint-satisfiability witnesses).

## Formalization Notes

Each of the four counterexamples verifies a discrepancy in the compiled text of
`arXiv:2107.00117v1` under all standing and local hypotheses of the corresponding statement; the
repaired statements are proved in `PolarityHorizon`, `HorizonCharacterization`, and
`SpectralMapping`.
-/

public section

open Filter Topology
open scoped Pointwise

namespace Papers.arxiv_2107_00117

/-! ### Shared finite-dimensional helpers -/

section Helpers

private lemma inner_fin2_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma convex_combination_sq_le {a x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ 1 - a) :
    (a * x + (1 - a) * y) ^ 2 ≤ a * x ^ 2 + (1 - a) * y ^ 2 := by
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)),
    show a * x ^ 2 + (1 - a) * y ^ 2 - (a * x + (1 - a) * y) ^ 2 =
      a * (1 - a) * (x - y) ^ 2 by ring]

private lemma continuous_toLp_fin2 {X : Type*} [TopologicalSpace X] {f₀ f₁ : X → ℝ}
    (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) :
    Continuous (fun x : X ↦ (WithLp.toLp 2 ![f₀ x, f₁ x] : EuclideanSpace ℝ (Fin 2))) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simpa using hf₀
  · simpa using hf₁

private lemma coe_mem_gamma0Set_of_convexOn_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nonempty E] {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) : (fun x ↦ (f x : EReal)) ∈ gamma0Set E := by
  have hbot : ∀ x, (f x : EReal) ≠ ⊥ := fun _ ↦ EReal.coe_ne_bot _
  have hdom : effDom (fun x ↦ (f x : EReal)) = Set.univ := by ext x; simp [EReal.coe_lt_top]
  exact mem_gamma0Set_iff.mpr ⟨mem_gammaSet_iff.mpr ⟨isProperFun_iff.mpr
    ⟨⟨Classical.arbitrary E, by rw [hdom]; trivial⟩, hbot⟩,
    (isConvexFun_iff_convexOn_toReal hbot).mpr (by simpa [hdom] using hconv)⟩,
    isClosedFun_iff_lowerSemicontinuous.mpr
      (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous⟩

end Helpers

/-! ### Erratum 1: $C + C^\infty \ne \mathrm{cl}\, C$ for a nonempty convex set -/

section Erratum1

/-- The horizon cone of the bounded open interval `(0, 1) ⊆ ℝ` is `{0}`. -/
theorem horizonCone_Ioo_zero_one : horizonCone (Set.Ioo (0 : ℝ) 1) = {0} := by
  have hne : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  ext u
  rw [Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun hu ↦ hu ▸ (isCone_horizonCone hne).zero_mem⟩
  obtain ⟨t, x, ht_pos, ht0, hx_mem, hlim⟩ := mem_horizonCone_iff_seq.mp hu
  have hsq : Tendsto (fun k ↦ t k • x k) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
      (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [smul_eq_mul]; exact mul_nonneg (ht_pos k).le (hx_mem k).1.le
    · rw [smul_eq_mul]; exact mul_le_of_le_one_right (ht_pos k).le (hx_mem k).2.le
  exact tendsto_nhds_unique hlim hsq

/-- Counterexample showing that a nonempty convex set `C ⊆ ℝ` need not satisfy
`C + horizonCone C = closure C`, witnessed by `C = Set.Ioo (0 : ℝ) 1`. -/
theorem erratum_add_horizonCone_ne_closure :
    ∃ C : Set ℝ, C.Nonempty ∧ Convex ℝ C ∧ horizonCone C = {0} ∧
      C + horizonCone C ≠ closure C := by
  refine ⟨Set.Ioo (0 : ℝ) 1, ⟨1 / 2, by norm_num, by norm_num⟩, convex_Ioo 0 1,
    horizonCone_Ioo_zero_one, ?_⟩
  rw [horizonCone_Ioo_zero_one, Set.add_singleton, closure_Ioo zero_ne_one]
  intro hEq
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  rw [← hEq] at h0
  rcases h0 with ⟨x, hx, hx0⟩
  linarith [hx.1]

end Erratum1

/-! ### Erratum 2: reversed inequality in the dual characterization of `coneLE` -/

section Erratum2

/-- Counterexample showing that for a closed convex cone `K` and `x, y` with `coneLE K x y`,
the reversed dual inequality `inner ℝ u y ≤ inner ℝ u x` fails for some `u ∈ dualCone K`. -/
theorem erratum_lem_l1_reversed_ineq :
    ∃ (K : Set ℝ) (x y u : ℝ), IsCone K ∧ IsClosed K ∧ Convex ℝ K ∧
      coneLE K x y ∧ u ∈ dualCone K ∧ ¬ (inner ℝ u y ≤ inner ℝ u x) := by
  refine ⟨Set.Ici (0 : ℝ), 0, 1, 1, ?_, isClosed_Ici, convex_Ici 0, ?_, ?_, ?_⟩
  · exact isCone_iff.mpr ⟨⟨0, le_rfl⟩, fun v hv t ht ↦ mul_nonneg ht hv⟩
  · rw [coneLE_iff]; simp
  · rw [mem_dualCone_iff]; intro v hv; simpa using hv
  · simp

/-- The reversed dual equivalence fails on the closed convex cone `Set.Ici (0 : ℝ)` at `x = 0`,
`y = 1`. -/
theorem erratum_lem_l1_not_equiv :
    ¬ (coneLE (Set.Ici (0 : ℝ)) (0 : ℝ) 1 ↔
        ∀ u ∈ dualCone (Set.Ici (0 : ℝ)), inner ℝ u (1 : ℝ) ≤ inner ℝ u 0) := by
  intro hiff
  have hle : coneLE (Set.Ici (0 : ℝ)) (0 : ℝ) 1 := by rw [coneLE_iff]; simp
  have hu : (1 : ℝ) ∈ dualCone (Set.Ici (0 : ℝ)) := by
    rw [mem_dualCone_iff]; intro v hv; simpa using hv
  have hbad := hiff.mp hle 1 hu
  simp at hbad
  norm_num at hbad

end Erratum2

/-! ### Erratum 3: $\mathrm{Epi}_K F = \overline{\mathrm{co}}(\mathrm{gph}\, F)$ does not imply
$K \subseteq -\hat{K}_F^\circ$ or $K \subseteq -K^\circ$ -/

section Erratum3

/-- The closed convex pointed obtuse cone generated by `(1, 0)` and `(-1, 1)` in `ℝ²`. -/
def erratum3Cone : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ y 1 ∧ 0 ≤ y 0 + y 1}

/-- Definitional equality for `erratum3Cone`. -/
lemma erratum3Cone_def :
    erratum3Cone = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 1 ∧ 0 ≤ y 0 + y 1} := by rfl

/-- Membership characterization for `erratum3Cone`. -/
@[simp, grind =] lemma mem_erratum3Cone_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ erratum3Cone ↔ 0 ≤ y 1 ∧ 0 ≤ y 0 + y 1 := by rfl

/-- Quadratic map `F(x₀, x₁) = (x₀² - x₁², x₁²)` lifted to `WithTop (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def erratum3Map :
    EuclideanSpace ℝ (Fin 2) → WithTop (EuclideanSpace ℝ (Fin 2)) :=
  liftTotal fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2 - (x 1) ^ 2, (x 1) ^ 2]

/-- Definitional equality for `erratum3Map`. -/
lemma erratum3Map_def :
    erratum3Map = liftTotal fun x : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![(x 0) ^ 2 - (x 1) ^ 2, (x 1) ^ 2] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Evaluation of `erratum3Map`. -/
@[simp] lemma erratum3Map_apply (x : EuclideanSpace ℝ (Fin 2)) :
    erratum3Map x =
      ((WithLp.toLp 2 ![(x 0) ^ 2 - (x 1) ^ 2, (x 1) ^ 2] : EuclideanSpace ℝ (Fin 2)) :
        WithTop (EuclideanSpace ℝ (Fin 2))) := by
  rw [erratum3Map_def, liftTotal_apply]

/-- `erratum3Cone` is a cone. -/
theorem isCone_erratum3Cone : IsCone erratum3Cone := by
  refine isCone_iff.mpr ⟨⟨0, by simp⟩, fun y hy t ht ↦ ?_⟩
  rcases mem_erratum3Cone_iff.mp hy with ⟨hy1, hy01⟩
  refine mem_erratum3Cone_iff.mpr ⟨?_, ?_⟩
  · simpa [PiLp.smul_apply, smul_eq_mul] using mul_nonneg ht hy1
  · have heq : (t • y) 0 + (t • y) 1 = t * (y 0 + y 1) := by
      simp [PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]; exact mul_nonneg ht hy01

/-- `erratum3Cone` is closed. -/
theorem isClosed_erratum3Cone : IsClosed erratum3Cone := by
  have hEq : erratum3Cone =
      {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 1} ∩
        {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 + y 1} := by
    ext y; simp
  rw [hEq]
  exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1)).inter
    (isClosed_le continuous_const
      ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)))

/-- `erratum3Cone` is convex. -/
theorem convex_erratum3Cone : Convex ℝ erratum3Cone := by
  intro y hy z hz a b ha hb _
  rcases mem_erratum3Cone_iff.mp hy with ⟨hy1, hy01⟩
  rcases mem_erratum3Cone_iff.mp hz with ⟨hz1, hz01⟩
  refine mem_erratum3Cone_iff.mpr ⟨?_, ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hy1) (mul_nonneg hb hz1)
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [mul_nonneg ha hy01, mul_nonneg hb hz01]

/-- `erratum3Cone` is pointed. -/
theorem isPointedCone_erratum3Cone : IsPointedCone erratum3Cone := by
  refine isPointedCone_iff.mpr ⟨isCone_erratum3Cone, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, hny⟩
    rw [mem_erratum3Cone_iff] at hy
    rw [Set.mem_neg, mem_erratum3Cone_iff] at hny
    simp only [PiLp.neg_apply] at hny
    rw [Set.mem_singleton_iff]
    ext i
    fin_cases i <;> simp <;> linarith
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨isCone_erratum3Cone.zero_mem, by simp [isCone_erratum3Cone.zero_mem]⟩

/-- The dual cone of `erratum3Cone` is `{u | 0 ≤ u 0 ∧ u 0 ≤ u 1}`. -/
theorem dualCone_erratum3Cone_eq :
    dualCone erratum3Cone = {u : EuclideanSpace ℝ (Fin 2) | 0 ≤ u 0 ∧ u 0 ≤ u 1} := by
  ext u
  rw [mem_dualCone_iff]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hu0, hu01⟩ y hy ↦ ?_⟩
  · have h1 := h (WithLp.toLp 2 ![1, 0]) (by simp)
    rw [inner_fin2_eq] at h1; simpa using h1
  · have h2 := h (WithLp.toLp 2 ![-1, 1]) (by simp)
    rw [inner_fin2_eq] at h2; simp at h2; linarith
  · rcases mem_erratum3Cone_iff.mp hy with ⟨hy1, hy01⟩
    rw [inner_fin2_eq]
    have hdecomp : y 0 * u 0 + y 1 * u 1 = u 0 * (y 0 + y 1) + (u 1 - u 0) * y 1 := by ring
    rw [hdecomp]
    exact add_nonneg (mul_nonneg hu0 hy01) (mul_nonneg (sub_nonneg.mpr hu01) hy1)

/-- `erratum3Map` is proper. -/
theorem isProperMap_erratum3Map : IsProperMap erratum3Map :=
  isProperMap_iff.mpr ⟨0, mem_domMap_iff.mpr (by rw [erratum3Map_apply]; exact WithTop.coe_ne_top)⟩

/-- `erratum3Map` is `erratum3Cone`-convex. -/
theorem isKConvex_erratum3Map : IsKConvex erratum3Cone erratum3Map := by
  rw [isKConvex_iff_forall_dualCone isCone_erratum3Cone isClosed_erratum3Cone convex_erratum3Cone]
  intro u hu
  rw [dualCone_erratum3Cone_eq] at hu
  rcases hu with ⟨hu0, hu01⟩
  rw [isConvexFun_iff_convexOn_toReal (scalarize_ne_bot u erratum3Map), effDom_scalarize,
    erratum3Map_def, domMap_liftTotal]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  have hval : ∀ z : EuclideanSpace ℝ (Fin 2),
      (scalarize u (liftTotal fun p : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![(p 0) ^ 2 - (p 1) ^ 2, (p 1) ^ 2] : EuclideanSpace ℝ (Fin 2))) z).toReal =
        u 0 * (z 0) ^ 2 + (u 1 - u 0) * (z 1) ^ 2 := fun z ↦ by
    rw [scalarize_liftTotal_apply, EReal.toReal_coe, inner_fin2_eq]; simp; ring
  simp only [smul_eq_mul, hval, PiLp.add_apply, PiLp.smul_apply]
  have h0 := mul_le_mul_of_nonneg_left (convex_combination_sq_le (x := x 0) (y := y 0) ha hb) hu0
  have h1 := mul_le_mul_of_nonneg_left (convex_combination_sq_le (x := x 1) (y := y 1) ha hb)
    (sub_nonneg.mpr hu01)
  linarith

/-- `erratum3Map` is `erratum3Cone`-closed. -/
theorem isKClosed_erratum3Map : IsKClosed erratum3Cone erratum3Map := by
  rw [erratum3Map_def]
  exact isKClosed_liftTotal_of_continuous isClosed_erratum3Cone
    (continuous_toLp_fin2
      (((PiLp.continuous_apply 2 _ 0).pow 2).sub ((PiLp.continuous_apply 2 _ 1).pow 2))
      ((PiLp.continuous_apply 2 _ 1).pow 2))

/-- The $K$-epigraph of `erratum3Map` equals the closed convex hull of its graph. -/
theorem kEpigraph_erratum3_eq_closedConvexHull :
    kEpigraph erratum3Cone erratum3Map = closedConvexHull ℝ (graphMap erratum3Map) := by
  refine kEpigraph_eq_closedConvexHull_of_subset isCone_erratum3Cone isClosed_erratum3Cone
    convex_erratum3Cone isKConvex_erratum3Map isKClosed_erratum3Map ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  rcases mem_erratum3Cone_iff.mp hy with ⟨hy1, hy01⟩
  let xPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (y 0 + y 1), Real.sqrt (y 1)]
  let xNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sqrt (y 0 + y 1), -Real.sqrt (y 1)]
  have hPos : (xPos, y) ∈ graphMap erratum3Map := by
    rw [mem_graphMap_iff, erratum3Map_apply, WithTop.coe_inj]
    ext i
    fin_cases i
    · simp [xPos, Real.sq_sqrt hy01, Real.sq_sqrt hy1]
    · simp [xPos, Real.sq_sqrt hy1]
  have hNeg : (xNeg, y) ∈ graphMap erratum3Map := by
    rw [mem_graphMap_iff, erratum3Map_apply, WithTop.coe_inj]
    ext i
    fin_cases i
    · simp [xNeg, Real.sq_sqrt hy01, Real.sq_sqrt hy1]
    · simp [xNeg, Real.sq_sqrt hy1]
  have hmid : (1 / 2 : ℝ) • (xPos, y) + (1 / 2 : ℝ) • (xNeg, y) = (0, y) := by
    ext i
    · fin_cases i <;> simp [xPos, xNeg]
    · fin_cases i <;> simp <;> ring
  rw [← hmid]
  exact convex_closedConvexHull (subset_closedConvexHull (𝕜 := ℝ) hPos)
    (subset_closedConvexHull (𝕜 := ℝ) hNeg) (by norm_num) (by norm_num) (by norm_num)

/-- The minimal closed convex cone `hatKFCone erratum3Map` equals `erratum3Cone`. -/
theorem hatKFCone_erratum3Map_eq : hatKFCone erratum3Map = erratum3Cone := by
  obtain ⟨_, hK_eq, hKF_eq⟩ :=
    (kEpigraph_eq_closedConvexHull_iff_eq_kUpperFCone_and_hatKFCone isCone_erratum3Cone
      isProperMap_erratum3Map).mp kEpigraph_erratum3_eq_closedConvexHull
  exact (hK_eq.trans hKF_eq).symm

/-- `erratum3Cone` is not contained in its own dual cone. -/
theorem not_erratum3Cone_subset_dualCone : ¬ (erratum3Cone ⊆ dualCone erratum3Cone) := by
  intro hsub
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  have he₀ : e₀ ∈ erratum3Cone := by simp [e₀]
  have hv₁ : v₁ ∈ erratum3Cone := by simp [v₁]
  have hge := (mem_dualCone_iff.mp (hsub hv₁)) e₀ he₀
  rw [inner_fin2_eq] at hge
  simp [e₀, v₁] at hge
  norm_num at hge

/-- Counterexample showing that a closed convex pointed cone `K` and a proper `K`-convex,
`K`-closed map `F` with `kEpigraph K F = closedConvexHull ℝ (graphMap F)` need not satisfy
`K ⊆ dualCone (hatKFCone F)`. -/
theorem erratum_prop_K_subset_dualCone_hatKF :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → WithTop (EuclideanSpace ℝ (Fin 2))),
      IsPointedCone K ∧ IsClosed K ∧ Convex ℝ K ∧
      IsProperMap F ∧ IsKConvex K F ∧ IsKClosed K F ∧
      kEpigraph K F = closedConvexHull ℝ (graphMap F) ∧
      hatKFCone F = K ∧ ¬ (K ⊆ dualCone (hatKFCone F)) := by
  refine ⟨erratum3Cone, erratum3Map, isPointedCone_erratum3Cone, isClosed_erratum3Cone,
    convex_erratum3Cone, isProperMap_erratum3Map, isKConvex_erratum3Map, isKClosed_erratum3Map,
    kEpigraph_erratum3_eq_closedConvexHull, hatKFCone_erratum3Map_eq, ?_⟩
  rw [hatKFCone_erratum3Map_eq]
  exact not_erratum3Cone_subset_dualCone

/-- Counterexample showing that a closed convex pointed cone `K` and a proper `K`-convex,
`K`-closed map `F` with `kEpigraph K F = closedConvexHull ℝ (graphMap F)` need not satisfy
`K ⊆ dualCone K`. -/
theorem erratum_cor_K_subset_dualCone_self :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → WithTop (EuclideanSpace ℝ (Fin 2))),
      IsPointedCone K ∧ IsClosed K ∧ Convex ℝ K ∧
      IsProperMap F ∧ IsKConvex K F ∧ IsKClosed K F ∧
      kEpigraph K F = closedConvexHull ℝ (graphMap F) ∧
      ¬ (K ⊆ dualCone K) :=
  ⟨erratum3Cone, erratum3Map, isPointedCone_erratum3Cone, isClosed_erratum3Cone,
    convex_erratum3Cone, isProperMap_erratum3Map, isKConvex_erratum3Map, isKClosed_erratum3Map,
    kEpigraph_erratum3_eq_closedConvexHull, not_erratum3Cone_subset_dualCone⟩

end Erratum3

/-! ### Erratum 4: omitted minus sign in the polar cone of the majorization cone $K_n$ -/

section Erratum4

/-- Counterexample in dimension `n = 2` showing that the cone of nonincreasing vectors is
`dualCone (majorizationCone 2)` (`-K_2^\circ`) rather than `polarCone (majorizationCone 2)`
(`K_2^\circ`), witnessed by `v = (1, -1) ∈ majorizationCone 2` and `w = (2, 1)`. -/
theorem erratum_prop_spec_polar_sign :
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    v ∈ majorizationCone 2 ∧ w 1 ≤ w 0 ∧ Antitone w.ofLp ∧
      0 < inner ℝ v w ∧ w ∈ dualCone (majorizationCone 2) ∧
      w ∉ polarCone (majorizationCone 2) ∧
      polarCone (majorizationCone 2) ≠ {z : EuclideanSpace ℝ (Fin 2) | Antitone z.ofLp} := by
  intro v w
  have hv : v ∈ majorizationCone 2 := by
    rw [mem_majorizationCone_iff]
    refine ⟨fun k ↦ ?_, by simp [v, Fin.sum_univ_two]⟩
    fin_cases k <;> simp [v, Fin.sum_univ_two]
  have hw_anti : Antitone w.ofLp := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢
  have hinn : inner ℝ v w = 1 := by
    rw [inner_fin2_eq]; simp [v, w]; norm_num
  have hw_dual : w ∈ dualCone (majorizationCone 2) := by
    rw [dualCone_majorizationCone_eq]; exact hw_anti
  have hw_not_polar : w ∉ polarCone (majorizationCone 2) := fun hw_pol ↦ by
    have hle := mem_polarCone_iff.mp hw_pol v hv
    linarith
  refine ⟨hv, by simp [w], hw_anti, by linarith, hw_dual, hw_not_polar, fun hEq ↦ ?_⟩
  exact hw_not_polar (hEq.symm ▸ hw_anti)

end Erratum4

/-! ### Non-vacuity joint-satisfiability witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

/-- The nonnegative orthant `ℝ₊²` in `EuclideanSpace ℝ (Fin 2)`. -/
def nonnegCone2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | 0 ≤ y 0 ∧ 0 ≤ y 1}

/-- Definitional equality for `nonnegCone2`. -/
lemma nonnegCone2_def :
    nonnegCone2 = {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0 ∧ 0 ≤ y 1} := by rfl

/-- Membership characterization for `nonnegCone2`. -/
@[simp, grind =] lemma mem_nonnegCone2_iff {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ nonnegCone2 ↔ 0 ≤ y 0 ∧ 0 ≤ y 1 := by rfl

/-- The coordinatewise squaring map `F(x₀, x₁) = (x₀², x₁²)` lifted to `WithTop`. -/
noncomputable def quadMap2 :
    EuclideanSpace ℝ (Fin 2) → WithTop (EuclideanSpace ℝ (Fin 2)) :=
  liftTotal fun x ↦ WithLp.toLp 2 ![(x 0) ^ 2, (x 1) ^ 2]

/-- Definitional equality for `quadMap2`. -/
lemma quadMap2_def :
    quadMap2 = liftTotal fun x : EuclideanSpace ℝ (Fin 2) ↦
      (WithLp.toLp 2 ![(x 0) ^ 2, (x 1) ^ 2] : EuclideanSpace ℝ (Fin 2)) := by rfl

/-- Evaluation of `quadMap2`. -/
@[simp] lemma quadMap2_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadMap2 x =
      ((WithLp.toLp 2 ![(x 0) ^ 2, (x 1) ^ 2] : EuclideanSpace ℝ (Fin 2)) :
        WithTop (EuclideanSpace ℝ (Fin 2))) := by
  rw [quadMap2_def, liftTotal_apply]

/-- The linear functional `g(y₀, y₁) = y₀ + y₁` on `EuclideanSpace ℝ (Fin 2)` as an `EReal` map. -/
def sumFun2 (y : EuclideanSpace ℝ (Fin 2)) : EReal :=
  ((y 0 + y 1 : ℝ) : EReal)

/-- Definitional equality for `sumFun2`. -/
lemma sumFun2_def :
    sumFun2 = fun y : EuclideanSpace ℝ (Fin 2) ↦ ((y 0 + y 1 : ℝ) : EReal) := by rfl

/-- Evaluation of `sumFun2`. -/
@[simp] lemma sumFun2_apply (y : EuclideanSpace ℝ (Fin 2)) :
    sumFun2 y = ((y 0 + y 1 : ℝ) : EReal) := by rfl

private lemma isCone_nonnegCone2 : IsCone nonnegCone2 := by
  refine isCone_iff.mpr ⟨⟨0, by simp⟩, fun y hy t ht ↦ ?_⟩
  rcases mem_nonnegCone2_iff.mp hy with ⟨hy0, hy1⟩
  exact mem_nonnegCone2_iff.mpr ⟨by simpa [PiLp.smul_apply] using mul_nonneg ht hy0,
    by simpa [PiLp.smul_apply] using mul_nonneg ht hy1⟩

private lemma isClosed_nonnegCone2 : IsClosed nonnegCone2 := by
  have hEq : nonnegCone2 =
      {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 0} ∩ {y : EuclideanSpace ℝ (Fin 2) | 0 ≤ y 1} := by
    ext y; simp
  rw [hEq]
  exact (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ 1))

private lemma convex_nonnegCone2 : Convex ℝ nonnegCone2 := by
  intro y hy z hz a b ha hb _
  rcases mem_nonnegCone2_iff.mp hy with ⟨hy0, hy1⟩
  rcases mem_nonnegCone2_iff.mp hz with ⟨hz0, hz1⟩
  exact mem_nonnegCone2_iff.mpr
    ⟨by simpa [PiLp.add_apply, PiLp.smul_apply] using
        add_nonneg (mul_nonneg ha hy0) (mul_nonneg hb hz0),
      by simpa [PiLp.add_apply, PiLp.smul_apply] using
        add_nonneg (mul_nonneg ha hy1) (mul_nonneg hb hz1)⟩

private lemma isPointedCone_nonnegCone2 : IsPointedCone nonnegCone2 := by
  refine isPointedCone_iff.mpr ⟨isCone_nonnegCone2, Set.Subset.antisymm ?_ ?_⟩
  · rintro y ⟨hy, hny⟩
    rw [mem_nonnegCone2_iff] at hy
    rw [Set.mem_neg, mem_nonnegCone2_iff] at hny
    simp only [PiLp.neg_apply] at hny
    rw [Set.mem_singleton_iff]
    ext i
    fin_cases i <;> simp <;> linarith
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨isCone_nonnegCone2.zero_mem, by simp [isCone_nonnegCone2.zero_mem]⟩

private lemma dualCone_nonnegCone2_eq : dualCone nonnegCone2 = nonnegCone2 := by
  ext u
  rw [mem_dualCone_iff, mem_nonnegCone2_iff]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hu0, hu1⟩ y hy ↦ ?_⟩
  · have h0 := h (WithLp.toLp 2 ![1, 0]) (by simp)
    rw [inner_fin2_eq] at h0; simpa using h0
  · have h1 := h (WithLp.toLp 2 ![0, 1]) (by simp)
    rw [inner_fin2_eq] at h1; simpa using h1
  · rcases mem_nonnegCone2_iff.mp hy with ⟨hy0, hy1⟩
    rw [inner_fin2_eq]
    exact add_nonneg (mul_nonneg hy0 hu0) (mul_nonneg hy1 hu1)

private lemma isKConvex_quadMap2 : IsKConvex nonnegCone2 quadMap2 := by
  rw [isKConvex_iff_forall_dualCone isCone_nonnegCone2 isClosed_nonnegCone2 convex_nonnegCone2,
    dualCone_nonnegCone2_eq]
  intro u hu
  rcases mem_nonnegCone2_iff.mp hu with ⟨hu0, hu1⟩
  rw [isConvexFun_iff_convexOn_toReal (scalarize_ne_bot u quadMap2), effDom_scalarize,
    quadMap2_def, domMap_liftTotal]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
  subst hb_eq
  have hval : ∀ z : EuclideanSpace ℝ (Fin 2),
      (scalarize u (liftTotal fun p : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![(p 0) ^ 2, (p 1) ^ 2] : EuclideanSpace ℝ (Fin 2))) z).toReal =
        u 0 * (z 0) ^ 2 + u 1 * (z 1) ^ 2 := fun z ↦ by
    rw [scalarize_liftTotal_apply, EReal.toReal_coe, inner_fin2_eq]; simp
  simp only [smul_eq_mul, hval, PiLp.add_apply, PiLp.smul_apply]
  have h0 := mul_le_mul_of_nonneg_left (convex_combination_sq_le (x := x 0) (y := y 0) ha hb) hu0
  have h1 := mul_le_mul_of_nonneg_left (convex_combination_sq_le (x := x 1) (y := y 1) ha hb) hu1
  linarith

private lemma isKClosed_quadMap2 : IsKClosed nonnegCone2 quadMap2 := by
  rw [quadMap2_def]
  exact isKClosed_liftTotal_of_continuous isClosed_nonnegCone2
    (continuous_toLp_fin2
      ((PiLp.continuous_apply 2 _ 0).pow 2)
      ((PiLp.continuous_apply 2 _ 1).pow 2))

private lemma kFCone_quadMap2_eq : kFCone quadMap2 = nonnegCone2 := by
  have hdom : Convex ℝ (domMap quadMap2) := by
    rw [quadMap2_def, domMap_liftTotal]; exact convex_univ
  have hdual : dualCone (kFCone quadMap2) = nonnegCone2 := by
    rw [dualCone_kFCone_eq hdom]
    ext u
    simp only [Set.mem_ofPred_eq, mem_nonnegCone2_iff]
    rw [isConvexFun_iff_convexOn_toReal (scalarize_ne_bot u quadMap2), effDom_scalarize,
      quadMap2_def, domMap_liftTotal]
    have hval : ∀ z : EuclideanSpace ℝ (Fin 2),
        (scalarize u (liftTotal fun p : EuclideanSpace ℝ (Fin 2) ↦
          (WithLp.toLp 2 ![(p 0) ^ 2, (p 1) ^ 2] : EuclideanSpace ℝ (Fin 2))) z).toReal =
          u 0 * (z 0) ^ 2 + u 1 * (z 1) ^ 2 := fun z ↦ by
      rw [scalarize_liftTotal_apply, EReal.toReal_coe, inner_fin2_eq]; simp
    refine ⟨fun hconv ↦ ⟨?_, ?_⟩, fun ⟨hu0, hu1⟩ ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
    · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
      let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have hmid := hconv.2 (Set.mem_univ p) (Set.mem_univ q)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = 0 := by ext i; fin_cases i <;> simp [p, q]
      dsimp only at hmid; rw [hpq, hval 0, hval p, hval q] at hmid; simp [p, q] at hmid; linarith
    · let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
      let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have hmid := hconv.2 (Set.mem_univ p) (Set.mem_univ q)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpq : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q = 0 := by ext i; fin_cases i <;> simp [p, q]
      dsimp only at hmid; rw [hpq, hval 0, hval p, hval q] at hmid; simp [p, q] at hmid; linarith
    · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      subst hb_eq
      simp only [smul_eq_mul, hval, PiLp.add_apply, PiLp.smul_apply]
      have h0 := mul_le_mul_of_nonneg_left
        (convex_combination_sq_le (x := x 0) (y := y 0) ha hb) hu0
      have h1 := mul_le_mul_of_nonneg_left
        (convex_combination_sq_le (x := x 1) (y := y 1) ha hb) hu1
      linarith
  rw [← dualCone_dualCone_eq_self (isCone_kFCone quadMap2) (isClosed_kFCone quadMap2)
    (convex_kFCone quadMap2), hdual, dualCone_nonnegCone2_eq]

/-- Non-vacuity joint-satisfiability witness on `EuclideanSpace ℝ (Fin 2)`: the nonnegative
orthant `nonnegCone2` and the quadratic map `quadMap2` jointly satisfy pointedness, closedness,
convexity, non-degeneracy (`K ≠ {0}`, `K ≠ Set.univ`), self-duality (`K ⊆ dualCone K`),
properness, $K$-convexity, $K$-closedness, existence of $\hat{K}_F$, coincidence
`kFCone F = hatKFCone F = kUpperFCone F = K`, and
`kEpigraph K F = closedConvexHull ℝ (graphMap F)`. -/
theorem nonvacuity_kEpigraph_eq_closedConvexHull :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → WithTop (EuclideanSpace ℝ (Fin 2))),
      IsPointedCone K ∧ IsClosed K ∧ Convex ℝ K ∧
      K ≠ {0} ∧ K ≠ Set.univ ∧ K ⊆ dualCone K ∧
      IsProperMap F ∧ IsKConvex K F ∧ IsKClosed K F ∧
      HasHatKF F ∧ kFCone F = K ∧ hatKFCone F = K ∧ kUpperFCone F = K ∧
      kEpigraph K F = closedConvexHull ℝ (graphMap F) := by
  have hprop : IsProperMap quadMap2 :=
    isProperMap_iff.mpr ⟨0, mem_domMap_iff.mpr (by rw [quadMap2_apply]; exact WithTop.coe_ne_top)⟩
  have hEpi : kEpigraph nonnegCone2 quadMap2 = closedConvexHull ℝ (graphMap quadMap2) := by
    refine kEpigraph_eq_closedConvexHull_of_subset isCone_nonnegCone2 isClosed_nonnegCone2
      convex_nonnegCone2 isKConvex_quadMap2 isKClosed_quadMap2 ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rcases mem_nonnegCone2_iff.mp hy with ⟨hy0, hy1⟩
    let xPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (y 0), Real.sqrt (y 1)]
    let xNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sqrt (y 0), -Real.sqrt (y 1)]
    have hPos : (xPos, y) ∈ graphMap quadMap2 := by
      rw [mem_graphMap_iff, quadMap2_apply, WithTop.coe_inj]
      ext i; fin_cases i <;> simp [xPos, Real.sq_sqrt hy0, Real.sq_sqrt hy1]
    have hNeg : (xNeg, y) ∈ graphMap quadMap2 := by
      rw [mem_graphMap_iff, quadMap2_apply, WithTop.coe_inj]
      ext i; fin_cases i <;> simp [xNeg, Real.sq_sqrt hy0, Real.sq_sqrt hy1]
    have hmid : (1 / 2 : ℝ) • (xPos, y) + (1 / 2 : ℝ) • (xNeg, y) = (0, y) := by
      ext i
      · fin_cases i <;> simp [xPos, xNeg]
      · fin_cases i <;> simp <;> ring
    rw [← hmid]
    exact convex_closedConvexHull (subset_closedConvexHull (𝕜 := ℝ) hPos)
      (subset_closedConvexHull (𝕜 := ℝ) hNeg) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨hhat, hK_upper, hupper_hat⟩ :=
    (kEpigraph_eq_closedConvexHull_iff_eq_kUpperFCone_and_hatKFCone
      isCone_nonnegCone2 hprop).mp hEpi
  have hne_zero : nonnegCone2 ≠ {0} := by
    intro hEq
    have h1 : (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegCone2 := by simp
    rw [hEq, Set.mem_singleton_iff] at h1
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h1
    simp at h0
  have hne_univ : nonnegCone2 ≠ Set.univ := by
    intro hEq
    have h1 : (WithLp.toLp 2 ![-1, 0] : EuclideanSpace ℝ (Fin 2)) ∈ nonnegCone2 := by
      rw [hEq]; trivial
    rw [mem_nonnegCone2_iff] at h1
    norm_num at h1
  exact ⟨nonnegCone2, quadMap2, isPointedCone_nonnegCone2, isClosed_nonnegCone2,
    convex_nonnegCone2, hne_zero, hne_univ, dualCone_nonnegCone2_eq.symm.subset,
    hprop, isKConvex_quadMap2, isKClosed_quadMap2, hhat, kFCone_quadMap2_eq,
    (hK_upper.trans hupper_hat).symm, hK_upper.symm, hEpi⟩

/-- Non-vacuity joint-satisfiability witness for composite convexity on `EuclideanSpace ℝ (Fin 2)`:
`sumFun2 ∈ gamma0Set`, `quadMap2` has convex domain and is `nonnegCone2`-convex, `sumFun2` is
`nonnegCone2`-increasing, `compExtended sumFun2 quadMap2 ∈ gamma0Set`, and all four equivalent
conditions of `exists_cone_isKIncreasing_and_isKConvex_tfae` hold jointly. -/
theorem nonvacuity_composite_convexity_tfae :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 2)))
      (g : EuclideanSpace ℝ (Fin 2) → EReal)
      (F : EuclideanSpace ℝ (Fin 2) → WithTop (EuclideanSpace ℝ (Fin 2))),
      IsCone K ∧ g ∈ gamma0Set (EuclideanSpace ℝ (Fin 2)) ∧
      Convex ℝ (domMap F) ∧ IsProperFun (compExtended g F) ∧
      compExtended g F ∈ gamma0Set (EuclideanSpace ℝ (Fin 2)) ∧
      IsKIncreasing K g ∧ IsKConvex K F ∧
      IsKIncreasing (kFCone F) g ∧
      kFCone F ⊆ -horizonLevelCone g ∧
      polarCone (horizonLevelCone g) ⊆ dualCone (kFCone F) := by
  have hg : sumFun2 ∈ gamma0Set (EuclideanSpace ℝ (Fin 2)) := by
    rw [sumFun2_def]
    refine coe_mem_gamma0Set_of_convexOn_continuous ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
      ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hdom : Convex ℝ (domMap quadMap2) := by
    rw [quadMap2_def, domMap_liftTotal]; exact convex_univ
  have hcomp_eq : compExtended sumFun2 quadMap2 =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ (((x 0) ^ 2 + (x 1) ^ 2 : ℝ) : EReal) := by
    ext x
    rw [quadMap2_def, compExtended_liftTotal_apply, sumFun2_apply]
    simp
  have hcomp_gam : compExtended sumFun2 quadMap2 ∈ gamma0Set (EuclideanSpace ℝ (Fin 2)) := by
    rw [hcomp_eq]
    refine coe_mem_gamma0Set_of_convexOn_continuous ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      (((PiLp.continuous_apply 2 _ 0).pow 2).add ((PiLp.continuous_apply 2 _ 1).pow 2))
    have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
    subst hb_eq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [convex_combination_sq_le (x := x 0) (y := y 0) ha hb,
      convex_combination_sq_le (x := x 1) (y := y 1) ha hb]
  have hcomp_prop : IsProperFun (compExtended sumFun2 quadMap2) :=
    (mem_gammaSet_iff.mp (mem_gamma0Set_iff.mp hcomp_gam).1).1
  have hinc : IsKIncreasing nonnegCone2 sumFun2 := by
    refine isKIncreasing_iff.mpr fun x y hxy ↦ ?_
    rcases mem_nonnegCone2_iff.mp (coneLE_iff.mp hxy) with ⟨h0, h1⟩
    simp only [PiLp.sub_apply, sub_nonneg] at h0 h1
    rw [sumFun2_apply, sumFun2_apply, EReal.coe_le_coe_iff]
    linarith
  have htfae := exists_cone_isKIncreasing_and_isKConvex_tfae hg hdom hcomp_prop
  have h1 : ∃ K : Set (EuclideanSpace ℝ (Fin 2)),
      IsCone K ∧ IsKIncreasing K sumFun2 ∧ IsKConvex K quadMap2 :=
    ⟨nonnegCone2, isCone_nonnegCone2, hinc, isKConvex_quadMap2⟩
  exact ⟨nonnegCone2, sumFun2, quadMap2, isCone_nonnegCone2, hg, hdom, hcomp_prop, hcomp_gam,
    hinc, isKConvex_quadMap2, (htfae.out 1 2).mp h1, (htfae.out 1 3).mp h1, (htfae.out 1 4).mp h1⟩

end NonVacuity

end Papers.arxiv_2107_00117
