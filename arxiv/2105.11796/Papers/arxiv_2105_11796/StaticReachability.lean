module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Kim, Stanley Bak, Parasara Sridhar
   Duggirala, "Automatic Dynamic Parallelotope Bundles for Reachability Analysis of Nonlinear
   Systems", arXiv:2105.11796 (v2), https://arxiv.org/abs/2105.11796. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11796.Defs

/-!
# Manual Static Parallelotope Bundle Reachability (Section 4.1, Algorithm 1)

This module formalizes the static parallelotope bundle transformation `TransformBundle` and the
manual static reachability algorithm from Section 4.1 (`theory.tex:13-116`, `algorithm_old.tex`) of
Kim, Bak, and Duggirala, *Automatic Dynamic Parallelotope Bundles for Reachability Analysis of
Nonlinear Systems* (`arXiv:2105.11796v2`):

- **Box-domain reformulation (`boxObjectivePos`, `boxObjectiveNeg`, Eq. (8))**: reducing the
  extremization of `Λᵢ · f(x)` over a parallelotope `P = ⟨a, G⟩` to `optBox` over `[0, 1]ⁿ`.
- **Single-parallelotope and bundle directional bounds (`parallelotopeUpperBound`,
  `parallelotopeLowerBound`, `bundleUpperBound`, `bundleLowerBound`)**: taking the minimum of
  upper bounds and maximum of lower bounds across all constituent parallelotopes in `Q`.
- **`TransformBundle` (`transformBundle`, Algorithm 1 lines 32–48)** and **Lemma 1
  (`transformBundle_sound`, `lem:correctness`)**: proving `f '' Q.toSet ⊆ Q'.toSet`.
- **Multi-step static reachability (`staticReachability`, `staticReachability_sound`, Algorithm 1
  lines 24–29)**: proving `reachableSet f Θ k ⊆ Q_k.toSet` for every discrete step `k`.
-/

namespace Papers.arxiv_2105_11796

open Matrix

public section

/-! ### Directional Box Objectives and Bounds Over a Parallelotope -/

/-- The objective `α ↦ v · f(a + ∑ j, αⱼ gⱼ)` on `[0, 1]ⁿ` for upper-bounding `v · f(x)` over a
parallelotope `P` in generator form `⟨a, G⟩` (Section 4.1, Eq. (8)). -/
@[expose] noncomputable def boxObjectivePos {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (P : HalfSpaceParallelotope n) (v : Fin n → ℝ) (α : Fin n → ℝ) : ℝ :=
  dotProduct v
    (f (P.toGenParallelotope.anchor + ∑ j, α j • P.toGenParallelotope.generators j))

/-- Definitional unfolding of `boxObjectivePos`. -/
theorem boxObjectivePos_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (P : HalfSpaceParallelotope n) (v : Fin n → ℝ) (α : Fin n → ℝ) :
    boxObjectivePos f P v α =
      dotProduct v
        (f (P.toGenParallelotope.anchor + ∑ j, α j • P.toGenParallelotope.generators j)) :=
  rfl

/-- Negated box objective `α ↦ -(v · f(a + ∑ j, αⱼ gⱼ))` used to lower-bound `v · f(x)` via
`-optBox(-v · f)` (Section 4.1, `theory.tex:80`). -/
@[expose] noncomputable def boxObjectiveNeg {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (P : HalfSpaceParallelotope n) (v : Fin n → ℝ) (α : Fin n → ℝ) : ℝ :=
  -boxObjectivePos f P v α

/-- Definitional unfolding of `boxObjectiveNeg`. -/
theorem boxObjectiveNeg_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (P : HalfSpaceParallelotope n) (v : Fin n → ℝ) (α : Fin n → ℝ) :
    boxObjectiveNeg f P v α = -boxObjectivePos f P v α := rfl

private lemma continuous_boxObjectivePos {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (P : HalfSpaceParallelotope n) (v : Fin n → ℝ) :
    Continuous (boxObjectivePos f P v) := by
  unfold boxObjectivePos dotProduct
  fun_prop

private lemma continuous_boxObjectiveNeg {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (P : HalfSpaceParallelotope n) (v : Fin n → ℝ) :
    Continuous (boxObjectiveNeg f P v) :=
  (continuous_boxObjectivePos hf P v).neg

/-- Conservative upper bound `optBox(v · f)` for `max_{x ∈ P} (v · f(x))` computed by
`solver` on the generator box `[0, 1]ⁿ` of `P`. -/
@[expose] noncomputable def parallelotopeUpperBound {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (P : HalfSpaceParallelotope n) (v : Fin n → ℝ) : ℝ :=
  solver.upperBound (boxObjectivePos f P v)

/-- Conservative lower bound `-optBox(-v · f)` for `min_{x ∈ P} (v · f(x))` computed by
`solver` on the generator box `[0, 1]ⁿ` of `P`. -/
@[expose] noncomputable def parallelotopeLowerBound {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (P : HalfSpaceParallelotope n) (v : Fin n → ℝ) : ℝ :=
  -(solver.upperBound (boxObjectiveNeg f P v))

/-- Soundness of `parallelotopeUpperBound`: for every `x ∈ P`, `v · f(x)` is bounded above by
`parallelotopeUpperBound f solver P v`. -/
theorem dotProduct_le_parallelotopeUpperBound {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {P : HalfSpaceParallelotope n}
    (hinv : IsUnit P.template) (v : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ P.toSet) :
    dotProduct v (f x) ≤ parallelotopeUpperBound f solver P v := by
  rw [← P.toGenParallelotope_toSet_eq hinv, GenParallelotope.mem_toSet_iff] at hx
  obtain ⟨α, hα, rfl⟩ := hx
  have hIcc : α ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨fun i ↦ (hα i).1, fun i ↦ (hα i).2⟩
  exact solver.le_upperBound (boxObjectivePos f P v)
    (continuous_boxObjectivePos hf P v).continuousOn α hIcc

/-- Soundness of `parallelotopeLowerBound`: for every `x ∈ P`, `v · f(x)` is bounded below by
`parallelotopeLowerBound f solver P v`. -/
theorem parallelotopeLowerBound_le_dotProduct {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {P : HalfSpaceParallelotope n}
    (hinv : IsUnit P.template) (v : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ P.toSet) :
    parallelotopeLowerBound f solver P v ≤ dotProduct v (f x) := by
  rw [← P.toGenParallelotope_toSet_eq hinv, GenParallelotope.mem_toSet_iff] at hx
  obtain ⟨α, hα, rfl⟩ := hx
  have hIcc : α ∈ Set.Icc (0 : Fin n → ℝ) 1 := ⟨fun i ↦ (hα i).1, fun i ↦ (hα i).2⟩
  have hub := solver.le_upperBound (boxObjectiveNeg f P v)
    (continuous_boxObjectiveNeg hf P v).continuousOn α hIcc
  unfold parallelotopeLowerBound
  linarith [show boxObjectiveNeg f P v α = -dotProduct v
    (f (P.toGenParallelotope.anchor + ∑ j, α j • P.toGenParallelotope.generators j)) from rfl]

/-! ### Bundle-Level Directional Bounds (`TransformBundle` Inner Loop) -/

/-- Tightest upper bound on `v · f(x)` over a parallelotope bundle `Q`, computed as the minimum
of `parallelotopeUpperBound` across all constituent parallelotopes `P ∈ Q`
(Algorithm 1, line 38). -/
noncomputable def bundleUpperBoundList {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (v : Fin n → ℝ) :
    List (HalfSpaceParallelotope n) → ℝ
  | [] => 0
  | [P] => parallelotopeUpperBound f solver P v
  | P :: P' :: Ps =>
      min (parallelotopeUpperBound f solver P v) (bundleUpperBoundList f solver v (P' :: Ps))

/-- Tightest lower bound on `v · f(x)` over a parallelotope bundle `Q`, computed as the maximum
of `parallelotopeLowerBound` across all constituent parallelotopes `P ∈ Q`
(Algorithm 1, line 39). -/
noncomputable def bundleLowerBoundList {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (v : Fin n → ℝ) :
    List (HalfSpaceParallelotope n) → ℝ
  | [] => 0
  | [P] => parallelotopeLowerBound f solver P v
  | P :: P' :: Ps =>
      max (parallelotopeLowerBound f solver P v) (bundleLowerBoundList f solver v (P' :: Ps))

/-- Bundle-level upper bound on `v · f(x)` over `Q : ParallelotopeBundle n`. -/
@[expose] noncomputable def bundleUpperBound {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n) (v : Fin n → ℝ) : ℝ :=
  bundleUpperBoundList f solver v Q.parallelotopes

/-- Bundle-level lower bound on `v · f(x)` over `Q : ParallelotopeBundle n`. -/
@[expose] noncomputable def bundleLowerBound {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n) (v : Fin n → ℝ) : ℝ :=
  bundleLowerBoundList f solver v Q.parallelotopes

private lemma dotProduct_le_bundleUpperBoundList {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) (v : Fin n → ℝ)
    {Ps : List (HalfSpaceParallelotope n)} (hne : Ps ≠ [])
    (hinv : ∀ P ∈ Ps, IsUnit P.template) {x : Fin n → ℝ} (hx : ∀ P ∈ Ps, x ∈ P.toSet) :
    dotProduct v (f x) ≤ bundleUpperBoundList f solver v Ps := by
  induction Ps with
  | nil => exact absurd rfl hne
  | cons P tl ih =>
      cases tl with
      | nil =>
          simp only [bundleUpperBoundList]
          exact dotProduct_le_parallelotopeUpperBound hf solver
            (hinv P (List.mem_cons_self ..)) v (hx P (List.mem_cons_self ..))
      | cons P' Ps' =>
          simp only [bundleUpperBoundList, le_min_iff]
          refine ⟨dotProduct_le_parallelotopeUpperBound hf solver
              (hinv P (List.mem_cons_self ..)) v (hx P (List.mem_cons_self ..)), ?_⟩
          exact ih (List.cons_ne_nil _ _)
            (fun Q hQ ↦ hinv Q (List.mem_cons_of_mem P hQ))
            (fun Q hQ ↦ hx Q (List.mem_cons_of_mem P hQ))

private lemma bundleLowerBoundList_le_dotProduct {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) (v : Fin n → ℝ)
    {Ps : List (HalfSpaceParallelotope n)} (hne : Ps ≠ [])
    (hinv : ∀ P ∈ Ps, IsUnit P.template) {x : Fin n → ℝ} (hx : ∀ P ∈ Ps, x ∈ P.toSet) :
    bundleLowerBoundList f solver v Ps ≤ dotProduct v (f x) := by
  induction Ps with
  | nil => exact absurd rfl hne
  | cons P tl ih =>
      cases tl with
      | nil =>
          simp only [bundleLowerBoundList]
          exact parallelotopeLowerBound_le_dotProduct hf solver
            (hinv P (List.mem_cons_self ..)) v (hx P (List.mem_cons_self ..))
      | cons P' Ps' =>
          simp only [bundleLowerBoundList, max_le_iff]
          refine ⟨parallelotopeLowerBound_le_dotProduct hf solver
              (hinv P (List.mem_cons_self ..)) v (hx P (List.mem_cons_self ..)), ?_⟩
          exact ih (List.cons_ne_nil _ _)
            (fun Q hQ ↦ hinv Q (List.mem_cons_of_mem P hQ))
            (fun Q hQ ↦ hx Q (List.mem_cons_of_mem P hQ))

/-- For any `x ∈ Q.toSet`, `v · f(x) ≤ bundleUpperBound f solver Q v`. -/
theorem dotProduct_le_bundleUpperBound {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {Q : ParallelotopeBundle n}
    (hne : Q.parallelotopes ≠ []) (hinv : ∀ P ∈ Q.parallelotopes, IsUnit P.template)
    (v : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ Q.toSet) :
    dotProduct v (f x) ≤ bundleUpperBound f solver Q v :=
  dotProduct_le_bundleUpperBoundList hf solver v hne hinv ((Q.mem_toSet_iff x).mp hx)

/-- For any `x ∈ Q.toSet`, `bundleLowerBound f solver Q v ≤ v · f(x)`. -/
theorem bundleLowerBound_le_dotProduct {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {Q : ParallelotopeBundle n}
    (hne : Q.parallelotopes ≠ []) (hinv : ∀ P ∈ Q.parallelotopes, IsUnit P.template)
    (v : Fin n → ℝ) {x : Fin n → ℝ} (hx : x ∈ Q.toSet) :
    bundleLowerBound f solver Q v ≤ dotProduct v (f x) :=
  bundleLowerBoundList_le_dotProduct hf solver v hne hinv ((Q.mem_toSet_iff x).mp hx)

/-- Whenever `Q` is nonempty and consists of invertible parallelotopes, the computed lower bound
never exceeds the computed upper bound: `bundleLowerBound ≤ bundleUpperBound`. -/
theorem bundleLowerBound_le_bundleUpperBound {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {Q : ParallelotopeBundle n}
    (hQ_ne : Q.toSet.Nonempty) (hne : Q.parallelotopes ≠ [])
    (hinv : ∀ P ∈ Q.parallelotopes, IsUnit P.template) (v : Fin n → ℝ) :
    bundleLowerBound f solver Q v ≤ bundleUpperBound f solver Q v := by
  obtain ⟨x₀, hx₀⟩ := hQ_ne
  exact (bundleLowerBound_le_dotProduct hf solver hne hinv v hx₀).trans
    (dotProduct_le_bundleUpperBound hf solver hne hinv v hx₀)

/-! ### `TransformBundle` and Lemma 1 (`lem:correctness`) -/

/-- Constructs the shared-template bundle produced by `TransformBundle(f, Q, Λ)`
(Algorithm 1, lines 32–47). When `Q` is nonempty, `max (lower i) (upper i) = upper i`. -/
noncomputable def transformSharedBundle {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n)
    (Λ : Matrix (Fin m) (Fin n) ℝ) (indexSets : List (Fin n → Fin m)) :
    SharedTemplateBundle n m where
  template := Λ
  lower i := bundleLowerBound f solver Q (Λ i)
  upper i := max (bundleLowerBound f solver Q (Λ i)) (bundleUpperBound f solver Q (Λ i))
  lower_le_upper _ := le_max_left _ _
  indexSets := indexSets

/-- `TransformBundle(f, Q, Λ)` computing the successor parallelotope bundle `Q'` from bundle `Q`,
template matrix `Λ`, and row index selections `indexSets` (Algorithm 1, lines 32–48). -/
noncomputable def transformBundle {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n)
    (Λ : Matrix (Fin m) (Fin n) ℝ) (indexSets : List (Fin n → Fin m)) :
    ParallelotopeBundle n :=
  (transformSharedBundle f solver Q Λ indexSets).toParallelotopeBundle

/-- **Lemma 1 (`lem:correctness`, `theory.tex:93-96`)**: The parallelotope bundle `Q'` computed
using `TransformBundle` is a sound one-step overapproximation of the image of `Q` under the
nonlinear dynamics `x⁺ = f(x)`: `f '' Q.toSet ⊆ Q'.toSet`. -/
theorem transformBundle_sound {n m : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {Q : ParallelotopeBundle n}
    (hne : Q.parallelotopes ≠ []) (hinv : ∀ P ∈ Q.parallelotopes, IsUnit P.template)
    (Λ : Matrix (Fin m) (Fin n) ℝ) (indexSets : List (Fin n → Fin m)) :
    f '' Q.toSet ⊆ (transformBundle f solver Q Λ indexSets).toSet := by
  rintro _ ⟨x, hx, rfl⟩
  rw [ParallelotopeBundle.mem_toSet_iff]
  intro P' hP'
  simp only [transformBundle, SharedTemplateBundle.toParallelotopeBundle_parallelotopes,
    List.mem_map] at hP'
  obtain ⟨I, _, rfl⟩ := hP'
  intro j
  have hrow : ((Λ.submatrix I id) *ᵥ f x) j = dotProduct (Λ (I j)) (f x) := by
    simp [Matrix.submatrix, Matrix.mulVec, dotProduct]
  simp only [SharedTemplateBundle.component_template, SharedTemplateBundle.component_lower,
    SharedTemplateBundle.component_upper, transformSharedBundle, Function.comp_apply, hrow]
  refine ⟨bundleLowerBound_le_dotProduct hf solver hne hinv (Λ (I j)) hx, ?_⟩
  exact (dotProduct_le_bundleUpperBound hf solver hne hinv (Λ (I j)) hx).trans (le_max_right _ _)

/-- Every constituent parallelotope in `transformBundle f solver Q Λ indexSets` has an invertible
template matrix whenever every index selection `I ∈ indexSets` yields an invertible submatrix
`Λ.submatrix I id`. -/
theorem transformBundle_isUnit {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n)
    (Λ : Matrix (Fin m) (Fin n) ℝ) {indexSets : List (Fin n → Fin m)}
    (hΛ : ∀ I ∈ indexSets, IsUnit (Λ.submatrix I id)) :
    ∀ P' ∈ (transformBundle f solver Q Λ indexSets).parallelotopes, IsUnit P'.template := by
  intro P' hP'
  simp only [transformBundle, SharedTemplateBundle.toParallelotopeBundle_parallelotopes,
    List.mem_map] at hP'
  obtain ⟨I, hI, rfl⟩ := hP'
  exact hΛ I hI

/-- Whenever `indexSets` is nonempty, `transformBundle` produces a nonempty list of
parallelotopes. -/
theorem transformBundle_parallelotopes_ne_nil {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (Q : ParallelotopeBundle n)
    (Λ : Matrix (Fin m) (Fin n) ℝ) {indexSets : List (Fin n → Fin m)}
    (hne : indexSets ≠ []) :
    (transformBundle f solver Q Λ indexSets).parallelotopes ≠ [] := by
  let _ := solver.upperBound
  simp [transformBundle, transformSharedBundle, hne]

/-! ### Multi-Step Manual Static Reachability (Algorithm 1) -/

/-- The `k`-step manual static reachability computation `Q_k` (Algorithm 1, lines 24–29):
`Q₀ = {P₀}` and `Q_{k+1} = TransformBundle(f, Q_k, Λ)` for static template matrix `Λ` and
index sets `indexSets`. -/
@[expose] noncomputable def staticReachability {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (P₀ : HalfSpaceParallelotope n)
    (Λ : Matrix (Fin m) (Fin n) ℝ) (indexSets : List (Fin n → Fin m)) :
    ℕ → ParallelotopeBundle n
  | 0 => ⟨[P₀]⟩
  | k + 1 => transformBundle f solver (staticReachability f solver P₀ Λ indexSets k) Λ indexSets

/-- At step `0`, `staticReachability` equals the singleton bundle `{P₀}`. -/
@[simp]
theorem staticReachability_zero {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (P₀ : HalfSpaceParallelotope n)
    (Λ : Matrix (Fin m) (Fin n) ℝ) (indexSets : List (Fin n → Fin m)) :
    staticReachability f solver P₀ Λ indexSets 0 = ⟨[P₀]⟩ := rfl

/-- Advancing `staticReachability` by one step invokes `transformBundle`. -/
@[simp]
theorem staticReachability_succ {n m : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (solver : BoxUpperBoundSolver n) (P₀ : HalfSpaceParallelotope n)
    (Λ : Matrix (Fin m) (Fin n) ℝ) (indexSets : List (Fin n → Fin m)) (k : ℕ) :
    staticReachability f solver P₀ Λ indexSets (k + 1) =
      transformBundle f solver (staticReachability f solver P₀ Λ indexSets k) Λ indexSets :=
  rfl

private lemma staticReachability_invariants {n m : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {Θ : Set (Fin n → ℝ)}
    {P₀ : HalfSpaceParallelotope n} (hΘ : Θ ⊆ P₀.toSet) (hP₀ : IsUnit P₀.template)
    (Λ : Matrix (Fin m) (Fin n) ℝ) {indexSets : List (Fin n → Fin m)}
    (hI_ne : indexSets ≠ []) (hΛ : ∀ I ∈ indexSets, IsUnit (Λ.submatrix I id)) (k : ℕ) :
    reachableSet f Θ k ⊆ (staticReachability f solver P₀ Λ indexSets k).toSet ∧
      (staticReachability f solver P₀ Λ indexSets k).parallelotopes ≠ [] ∧
      ∀ P ∈ (staticReachability f solver P₀ Λ indexSets k).parallelotopes, IsUnit P.template := by
  induction k with
  | zero =>
      refine ⟨?_, List.cons_ne_nil _ _, ?_⟩
      · simpa [reachableSet_zero] using hΘ
      · intro P hP
        simp only [staticReachability_zero, List.mem_singleton] at hP
        exact hP ▸ hP₀
  | succ k ih =>
      obtain ⟨hsub, hne, hinv⟩ := ih
      refine ⟨?_, ?_, transformBundle_isUnit f solver _ Λ hΛ⟩
      · rw [reachableSet_succ]
        exact (Set.image_mono hsub).trans (transformBundle_sound hf solver hne hinv Λ indexSets)
      · intro hemp
        simp only [staticReachability_succ, transformBundle,
          SharedTemplateBundle.toParallelotopeBundle_parallelotopes, List.map_eq_nil_iff] at hemp
        exact hI_ne hemp

/-- **Soundness of Manual Static Reachability (Algorithm 1, `alg:old`)**: starting from an
initial set `Θ ⊆ P₀`, for every discrete step `k`, the true reachable set `Θ_k` is contained in
the computed overapproximation `Q_k = staticReachability f solver P₀ Λ indexSets k`. -/
theorem staticReachability_sound {n m : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : Continuous f) (solver : BoxUpperBoundSolver n) {Θ : Set (Fin n → ℝ)}
    {P₀ : HalfSpaceParallelotope n} (hΘ : Θ ⊆ P₀.toSet) (hP₀ : IsUnit P₀.template)
    (Λ : Matrix (Fin m) (Fin n) ℝ) {indexSets : List (Fin n → Fin m)}
    (hI_ne : indexSets ≠ []) (hΛ : ∀ I ∈ indexSets, IsUnit (Λ.submatrix I id)) (k : ℕ) :
    reachableSet f Θ k ⊆ (staticReachability f solver P₀ Λ indexSets k).toSet :=
  (staticReachability_invariants hf solver hΘ hP₀ Λ hI_ne hΛ k).1

end

end Papers.arxiv_2105_11796
