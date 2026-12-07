module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu
   Meng, Zhouchen Lin, "Investigating Bi-Level Optimization for Learning and Vision from a
   Unified Perspective: A Survey and Beyond", arXiv:2101.11517 (v3),
   https://arxiv.org/abs/2101.11517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2101_11517.ConvergenceRepairs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Order.Compact

/-!
# Counterexamples for the Gradient-Norm Alternative and Two-Dimensional Non-Singleton Witness

Smooth counterexamples on `EuclideanSpace ℝ (Fin 1)` demonstrating why the partial-gradient norm
alternative `HasUniformLLGradApprox` in Section 8.2 Property (1) requires additional lower-level
structure on nonconvex problems, together with a joint two-dimensional non-singleton witness on
`EuclideanSpace ℝ (Fin 2)`, formalized under standard Lean axioms:

1. **Convex-domain smooth-objective counterexample**:
   `exists_gradApprox_counterexample_convex_domain` constructs real-analytic objectives `F, f` on
   the convex compact interval `X = {x ∈ EuclideanSpace ℝ (Fin 1) | x 0 ∈ [0, 1]}` satisfying
   `IsLLSingleton`, `HasUniformLLGradApprox`, and `HasPointwiseISBApprox`, for which the unique
   limit `e₀` of global minimizers `xSeq T` is neither a local nor a global minimizer of
   `optimisticValueFn` on `X` and the optimal values fail to converge.
2. **Smooth-iterate counterexample**:
   `exists_gradApprox_counterexample_smooth_iterates` constructs a compact nonempty domain
   `X ⊆ EuclideanSpace ℝ (Fin 1)`, real-analytic objectives `F, f`, and `C^∞`-smooth bump-function
   best-response iterates `ySeq T` exhibiting the same failure of local/global optimality and
   optimal-value convergence.
3. **Non-singleton two-dimensional joint witness**:
   `exists_nonSingleton_bilevel_witness_fin2` constructs real-analytic objectives and linear
   contraction iterates on the closed unit ball of `EuclideanSpace ℝ (Fin 2)` jointly satisfying
   `¬ IsLLSingleton`, `TauCeti.IsPolyakLojasiewicz`, `HasUniformLLValueApprox`,
   `HasUniformLLGradApprox`, and `HasPointwiseISBApprox`.

## Main declarations

- `Papers.«arxiv-2101.11517».exists_gradApprox_counterexample_convex_domain`
- `Papers.«arxiv-2101.11517».exists_gradApprox_counterexample_smooth_iterates`
- `Papers.«arxiv-2101.11517».exists_nonSingleton_bilevel_witness_fin2`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section VII & Section VIII-B (`Clean.tex` lines 1556–1613): non-singleton joint
  witness `exists_nonSingleton_bilevel_witness_fin2` and counterexamples
  `exists_gradApprox_counterexample_convex_domain`,
  `exists_gradApprox_counterexample_smooth_iterates`.

Note: Provides the compiling counterexamples documented in `README.md` (`## Formalization Notes`)
for the partial-gradient norm alternative of Section VIII-B Property (1) (`Clean.tex` lines
1561–1563) in Theorem 1.
-/

public section

namespace Papers.arxiv_2101_11517

open scoped ContDiff RealInnerProductSpace Topology

section CounterexamplesAndWitness

private lemma csInf_image_eq_of_isMinOn {U : Type*} {g : U → ℝ} {X : Set U} {x₀ : U}
    (hx₀ : x₀ ∈ X) (hmin : IsMinOn g X x₀) :
    sInf (g '' X) = g x₀ := by
  have hmin' := isMinOn_iff.mp hmin
  have hbdd : BddBelow (g '' X) := ⟨g x₀, by rintro _ ⟨x, hx, rfl⟩; exact hmin' x hx⟩
  exact le_antisymm (csInf_le hbdd ⟨x₀, hx₀, rfl⟩)
    (le_csInf ⟨g x₀, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, hx'⟩ ↦ hx' ▸ hmin' x hx)

private lemma fin1_eq_smul_single (v : EuclideanSpace ℝ (Fin 1)) :
    v = (v 0) • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i; simp

private lemma partialGradY_comp_coord {n : ℕ} {U : Type*} {φ : U → EuclideanSpace ℝ (Fin n) → ℝ}
    {q : U → ℝ → ℝ} {q' : U → ℝ → ℝ} (i : Fin n) (hφ : ∀ x y, φ x y = q x (y i))
    (hq : ∀ x t, HasDerivAt (q x) (q' x t) t) (x : U) (y : EuclideanSpace ℝ (Fin n)) :
    partialGradY φ x y = (q' x (y i)) • EuclideanSpace.single i (1 : ℝ) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj (p := 2) (β := fun _ : Fin n ↦ ℝ) i
  have hcomp : HasFDerivAt (φ x) ((q' x (y i)) • L) y := by
    have heq : φ x = (q x) ∘ L := funext (hφ x)
    rw [heq]; convert (hq x (y i)).comp_hasFDerivAt y L.hasFDerivAt using 1
  have hdual : ((q' x (y i)) • L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        ((q' x (y i)) • EuclideanSpace.single i (1 : ℝ)) := by
    ext v; simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  rw [partialGradY_def]
  exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hcomp)).gradient

private noncomputable def ceLowerObj (_ y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (y 0) ^ 4 / 4 - 2 * (y 0) ^ 3 / 3 + (y 0) ^ 2 / 2

private noncomputable def ceUpperObj (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  x 0 - 2 * y 0

private noncomputable def cePointSeq (T : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 - 1 / ((T : ℝ) + 2))

private lemma contDiff_ceLowerObj : ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry ceLowerObj) := by
  have h2 : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).comp contDiff_snd
  exact (((h2.pow 4).div_const 4).sub ((contDiff_const.mul (h2.pow 3)).div_const 3)).add
    ((h2.pow 2).div_const 2)

private lemma contDiff_ceUpperObj : ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry ceUpperObj) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.1 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).comp contDiff_fst
  have h2 : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ p.2 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff).comp contDiff_snd
  exact h1.sub (contDiff_const.mul h2)

private lemma ceLowerObj_solSet_and_optValue (x : EuclideanSpace ℝ (Fin 1)) :
    llValueFn ceLowerObj Set.univ x = 0 ∧ llSolSet ceLowerObj Set.univ x = {0} ∧
      optimisticISBSolSet ceUpperObj ceLowerObj Set.univ x = {0} ∧
      optimisticValueFn ceUpperObj ceLowerObj Set.univ x = x 0 := by
  have hnn_iff : ∀ z y : EuclideanSpace ℝ (Fin 1),
      0 ≤ ceLowerObj z y ∧ (ceLowerObj z y ≤ 0 ↔ y = 0) := fun z y ↦ by
    have hid : ceLowerObj z y = (y 0) ^ 2 * ((y 0 - 4 / 3) ^ 2 + 2 / 9) / 4 := by
      dsimp [ceLowerObj]; ring
    refine ⟨by rw [hid]; positivity, ⟨fun hle ↦ ?_, fun hy ↦ by subst hy; simp [ceLowerObj]⟩⟩
    have hsq0 : (y 0) ^ 2 ≤ 0 := by
      rw [hid] at hle; nlinarith [sq_nonneg (y 0 - 4 / 3), sq_nonneg (y 0)]
    have hy0 : y 0 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    ext i; fin_cases i; simpa using hy0
  have hsol_all : ∀ z : EuclideanSpace ℝ (Fin 1),
      llValueFn ceLowerObj Set.univ z = 0 ∧ llSolSet ceLowerObj Set.univ z = {0} := fun z ↦ by
    have hbdd : BddBelow (ceLowerObj z '' Set.univ) :=
      ⟨0, by rintro _ ⟨y, _, rfl⟩; exact (hnn_iff z y).1⟩
    have hval : llValueFn ceLowerObj Set.univ z = 0 := by
      rw [llValueFn_def]
      refine le_antisymm (by simpa [ceLowerObj] using csInf_le hbdd ⟨0, trivial, rfl⟩)
        (le_csInf ⟨0, 0, trivial, by simp [ceLowerObj]⟩ fun _ ⟨y, _, hy⟩ ↦ hy ▸ (hnn_iff z y).1)
    refine ⟨hval, Set.ext fun y ↦ ?_⟩
    rw [mem_llSolSet_iff, hval, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hle⟩ ↦ (hnn_iff z y).2.mp hle, fun hy ↦ ⟨trivial, (hnn_iff z y).2.mpr hy⟩⟩
  have hsing := optimisticValueFn_eq_pessimisticValueFn_of_singleton
    (F := ceUpperObj) (f := ceLowerObj) (X := Set.univ) (Y := Set.univ)
    (yStar := fun _ ↦ 0) (fun z _ ↦ (hsol_all z).2) (Set.mem_univ x)
  refine ⟨(hsol_all x).1, (hsol_all x).2, hsing.1, ?_⟩
  rw [hsing.2.2.1, brValueFn_apply]; simp [ceUpperObj]

private lemma partialGradY_ceLowerObj_eq (x y : EuclideanSpace ℝ (Fin 1)) :
    partialGradY ceLowerObj x y = (y 0 * (y 0 - 1) ^ 2) • EuclideanSpace.single 0 (1 : ℝ) := by
  refine partialGradY_comp_coord (q := fun _ t ↦ t ^ 4 / 4 - 2 * t ^ 3 / 3 + t ^ 2 / 2)
    (q' := fun _ t ↦ t * (t - 1) ^ 2) 0 (fun _ _ ↦ rfl) (fun _ t ↦ ?_) x y
  convert (((hasDerivAt_pow 4 t).div_const 4).sub
    (((hasDerivAt_pow 3 t).const_mul 2).div_const 3)).add ((hasDerivAt_pow 2 t).div_const 2)
    using 1; ring

private lemma tendsto_cePointSeq :
    Filter.Tendsto cePointSeq Filter.atTop (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) := by
  have h0 : Filter.Tendsto (fun T : ℕ ↦ (1 : ℝ) / ((T : ℝ) + 2)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hscal : Filter.Tendsto (fun T : ℕ ↦ 1 - 1 / ((T : ℝ) + 2)) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hcont : Continuous (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) := by
    have heq : (fun t : ℝ ↦ EuclideanSpace.single (0 : Fin 1) t) =
        fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
      ext t i; fin_cases i; simp
    rw [heq]; exact continuous_id.smul continuous_const
  exact hcont.continuousAt.tendsto.comp hscal

private lemma cePointSeq_ne_one (T : ℕ) : cePointSeq T ≠ EuclideanSpace.single 0 (1 : ℝ) := by
  intro heq
  have h0 := congrArg (fun v ↦ v 0) heq
  simp only [cePointSeq, PiLp.single_apply, ↓reduceIte] at h0
  linarith [show (0 : ℝ) < 1 / ((T : ℝ) + 2) by positivity]

private lemma verify_ce_on_domain {X : Set (EuclideanSpace ℝ (Fin 1))}
    {ySeq : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hxSeq_mem : ∀ T, cePointSeq T ∈ X) (hx_nonneg : ∀ x ∈ X, 0 ≤ x 0)
    (hy_on_X : ∀ T, ∀ x ∈ X,
      ySeq T x = if x = cePointSeq T then EuclideanSpace.single 0 (1 : ℝ) else 0) :
    IsLLSingleton ceLowerObj X Set.univ ∧ HasUniformLLGradApprox ceLowerObj X Set.univ ySeq ∧
      HasPointwiseISBApprox ceUpperObj ceLowerObj X Set.univ ySeq ∧
      (∀ T, cePointSeq T ∈ X ∧ IsMinOn (fun x ↦ ceUpperObj x (ySeq T x)) X (cePointSeq T)) ∧
      ¬ IsLocalMinOn (optimisticValueFn ceUpperObj ceLowerObj Set.univ) X
          (EuclideanSpace.single 0 (1 : ℝ)) ∧
      ¬ Filter.Tendsto (fun T ↦ sInf ((fun x ↦ ceUpperObj x (ySeq T x)) '' X)) Filter.atTop
          (𝓝 (sInf (optimisticValueFn ceUpperObj ceLowerObj Set.univ '' X))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have hlls : IsLLSingleton ceLowerObj X Set.univ :=
    isLLSingleton_iff.mpr fun x _ ↦ ⟨0, (ceLowerObj_solSet_and_optValue x).2.1⟩
  have hbnd : IsUniformlyBoundedIn ySeq X Set.univ := by
    refine isUniformlyBoundedIn_iff.mpr ⟨fun _ _ _ ↦ trivial, ⟨1, fun T x hx ↦ ?_⟩⟩
    rw [hy_on_X T x hx]; split_ifs
    · exact he₀_norm.le
    · simp
  have hgrad : HasUniformLLGradApprox ceLowerObj X Set.univ ySeq := by
    refine hasUniformLLGradApprox_iff.mpr ⟨hbnd, fun ε hε ↦ ⟨0, fun T _ x hx ↦ ?_⟩⟩
    rw [hy_on_X T x hx]; split_ifs <;> rw [partialGradY_ceLowerObj_eq] <;> simp [hε.le]
  have hisb : HasPointwiseISBApprox ceUpperObj ceLowerObj X Set.univ ySeq := by
    refine hasPointwiseISBApprox_iff.mpr fun x hx ↦ ?_
    rw [(ceLowerObj_solSet_and_optValue x).2.2.1]
    refine ⟨⟨0, Set.mem_singleton 0⟩, ?_⟩
    have hev_ne : ∀ᶠ T in Filter.atTop, x ≠ cePointSeq T := by
      by_cases hxe : x = e₀
      · subst hxe; exact Filter.Eventually.of_forall fun T h ↦ cePointSeq_ne_one T h.symm
      · have hmem : e₀ ∈ ({x}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := fun h ↦ hxe h.symm
        filter_upwards [tendsto_cePointSeq.eventually (isOpen_compl_singleton.mem_nhds hmem)]
          with _ hT h
        exact hT h.symm
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_ne] with T hT
    have hy0 : ySeq T x = 0 := by
      rw [hy_on_X T x hx]; exact ite_eq_right_iff.mpr fun h ↦ (hT h).elim
    rw [hy0, Metric.infDist_singleton, dist_self]
  have hmin : ∀ T, cePointSeq T ∈ X ∧
      IsMinOn (fun x ↦ ceUpperObj x (ySeq T x)) X (cePointSeq T) := fun T ↦ by
    refine ⟨hxSeq_mem T, isMinOn_iff.mpr fun x hx ↦ ?_⟩
    have hyT : ySeq T (cePointSeq T) = e₀ := by
      rw [hy_on_X T (cePointSeq T) (hxSeq_mem T)]; exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
    rw [hyT, hy_on_X T x hx]; split_ifs with hxeq
    · subst hxeq; exact le_rfl
    · simp only [ceUpperObj, cePointSeq, e₀, PiLp.single_apply, ↓reduceIte,
        PiLp.zero_apply, mul_one, mul_zero, sub_zero]
      linarith [hx_nonneg x hx, show (0 : ℝ) < 1 / ((T : ℝ) + 2) by positivity]
  have hnot_loc :
      ¬ IsLocalMinOn (optimisticValueFn ceUpperObj ceLowerObj Set.univ) X e₀ := by
    intro hloc
    obtain ⟨T, hT⟩ := ((tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_cePointSeq, Filter.Eventually.of_forall hxSeq_mem⟩).eventually hloc).exists
    rw [(ceLowerObj_solSet_and_optValue e₀).2.2.2,
      (ceLowerObj_solSet_and_optValue (cePointSeq T)).2.2.2] at hT
    simp only [e₀, cePointSeq, PiLp.single_apply, ↓reduceIte] at hT
    linarith [show (0 : ℝ) < 1 / ((T : ℝ) + 2) by positivity]
  have hnot_val :
      ¬ Filter.Tendsto (fun T ↦ sInf ((fun x ↦ ceUpperObj x (ySeq T x)) '' X)) Filter.atTop
          (𝓝 (sInf (optimisticValueFn ceUpperObj ceLowerObj Set.univ '' X))) := by
    intro htend
    have hv_T : ∀ T, sInf ((fun x ↦ ceUpperObj x (ySeq T x)) '' X) =
        -1 - 1 / ((T : ℝ) + 2) := fun T ↦ by
      rw [csInf_image_eq_of_isMinOn (hxSeq_mem T) (hmin T).2,
        hy_on_X T (cePointSeq T) (hxSeq_mem T), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      simp only [ceUpperObj, cePointSeq, PiLp.single_apply, ↓reduceIte, mul_one]; ring
    have htend_neg1 :
        Filter.Tendsto (fun T ↦ sInf ((fun x ↦ ceUpperObj x (ySeq T x)) '' X))
          Filter.atTop (𝓝 (-1)) := by
      have h0 : Filter.Tendsto (fun T : ℕ ↦ (1 : ℝ) / ((T : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Filter.Tendsto (fun T : ℕ ↦ -1 - 1 / ((T : ℝ) + 2)) Filter.atTop (𝓝 (-1)) := by
        simpa using (tendsto_const_nhds (x := (-1 : ℝ))).sub h0
      exact h1.congr fun T ↦ (hv_T T).symm
    have heq_lim := tendsto_nhds_unique htend htend_neg1
    have hnonneg_inf : 0 ≤ sInf (optimisticValueFn ceUpperObj ceLowerObj Set.univ '' X) := by
      refine le_csInf ⟨_, ⟨cePointSeq 0, hxSeq_mem 0, rfl⟩⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [(ceLowerObj_solSet_and_optValue x).2.2.2]; exact hx_nonneg x hx
    linarith
  exact ⟨hlls, hgrad, hisb, hmin, hnot_loc, hnot_val⟩

/-- Convex-domain one-dimensional counterexample for the partial-gradient norm alternative: on the
convex compact interval `X = {x ∈ EuclideanSpace ℝ (Fin 1) | x 0 ∈ [0, 1]}`, there exist analytic
objectives `F, f`, lower-level iterates `ySeq`, and global minimizers `xSeq` converging to `e₀ ∈ X`
satisfying `IsLLSingleton`, `HasUniformLLGradApprox`, and `HasPointwiseISBApprox`, yet `e₀` is not
even a local minimizer of `optimisticValueFn` on `X` and the optimal values fail to converge. -/
theorem exists_gradApprox_counterexample_convex_domain :
    let X : Set (EuclideanSpace ℝ (Fin 1)) :=
      {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (0 : ℝ) 1}
    Convex ℝ X ∧ IsCompact X ∧ X.Nonempty ∧
      ∃ (F f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
        (ySeq : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (xSeq : ℕ → EuclideanSpace ℝ (Fin 1)),
        ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry F) ∧ ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry f) ∧
        IsLLSingleton f X Set.univ ∧ HasUniformLLGradApprox f X Set.univ ySeq ∧
        HasPointwiseISBApprox F f X Set.univ ySeq ∧
        (∀ T, xSeq T ∈ X ∧ IsMinOn (fun x ↦ F x (ySeq T x)) X (xSeq T)) ∧
        Filter.Tendsto xSeq Filter.atTop (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) ∧
        ¬ IsLocalMinOn (optimisticValueFn F f Set.univ) X (EuclideanSpace.single 0 (1 : ℝ)) ∧
        ¬ IsMinOn (optimisticValueFn F f Set.univ) X (EuclideanSpace.single 0 (1 : ℝ)) ∧
        ¬ Filter.Tendsto (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) Filter.atTop
            (𝓝 (sInf (optimisticValueFn F f Set.univ '' X))) := by
  classical
  intro X
  have hXconv : Convex ℝ X :=
    (convex_Icc (0 : ℝ) 1).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) (0 : Fin 1))
  have hXcomp : IsCompact X := by
    have heq : X = (fun t : ℝ ↦ t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) '' Set.Icc 0 1 := by
      ext x; exact ⟨fun hx ↦ ⟨x 0, hx, (fin1_eq_smul_single x).symm⟩,
        by rintro ⟨t, ht, rfl⟩; simpa [X] using ht⟩
    rw [heq]; exact isCompact_Icc.image (continuous_id.smul continuous_const)
  have hxSeq_mem : ∀ T, cePointSeq T ∈ X := fun T ↦ by
    change (cePointSeq T) 0 ∈ Set.Icc (0 : ℝ) 1
    simp only [cePointSeq, PiLp.single_apply, ↓reduceIte]
    exact ⟨by linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (T : ℝ) + 2) (by positivity)],
      by linarith [show (0 : ℝ) ≤ 1 / ((T : ℝ) + 2) by positivity]⟩
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun T x ↦ if x = cePointSeq T then EuclideanSpace.single 0 (1 : ℝ) else 0
  have hce := verify_ce_on_domain hxSeq_mem (fun _ hx ↦ hx.1) (fun _ _ _ ↦ rfl) (ySeq := ySeq)
  exact ⟨hXconv, hXcomp, ⟨0, by simp [X]⟩, ceUpperObj, ceLowerObj, ySeq, cePointSeq,
    contDiff_ceUpperObj, contDiff_ceLowerObj, hce.1, hce.2.1, hce.2.2.1, hce.2.2.2.1,
    tendsto_cePointSeq, hce.2.2.2.2.1, fun hmin ↦ hce.2.2.2.2.1 hmin.isLocalMinOn, hce.2.2.2.2.2⟩

/-- Smooth-iterate one-dimensional counterexample for the partial-gradient norm alternative: there
exist a compact nonempty subset `X ⊆ EuclideanSpace ℝ (Fin 1)`, analytic objectives `F, f`,
`C^∞`-smooth best-response iterates `ySeq T`, and global minimizers `xSeq` converging to `e₀ ∈ X`
satisfying `IsLLSingleton`, `HasUniformLLGradApprox`, and `HasPointwiseISBApprox`, yet `e₀` is not
a local or global minimizer of `optimisticValueFn` on `X` and optimal values fail to converge. -/
theorem exists_gradApprox_counterexample_smooth_iterates :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 1)))
      (F f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (ySeq : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xSeq : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsCompact X ∧ X.Nonempty ∧ EuclideanSpace.single 0 (1 : ℝ) ∈ X ∧
      ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry F) ∧
      ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry f) ∧ (∀ T, ContDiff ℝ ∞ (ySeq T)) ∧
      IsLLSingleton f X Set.univ ∧ HasUniformLLGradApprox f X Set.univ ySeq ∧
      HasPointwiseISBApprox F f X Set.univ ySeq ∧
      (∀ T, xSeq T ∈ X ∧ IsMinOn (fun x ↦ F x (ySeq T x)) X (xSeq T)) ∧
      Filter.Tendsto xSeq Filter.atTop (𝓝 (EuclideanSpace.single 0 (1 : ℝ))) ∧
      ¬ IsLocalMinOn (optimisticValueFn F f Set.univ) X (EuclideanSpace.single 0 (1 : ℝ)) ∧
      ¬ IsMinOn (optimisticValueFn F f Set.univ) X (EuclideanSpace.single 0 (1 : ℝ)) ∧
      ¬ Filter.Tendsto (fun T ↦ sInf ((fun x ↦ F x (ySeq T x)) '' X)) Filter.atTop
          (𝓝 (sInf (optimisticValueFn F f Set.univ '' X))) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := insert e₀ (Set.range cePointSeq)
  let rOut : ℕ → ℝ := fun T ↦ 1 / (((T : ℝ) + 2) * ((T : ℝ) + 3))
  have hr_pos : ∀ T, 0 < rOut T := fun T ↦ by dsimp [rOut]; positivity
  let bump : ∀ T, ContDiffBump (cePointSeq T) :=
    fun T ↦ ⟨rOut T / 2, rOut T, half_pos (hr_pos T), half_lt_self (hr_pos T)⟩
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun T x ↦ (bump T x) • e₀
  have hdist_fin1 : ∀ u v : EuclideanSpace ℝ (Fin 1), dist u v = |u 0 - v 0| := fun u v ↦ by
    rw [dist_eq_norm, fin1_eq_smul_single (u - v), PiLp.sub_apply, norm_smul, Real.norm_eq_abs]
    have hnorm1 : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    rw [hnorm1, mul_one]
  have hy_on_X : ∀ T, ∀ x ∈ X, ySeq T x = if x = cePointSeq T then e₀ else 0 := by
    intro T x hx
    rcases hx with rfl | ⟨k, rfl⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (cePointSeq_ne_one T h.symm).elim]
      have hle : (bump T).rOut ≤ dist e₀ (cePointSeq T) := by
        rw [hdist_fin1]
        simp only [bump, rOut, e₀, cePointSeq, PiLp.single_apply, ↓reduceIte]
        rw [show 1 - (1 - 1 / ((T : ℝ) + 2)) = 1 / ((T : ℝ) + 2) by ring,
          abs_of_pos (by positivity)]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by nlinarith : (T : ℝ) + 2 ≤ ((T : ℝ) + 2) * ((T : ℝ) + 3))
      simp [ySeq, (bump T).zero_of_le_dist hle]
    · by_cases hkT : k = T
      · subst hkT
        rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        have hmem := Metric.mem_closedBall_self (x := cePointSeq k) (bump k).rIn_pos.le
        simp [ySeq, (bump k).one_of_mem_closedBall hmem]
      · have hne : cePointSeq k ≠ cePointSeq T := by
          intro heq
          have h0 := congrArg (fun v ↦ v 0) heq
          simp only [cePointSeq, PiLp.single_apply, ↓reduceIte, one_div] at h0
          have hinv : ((k : ℝ) + 2)⁻¹ = ((T : ℝ) + 2)⁻¹ := by linarith
          exact hkT (Nat.cast_injective (by linarith [inv_inj.mp hinv] : (k : ℝ) = (T : ℝ)))
        rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
        have hle : (bump T).rOut ≤ dist (cePointSeq k) (cePointSeq T) := by
          rw [hdist_fin1]
          simp only [bump, rOut, cePointSeq, PiLp.single_apply, ↓reduceIte]
          have hden_pos : 0 < ((k : ℝ) + 2) * ((T : ℝ) + 2) :=
            mul_pos (by positivity) (by positivity)
          have hdiff : (1 - 1 / ((k : ℝ) + 2)) - (1 - 1 / ((T : ℝ) + 2)) =
              ((k : ℝ) - (T : ℝ)) / (((k : ℝ) + 2) * ((T : ℝ) + 2)) := by field_simp; ring
          rw [hdiff, abs_div, abs_of_pos hden_pos]
          have hbound : (k : ℝ) + 2 ≤ |(k : ℝ) - (T : ℝ)| * ((T : ℝ) + 3) := by
            rcases lt_trichotomy k T with hlt | rfl | hgt
            · have hk1 : (k : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              rw [abs_of_neg (by linarith)]; nlinarith
            · exact (hkT rfl).elim
            · have hTk : (T : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              rw [abs_of_pos (by linarith)]; nlinarith
          rw [div_le_div_iff₀ (by positivity) hden_pos]
          linarith [mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ (T : ℝ) + 2)]
        simp [ySeq, (bump T).zero_of_le_dist hle]
  have hx_nonneg : ∀ x ∈ X, 0 ≤ x 0 := by
    rintro x (rfl | ⟨k, rfl⟩)
    · simp [e₀]
    · simp only [cePointSeq, PiLp.single_apply, ↓reduceIte]
      linarith [div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2) (by positivity)]
  have hxSeq_mem : ∀ T, cePointSeq T ∈ X := fun T ↦ Set.mem_insert_of_mem _ ⟨T, rfl⟩
  have hce := verify_ce_on_domain hxSeq_mem hx_nonneg hy_on_X
  exact ⟨X, ceUpperObj, ceLowerObj, ySeq, cePointSeq, tendsto_cePointSeq.isCompact_insert_range,
    ⟨e₀, Set.mem_insert _ _⟩, Set.mem_insert _ _, contDiff_ceUpperObj, contDiff_ceLowerObj,
    fun T ↦ (bump T).contDiff.smul contDiff_const, hce.1, hce.2.1, hce.2.2.1, hce.2.2.2.1,
    tendsto_cePointSeq, hce.2.2.2.2.1, fun hmin ↦ hce.2.2.2.2.1 hmin.isLocalMinOn, hce.2.2.2.2.2⟩

/-- Non-singleton two-dimensional bilevel witness on `EuclideanSpace ℝ (Fin 2)`: on the closed unit
ball `X = Metric.closedBall 0 1` (compact, convex, with nonempty interior), there exist
real-analytic objectives `F, f`, real-analytic linear contraction iterates `ySeq`, and global
minimizers `xSeq` jointly satisfying `¬ IsLLSingleton f X Set.univ`, `TauCeti.IsPolyakLojasiewicz`,
`HasUniformLLValueApprox`, `HasUniformLLGradApprox`, and `HasPointwiseISBApprox`. -/
theorem exists_nonSingleton_bilevel_witness_fin2 :
    let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsCompact X ∧ Convex ℝ X ∧ (interior X).Nonempty ∧
      ∃ (F f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
        (ySeq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
        (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)),
        ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry F) ∧
        ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry f) ∧ (∀ T, ContDiff ℝ (⊤ : ℕ∞ω) (ySeq T)) ∧
        ¬ IsLLSingleton f X Set.univ ∧
        (∀ x ∈ X, TauCeti.IsPolyakLojasiewicz 2 (llValueFn f Set.univ x) (f x) (partialGradY f x)) ∧
        HasUniformLLValueApprox f X Set.univ ySeq ∧
        HasUniformLLGradApprox f X Set.univ ySeq ∧ HasPointwiseISBApprox F f X Set.univ ySeq ∧
        (∀ T, xSeq T ∈ X ∧ IsMinOn (fun x ↦ F x (ySeq T x)) X (xSeq T)) := by
  intro X
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun x y ↦ (y 0 - x 0) ^ 2
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x y ↦ (x 0 - 1 / 2) ^ 2 + (x 1 + 1 / 3) ^ 2 + (y 0) ^ 2 + (y 1 - x 1) ^ 2
  let ySeq : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun T x ↦ (1 - (1 / 2 : ℝ) ^ T) • x
  have px (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.1 i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_fst
  have py (i : Fin 2) : ContDiff ℝ (⊤ : ℕ∞ω)
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp contDiff_snd
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry f) := (py 0 |>.sub (px 0)).pow 2
  have hF_smooth : ContDiff ℝ (⊤ : ℕ∞ω) (Function.uncurry F) :=
    ((((px 0 |>.sub contDiff_const).pow 2).add ((px 1 |>.add contDiff_const).pow 2)).add
      (py 0 |>.pow 2)).add ((py 1 |>.sub (px 1)).pow 2)
  have hy_smooth : ∀ T, ContDiff ℝ (⊤ : ℕ∞ω) (ySeq T) :=
    fun T ↦ (contDiff_const (c := 1 - (1 / 2 : ℝ) ^ T)).smul contDiff_id
  have hll_val : ∀ x, llValueFn f Set.univ x = 0 := fun x ↦ by
    rw [llValueFn_def]
    have hbdd : BddBelow (f x '' Set.univ) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact sq_nonneg _⟩
    refine le_antisymm (by simpa [f] using csInf_le hbdd ⟨x, trivial, rfl⟩)
      (le_csInf ⟨0, x, trivial, by simp [f]⟩ fun _ ⟨_, _, hy⟩ ↦ hy ▸ sq_nonneg _)
  have hnot_lls : ¬ IsLLSingleton f X Set.univ := by
    rw [isLLSingleton_iff]; intro h
    obtain ⟨yStar, hyStar⟩ := h 0 (Metric.mem_closedBall_self zero_le_one)
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ llSolSet f Set.univ 0 := by
      rw [mem_llSolSet_iff, hll_val 0]; simp [f]
    have he1_mem : (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ∈
        llSolSet f Set.univ 0 := by rw [mem_llSolSet_iff, hll_val 0]; simp [f]
    rw [hyStar, Set.mem_singleton_iff] at h0_mem he1_mem
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (h0_mem.trans he1_mem.symm)
    simp at h1
  have hbnd : IsUniformlyBoundedIn ySeq X Set.univ := by
    refine isUniformlyBoundedIn_iff.mpr ⟨fun _ _ _ ↦ trivial, ⟨1, fun T x hx ↦ ?_⟩⟩
    have hx_norm : ‖x‖ ≤ 1 := by simpa [X] using hx
    have hpow_le : (1 / 2 : ℝ) ^ T ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact (mul_le_mul (by linarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ T)]) hx_norm
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hpow_zero : Filter.Tendsto (fun T : ℕ ↦ (1 / 2 : ℝ) ^ T) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hgrad_f : ∀ x y : EuclideanSpace ℝ (Fin 2),
      partialGradY f x y = (2 * (y 0 - x 0)) • EuclideanSpace.single 0 (1 : ℝ) := fun x y ↦
    partialGradY_comp_coord (q := fun x t ↦ (t - x 0) ^ 2) (q' := fun x t ↦ 2 * (t - x 0)) 0
      (fun _ _ ↦ rfl) (fun x t ↦ by
        have hd := (hasDerivAt_pow 2 (t - x 0)).comp t ((hasDerivAt_id t).sub_const (x 0))
        simpa [Function.comp_def] using hd) x y
  have hpl : ∀ x ∈ X,
      TauCeti.IsPolyakLojasiewicz 2 (llValueFn f Set.univ x) (f x) (partialGradY f x) := by
    intro x _
    refine TauCeti.isPolyakLojasiewicz_iff.mpr
      ⟨two_pos, fun y ↦ ⟨by rw [hll_val x]; exact sq_nonneg _, ?_⟩⟩
    rw [hll_val x, sub_zero, hgrad_f x y, norm_smul, Real.norm_eq_abs]
    have he₀_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    rw [he₀_norm, mul_one, sq_abs]; dsimp [f]; linarith
  have hgrad_approx : HasUniformLLGradApprox f X Set.univ ySeq := by
    refine hasUniformLLGradApprox_iff.mpr ⟨hbnd, fun ε hε ↦ ?_⟩
    obtain ⟨t₀, ht₀⟩ := (Metric.tendsto_atTop.mp hpow_zero) (ε / 2) (by positivity)
    refine ⟨t₀, fun T hT x hx ↦ ?_⟩
    have hx0 : |x 0| ≤ 1 := (PiLp.norm_apply_le x 0).trans (by simpa [X] using hx)
    have hsub : (ySeq T x) 0 - x 0 = -((1 / 2 : ℝ) ^ T * x 0) := by
      simp only [ySeq, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hgrad_f x (ySeq T x), hsub, norm_smul, Real.norm_eq_abs]
    have he₀_norm : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [PiLp.norm_single]
    rw [he₀_norm, mul_one,
      show 2 * -((1 / 2 : ℝ) ^ T * x 0) = -(2 * (1 / 2 : ℝ) ^ T * x 0) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg (by positivity)]
    have hpow_lt : (1 / 2 : ℝ) ^ T < ε / 2 := by
      simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ T)] using
        ht₀ T hT.le
    nlinarith [(by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ T)]
  have hval_approx : HasUniformLLValueApprox f X Set.univ ySeq :=
    hasUniformLLValueApprox_of_isPolyakLojasiewicz two_pos hpl hgrad_approx
  have hisb_approx : HasPointwiseISBApprox F f X Set.univ ySeq := by
    refine hasPointwiseISBApprox_iff.mpr fun x _ ↦ ?_
    have hx_isb : x ∈ optimisticISBSolSet F f Set.univ x := by
      rw [mem_optimisticISBSolSet_iff]
      refine ⟨by rw [mem_llSolSet_iff, hll_val x]; simp [f], isMinOn_iff.mpr fun y hy ↦ ?_⟩
      rw [mem_llSolSet_iff, hll_val x] at hy
      have hy0 : y 0 = x 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hy.2 (sq_nonneg _)))
      dsimp [F]; rw [hy0]; nlinarith [sq_nonneg (y 1 - x 1)]
    refine ⟨⟨x, hx_isb⟩, squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun T ↦ Metric.infDist_le_dist_of_mem hx_isb) ?_⟩
    have hdist : ∀ T, dist (ySeq T x) x = (1 / 2 : ℝ) ^ T * ‖x‖ := fun T ↦ by
      have hdiff : ySeq T x - x = -((1 / 2 : ℝ) ^ T • x) := by
        dsimp [ySeq]; rw [sub_smul, one_smul]; abel
      rw [dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)]
    simpa [hdist] using hpow_zero.mul_const ‖x‖
  have hx_ex : ∀ T, ∃ xT ∈ X, IsMinOn (fun x ↦ F x (ySeq T x)) X xT := fun T ↦
    (isCompact_closedBall 0 1).exists_isMinOn ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      ((hF_smooth.continuous.comp (continuous_id.prodMk (hy_smooth T).continuous)).continuousOn)
  exact ⟨isCompact_closedBall 0 1, convex_closedBall 0 1,
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)⟩,
    F, f, ySeq, fun T ↦ (hx_ex T).choose, hF_smooth, hf_smooth, hy_smooth, hnot_lls, hpl,
    hval_approx, hgrad_approx, hisb_approx, fun T ↦ (hx_ex T).choose_spec⟩

end CounterexamplesAndWitness

end Papers.arxiv_2101_11517
