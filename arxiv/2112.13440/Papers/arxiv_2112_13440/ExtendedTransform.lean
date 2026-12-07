module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ege Coban, Ilmar Gahramanov, Dilara Kosva,
   "Variational symmetries of Lagrangian systems with higher-order derivatives",
   arXiv:2112.13440 (v2), https://arxiv.org/abs/2112.13440, DOI:
   https://doi.org/10.1140/epjp/s13360-023-04241-5. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_13440.CyclicCoords

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Extended Configuration-Space Point Transformations

Extended configuration-space coordinate transformations `(x', t') ↦ (x_tr(x', t'), t_tr(x', t'))`,
induced jet-bundle transformation `coordJet2`, transformed second-order Lagrangian
`transformedLagrangian2`, infinitesimal shift families, local time inversion, and regularity /
reparametrization lemmas.

## Main declarations

* Transformation & jet maps: `Papers.arxiv_2112_13440.coordTimeDeriv`,
  `Papers.arxiv_2112_13440.coordSpaceDeriv`,
  `Papers.arxiv_2112_13440.coordSpaceDeriv_eq_coordTimeDeriv`,
  `Papers.arxiv_2112_13440.coordVel1`, `Papers.arxiv_2112_13440.coordAcc`,
  `Papers.arxiv_2112_13440.coordJet2`, `Papers.arxiv_2112_13440.transformedLagrangian2`.
* Shift families & chain rules: `Papers.arxiv_2112_13440.coordShiftX`,
  `Papers.arxiv_2112_13440.coordShiftT`, `Papers.arxiv_2112_13440.partialFst_coordShiftX`,
  `Papers.arxiv_2112_13440.partialFst_coordShiftT`,
  `Papers.arxiv_2112_13440.hasDerivAt_time_coord`,
  `Papers.arxiv_2112_13440.hasDerivAt_space_coord`,
  `Papers.arxiv_2112_13440.coordJet2_jetVec`,
  `Papers.arxiv_2112_13440.transformedLagrangian2_jetVec`.
* Spatial-partial, regularity & reparametrization API:
  `Papers.arxiv_2112_13440.contDiffAt_spacePartial`,
  `Papers.arxiv_2112_13440.contDiffAt_timeDeriv_space`,
  `Papers.arxiv_2112_13440.spacePartial_comm`,
  `Papers.arxiv_2112_13440.spacePartial_timeDeriv`,
  `Papers.arxiv_2112_13440.hasDerivAt_spacePartial_update`,
  `Papers.arxiv_2112_13440.contDiffAt_coordTimeDeriv`,
  `Papers.arxiv_2112_13440.contDiffAt_coordTimeDeriv3`,
  `Papers.arxiv_2112_13440.contDiffAt_coordVel1`,
  `Papers.arxiv_2112_13440.contDiffAt_coordJet2`,
  `Papers.arxiv_2112_13440.reparamIteratedDeriv_coord`,
  `Papers.arxiv_2112_13440.coordJet2_patch_eq_reparam`,
  `Papers.arxiv_2112_13440.exists_local_time_inverse`,
  `Papers.arxiv_2112_13440.contDiffAt_of_reparam`,
  `Papers.arxiv_2112_13440.hasDerivAt_lagrangian_mul`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`,
`varsym.tex:208-235`): extended point transformation definitions and Lagrangian transformation
rule eqs. `(219)`, `(222)`, `(226)`.

## Formalization Notes

Line 219 of `varsym.tex` prints `t` for `t'` on the RHS of .
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma cdProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {m : WithTop ℕ∞} {f : E → Fin n → ℝ} {p : E} (hf : ContDiffAt ℝ m f p) (i : Fin n) :
    ContDiffAt ℝ m (fun q ↦ f q i) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).contDiff.contDiffAt.comp p hf
private lemma cdJet2Comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {m : WithTop ℕ∞} {G : E → ℝ → F} {J : ℝ → E}
    {t : ℝ} (hG : ContDiffAt ℝ m (Function.uncurry G) (J t, t)) (hJ : ContDiffAt ℝ m J t) :
    ContDiffAt ℝ m (fun s ↦ G (J s) s) t := hG.comp₂ hJ contDiffAt_id
private lemma evJet2Comp {E : Type*} [TopologicalSpace E] {P : E × ℝ → Prop}
    {J : ℝ → E} {t : ℝ} (hJ : ContinuousAt J t) (hP : ∀ᶠ p in 𝓝 (J t, t), P p) :
    ∀ᶠ s in 𝓝 t, P (J s, s) := (hJ.prodMk continuous_id.continuousAt).preimage_mem_nhds hP

/-! ### 1. Spatial Partial Regularity and Schwarz Symmetry -/

private def toJet1 {n : ℕ} (f : (Fin n → ℝ) → ℝ → ℝ) (J : Fin 1 → Fin n → ℝ) (t : ℝ) : ℝ :=
  f (J 0) t
private lemma toJet1_cd {n : ℕ} {m : WithTop ℕ∞} {f : (Fin n → ℝ) → ℝ → ℝ} {q : Fin n → ℝ}
    {t : ℝ} (hf : ContDiffAt ℝ m (Function.uncurry f) (q, t)) :
    ContDiffAt ℝ m (Function.uncurry (toJet1 f)) (fun _ ↦ q, t) :=
  hf.comp (fun _ ↦ q, t)
    (((contDiff_jetProj 1 n 0).prodMk contDiff_snd).contDiffAt.of_le le_top)
private lemma jp_toJet1 {n : ℕ} (f : (Fin n → ℝ) → ℝ → ℝ) (i : Fin n) (q : Fin n → ℝ) (t : ℝ) :
    jetPartial (toJet1 f) 0 i (fun _ ↦ q) t = spacePartial f i q t := by
  rw [jetPartial_def, spacePartial_def]; congr 1 with v
  simp only [toJet1]; congr 1; ext j; simp [patchJet_apply, Function.update_apply]

private lemma sp_toJet1 {n : ℕ} (f : (Fin n → ℝ) → ℝ → ℝ) (i : Fin n) :
    toJet1 (spacePartial f i) = jetPartial (toJet1 f) 0 i := by
  funext J t; rw [show J = fun _ ↦ J 0 from funext fun k ↦ by fin_cases k; rfl]
  exact (jp_toJet1 f i (J 0) t).symm

/-- Regularity of `Function.uncurry (spacePartial f i)` when `Function.uncurry f` is
`C^(m + 1)`. -/
theorem contDiffAt_spacePartial {n m : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) (q, t)) (i : Fin n) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (spacePartial f i)) (q, t) := by
  rw [show Function.uncurry (spacePartial f i) = fun p : (Fin n → ℝ) × ℝ ↦
      jetPartial (toJet1 f) 0 i (fun _ ↦ p.1) p.2 from
    funext fun p ↦ (jp_toJet1 f i p.1 p.2).symm]
  exact (contDiffAt_jetPartial (toJet1_cd hf) 0 i).comp (q, t)
    (((contDiff_pi.2 fun _ ↦ contDiff_fst).prodMk contDiff_snd).contDiffAt.of_le le_top)

/-- Regularity of the partial time derivative `(q', r) ↦ deriv (fun s ↦ f q' s) r` when
`Function.uncurry f` is `C^(m + 1)`. -/
theorem contDiffAt_timeDeriv_space {n m : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) (q, t)) :
    ContDiffAt ℝ (m : WithTop ℕ∞)
      (Function.uncurry fun q' r ↦ deriv (fun s ↦ f q' s) r) (q, t) := by
  rw [show (Function.uncurry fun q' r ↦ deriv (fun s ↦ f q' s) r) = fun p : (Fin n → ℝ) × ℝ ↦
      timePartial (toJet1 f) (fun _ ↦ p.1) p.2 from
    funext fun p ↦ (timePartial_def (toJet1 f) (fun _ ↦ p.1) p.2).symm]
  exact (contDiffAt_timePartial (toJet1_cd hf)).comp (q, t)
    (((contDiff_pi.2 fun _ ↦ contDiff_fst).prodMk contDiff_snd).contDiffAt.of_le le_top)

/-- Schwarz mixed-partial symmetry for `spacePartial`. -/
theorem spacePartial_comm {n : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (q, t)) (i₁ i₂ : Fin n) :
    spacePartial (spacePartial f i₁) i₂ q t = spacePartial (spacePartial f i₂) i₁ q t := by
  rw [← jp_toJet1, ← jp_toJet1, sp_toJet1, sp_toJet1]
  exact jetPartial_comm (toJet1_cd hf) 0 0 i₁ i₂

/-- Schwarz mixed-partial symmetry between `spacePartial` and `deriv` in `t`. -/
theorem spacePartial_timeDeriv {n : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ} {q : Fin n → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (q, t)) (i : Fin n) :
    spacePartial (fun q' r ↦ deriv (fun s ↦ f q' s) r) i q t =
      deriv (fun s ↦ spacePartial f i q s) t := by
  have htd : toJet1 (fun q r ↦ deriv (fun s ↦ f q s) r) = timePartial (toJet1 f) := by
    funext J s; rw [timePartial_def]; rfl
  rw [← jp_toJet1, htd, jetPartial_timePartial (toJet1_cd hf) 0 i, ← sp_toJet1, timePartial_def]
  rfl

/-- Derivative of the single-coordinate slice `v ↦ g (Function.update q k v) r` at `q k`. -/
theorem hasDerivAt_spacePartial_update {n : ℕ} {g : (Fin n → ℝ) → ℝ → ℝ}
    {q : Fin n → ℝ} {r : ℝ} (hg : ContDiffAt ℝ 1 (Function.uncurry g) (q, r)) (k : Fin n) :
    HasDerivAt (fun v ↦ g (Function.update q k v) r) (spacePartial g k q r) (q k) := by
  rw [show (fun v ↦ g (Function.update q k v) r) =
    fun v ↦ toJet1 g (patchJet (fun _ ↦ q) 0 k v) r from funext fun v ↦ by
      simp only [toJet1]; congr 1; ext j; by_cases h : j = k <;> simp [h], ← jp_toJet1 g k q r]
  exact hasDerivAt_jetPartial_patch (toJet1_cd hg) 0 k

/-! ### 2. Extended Point Transformations and Induced Jet Maps -/

/-- Total `t'`-derivative of `t_tr(q', u)` evaluated at `(q', v', u)`. -/
noncomputable def coordTimeDeriv {n : ℕ} (t_tr : (Fin n → ℝ) → ℝ → ℝ) (q' v' : Fin n → ℝ)
    (u : ℝ) : ℝ := deriv (fun r ↦ t_tr q' r) u + ∑ m : Fin n, spacePartial t_tr m q' u * v' m
/-- Definitional unfolding of `coordTimeDeriv`. -/
theorem coordTimeDeriv_def {n : ℕ} (t_tr : (Fin n → ℝ) → ℝ → ℝ) (q' v' : Fin n → ℝ) (u : ℝ) :
    coordTimeDeriv t_tr q' v' u =
      deriv (fun r ↦ t_tr q' r) u + ∑ m : Fin n, spacePartial t_tr m q' u * v' m := (rfl)

/-- Total `t'`-derivative of transformed coordinates `x_tr(q', u)` at `(q', v', u)`. -/
noncomputable def coordSpaceDeriv {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (q' v' : Fin n → ℝ) (u : ℝ) (i : Fin n) : ℝ := coordTimeDeriv (fun q r ↦ x_tr q r i) q' v' u
/-- Definitional unfolding of `coordSpaceDeriv`. -/
theorem coordSpaceDeriv_def {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ) (q' v' : Fin n → ℝ)
    (u : ℝ) (i : Fin n) :
    coordSpaceDeriv x_tr q' v' u i = deriv (fun r ↦ x_tr q' r i) u +
      ∑ m : Fin n, spacePartial (fun q r ↦ x_tr q r i) m q' u * v' m := (rfl)
/-- Relation between `coordSpaceDeriv` and `coordTimeDeriv`. -/
theorem coordSpaceDeriv_eq_coordTimeDeriv {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (q' v' : Fin n → ℝ) (u : ℝ) (i : Fin n) :
    coordSpaceDeriv x_tr q' v' u i = coordTimeDeriv (fun q r ↦ x_tr q r i) q' v' u := (rfl)

/-- First transformed velocity `dx/dt = (dx/dt') / (dt/dt')` on first-order jet `(K, u)`. -/
noncomputable def coordVel1 {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (t_tr : (Fin n → ℝ) → ℝ → ℝ) (K : Fin 2 → Fin n → ℝ) (u : ℝ) : Fin n → ℝ :=
  fun i ↦ coordSpaceDeriv x_tr (K 0) (K 1) u i / coordTimeDeriv t_tr (K 0) (K 1) u
/-- Definitional unfolding of `coordVel1`. -/
theorem coordVel1_def {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ) (t_tr : (Fin n → ℝ) → ℝ → ℝ)
    (K : Fin 2 → Fin n → ℝ) (u : ℝ) : coordVel1 x_tr t_tr K u =
      fun i ↦ coordSpaceDeriv x_tr (K 0) (K 1) u i / coordTimeDeriv t_tr (K 0) (K 1) u := (rfl)
/-- Pointwise evaluation of `coordVel1`. -/
@[simp] theorem coordVel1_apply {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (t_tr : (Fin n → ℝ) → ℝ → ℝ) (K : Fin 2 → Fin n → ℝ) (u : ℝ) (i : Fin n) :
    coordVel1 x_tr t_tr K u i =
      coordSpaceDeriv x_tr (K 0) (K 1) u i / coordTimeDeriv t_tr (K 0) (K 1) u := (rfl)

/-- Second transformed derivative `d²x/dt² = (d(dx/dt)/dt') / (dt/dt')` on `(J', u)`. -/
noncomputable def coordAcc {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (t_tr : (Fin n → ℝ) → ℝ → ℝ) (J' : Fin 3 → Fin n → ℝ) (u : ℝ) : Fin n → ℝ :=
  fun i ↦ totalDeriv1 (fun K r ↦ coordVel1 x_tr t_tr K r i) J' u /
    coordTimeDeriv t_tr (J' 0) (J' 1) u
/-- Definitional unfolding of `coordAcc`. -/
theorem coordAcc_def {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ) (t_tr : (Fin n → ℝ) → ℝ → ℝ)
    (J' : Fin 3 → Fin n → ℝ) (u : ℝ) : coordAcc x_tr t_tr J' u = fun i ↦
      totalDeriv1 (fun K r ↦ coordVel1 x_tr t_tr K r i) J' u /
        coordTimeDeriv t_tr (J' 0) (J' 1) u := (rfl)
/-- Pointwise evaluation of `coordAcc`. -/
@[simp] theorem coordAcc_apply {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (t_tr : (Fin n → ℝ) → ℝ → ℝ) (J' : Fin 3 → Fin n → ℝ) (u : ℝ) (i : Fin n) :
    coordAcc x_tr t_tr J' u i = totalDeriv1 (fun K r ↦ coordVel1 x_tr t_tr K r i) J' u /
      coordTimeDeriv t_tr (J' 0) (J' 1) u := (rfl)

/-- Transformed second-order jet `(x, dx/dt, d²x/dt²)` induced by `(x_tr, t_tr)` at `(J', u)`. -/
noncomputable def coordJet2 {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (t_tr : (Fin n → ℝ) → ℝ → ℝ) (J' : Fin 3 → Fin n → ℝ) (u : ℝ) : Fin 3 → Fin n → ℝ :=
  ![x_tr (J' 0) u, coordVel1 x_tr t_tr (jetTrunc 2 J') u, coordAcc x_tr t_tr J' u]
/-- Definitional unfolding of `coordJet2`. -/
theorem coordJet2_def {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ) (t_tr : (Fin n → ℝ) → ℝ → ℝ)
    (J' : Fin 3 → Fin n → ℝ) (u : ℝ) : coordJet2 x_tr t_tr J' u =
      ![x_tr (J' 0) u, coordVel1 x_tr t_tr (jetTrunc 2 J') u, coordAcc x_tr t_tr J' u] := (rfl)
/-- Position level of `coordJet2`. -/
@[simp] theorem coordJet2_zero {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (t_tr : (Fin n → ℝ) → ℝ → ℝ) (J' : Fin 3 → Fin n → ℝ) (u : ℝ) :
    coordJet2 x_tr t_tr J' u 0 = x_tr (J' 0) u := (rfl)
/-- Velocity level of `coordJet2`. -/
@[simp] theorem coordJet2_one {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (t_tr : (Fin n → ℝ) → ℝ → ℝ) (J' : Fin 3 → Fin n → ℝ) (u : ℝ) :
    coordJet2 x_tr t_tr J' u 1 = coordVel1 x_tr t_tr (jetTrunc 2 J') u := (rfl)
/-- Acceleration level of `coordJet2`. -/
@[simp] theorem coordJet2_two {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (t_tr : (Fin n → ℝ) → ℝ → ℝ) (J' : Fin 3 → Fin n → ℝ) (u : ℝ) :
    coordJet2 x_tr t_tr J' u 2 = coordAcc x_tr t_tr J' u := (rfl)

/-- Transformed second-order Lagrangian `L'(J', u) = L(x, dx/dt, d²x/dt²; t) * (dt/dt')`. -/
noncomputable def transformedLagrangian2 {n : ℕ} (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ) (t_tr : (Fin n → ℝ) → ℝ → ℝ)
    (J' : Fin 3 → Fin n → ℝ) (u : ℝ) : ℝ :=
  L (coordJet2 x_tr t_tr J' u) (t_tr (J' 0) u) * coordTimeDeriv t_tr (J' 0) (J' 1) u
/-- Definitional unfolding of `transformedLagrangian2`. -/
theorem transformedLagrangian2_def {n : ℕ} (L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ)
    (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ) (t_tr : (Fin n → ℝ) → ℝ → ℝ)
    (J' : Fin 3 → Fin n → ℝ) (u : ℝ) : transformedLagrangian2 L x_tr t_tr J' u =
      L (coordJet2 x_tr t_tr J' u) (t_tr (J' 0) u) * coordTimeDeriv t_tr (J' 0) (J' 1) u := (rfl)

/-- One-parameter spatial family obtained by shifting the `k`-th primed coordinate by `s`. -/
def coordShiftX {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x' : ℝ → Fin n → ℝ) (k : Fin n)
    (s u : ℝ) : Fin n → ℝ := x_tr (Function.update (x' u) k (x' u k + s)) u
/-- Definitional unfolding of `coordShiftX`. -/
theorem coordShiftX_def {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ) (x' : ℝ → Fin n → ℝ)
    (k : Fin n) :
    coordShiftX x_tr x' k = fun s u ↦ x_tr (Function.update (x' u) k (x' u k + s)) u := (rfl)
/-- Pointwise evaluation of `coordShiftX`. -/
@[simp] theorem coordShiftX_apply {n : ℕ} (x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ)
    (x' : ℝ → Fin n → ℝ) (k : Fin n) (s u : ℝ) :
    coordShiftX x_tr x' k s u = x_tr (Function.update (x' u) k (x' u k + s)) u := (rfl)

/-- One-parameter time family obtained by shifting the `k`-th primed coordinate by `s`. -/
def coordShiftT {n : ℕ} (t_tr : (Fin n → ℝ) → ℝ → ℝ) (x' : ℝ → Fin n → ℝ) (k : Fin n)
    (s u : ℝ) : ℝ := t_tr (Function.update (x' u) k (x' u k + s)) u
/-- Definitional unfolding of `coordShiftT`. -/
theorem coordShiftT_def {n : ℕ} (t_tr : (Fin n → ℝ) → ℝ → ℝ) (x' : ℝ → Fin n → ℝ) (k : Fin n) :
    coordShiftT t_tr x' k = fun s u ↦ t_tr (Function.update (x' u) k (x' u k + s)) u := (rfl)
/-- Pointwise evaluation of `coordShiftT`. -/
@[simp] theorem coordShiftT_apply {n : ℕ} (t_tr : (Fin n → ℝ) → ℝ → ℝ) (x' : ℝ → Fin n → ℝ)
    (k : Fin n) (s u : ℝ) :
    coordShiftT t_tr x' k s u = t_tr (Function.update (x' u) k (x' u k + s)) u := (rfl)

private lemma cdPiSingle {n : ℕ} (k : Fin n) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ (Pi.single k s : Fin n → ℝ)) :=
  contDiff_pi.2 fun i ↦ by
    by_cases h : i = k
    · subst h; simp only [Pi.single_eq_same]; exact contDiff_id
    · simp [h, contDiff_const]

private lemma update_add_eq {n : ℕ} (q : Fin n → ℝ) (k : Fin n) (s : ℝ) :
    Function.update q k (q k + s) = q + Pi.single k s := by
  ext i; by_cases h : i = k <;> simp [h, add_comm]

/-- Spatial infinitesimal generator correspondence `∂(coordShiftX)/∂s|_{s=0} = ∂x_i/∂x'_k`. -/
theorem partialFst_coordShiftX {n : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {x' : ℝ → Fin n → ℝ} {k : Fin n} {u : ℝ}
    (hx_tr : ContDiffAt ℝ 1 (Function.uncurry x_tr) (x' u, u)) (i : Fin n) :
    partialFst (Function.uncurry (coordShiftX x_tr x' k)) (0, u) i =
      spacePartial (fun q r ↦ x_tr q r i) k (x' u) u := by
  have hcomp : ContDiffAt ℝ 1 (fun s ↦ coordShiftX x_tr x' k s u) 0 := by
    rw [show (fun s ↦ coordShiftX x_tr x' k s u) = Function.uncurry x_tr ∘
      fun s ↦ (x' u + Pi.single k s, u) from funext fun s ↦ by simp [update_add_eq]]
    exact (show ContDiffAt ℝ 1 (Function.uncurry x_tr) (x' u + Pi.single k 0, u) by
      simpa using hx_tr).comp 0
      (((contDiff_const.add (cdPiSingle k)).prodMk contDiff_const).contDiffAt.of_le le_top)
  rw [partialFst_def, spacePartial_def]
  change (deriv (fun s ↦ coordShiftX x_tr x' k s u) 0) i = _
  rw [← (hasDerivAt_pi.1 (hcomp.differentiableAt one_ne_zero).hasDerivAt i).deriv]
  change deriv (fun s ↦ x_tr (Function.update (x' u) k (x' u k + s)) u i) 0 = _
  rw [deriv_comp_const_add (fun v ↦ x_tr (Function.update (x' u) k v) u i) (x' u k) 0, add_zero]

/-- Time infinitesimal generator correspondence `∂(coordShiftT)/∂s|_{s=0} = ∂t/∂x'_k`. -/
theorem partialFst_coordShiftT {n : ℕ} (t_tr : (Fin n → ℝ) → ℝ → ℝ) (x' : ℝ → Fin n → ℝ)
    (k : Fin n) (u : ℝ) :
    partialFst (Function.uncurry (coordShiftT t_tr x' k)) (0, u) =
      spacePartial t_tr k (x' u) u := by
  rw [partialFst_def, spacePartial_def]
  change deriv (fun s ↦ t_tr (Function.update (x' u) k (x' u k + s)) u) 0 = _
  rw [deriv_comp_const_add (fun v ↦ t_tr (Function.update (x' u) k v) u) (x' u k) 0, add_zero]

/-- Total time derivative `d/du (t_tr (x' u) u)` along `x'`. -/
theorem hasDerivAt_time_coord {n : ℕ} {t_tr : (Fin n → ℝ) → ℝ → ℝ} {x' : ℝ → Fin n → ℝ}
    {u : ℝ} (ht_tr : ContDiffAt ℝ 1 (Function.uncurry t_tr) (x' u, u))
    (hx' : ContDiffAt ℝ 1 x' u) :
    HasDerivAt (fun r ↦ t_tr (x' r) r) (coordTimeDeriv t_tr (x' u) (deriv x' u) u) u :=
  (hasDerivAt_space_comp (ht_tr.differentiableAt one_ne_zero).hasFDerivAt
    (hx'.differentiableAt one_ne_zero).hasDerivAt).congr_deriv (coordTimeDeriv_def _ _ _ _).symm

/-- Total spatial derivative `d/du (x_tr (x' u) u i)` along `x'`. -/
theorem hasDerivAt_space_coord {n : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {x' : ℝ → Fin n → ℝ} {u : ℝ} (hx_tr : ContDiffAt ℝ 1 (Function.uncurry x_tr) (x' u, u))
    (hx' : ContDiffAt ℝ 1 x' u) (i : Fin n) :
    HasDerivAt (fun r ↦ x_tr (x' r) r i) (coordSpaceDeriv x_tr (x' u) (deriv x' u) u i) u :=
  hasDerivAt_time_coord (show ContDiffAt ℝ 1 (Function.uncurry fun q r ↦ x_tr q r i)
    (x' u, u) from cdProj hx_tr i) hx'

/-! ### 3. Jet Transformation Regularity and Reparametrization -/

/-- Regularity of `(p.1, p.2) ↦ coordTimeDeriv t_tr (p.1 0) (p.1 1) p.2` on order-1 jets. -/
theorem contDiffAt_coordTimeDeriv {n m : ℕ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {K : Fin 2 → Fin n → ℝ} {u : ℝ}
    (ht_tr : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry t_tr) (K 0, u)) :
    ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 2 → Fin n → ℝ) × ℝ ↦ coordTimeDeriv t_tr (p.1 0) (p.1 1) p.2) (K, u) := by
  have h0_at : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 2 → Fin n → ℝ) × ℝ ↦ (p.1 0, p.2)) (K, u) :=
    (((contDiff_jetProj 2 n 0).prodMk contDiff_snd).contDiffAt).of_le le_top
  rw [show (fun p : (Fin 2 → Fin n → ℝ) × ℝ ↦ coordTimeDeriv t_tr (p.1 0) (p.1 1) p.2) =
      fun p ↦ deriv (fun r ↦ t_tr (p.1 0) r) p.2 +
        ∑ j : Fin n, spacePartial t_tr j (p.1 0) p.2 * p.1 1 j from
    funext fun p ↦ coordTimeDeriv_def t_tr (p.1 0) (p.1 1) p.2]
  exact ((contDiffAt_timeDeriv_space ht_tr).comp (K, u) h0_at).add (ContDiffAt.sum fun j _ ↦
    ((contDiffAt_spacePartial ht_tr j).comp (K, u) h0_at).mul
      ((contDiff_jetProj_coord 2 n 1 j).contDiffAt.of_le le_top))

/-- Regularity of `(p.1, p.2) ↦ coordTimeDeriv t_tr (p.1 0) (p.1 1) p.2` on order-2 jets. -/
theorem contDiffAt_coordTimeDeriv3 {n m : ℕ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {J' : Fin 3 → Fin n → ℝ} {u : ℝ}
    (ht_tr : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry t_tr) (J' 0, u)) :
    ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦ coordTimeDeriv t_tr (p.1 0) (p.1 1) p.2) (J', u) := by
  have h := contDiffAt_jetTrunc_comp (G := fun K r ↦ coordTimeDeriv t_tr (K 0) (K 1) r)
    (contDiffAt_coordTimeDeriv (m := m) (K := jetTrunc 2 J') (u := u)
      (by rw [jetTrunc_zero]; exact ht_tr))
  simp_rw [jetTrunc_zero, jetTrunc_one] at h; exact h

/-- Regularity of `Function.uncurry (coordVel1 x_tr t_tr)` when `coordTimeDeriv ≠ 0`. -/
theorem contDiffAt_coordVel1 {n m : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {K : Fin 2 → Fin n → ℝ} {u : ℝ}
    (hx_tr : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry x_tr) (K 0, u))
    (ht_tr : ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry t_tr) (K 0, u))
    (hτ : coordTimeDeriv t_tr (K 0) (K 1) u ≠ 0) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (coordVel1 x_tr t_tr)) (K, u) :=
  contDiffAt_pi.2 fun i ↦ (contDiffAt_coordTimeDeriv (m := m) (K := K) (u := u)
    (show ContDiffAt ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fun q r ↦ x_tr q r i)
      (K 0, u) from cdProj hx_tr i)).div
    (contDiffAt_coordTimeDeriv (m := m) (K := K) (u := u) ht_tr) hτ

/-- Regularity of `Function.uncurry (coordJet2 x_tr t_tr)` when `coordTimeDeriv ≠ 0`. -/
theorem contDiffAt_coordJet2 {n m : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {J' : Fin 3 → Fin n → ℝ} {u : ℝ}
    (hx_tr : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry x_tr) (J' 0, u))
    (ht_tr : ContDiffAt ℝ ((m + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry t_tr) (J' 0, u))
    (hτ : coordTimeDeriv t_tr (J' 0) (J' 1) u ≠ 0) :
    ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry (coordJet2 x_tr t_tr)) (J', u) := by
  have hvel := contDiffAt_coordVel1 (m := m + 1) (K := jetTrunc 2 J') (u := u)
    (by rw [jetTrunc_zero]; exact hx_tr) (by rw [jetTrunc_zero]; exact ht_tr)
    (by rw [jetTrunc_zero, jetTrunc_one]; exact hτ)
  have h0 : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦ x_tr (p.1 0) p.2) (J', u) :=
    (hx_tr.of_le (by exact_mod_cast (by omega : m ≤ m + 2))).comp (J', u)
      (((contDiff_jetProj 3 n 0).prodMk contDiff_snd).contDiffAt.of_le le_top)
  have h1 : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦ coordVel1 x_tr t_tr (jetTrunc 2 p.1) p.2) (J', u) :=
    contDiffAt_jetTrunc_comp (G := fun K r ↦ coordVel1 x_tr t_tr K r)
      (hvel.of_le (by exact_mod_cast (by omega : m ≤ m + 1)))
  have h2 : ContDiffAt ℝ (m : WithTop ℕ∞)
      (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦ coordAcc x_tr t_tr p.1 p.2) (J', u) :=
    contDiffAt_pi.2 fun i ↦
      (contDiffAt_totalDeriv1 (F := fun K r ↦ coordVel1 x_tr t_tr K r i) (cdProj hvel i)).div
        (contDiffAt_coordTimeDeriv3 (ht_tr.of_le (by exact_mod_cast Nat.le_succ (m + 1)))) hτ
  refine contDiffAt_pi.2 fun k ↦ ?_
  rcases k with ⟨_ | _ | _ | k, hk⟩ <;> [exact h0; exact h1; exact h2; omega]

/-- Agreement between `reparamIteratedDeriv` of `(x_tr(y r, r), t_tr(y r, r))` and `coordJet2`. -/
theorem reparamIteratedDeriv_coord {n : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {y : ℝ → Fin n → ℝ} {u : ℝ}
    (hx_tr : ContDiffAt ℝ 2 (Function.uncurry x_tr) (y u, u))
    (ht_tr : ContDiffAt ℝ 2 (Function.uncurry t_tr) (y u, u)) (hy : ContDiffAt ℝ 3 y u)
    (hτ : coordTimeDeriv t_tr (y u) (deriv y u) u ≠ 0) (m : Fin 3) :
    reparamIteratedDeriv (m : ℕ) (fun _ r ↦ x_tr (y r) r) (fun _ r ↦ t_tr (y r) r) 0 u =
      coordJet2 x_tr t_tr (jetVec 2 y u) u m := by
  have ht_cd : ContDiffAt ℝ 2 (fun r ↦ t_tr (y r) r) u :=
    cdJet2Comp ht_tr (hy.of_le (by norm_num))
  have hdt_c : ContinuousAt (deriv fun r ↦ t_tr (y r) r) u := by
    simpa [iteratedDeriv_one] using
      (contDiffAt_iteratedDeriv_of_add (k := 1) (m := 1) (by exact_mod_cast ht_cd)).continuousAt
  have hdt_u := (hasDerivAt_time_coord (ht_tr.of_le one_le_two) (hy.of_le (by norm_num))).deriv
  have h1 : ∀ᶠ r in 𝓝 u, reparamIteratedDeriv 1 (fun _ s ↦ x_tr (y s) s)
      (fun _ s ↦ t_tr (y s) s) 0 r = coordVel1 x_tr t_tr (jetTrunc 2 (jetVec 2 y r)) r := by
    filter_upwards [evJet2Comp hy.continuousAt (hx_tr.eventually (by simp)),
      evJet2Comp hy.continuousAt (ht_tr.eventually (by simp)), hy.eventually (by simp),
      hdt_c.eventually_ne (hdt_u.symm ▸ hτ)] with r hx_r ht_r hy_r hτ_r
    have hy1 : ContDiffAt ℝ 1 y r := hy_r.of_le (by norm_num)
    have hdt_r := (hasDerivAt_time_coord (ht_r.of_le one_le_two) hy1).deriv
    have hdx_r := hasDerivAt_pi.2 fun i ↦ hasDerivAt_space_coord (hx_r.of_le one_le_two) hy1 i
    rw [reparamIteratedDeriv_succ 0]; simp_rw [reparamIteratedDeriv_zero]
    ext i; rw [Pi.smul_apply, smul_eq_mul, hdx_r.deriv]
    simp only [coordVel1_apply, jetTrunc_zero, jetTrunc_one, jetVec_zero,
      jetVec_one (hy1.differentiableAt one_ne_zero), hdt_r]
    ring
  fin_cases m <;> dsimp
  · simp [coordJet2_zero, jetVec_zero]
  · rw [coordJet2_one]; exact mem_of_mem_nhds h1
  · have hV (i) : ContDiffAt ℝ 1 (Function.uncurry fun K r ↦ coordVel1 x_tr t_tr K r i)
        (jetTrunc 2 (jetVec 2 y u), u) := cdProj (contDiffAt_coordVel1 (m := 1)
      (by rw [jetTrunc_zero, jetVec_zero]; exact hx_tr)
      (by rw [jetTrunc_zero, jetVec_zero]; exact ht_tr)
      (by rw [jetTrunc_zero, jetTrunc_one, jetVec_zero,
        jetVec_one (hy.differentiableAt (by norm_num))]; exact hτ)) i
    have htr1 : ContDiffAt ℝ 1 (fun r ↦ jetTrunc 2 (jetVec 2 y r)) u := by
      exact_mod_cast contDiffAt_jetTrunc_jetVec (N := 2) (m := 1) (by exact_mod_cast hy)
    rw [reparamIteratedDeriv_succ 1, Filter.EventuallyEq.deriv_eq h1, coordJet2_two]; ext i
    have hpi := (hasDerivAt_pi.1 ((contDiffAt_pi.2 fun j ↦
      cdJet2Comp (hV j) htr1).differentiableAt one_ne_zero).hasDerivAt i).deriv.symm
    simp only [Pi.smul_apply, smul_eq_mul, coordAcc_apply, hpi, ← totalDeriv1_eq_deriv (hV i) hy,
      hdt_u, jetVec_zero, jetVec_one (hy.differentiableAt (by norm_num))]; ring

private lemma itDeriv_pi {n k : ℕ} {x : ℝ → Fin n → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ (k : WithTop ℕ∞) x t) (i : Fin n) :
    iteratedDeriv k x t i = iteratedDeriv k (fun s ↦ x s i) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hx_ev : ∀ᶠ s in 𝓝 t, iteratedDeriv k x s i = iteratedDeriv k (fun r ↦ x r i) s :=
      ((hx.of_le (by exact_mod_cast Nat.le_succ k)).eventually
        (ENat.natCast_ne_coe_top _)).mono fun s hs ↦ ih hs
    rw [iteratedDeriv_succ, iteratedDeriv_succ, ← Filter.EventuallyEq.deriv_eq hx_ev]
    exact (hasDerivAt_pi.1
      (differentiableAt_iteratedDeriv_of_contDiffAt hx).hasDerivAt i).deriv.symm

/-- Reparametrized second-order jet identity:
`coordJet2 x_tr t_tr (jetVec 2 x' u) u = jetVec 2 x t`. -/
theorem coordJet2_jetVec {n : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {x' x : ℝ → Fin n → ℝ} {u : ℝ}
    (hx_tr : ContDiffAt ℝ 2 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 2 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 3 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0) (hx : ContDiffAt ℝ 2 x (t_tr (x' u) u))
    (hcomp : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r) :
    coordJet2 x_tr t_tr (jetVec 2 x' u) u = jetVec 2 x (t_tr (x' u) u) := by
  have ht1 : ContDiffAt ℝ 1 (fun r ↦ t_tr (x' r) r) u :=
    cdJet2Comp (ht_tr.of_le one_le_two) (hx'.of_le (by norm_num))
  have hdt := (hasDerivAt_time_coord (ht_tr.of_le one_le_two) (hx'.of_le (by norm_num))).deriv
  ext m i
  rw [← reparamIteratedDeriv_coord hx_tr ht_tr hx' hτ m,
    reparamIteratedDeriv_eq_iteratedDeriv (m : ℕ) ht1 (hdt.symm ▸ hτ) hcomp
      (hx.of_le (by exact_mod_cast (by omega : (m : ℕ) ≤ 2))),
    jetVec_apply]
  exact itDeriv_pi (hx.of_le (by exact_mod_cast (by omega : (m : ℕ) ≤ 2))) i

/-- Transformed Lagrangian evaluation along a reparametrized curve. -/
theorem transformedLagrangian2_jetVec {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {x' x : ℝ → Fin n → ℝ} {u : ℝ}
    (hx_tr : ContDiffAt ℝ 2 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 2 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 3 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0) (hx : ContDiffAt ℝ 2 x (t_tr (x' u) u))
    (hcomp : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r) :
    transformedLagrangian2 L x_tr t_tr (jetVec 2 x' u) u =
      L (jetVec 2 x (t_tr (x' u) u)) (t_tr (x' u) u) * deriv (fun r ↦ t_tr (x' r) r) u := by
  rw [transformedLagrangian2_def, coordJet2_jetVec hx_tr ht_tr hx' hτ hx hcomp, jetVec_zero,
    jetVec_one (hx'.differentiableAt (by norm_num)),
    (hasDerivAt_time_coord (ht_tr.of_le one_le_two) (hx'.of_le (by norm_num))).deriv]

private lemma reparam_const_s {n : ℕ} (m : ℕ) (X : ℝ → ℝ → Fin n → ℝ) (T : ℝ → ℝ → ℝ) (s t : ℝ) :
    reparamIteratedDeriv m X T s t =
      reparamIteratedDeriv m (fun _ r ↦ X s r) (fun _ r ↦ T s r) 0 t := by
  induction m generalizing t with
  | zero => simp [reparamIteratedDeriv_zero]
  | succ m ih =>
    simp only [reparamIteratedDeriv_succ, show (fun r ↦ reparamIteratedDeriv m X T s r) =
      fun r ↦ reparamIteratedDeriv m (fun _ u ↦ X s u) (fun _ u ↦ T s u) 0 r from funext (ih ·)]

private lemma jv_update_add {n : ℕ} (x' : ℝ → Fin n → ℝ) (k : Fin n) (s u : ℝ) :
    jetVec 2 (fun r ↦ Function.update (x' r) k (x' r k + s)) u =
      patchJet (jetVec 2 x' u) 0 k (x' u k + s) := by
  have hi (i : Fin n) : (fun r ↦ Function.update (x' r) k (x' r k + s) i) =
      fun r ↦ x' r i + if i = k then s else 0 := funext fun r ↦ by by_cases h : i = k <;> simp [h]
  ext m i; fin_cases m
  · simp [jetVec_apply, patchJet_apply, Function.update_apply]
  · simp [jetVec_apply, patchJet_apply, hi i, deriv_add_const]
  · simp only [jetVec_apply, patchJet_apply]
    rw [iteratedDeriv_succ', show deriv (fun r ↦ Function.update (x' r) k (x' r k + s) i) =
      deriv (fun r ↦ x' r i) from funext fun r ↦ by rw [hi i, deriv_add_const],
      ← iteratedDeriv_succ']; rfl

/-- Along a perturbation `x'_k ↦ x'_k + s`, `coordJet2` agrees with `reparamIteratedDeriv` of
`(coordShiftX, coordShiftT)` and `coordTimeDeriv` agrees with `partialSnd` of `coordShiftT`. -/
theorem coordJet2_patch_eq_reparam {n : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {x' : ℝ → Fin n → ℝ} {k : Fin n} {u : ℝ}
    (hx_tr : ContDiffAt ℝ 2 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 2 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 3 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0) :
    ∀ᶠ s in 𝓝 (0 : ℝ), (∀ m : Fin 3,
      coordJet2 x_tr t_tr (patchJet (jetVec 2 x' u) 0 k (x' u k + s)) u m =
        reparamIteratedDeriv (m : ℕ) (coordShiftX x_tr x' k) (coordShiftT t_tr x' k) s u) ∧
      coordTimeDeriv t_tr (patchJet (jetVec 2 x' u) 0 k (x' u k + s) 0)
        (patchJet (jetVec 2 x' u) 0 k (x' u k + s) 1) u =
        partialSnd (Function.uncurry (coordShiftT t_tr x' k)) (s, u) := by
  let x_s : ℝ → ℝ → Fin n → ℝ := fun s r ↦ x' r + Pi.single k s
  have hxs_c : ContinuousAt (fun s ↦ (x' u + Pi.single k s, u)) 0 :=
    (continuousAt_const.add (cdPiSingle k).continuous.continuousAt).prodMk continuousAt_const
  have hτ_c : ContinuousAt (fun s ↦ coordTimeDeriv t_tr (x_s s u) (deriv x' u) u) 0 := by
    have hK_c : ContinuousAt (fun s ↦ (![x_s s u, deriv x' u], u)) 0 :=
      (continuousAt_pi.2 fun m ↦
        by fin_cases m <;> [exact continuousAt_fst.comp hxs_c; exact continuousAt_const]).prodMk
        continuousAt_const
    have hctd := (contDiffAt_coordTimeDeriv (m := 1) (K := ![x' u, deriv x' u]) (u := u)
      ht_tr).continuousAt
    rw [show (![x' u, deriv x' u], u) = (![x_s 0 u, deriv x' u], u) by simp [x_s]] at hctd
    exact hctd.comp (f := fun s ↦ (![x_s s u, deriv x' u], u)) hK_c
  filter_upwards [hxs_c.eventually (by simpa using hx_tr.eventually (by simp)),
    hxs_c.eventually (by simpa using ht_tr.eventually (by simp)),
    hτ_c.eventually_ne (by simpa [x_s] using hτ)] with s hx_s ht_s hτ_s
  have hcd : ContDiffAt ℝ 3 (x_s s) u := hx'.add contDiffAt_const
  have hds : deriv (x_s s) u = deriv x' u := deriv_add_const _
  have hjet : jetVec 2 (x_s s) u = patchJet (jetVec 2 x' u) 0 k (x' u k + s) := by
    simpa only [x_s, ← update_add_eq] using jv_update_add x' k s u
  refine ⟨fun m ↦ ?_, ?_⟩
  · rw [← hjet, reparam_const_s, ← reparamIteratedDeriv_coord hx_s ht_s hcd (hds ▸ hτ_s) m]
    simp [x_s, ← update_add_eq]
  · rw [partialSnd_def, ← hjet, jetVec_zero, jetVec_one (hcd.differentiableAt (by norm_num))]
    simpa [x_s, ← update_add_eq] using
      (hasDerivAt_time_coord (ht_s.of_le one_le_two) (hcd.of_le (by norm_num))).deriv.symm

/-- Existence of a local `C^m` inverse `σ` to `r ↦ t_tr (x' r) r` around `u`. -/
theorem exists_local_time_inverse {n m : ℕ} (hm : 1 ≤ m)
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {x' : ℝ → Fin n → ℝ} {u : ℝ}
    (ht_tr : ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry t_tr) (x' u, u))
    (hx' : ContDiffAt ℝ (m : WithTop ℕ∞) x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0) :
    ∃ σ : ℝ → ℝ, σ (t_tr (x' u) u) = u ∧ ContDiffAt ℝ (m : WithTop ℕ∞) σ (t_tr (x' u) u) ∧
      (∀ᶠ r in 𝓝 u, σ (t_tr (x' r) r) = r) ∧
      (∀ᶠ t in 𝓝 (t_tr (x' u) u), t_tr (x' (σ t)) (σ t) = t) := by
  have hm1 : (1 : WithTop ℕ∞) ≤ (m : WithTop ℕ∞) := by exact_mod_cast hm
  let c := coordTimeDeriv t_tr (x' u) (deriv x' u) u
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := (c * ·), invFun := (c⁻¹ * ·), map_add' := mul_add c,
      map_smul' := fun a b ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring,
      left_inv := fun v ↦ by simp [c, hτ], right_inv := fun v ↦ by simp [c, hτ],
      continuous_toFun := continuous_const.mul continuous_id,
      continuous_invFun := continuous_const.mul continuous_id }
  have hf' : HasFDerivAt (fun r ↦ t_tr (x' r) r) (e : ℝ →L[ℝ] ℝ) u := by
    convert (hasDerivAt_time_coord (ht_tr.of_le hm1) (hx'.of_le hm1)).hasFDerivAt using 1
    ext; simp [e, c]
  have hm_ne : (m : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have ht_fn := cdJet2Comp ht_tr hx'
  exact ⟨ht_fn.localInverse hf' hm_ne, ht_fn.localInverse_apply_image hf' hm_ne,
    ht_fn.to_localInverse hf' hm_ne, (ht_fn.hasStrictFDerivAt hf' hm_ne).eventually_left_inverse,
    (ht_fn.hasStrictFDerivAt hf' hm_ne).eventually_right_inverse⟩

/-- Regularity `C^m` of `x` at `t_tr (x' u) u` deduced from
`x (t_tr (x' r) r) = x_tr (x' r) r`. -/
theorem contDiffAt_of_reparam {n m : ℕ} (hm : 1 ≤ m) {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {x' x : ℝ → Fin n → ℝ} {u : ℝ}
    (hx_tr : ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry t_tr) (x' u, u))
    (hx' : ContDiffAt ℝ (m : WithTop ℕ∞) x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r) :
    ContDiffAt ℝ (m : WithTop ℕ∞) x (t_tr (x' u) u) := by
  obtain ⟨σ, hσu, hσ_cd, _, hright⟩ := exists_local_time_inverse hm ht_tr hx' hτ
  have heq : x =ᶠ[𝓝 (t_tr (x' u) u)] fun t ↦ x_tr (x' (σ t)) (σ t) := by
    filter_upwards [hσ_cd.continuousAt.eventually (by rw [hσu]; exact hcomp), hright] with t h1 h2
    nth_rw 1 [← h2]; exact h1
  have h1 : ContDiffAt ℝ (m : WithTop ℕ∞) (fun t ↦ x' (σ t)) (t_tr (x' u) u) :=
    (hσu ▸ hx').comp (t_tr (x' u) u) hσ_cd
  exact ((show ContDiffAt ℝ (m : WithTop ℕ∞) (Function.uncurry x_tr)
    (x' (σ (t_tr (x' u) u)), σ (t_tr (x' u) u)) from by rw [hσu]; exact hx_tr).comp
    (f := fun t ↦ (x' (σ t), σ t)) (t_tr (x' u) u) (h1.prodMk hσ_cd)).congr_of_eventuallyEq heq

/-- Product-rule chain derivative for `s ↦ L (J s) (t s) * D s`. -/
theorem hasDerivAt_lagrangian_mul {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {J : ℝ → Fin 3 → Fin n → ℝ} {t D : ℝ → ℝ} {dJ : Fin 3 → Fin n → ℝ} {s₀ dt dD : ℝ}
    (hJ : HasDerivAt J dJ s₀) (ht : HasDerivAt t dt s₀) (hD : HasDerivAt D dD s₀)
    (hL : ContDiffAt ℝ 1 (Function.uncurry L) (J s₀, t s₀)) :
    HasDerivAt (fun s ↦ L (J s) (t s) * D s)
      (((∑ i : Fin n, ∑ m : Fin 3, jetPartial L m i (J s₀) (t s₀) * dJ m i) +
        timePartial L (J s₀) (t s₀) * dt) * D s₀ + L (J s₀) (t s₀) * dD) s₀ := by
  have hF := (hL.differentiableAt one_ne_zero).hasFDerivAt
  refine ((hF.comp_hasDerivAt s₀ (hJ.prodMk ht)).fun_mul hD).congr_deriv ?_
  have hsplit : (dJ, dt) = dt • ((0 : Fin 3 → Fin n → ℝ), (1 : ℝ)) +
      ∑ m : Fin 3, ∑ i : Fin n, dJ m i • (basisJet m i, (0 : ℝ)) := by
    apply Prod.ext
    · ext m i; simp only [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single m (fun m' _ hm' ↦ Finset.sum_eq_zero fun i' _ ↦ by
        simp [hm'.symm]) (fun hm ↦ absurd (Finset.mem_univ m) hm),
        Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi'.symm])
          (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp
    · simp [Prod.snd_sum]
  rw [hsplit, map_add, map_smul, smul_eq_mul, ← hasFDerivAt_timePartial_eq hF, mul_comm dt]
  simp_rw [map_sum, map_smul, smul_eq_mul, ← hasFDerivAt_jetPartial_eq hF, mul_comm (dJ _ _)]
  rw [Finset.sum_comm, add_comm (timePartial _ _ _ * _)]

end Papers.arxiv_2112_13440
