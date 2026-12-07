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

public import Papers.arxiv_2112_13440.CyclicReduction

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Transformed Conjugate Momentum and Cyclic-Coordinate Witness

Identification of the primed Ostrogradsky conjugate momentum `conjugateMomentum2` with the
Rund–Trautman conserved charge `conservedCharge2` (`G = 0`), plus a joint non-vacuity witness.

## Main declarations

* `Papers.arxiv_2112_13440.conjugateMomentum2_transformed_eq_conservedCharge2`,
  `Papers.arxiv_2112_13440.cyclicCoords_nonvacuity_witness`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`,
`varsym.tex:243-250`): conjugate momentum under extended point transformations, `(245)-(247)`.

## Formalization Notes

Line 245 of `varsym.tex` omits subscript `i` on `\dot{x}` in the last term.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2112_13440

private lemma cdProj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {m : WithTop ℕ∞} {f : E → Fin n → ℝ} {p : E} (hf : ContDiffAt ℝ m f p) (i : Fin n) :
    ContDiffAt ℝ m (fun q ↦ f q i) p :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).contDiff.contDiffAt.comp p hf
private lemma evJet2Comp {E : Type*} [TopologicalSpace E] {P : E × ℝ → Prop}
    {J : ℝ → E} {t : ℝ} (hJ : ContinuousAt J t) (hP : ∀ᶠ p in 𝓝 (J t, t), P p) :
    ∀ᶠ s in 𝓝 t, P (J s, s) := (hJ.prodMk continuous_id.continuousAt).preimage_mem_nhds hP
private lemma cdJP1 {M n : ℕ} {F : (Fin M → Fin n → ℝ) → ℝ → ℝ} {J : Fin M → Fin n → ℝ} {t : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (J, t)) (k : Fin M) (i : Fin n) :
    ContDiffAt ℝ 1 (Function.uncurry (jetPartial F k i)) (J, t) := by
  exact_mod_cast contDiffAt_jetPartial (m := 1) (by exact_mod_cast hF) k i
private lemma hdComp {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' (f x)) : HasDerivAt (fun s ↦ g (f s)) (g' * f') x := hg.comp x hf

private lemma jetPartial_coordVel1_aux {n : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {K : Fin 2 → Fin n → ℝ} {r N' D' : ℝ} {m : Fin 2} {k i : Fin n}
    (hD : coordTimeDeriv t_tr (K 0) (K 1) r ≠ 0)
    (hN : HasDerivAt (fun v ↦ coordTimeDeriv (fun q s ↦ x_tr q s i) (patchJet K m k v 0)
      (patchJet K m k v 1) r) N' (K m k))
    (hDen : HasDerivAt (fun v ↦ coordTimeDeriv t_tr (patchJet K m k v 0)
      (patchJet K m k v 1) r) D' (K m k)) :
    jetPartial (fun K' r' ↦ coordVel1 x_tr t_tr K' r' i) m k K r =
      (N' - coordVel1 x_tr t_tr K r i * D') / coordTimeDeriv t_tr (K 0) (K 1) r := by
  have hd := hN.div hDen (by rw [patchJet_self]; exact hD); rw [patchJet_self] at hd
  rw [jetPartial_def, show (fun v ↦ coordVel1 x_tr t_tr (patchJet K m k v) r i) =
    (fun v ↦ coordTimeDeriv (fun q s ↦ x_tr q s i) (patchJet K m k v 0)
      (patchJet K m k v 1) r) /
    (fun v ↦ coordTimeDeriv t_tr (patchJet K m k v 0) (patchJet K m k v 1) r) from
      funext fun v ↦ by rw [coordVel1_apply, coordSpaceDeriv_eq_coordTimeDeriv]; rfl,
    hd.deriv, coordVel1_apply, coordSpaceDeriv_eq_coordTimeDeriv]
  field_simp [hD]
private lemma hasDerivAt_coordTimeDeriv_patch1 {n : ℕ} (f : (Fin n → ℝ) → ℝ → ℝ)
    (K : Fin 2 → Fin n → ℝ) (r : ℝ) (k : Fin n) :
    HasDerivAt (fun v ↦ coordTimeDeriv f (patchJet K 1 k v 0) (patchJet K 1 k v 1) r)
      (spacePartial f k (K 0) r) (K 1 k) := by
  rw [show (fun v ↦ coordTimeDeriv f (patchJet K 1 k v 0) (patchJet K 1 k v 1) r) = fun v ↦
    deriv (fun s ↦ f (K 0) s) r + ∑ m : Fin n, spacePartial f m (K 0) r *
      (if m = k then v else K 1 m) from funext fun v ↦ by
    rw [coordTimeDeriv_def, show patchJet K 1 k v 0 = K 0 from funext fun _ ↦ by simp]
    simp [patchJet_apply]]
  refine ((hasDerivAt_const (K 1 k) _).fun_add (HasDerivAt.fun_sum
    (A' := fun m ↦ if m = k then spacePartial f m (K 0) r else 0) fun m _ ↦ ?_)).congr_deriv
    (by simp)
  by_cases hm : m = k
  · simp only [hm, ↓reduceIte]; simpa using (hasDerivAt_id (K 1 k)).const_mul _
  · simp only [hm, ↓reduceIte]; exact hasDerivAt_const (K 1 k) _
private lemma hasDerivAt_coordTimeDeriv_patch0 {n : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ}
    {K : Fin 2 → Fin n → ℝ} {r : ℝ} (hf : ContDiffAt ℝ 2 (Function.uncurry f) (K 0, r))
    (k : Fin n) :
    HasDerivAt (fun v ↦ coordTimeDeriv f (patchJet K 0 k v 0) (patchJet K 0 k v 1) r)
      (coordTimeDeriv (spacePartial f k) (K 0) (K 1) r) (K 0 k) := by
  have hT := (hasDerivAt_spacePartial_update (contDiffAt_timeDeriv_space (m := 1) hf) k
    ).congr_deriv (spacePartial_timeDeriv hf k)
  have hS := HasDerivAt.fun_sum fun m (_ : m ∈ Finset.univ) ↦
    ((hasDerivAt_spacePartial_update (contDiffAt_spacePartial (m := 1) hf m) k).mul_const
      (K 1 m)).congr_deriv (by rw [spacePartial_comm hf m k])
  rw [show (fun v ↦ coordTimeDeriv f (patchJet K 0 k v 0) (patchJet K 0 k v 1) r) = fun v ↦
      deriv (fun s ↦ f (Function.update (K 0) k v) s) r +
        ∑ m : Fin n, spacePartial f m (Function.update (K 0) k v) r * K 1 m from
      funext fun v ↦ by
      rw [coordTimeDeriv_def, show patchJet K 0 k v 0 = Function.update (K 0) k v from
        funext fun j ↦ by by_cases h : j = k <;> simp [h],
        show patchJet K 0 k v 1 = K 1 from funext fun _ ↦ by simp], coordTimeDeriv_def]
  exact hT.fun_add hS
private lemma jetPartial_transformed_two {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {J' : Fin 3 → Fin n → ℝ} {r : ℝ} (k : Fin n)
    (hx_tr : ContDiffAt ℝ 3 (Function.uncurry x_tr) (J' 0, r))
    (ht_tr : ContDiffAt ℝ 3 (Function.uncurry t_tr) (J' 0, r))
    (hD : coordTimeDeriv t_tr (J' 0) (J' 1) r ≠ 0)
    (hL : ContDiffAt ℝ 1 (Function.uncurry L) (coordJet2 x_tr t_tr J' r, t_tr (J' 0) r)) :
    jetPartial (transformedLagrangian2 L x_tr t_tr) 2 k J' r =
      ∑ i : Fin n, jetPartial L 2 i (coordJet2 x_tr t_tr J' r) (t_tr (J' 0) r) *
        ((spacePartial (fun q s ↦ x_tr q s i) k (J' 0) r -
          coordVel1 x_tr t_tr (jetTrunc 2 J') r i * spacePartial t_tr k (J' 0) r) /
          coordTimeDeriv t_tr (J' 0) (J' 1) r) := by
  let D := coordTimeDeriv t_tr (J' 0) (J' 1) r
  have h01 (v) : patchJet J' 2 k v 0 = J' 0 ∧ patchJet J' 2 k v 1 = J' 1 :=
    ⟨funext fun _ ↦ by simp, funext fun _ ↦ by simp⟩
  have hvel_cd (i) : ContDiffAt ℝ 2 (Function.uncurry fun K s ↦ coordVel1 x_tr t_tr K s i)
      (jetTrunc 2 J', r) := by
    exact_mod_cast cdProj (contDiffAt_coordVel1 (m := 2)
      (by rw [jetTrunc_zero]; exact_mod_cast hx_tr)
      (by rw [jetTrunc_zero]; exact_mod_cast ht_tr)
      (by rw [jetTrunc_zero, jetTrunc_one]; exact hD)) i
  have hdJ : HasDerivAt (fun v ↦ coordJet2 x_tr t_tr (patchJet J' 2 k v) r)
      (fun (m : Fin 3) (i : Fin n) ↦ if m = 2 then
        jetPartial (fun K s ↦ coordVel1 x_tr t_tr K s i) 1 k (jetTrunc 2 J') r / D else 0)
      (J' 2 k) := by
    refine hasDerivAt_pi.2 fun m ↦ hasDerivAt_pi.2 fun i ↦ ?_; fin_cases m <;> dsimp
    · simpa [coordJet2_zero, (h01 _).1] using hasDerivAt_const (J' 2 k) (x_tr (J' 0) r i)
    · simpa [coordJet2_one, jetTrunc_patchJet_last] using
        hasDerivAt_const (J' 2 k) (coordVel1 x_tr t_tr (jetTrunc 2 J') r i)
    · have htd := hasDerivAt_jetPartial_patch
        (by exact_mod_cast contDiffAt_totalDeriv1 (m := 1) (hvel_cd i)) 2 k
      rw [jetPartial_totalDeriv1_two] at htd
      simpa [coordJet2_two, coordAcc_apply, (h01 _).1, (h01 _).2] using htd.div_const D
  have hL_at : ContDiffAt ℝ 1 (Function.uncurry L)
      (coordJet2 x_tr t_tr (patchJet J' 2 k (J' 2 k)) r, t_tr (J' 0) r) := by
    rw [patchJet_self]; exact hL
  have hLD := (hasDerivAt_lagrangian_mul hdJ (hasDerivAt_const (J' 2 k) (t_tr (J' 0) r))
    (hasDerivAt_const (J' 2 k) D) hL_at).deriv
  have hLHS : jetPartial (transformedLagrangian2 L x_tr t_tr) 2 k J' r =
      deriv (fun v ↦ L (coordJet2 x_tr t_tr (patchJet J' 2 k v) r) (t_tr (J' 0) r) * D)
        (J' 2 k) := by
    rw [jetPartial_def]; congr 1 with v; rw [transformedLagrangian2_def, (h01 v).1, (h01 v).2]
  rw [hLHS, hLD, patchJet_self, mul_zero, add_zero, mul_zero, add_zero, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_three]; simp only [Fin.reduceEq, ↓reduceIte, mul_zero, zero_add, add_zero]
  rw [jetPartial_coordVel1_aux (by rw [jetTrunc_zero, jetTrunc_one]; exact hD)
    (hasDerivAt_coordTimeDeriv_patch1 (fun q s ↦ x_tr q s i) (jetTrunc 2 J') r k)
    (hasDerivAt_coordTimeDeriv_patch1 t_tr (jetTrunc 2 J') r k), jetTrunc_zero, jetTrunc_one]
  dsimp only [D]; field_simp [hD]
private lemma coordVel1_jetVec_eventually {n : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {x' x : ℝ → Fin n → ℝ} {u : ℝ}
    (hx_tr : ContDiffAt ℝ 1 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 1 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 2 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hx : ContDiffAt ℝ 1 x (t_tr (x' u) u))
    (hcomp : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r) :
    ∀ᶠ r in 𝓝 u, ∀ i : Fin n,
      coordVel1 x_tr t_tr (jetTrunc 2 (jetVec 2 x' r)) r i =
        deriv (fun s ↦ x s i) (t_tr (x' r) r) := by
  have hK_c : ContinuousAt (fun r ↦ (![x' r, deriv x' r], r)) u :=
    (continuousAt_pi.2 fun m ↦ by
      fin_cases m
      · exact hx'.continuousAt
      · simpa [iteratedDeriv_one] using
          (contDiffAt_iteratedDeriv_of_add (k := 1) (m := 1) hx').continuousAt).prodMk
      continuousAt_id
  have hτ_c : ContinuousAt (fun r ↦ coordTimeDeriv t_tr (x' r) (deriv x' r) r) u :=
    (contDiffAt_coordTimeDeriv (m := 0) (K := ![x' u, deriv x' u]) (u := u)
      (by exact_mod_cast ht_tr)).continuousAt.comp (f := fun r ↦ (![x' r, deriv x' r], r)) hK_c
  filter_upwards [evJet2Comp hx'.continuousAt (hx_tr.eventually (by simp)),
    evJet2Comp hx'.continuousAt (ht_tr.eventually (by simp)), hx'.eventually (by simp),
    hτ_c.eventually_ne hτ, hcomp.eventually_nhds,
    (ht_tr.comp₂ (hx'.of_le one_le_two) contDiffAt_id :
      ContDiffAt ℝ 1 (fun s ↦ t_tr (x' s) s) u).continuousAt.eventually
      (hx.eventually (by simp))] with r hxr htr hx'r hτr hcr hx_r i
  have hr1 := (hx'r.of_le one_le_two : ContDiffAt ℝ 1 x' r)
  have hsp := (hdComp (hasDerivAt_time_coord (x' := x') htr hr1)
    ((cdProj hx_r i).differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq
      (hcr.mono fun s hs ↦ (congrFun hs i).symm) |>.unique (hasDerivAt_space_coord hxr hr1 i)
  rw [coordVel1_apply, jetTrunc_zero, jetTrunc_one, jetVec_zero,
    jetVec_one (hr1.differentiableAt one_ne_zero), ← hsp, mul_div_cancel_right₀ _ hτr]

/-- Primed Ostrogradsky conjugate momentum equals the Rund–Trautman conserved charge (`G = 0`). -/
theorem conjugateMomentum2_transformed_eq_conservedCharge2 {n : ℕ}
    {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → Fin n → ℝ} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {x' x : ℝ → Fin n → ℝ} {u : ℝ} (k : Fin n)
    (hx_tr : ContDiffAt ℝ 3 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 3 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 3 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r)
    (hL : ContDiffAt ℝ 2 (Function.uncurry L) (jetVec 2 x (t_tr (x' u) u), t_tr (x' u) u))
    (hη : ∀ᶠ r in 𝓝 u, η (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      fun i ↦ spacePartial (fun q s ↦ x_tr q s i) k (x' r) r)
    (hζ : ∀ᶠ r in 𝓝 u, ζ (x (t_tr (x' r) r)) (t_tr (x' r) r) = spacePartial t_tr k (x' r) r) :
    conjugateMomentum2 (transformedLagrangian2 L x_tr t_tr) x' u k =
      conservedCharge2 L η ζ (fun _ _ ↦ 0) x (t_tr (x' u) u) := by
  let t_fn : ℝ → ℝ := fun r ↦ t_tr (x' r) r; let t₀ := t_fn u
  let J' := jetVec 2 x' u; let K' := jetTrunc 2 J'
  let τ : ℝ → ℝ := fun r ↦ coordTimeDeriv t_tr (x' r) (deriv x' r) r
  let V : Fin n → (Fin 2 → Fin n → ℝ) → ℝ → ℝ := fun i K r ↦ coordVel1 x_tr t_tr K r i
  let W : Fin n → (Fin 2 → Fin n → ℝ) → ℝ → ℝ := fun i K r ↦
    spacePartial (fun q s ↦ x_tr q s i) k (K 0) r - V i K r * spacePartial t_tr k (K 0) r
  have hJ0 : J' 0 = x' u := jetVec_zero x' u
  have hJ1 : J' 1 = deriv x' u := jetVec_one (hx'.differentiableAt (by norm_num))
  have hK0 : K' 0 = x' u := (jetTrunc_zero J').trans hJ0
  have hK1 : K' 1 = deriv x' u := (jetTrunc_one J').trans hJ1
  have hx3 : ContDiffAt ℝ 3 x t₀ := by
    exact_mod_cast contDiffAt_of_reparam (m := 3) (by norm_num) hx_tr ht_tr hx' hτ hcomp
  have hjet_eq := coordJet2_jetVec (hx_tr.of_le (by norm_num)) (ht_tr.of_le (by norm_num)) hx' hτ
    (hx3.of_le (by norm_num)) hcomp
  have hv_ev := coordVel1_jetVec_eventually (hx_tr.of_le (by norm_num))
    (ht_tr.of_le (by norm_num)) (hx'.of_le (by norm_num)) hτ (hx3.of_le (by norm_num)) hcomp
  have hW_ev (i) : (fun r ↦ W i (jetTrunc 2 (jetVec 2 x' r)) r) =ᶠ[𝓝 u]
      fun r ↦ evoChar η ζ x (t_fn r) i := by
    filter_upwards [hv_ev, hη, hζ] with r hvr hηr hζr
    simp only [W, V, jetTrunc_zero, jetVec_zero]; rw [hvr i, evoChar_def, ← congrFun hηr i, ← hζr]
  obtain ⟨heta_cd, hzeta_cd⟩ := contDiffAt_eta_zeta_local k hx_tr ht_tr hx' hτ hη hζ
  have hevo_cd (i) : ContDiffAt ℝ 1 (fun s ↦ evoChar η ζ x s i) t₀ := by
    rw [show (fun s ↦ evoChar η ζ x s i) = fun s ↦ (fun _ r ↦ η (x r) r) (x s) s i -
      deriv (fun r ↦ x r i) s * (fun _ r ↦ ζ (x r) r) (x s) s from
      funext fun s ↦ evoChar_def η ζ x s i]
    have hdx : ContDiffAt ℝ 1 (deriv fun r ↦ x r i) t₀ := by
      simpa [iteratedDeriv_one] using contDiffAt_iteratedDeriv_of_add (k := 1) (m := 1)
        (by exact_mod_cast cdProj (hx3.of_le (by norm_num)) i)
    exact (cdProj ((heta_cd.of_le one_le_two).comp₂ (hx3.of_le (by norm_num))
      contDiffAt_id) i).sub (hdx.mul ((hzeta_cd.of_le one_le_two).comp₂
        (hx3.of_le (by norm_num)) contDiffAt_id))
  have ht_d := hasDerivAt_time_coord (ht_tr.of_le (by norm_num)) (hx'.of_le (by norm_num))
  have hKτ : ContDiffAt ℝ 1
      (Function.uncurry fun (K : Fin 2 → Fin n → ℝ) r ↦ coordTimeDeriv t_tr (K 0) (K 1) r)
      (K', u) := by
    exact_mod_cast contDiffAt_coordTimeDeriv (m := 1) (K := K') (u := u)
      (by rw [hK0]; exact_mod_cast ht_tr.of_le (by norm_num))
  have htr_u : ContDiffAt ℝ 1 (fun s ↦ jetTrunc 2 (jetVec 2 x' s)) u := by
    exact_mod_cast contDiffAt_jetTrunc_jetVec (N := 2) (m := 1) (by exact_mod_cast hx')
  have hτ_cd : ContDiffAt ℝ 1 τ u := (hKτ.comp₂ htr_u contDiffAt_id).congr_of_eventuallyEq
      ((hx'.eventually (by simp)).mono fun r (hr : ContDiffAt ℝ 3 x' r) ↦ by
        simp [τ, jetTrunc_zero, jetTrunc_one, jetVec_zero,
          jetVec_one (hr.differentiableAt (by norm_num))])
  have hτ_d := (hτ_cd.differentiableAt one_ne_zero).hasDerivAt
  have hW_der (i) : HasDerivAt (fun r ↦ W i (jetTrunc 2 (jetVec 2 x' r)) r)
      (deriv (fun s ↦ evoChar η ζ x s i) t₀ * τ u) u :=
    (hdComp ht_d ((hevo_cd i).differentiableAt one_ne_zero).hasDerivAt).congr_of_eventuallyEq
      (hW_ev i)
  have hV_cd (i) : ContDiffAt ℝ 2 (Function.uncurry (V i)) (K', u) := by
    exact_mod_cast cdProj (contDiffAt_coordVel1 (m := 2) (by rw [hK0]; exact_mod_cast hx_tr)
      (by rw [hK0]; exact_mod_cast ht_tr) (by rw [hK0, hK1]; exact hτ)) i
  have hW_tot_eq (i) : deriv (fun s ↦ evoChar η ζ x s i) t₀ * τ u =
      coordTimeDeriv (spacePartial (fun q s ↦ x_tr q s i) k) (x' u) (deriv x' u) u -
      V i K' u * coordTimeDeriv (spacePartial t_tr k) (x' u) (deriv x' u) u -
      totalDeriv1 (V i) J' u * spacePartial t_tr k (x' u) u := by
    have hspX := hasDerivAt_time_coord ((contDiffAt_spacePartial (m := 2)
      (show ContDiffAt ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry fun q s ↦ x_tr q s i)
        (x' u, u) from cdProj hx_tr i) k).of_le one_le_two) (hx'.of_le (by norm_num))
    have hspT := hasDerivAt_time_coord
      ((contDiffAt_spacePartial (m := 2) ht_tr k).of_le one_le_two) (hx'.of_le (by norm_num))
    have hW2 := hspX.sub ((hasDerivAt_totalDeriv1 ((hV_cd i).of_le one_le_two) hx').mul hspT)
    rw [(hW_der i).unique (hW2.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      simp [W, jetTrunc_zero, jetVec_zero]))]; ring
  have hjp1_V (i) : totalDeriv1 (jetPartial (V i) 1 k) J' u =
      (deriv (fun s ↦ evoChar η ζ x s i) t₀ * τ u * τ u -
        evoChar η ζ x t₀ i * deriv τ u) / τ u ^ 2 := by
    have hev : (fun r ↦ jetPartial (V i) 1 k (jetTrunc 2 (jetVec 2 x' r)) r) =ᶠ[𝓝 u]
        fun r ↦ W i (jetTrunc 2 (jetVec 2 x' r)) r / τ r := by
      filter_upwards [hτ_cd.continuousAt.eventually_ne hτ, hx'.eventually (by simp)] with
        r hτr (hr : ContDiffAt ℝ 3 x' r)
      have hr1 := hr.differentiableAt (by norm_num)
      rw [jetPartial_coordVel1_aux
        (by simpa [jetTrunc_zero, jetTrunc_one, jetVec_zero, jetVec_one hr1] using hτr)
        (hasDerivAt_coordTimeDeriv_patch1 (fun q s ↦ x_tr q s i) (jetTrunc 2 (jetVec 2 x' r)) r k)
        (hasDerivAt_coordTimeDeriv_patch1 t_tr (jetTrunc 2 (jetVec 2 x' r)) r k)]
      simp only [W, V, τ, jetTrunc_zero, jetTrunc_one, jetVec_zero, jetVec_one hr1]
    have hWu : W i (jetTrunc 2 (jetVec 2 x' u)) u = evoChar η ζ x t₀ i :=
      mem_of_mem_nhds (hW_ev i)
    rw [totalDeriv1_eq_deriv (cdJP1 (hV_cd i) 1 k) hx', hev.deriv_eq,
      ((hW_der i).fun_div hτ_d hτ).deriv, hWu]
  have hjp_L'1 : jetPartial (transformedLagrangian2 L x_tr t_tr) 1 k J' u =
      ζ (x t₀) t₀ * L (jetVec 2 x t₀) t₀ + ∑ i : Fin n,
        (evoChar η ζ x t₀ i * jetPartial L 1 i (jetVec 2 x t₀) t₀ +
          (2 * deriv (fun s ↦ evoChar η ζ x s i) t₀ -
            evoChar η ζ x t₀ i * deriv τ u / τ u ^ 2) *
            jetPartial L 2 i (jetVec 2 x t₀) t₀) := by
    have h0 (v) : patchJet J' 1 k v 0 = J' 0 := funext fun _ ↦ by simp
    have hD_c : HasDerivAt (fun v ↦ coordTimeDeriv t_tr (patchJet J' 1 k v 0)
        (patchJet J' 1 k v 1) u) (ζ (x t₀) t₀) (J' 1 k) := by
      rw [mem_of_mem_nhds hζ]
      simpa [show ∀ v, coordTimeDeriv t_tr (patchJet J' 1 k v 0) (patchJet J' 1 k v 1) u =
          coordTimeDeriv t_tr (patchJet K' 1 k v 0) (patchJet K' 1 k v 1) u from fun v ↦ by
            congr 1 <;> ext j <;> simp [K'], hK0, show K' 1 k = J' 1 k from
              congrFun (jetTrunc_one J') k]
        using hasDerivAt_coordTimeDeriv_patch1 t_tr K' u k
    have hdJ1 : HasDerivAt (fun v ↦ coordJet2 x_tr t_tr (patchJet J' 1 k v) u)
        (fun (m : Fin 3) (i : Fin n) ↦ match m with
          | 0 => 0 | 1 => jetPartial (V i) 1 k K' u
          | 2 => (jetPartial (totalDeriv1 (V i)) 1 k J' u * τ u -
              totalDeriv1 (V i) J' u * ζ (x t₀) t₀) / τ u ^ 2) (J' 1 k) := by
      refine hasDerivAt_pi.2 fun m ↦ hasDerivAt_pi.2 fun i ↦ ?_; fin_cases m <;> dsimp
      · simpa [coordJet2_zero, h0] using hasDerivAt_const (J' 1 k) (x_tr (J' 0) u i)
      · have htr1 (v) : jetTrunc 2 (patchJet J' 1 k v) = patchJet K' 1 k v :=
          jetTrunc_patchJet_castSucc J' 1 k v
        have hd := hasDerivAt_jetPartial_patch ((hV_cd i).of_le one_le_two) 1 k
        rw [show K' 1 k = J' 1 k from congrFun (jetTrunc_one J') k] at hd
        rw [show (fun v ↦ coordJet2 x_tr t_tr (patchJet J' 1 k v) u 1 i) =
          fun v ↦ V i (patchJet K' 1 k v) u from
          funext fun v ↦ by simp only [coordJet2_one, V, htr1]]
        exact hd
      · have hnum := hasDerivAt_jetPartial_patch
          (by exact_mod_cast contDiffAt_totalDeriv1 (m := 1) (hV_cd i)) 1 k
        have hd := hnum.fun_div hD_c (by rw [patchJet_self, hJ0, hJ1]; exact hτ)
        rw [patchJet_self] at hd; simpa only [coordJet2_two, coordAcc_apply, hJ0, hJ1] using hd
    have hL_at : ContDiffAt ℝ 1 (Function.uncurry L)
        (coordJet2 x_tr t_tr (patchJet J' 1 k (J' 1 k)) u, t_tr (J' 0) u) := by
      rw [patchJet_self, hjet_eq, hJ0]; exact hL.of_le one_le_two
    have hLD := (hasDerivAt_lagrangian_mul hdJ1 (hasDerivAt_const (J' 1 k) (t_tr (J' 0) u))
      hD_c hL_at).deriv
    have hLHS : jetPartial (transformedLagrangian2 L x_tr t_tr) 1 k J' u =
        deriv (fun v ↦ L (coordJet2 x_tr t_tr (patchJet J' 1 k v) u) (t_tr (J' 0) u) *
          coordTimeDeriv t_tr (patchJet J' 1 k v 0) (patchJet J' 1 k v 1) u) (J' 1 k) := by
      rw [jetPartial_def]; congr 1 with v; rw [transformedLagrangian2_def, h0 v]
    rw [hLHS, hLD, patchJet_self, hjet_eq,
      show coordTimeDeriv t_tr (J' 0) (J' 1) u = τ u from by rw [hJ0, hJ1],
      show t_tr (J' 0) u = t₀ from by rw [hJ0],
      add_comm, mul_comm (L (jetVec 2 x t₀) t₀), mul_zero, add_zero, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Fin.sum_univ_three]; dsimp
    have hV1 : jetPartial (V i) 1 k K' u = evoChar η ζ x t₀ i / τ u := by
      rw [jetPartial_coordVel1_aux (by rw [hK0, hK1]; exact hτ)
          (hasDerivAt_coordTimeDeriv_patch1 (fun q s ↦ x_tr q s i) K' u k)
          (hasDerivAt_coordTimeDeriv_patch1 t_tr K' u k), hK0, hK1]
      simpa [W, V, K', J', hK0, hK1] using congrArg (· / τ u) (mem_of_mem_nhds (hW_ev i))
    have hV0 : jetPartial (V i) 0 k K' u = (deriv (fun s ↦ evoChar η ζ x s i) t₀ * τ u +
        totalDeriv1 (V i) J' u * ζ (x t₀) t₀) / τ u := by
      have hx_cd0 := (hx_tr.of_le (by norm_num) : ContDiffAt ℝ 2 _ (x' u, u))
      have ht_cd0 := (ht_tr.of_le (by norm_num) : ContDiffAt ℝ 2 _ (x' u, u))
      rw [jetPartial_coordVel1_aux (by rw [hK0, hK1]; exact hτ)
        (hasDerivAt_coordTimeDeriv_patch0 (by rw [hK0]; exact cdProj hx_cd0 i) k)
        (hasDerivAt_coordTimeDeriv_patch0 (by rw [hK0]; exact ht_cd0) k), hK0, hK1]
      have hW_i := hW_tot_eq i; rw [(mem_of_mem_nhds hζ).symm] at hW_i
      dsimp only [τ, V] at hW_i ⊢; congr 1; linarith [hW_i]
    rw [jetPartial_totalDeriv1_one (hV_cd i) k, hV1, hV0, hjp1_V i]
    have hτ_ne : τ u ≠ 0 := hτ; dsimp only [t₀, t_fn]; field_simp [hτ_ne]; ring
  have hjp_L'2_d : deriv (fun r ↦ jetPartial (transformedLagrangian2 L x_tr t_tr) 2 k
      (jetVec 2 x' r) r) u = ∑ i : Fin n,
        (deriv (fun s ↦ jetPartial L 2 i (jetVec 2 x s) s) t₀ * evoChar η ζ x t₀ i +
          jetPartial L 2 i (jetVec 2 x t₀) t₀ * (deriv (fun s ↦ evoChar η ζ x s i) t₀ -
            evoChar η ζ x t₀ i * deriv τ u / τ u ^ 2)) := by
    have hjx_cont : ContinuousAt (fun t ↦ (jetVec 2 x t, t)) t₀ :=
      (by exact_mod_cast contDiffAt_jetVec (N := 2) (m := 1) hx3 :
        ContDiffAt ℝ 1 (jetVec 2 x) t₀).continuousAt.prodMk continuousAt_id
    have hev : (fun r ↦ jetPartial (transformedLagrangian2 L x_tr t_tr) 2 k
        (jetVec 2 x' r) r) =ᶠ[𝓝 u]
        fun r ↦ ∑ i : Fin n, jetPartial L 2 i (jetVec 2 x (t_fn r)) (t_fn r) *
          (evoChar η ζ x (t_fn r) i / τ r) := by
      filter_upwards [evJet2Comp hx'.continuousAt (hx_tr.eventually (by simp)),
        evJet2Comp hx'.continuousAt (ht_tr.eventually (by simp)), hx'.eventually (by simp),
        hτ_cd.continuousAt.eventually_ne hτ, hcomp.eventually_nhds,
        ht_d.continuousAt.eventually (hx3.eventually (by simp)),
        ht_d.continuousAt.eventually (hjx_cont.eventually (hL.eventually (by simp))),
        hv_ev, hη, hζ] with r hxtr_r httr_r (hr3 : ContDiffAt ℝ 3 x' r) hτ_r hcr hxr hLr hvr hηr
          hζr
      have hr1 := hr3.differentiableAt (by norm_num)
      have hcj := coordJet2_jetVec (hxtr_r.of_le (by norm_num)) (httr_r.of_le (by norm_num))
        hr3 hτ_r (hxr.of_le (by norm_num)) hcr
      have hτ_jv : coordTimeDeriv t_tr (jetVec 2 x' r 0) (jetVec 2 x' r 1) r ≠ 0 := by
        simpa [jetVec_zero, jetVec_one hr1] using hτ_r
      have hL_cj : ContDiffAt ℝ 1 (Function.uncurry L)
          (coordJet2 x_tr t_tr (jetVec 2 x' r) r, t_tr (jetVec 2 x' r 0) r) := by
        rw [hcj, jetVec_zero]; exact hLr.of_le one_le_two
      rw [jetPartial_transformed_two k (by rw [jetVec_zero]; exact hxtr_r)
          (by rw [jetVec_zero]; exact httr_r) hτ_jv hL_cj, hcj]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [jetVec_zero, jetVec_one hr1, ← congrFun hηr i, ← hζr, hvr i, evoChar_def]
    have hsum_d : HasDerivAt (fun r ↦ ∑ i : Fin n,
        jetPartial L 2 i (jetVec 2 x (t_fn r)) (t_fn r) * (evoChar η ζ x (t_fn r) i / τ r))
        (∑ i : Fin n,
          (deriv (fun s ↦ jetPartial L 2 i (jetVec 2 x s) s) t₀ * evoChar η ζ x t₀ i +
            jetPartial L 2 i (jetVec 2 x t₀) t₀ * (deriv (fun s ↦ evoChar η ζ x s i) t₀ -
              evoChar η ζ x t₀ i * deriv τ u / τ u ^ 2))) u := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hP_d := ((contDiffAt_jetPartial_along (by exact_mod_cast hL)
        (by exact_mod_cast hx3) 2 i).differentiableAt one_ne_zero).hasDerivAt
      have hevo_d := ((hevo_cd i).differentiableAt one_ne_zero).hasDerivAt
      refine ((hdComp ht_d hP_d).fun_mul
        ((hdComp ht_d hevo_d).fun_div hτ_d hτ)).congr_deriv ?_
      have hτ_ne : τ u ≠ 0 := hτ; dsimp only [τ, t₀, t_fn] at hτ_ne ⊢; field_simp [hτ_ne]
    rw [hev.deriv_eq, hsum_d.deriv]
  rw [conjugateMomentum2_def, conservedCharge2_def, hjp_L'1, hjp_L'2_d, sub_zero, add_sub_assoc]
  congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- **Joint non-vacuity witness** verifying cyclic-coordinate reduction, conjugate-momentum
matching, and gauge elimination on the 1D oscillator `L = (x''² - x'²)/2` under
`(x_tr, t_tr) = (cos u + q'_0, u + q'_0)` and `L_g = x''²/2 + x x'` with `F = -x²/2`, `G' = x`,
`y(t) = t³`. -/
theorem cyclicCoords_nonvacuity_witness :
    let L : (Fin 3 → Fin 1 → ℝ) → ℝ → ℝ := fun J _ ↦ (J 2 0 ^ 2 - J 1 0 ^ 2) / 2
    let x_tr : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun q' u _ ↦ Real.cos u + q' 0
    let t_tr : (Fin 1 → ℝ) → ℝ → ℝ := fun q' u ↦ u + q' 0
    let x' : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let x : ℝ → Fin 1 → ℝ := curve1D Real.cos
    let η : (Fin 1 → ℝ) → ℝ → Fin 1 → ℝ := fun _ _ _ ↦ 1
    let ζ : (Fin 1 → ℝ) → ℝ → ℝ := fun _ _ ↦ 1
    let L' := transformedLagrangian2 L x_tr t_tr
    let L_g : (Fin 3 → Fin 1 → ℝ) → ℝ → ℝ := fun J _ ↦ J 2 0 ^ 2 / 2 + J 0 0 * J 1 0
    let F : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ := fun K _ ↦ -(K 0 0 ^ 2 / 2)
    let G' : (Fin 2 → Fin 1 → ℝ) → ℝ → ℝ := fun K _ ↦ K 0 0
    let y : ℝ → Fin 1 → ℝ := fun t _ ↦ t ^ 3
    IsCyclicCoord2 L' 0 ∧ IsEulerLagrange2On L Set.univ x ∧ IsEulerLagrange2On L' Set.univ x' ∧
      VariationalSymmetryCond2 L η ζ (fun _ _ ↦ 0) Set.univ x ∧
      (∀ u : ℝ, conjugateMomentum2 L' x' u 0 = -(1 / 2) ∧
        conservedCharge2 L η ζ (fun _ _ ↦ 0) x u = -(1 / 2)) ∧
      IsCyclicCoord2 (gaugeShiftLagrangian2 L_g F) 0 ∧ IsEulerLagrange2On L_g Set.univ y ∧
      ∀ t : ℝ, conjugateMomentum2 L_g y t 0 - G' (jetTrunc 2 (jetVec 2 y t)) t = -6 ∧
        conjugateMomentum2 (gaugeShiftLagrangian2 L_g F) y t 0 = -6 := by
  intro L x_tr t_tr x' x η ζ L' L_g F G' y
  have hτ_eq (q' v' u) : coordTimeDeriv t_tr q' v' u = 1 + v' 0 := by
    rw [coordTimeDeriv_def, Fin.sum_univ_one, spacePartial_def]; simp [t_tr]
  have hsp_x (q' u) : spacePartial (fun q r ↦ x_tr q r 0) 0 q' u = 1 := by
    rw [spacePartial_def]; simp [x_tr]
  have hdx_eq (q' v' u) : coordSpaceDeriv x_tr q' v' u 0 = -Real.sin u + v' 0 := by
    rw [coordSpaceDeriv_def, Fin.sum_univ_one, hsp_x, one_mul]
    exact congrArg (· + v' 0) ((Real.hasDerivAt_cos u).add_const (q' 0)).deriv
  have hCyc1 : IsCyclicCoord2 L' 0 := by
    rw [isCyclicCoord2_iff]; intro J' u; rw [jetPartial_def]
    have hp12 (v) : patchJet J' 0 0 v 1 = J' 1 ∧ patchJet J' 0 0 v 2 = J' 2 :=
      ⟨funext fun i ↦ by fin_cases i; simp, funext fun i ↦ by fin_cases i; simp⟩
    have hVfun : (fun K r ↦ coordVel1 x_tr t_tr K r 0) =
        fun K r ↦ (-Real.sin r + K 1 0) / (1 + K 1 0) :=
      funext fun K ↦ funext fun r ↦ by rw [coordVel1_apply, hdx_eq, hτ_eq]
    have hconst : (fun v ↦ L' (patchJet J' 0 0 v) u) = fun _ ↦
        (((totalDeriv1 (fun K r ↦ (-Real.sin r + K 1 0) / (1 + K 1 0)) J' u /
          (1 + J' 1 0)) ^ 2 - ((-Real.sin u + J' 1 0) / (1 + J' 1 0)) ^ 2) / 2) *
          (1 + J' 1 0) := funext fun v ↦ by
      have hVeq : totalDeriv1 (fun K r ↦ coordVel1 x_tr t_tr K r 0) (patchJet J' 0 0 v) u =
          totalDeriv1 (fun K r ↦ (-Real.sin r + K 1 0) / (1 + K 1 0)) J' u := by
        rw [hVfun, totalDeriv1_def, totalDeriv1_def, Fin.sum_univ_one, Fin.sum_univ_one,
          Fin.sum_univ_one, Fin.sum_univ_one, (hp12 v).1, (hp12 v).2]
        simp [timePartial_def, jetPartial_def, patchJet_apply]
      dsimp only [L', L]; rw [transformedLagrangian2_def, coordJet2_two, coordJet2_one,
        coordAcc_apply, hVeq]
      simp [coordVel1_apply, jetTrunc_zero, jetTrunc_one, hdx_eq, hτ_eq, (hp12 v).1]
    rw [hconst, deriv_const]
  have hCyc1' : ∀ J' t', jetPartial L' 0 0 J' t' = 0 := (isCyclicCoord2_iff L' 0).mp hCyc1
  have hx_cd : ContDiff ℝ ⊤ x := by
    rw [show x = curve1D Real.cos from rfl, curve1D_def]
    exact contDiff_pi.2 fun _ ↦ Real.contDiff_cos
  have hcos : (fun s ↦ x s 0) = Real.cos := funext fun s ↦ curve1D_apply Real.cos s 0
  have hd_cos (t : ℝ) : deriv Real.cos t = -Real.sin t := by simp
  have hd2_cos (t : ℝ) : iteratedDeriv 2 Real.cos t = -Real.cos t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv Real.cos = fun s ↦ -Real.sin s from
      funext hd_cos]; simp
  have hL0 (J t) : jetPartial L 0 0 J t = 0 := by rw [jetPartial_def]; simp [L]
  have hL1 (J t) : jetPartial L 1 0 J t = -J 1 0 := by
    rw [jetPartial_def, show (fun v ↦ L (patchJet J 1 0 v) t) = fun v ↦ (J 2 0 ^ 2 - v ^ 2) / 2
      from funext fun v ↦ by simp [L]]
    exact ((((hasDerivAt_const _ (J 2 0 ^ 2)).sub (hasDerivAt_pow 2 (J 1 0))).div_const
      2).congr_deriv (by simp; ring)).deriv
  have hL2 (J t) : jetPartial L 2 0 J t = J 2 0 := by
    rw [jetPartial_def, show (fun v ↦ L (patchJet J 2 0 v) t) = fun v ↦ (v ^ 2 - J 1 0 ^ 2) / 2
      from funext fun v ↦ by simp [L]]
    exact ((((hasDerivAt_pow 2 (J 2 0)).sub_const _).div_const 2).congr_deriv (by simp)).deriv
  have hEL : IsEulerLagrange2On L Set.univ x := by
    rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
    refine ⟨fun t _ ↦ hx_cd.contDiffAt.of_le le_top, fun t _ i ↦ ?_⟩
    fin_cases i; dsimp; rw [← eulerLagrange2_eq_high, eulerLagrange2_def, hL0,
      show deriv (fun s ↦ jetPartial L 1 0 (jetVec 2 x s) s) t = Real.cos t from by
        rw [show (fun s ↦ jetPartial L 1 0 (jetVec 2 x s) s) = Real.sin from funext fun s ↦ by
          simp [hL1, jetVec_apply, iteratedDeriv_one, hcos, hd_cos]]; simp,
      show iteratedDeriv 2 (fun s ↦ jetPartial L 2 0 (jetVec 2 x s) s) t = Real.cos t from by
        rw [show (fun s ↦ jetPartial L 2 0 (jetVec 2 x s) s) = fun s ↦ -Real.cos s from
          funext fun s ↦ by simp [hL2, jetVec_apply, hcos, hd2_cos], iteratedDeriv_fun_neg,
          hd2_cos]; ring]; ring
  have hL_cd : ContDiff ℝ ⊤ (Function.uncurry L) :=
    (((contDiff_jetProj_coord 3 1 2 0).pow 2).sub
      ((contDiff_jetProj_coord 3 1 1 0).pow 2)).div_const 2
  have hx_tr_cd : ContDiff ℝ ⊤ (Function.uncurry x_tr) := contDiff_pi.2 fun _ ↦
    (Real.contDiff_cos.comp contDiff_snd).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_fst)
  have ht_tr_cd : ContDiff ℝ ⊤ (Function.uncurry t_tr) := contDiff_snd.add
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).contDiff.comp contDiff_fst)
  have hQ (u : ℝ) : conservedCharge2 L η ζ (fun _ _ ↦ 0) x u = -(1 / 2) := by
    rw [conservedCharge2_def, Fin.sum_univ_one]
    have hevo : (fun s ↦ evoChar η ζ x s 0) = fun s ↦ 1 + Real.sin s := funext fun s ↦ by
      simp [evoChar_def, η, ζ, hcos, hd_cos]
    have hP2 : (fun s ↦ jetPartial L 2 0 (jetVec 2 x s) s) = fun s ↦ -Real.cos s :=
      funext fun s ↦ by simp [hL2, jetVec_apply, hcos, hd2_cos]
    rw [show ζ (x u) u = 1 from rfl, one_mul,
      show L (jetVec 2 x u) u = (Real.cos u ^ 2 - Real.sin u ^ 2) / 2 from by
        simp [L, jetVec_apply, iteratedDeriv_one, hcos, hd_cos, hd2_cos],
      show jetPartial L 1 0 (jetVec 2 x u) u = Real.sin u from by
        simp [hL1, jetVec_apply, iteratedDeriv_one, hcos, hd_cos],
      show deriv (fun s ↦ evoChar η ζ x s 0) u = Real.cos u from by
        rw [hevo]; exact ((hasDerivAt_const u (1 : ℝ)).add (Real.hasDerivAt_sin u)).deriv.trans
          (zero_add _),
      show deriv (fun s ↦ jetPartial L 2 0 (jetVec 2 x s) s) u = Real.sin u from by
        rw [hP2]; simp, congrFun hP2 u, congrFun hevo u]
    linear_combination -(Real.sin_sq_add_cos_sq u) / 2
  have hζ_sp (r) : spacePartial t_tr 0 (x' r) r = 1 := by rw [spacePartial_def]; simp [t_tr]
  have hcomp0 (u : ℝ) : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r :=
    Eventually.of_forall fun r ↦ by ext i; simp [x, curve1D_apply, x_tr, t_tr, x']
  have hη0 (u : ℝ) : ∀ᶠ r in 𝓝 u, η (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      fun i ↦ spacePartial (fun q s ↦ x_tr q s i) 0 (x' r) r :=
    Eventually.of_forall fun r ↦ by ext i; fin_cases i; simp [η, hsp_x]
  have hζ0 (u : ℝ) : ∀ᶠ r in 𝓝 u, ζ (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      spacePartial t_tr 0 (x' r) r := Eventually.of_forall fun r ↦ by simp [ζ, hζ_sp r]
  have hp' (u : ℝ) : conjugateMomentum2 L' x' u 0 = -(1 / 2) := by
    have h1 := conjugateMomentum2_transformed_eq_conservedCharge2 (L := L) (x_tr := x_tr)
      (t_tr := t_tr) (η := η) (ζ := ζ) (x' := x') (x := x) (u := u) 0
      (hx_tr_cd.contDiffAt.of_le le_top) (ht_tr_cd.contDiffAt.of_le le_top)
      (contDiff_const.contDiffAt.of_le le_top) (by simp [hτ_eq, x']) (hcomp0 u)
      (hL_cd.contDiffAt.of_le le_top) (hη0 u) (hζ0 u)
    rw [show t_tr (x' u) u = u by simp [t_tr, x']] at h1; exact h1.trans (hQ u)
  have hEL' : IsEulerLagrange2On L' Set.univ x' := by
    rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
    refine ⟨fun t _ ↦ contDiff_const.contDiffAt.of_le le_top, fun u _ i ↦ ?_⟩
    fin_cases i; dsimp; rw [← eulerLagrange2_eq_high]
    have hL'_cd : ContDiffAt ℝ 3 (Function.uncurry L') (jetVec 2 x' u, u) := by
      rw [show Function.uncurry L' = fun p : (Fin 3 → Fin 1 → ℝ) × ℝ ↦
          L (coordJet2 x_tr t_tr p.1 p.2) (t_tr (p.1 0) p.2) *
            coordTimeDeriv t_tr (p.1 0) (p.1 1) p.2 from
        funext fun p ↦ transformedLagrangian2_def L x_tr t_tr p.1 p.2]
      exact ((hL_cd.contDiffAt.of_le le_top).comp (jetVec 2 x' u, u)
        ((contDiffAt_coordJet2 (m := 3) (J' := jetVec 2 x' u) (u := u)
          (by rw [jetVec_zero]; exact hx_tr_cd.contDiffAt.of_le le_top)
          (by rw [jetVec_zero]; exact ht_tr_cd.contDiffAt.of_le le_top)
          (by rw [jetVec_zero, jetVec_one (contDiff_const.contDiffAt.differentiableAt
              one_ne_zero)]; simp [hτ_eq, x'])).prodMk
          ((ht_tr_cd.comp ((contDiff_jetProj 3 1 0).prodMk contDiff_snd)).contDiffAt.of_le
            le_top))).mul
        (contDiffAt_coordTimeDeriv3 (m := 3) (J' := jetVec 2 x' u) (u := u)
          (by rw [jetVec_zero]; exact ht_tr_cd.contDiffAt.of_le le_top))
    have hsub := (hasDerivAt_conjugateMomentum2 hL'_cd (contDiff_const.contDiffAt.of_le le_top) 0
      ).unique (by rw [show (fun s ↦ conjugateMomentum2 L' x' s 0) = fun _ ↦ -(1 / 2 : ℝ) from
        funext hp']; exact hasDerivAt_const u _)
    rw [hCyc1' _ u, zero_sub, neg_eq_zero] at hsub; exact hsub
  have hSym : VariationalSymmetryCond2 L η ζ (fun _ _ ↦ 0) Set.univ x :=
    variationalSymmetryCond2_of_transformed (I' := Set.univ) (x' := x') 0
      (fun t _ ↦ ⟨t, trivial, by simp [t_tr, x']⟩)
      (fun _ _ ↦ hx_tr_cd.contDiffAt.of_le le_top) (fun _ _ ↦ ht_tr_cd.contDiffAt.of_le le_top)
      (fun _ _ ↦ contDiff_const.contDiffAt.of_le le_top) (fun _ _ ↦ by simp [hτ_eq, x'])
      (fun u _ ↦ hcomp0 u) (fun _ _ ↦ hL_cd.contDiffAt.of_le le_top) (fun u _ ↦ hη0 u)
      (fun u _ ↦ hζ0 u) (fun _ _ ↦ contDiff_const.contDiffAt.of_le le_top)
      (fun u _ ↦ by rw [hCyc1' _ u]; simp)
  have hLg_cd : ContDiff ℝ ⊤ (Function.uncurry L_g) :=
    (((contDiff_jetProj_coord 3 1 2 0).pow 2).div_const 2).add
      ((contDiff_jetProj_coord 3 1 0 0).mul (contDiff_jetProj_coord 3 1 1 0))
  have hF_cd : ContDiff ℝ ⊤ (Function.uncurry F) :=
    (((contDiff_jetProj_coord 2 1 0 0).pow 2).div_const 2).neg
  have hF0 (K t) : jetPartial F 0 0 K t = -K 0 0 := by
    rw [jetPartial_def, show (fun v ↦ F (patchJet K 0 0 v) t) = fun v ↦ -(v ^ 2 / 2) from
      funext fun v ↦ by simp [F]]
    exact (((hasDerivAt_pow 2 (K 0 0)).div_const 2).neg.congr_deriv (by simp)).deriv
  have hLg0 (J t) : jetPartial L_g 0 0 J t = J 1 0 := by
    rw [jetPartial_def, show (fun v ↦ L_g (patchJet J 0 0 v) t) = fun v ↦ J 2 0 ^ 2 / 2 +
      v * J 1 0 from funext fun v ↦ by simp [L_g]]
    exact (((hasDerivAt_const _ _).add ((hasDerivAt_id _).mul_const _)).congr_deriv
      (by ring)).deriv
  have hLg1 (J t) : jetPartial L_g 1 0 J t = J 0 0 := by
    rw [jetPartial_def, show (fun v ↦ L_g (patchJet J 1 0 v) t) = fun v ↦ J 2 0 ^ 2 / 2 +
      J 0 0 * v from funext fun v ↦ by simp [L_g]]
    exact (((hasDerivAt_const _ _).add ((hasDerivAt_id _).const_mul _)).congr_deriv
      (by ring)).deriv
  have hLg2 (J t) : jetPartial L_g 2 0 J t = J 2 0 := by
    rw [jetPartial_def, show (fun v ↦ L_g (patchJet J 2 0 v) t) = fun v ↦ v ^ 2 / 2 +
      J 0 0 * J 1 0 from funext fun v ↦ by simp [L_g]]
    exact ((((hasDerivAt_pow 2 (J 2 0)).div_const 2).add_const _).congr_deriv (by simp)).deriv
  have hG't (J t) : totalDeriv1 G' J t = J 1 0 := by
    rw [totalDeriv1_def, Fin.sum_univ_one, Fin.sum_univ_one, timePartial_def, jetPartial_def,
      jetPartial_def]; simp [G']
  have hCyc_g := isCyclicCoord2_gaugeShiftLagrangian2 (L' := L_g) (F := F) (G' := G') 0
    (fun _ _ ↦ hLg_cd.contDiffAt.of_le le_top) (fun _ _ ↦ hF_cd.contDiffAt.of_le le_top)
    (fun K t ↦ by rw [hF0]; ring) (fun J t ↦ by rw [hLg0, hG't])
  have hy_cd : ContDiff ℝ ⊤ y := contDiff_pi.2 fun _ ↦ contDiff_id.pow 3
  have hy1 (t) : deriv (fun s ↦ y s 0) t = 3 * t ^ 2 := by simp [y, (hasDerivAt_pow 3 t).deriv]
  have hy2 (t : ℝ) : iteratedDeriv 2 (fun s ↦ y s 0) t = 6 * t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv (fun s ↦ y s 0) = fun s ↦ 3 * s ^ 2 from
      funext hy1]; exact (((hasDerivAt_pow 2 t).const_mul 3).congr_deriv (by simp; ring)).deriv
  have hEL_g : IsEulerLagrange2On L_g Set.univ y := by
    rw [isEulerLagrange2On_iff_high, isEulerLagrangeOn_iff]
    refine ⟨fun t _ ↦ hy_cd.contDiffAt.of_le le_top, fun t _ i ↦ ?_⟩
    fin_cases i; dsimp; rw [← eulerLagrange2_eq_high, eulerLagrange2_def, hLg0,
      show deriv (fun s ↦ jetPartial L_g 1 0 (jetVec 2 y s) s) t = 3 * t ^ 2 from by
        rw [show (fun s ↦ jetPartial L_g 1 0 (jetVec 2 y s) s) = fun s ↦ s ^ 3 from funext fun s ↦
          by simp [hLg1, jetVec_apply, y]]; simp [(hasDerivAt_pow 3 t).deriv],
      show iteratedDeriv 2 (fun s ↦ jetPartial L_g 2 0 (jetVec 2 y s) s) t = 0 from by
        rw [show (fun s ↦ jetPartial L_g 2 0 (jetVec 2 y s) s) = fun s ↦ 6 * s from funext fun s ↦
          by simp [hLg2, jetVec_apply, hy2], iteratedDeriv_succ, iteratedDeriv_one,
          show deriv (fun s : ℝ ↦ 6 * s) = fun _ ↦ (6 : ℝ) from funext fun _ ↦ by simp]; simp]
    simp [jetVec_apply, iteratedDeriv_one, hy1]
  refine ⟨hCyc1, hEL, hEL', hSym, fun u ↦ ⟨hp' u, hQ u⟩, hCyc_g, hEL_g, fun t ↦ ?_⟩
  have hp_g : conjugateMomentum2 L_g y t 0 = t ^ 3 - 6 := by
    rw [conjugateMomentum2_def, hLg1, jetVec_apply, Fin.val_zero, iteratedDeriv_zero,
      show (fun s ↦ jetPartial L_g 2 0 (jetVec 2 y s) s) = fun s ↦ 6 * s from funext fun s ↦
        by simp [hLg2, jetVec_apply, hy2], show deriv (fun s : ℝ ↦ 6 * s) t = 6 from by simp]
  have hcg := conjugateMomentum2_gaugeShiftLagrangian2 (hLg_cd.contDiffAt.of_le le_top)
    (hF_cd.contDiffAt.of_le le_top) (hy_cd.contDiffAt.of_le le_top) 0 (t' := t)
  rw [hp_g, hF0, jetTrunc_zero, jetVec_zero] at hcg
  rw [hp_g, show G' (jetTrunc 2 (jetVec 2 y t)) t = t ^ 3 from by simp [G', y]]
  exact ⟨by ring, hcg.trans (by dsimp [y]; ring)⟩
end Papers.arxiv_2112_13440
