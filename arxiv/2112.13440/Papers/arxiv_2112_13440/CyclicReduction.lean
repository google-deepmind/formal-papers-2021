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

public import Papers.arxiv_2112_13440.ExtendedTransform

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Cyclic-Coordinate Reduction to Variational Symmetries

Reduction of the transformed-coordinate partial derivative `∂L'/∂x'_k` along an extended point
transformation to the second-order variational symmetry operator `variationalSymmetryLHS2`,
cyclicity equivalence, and conservation of the Rund–Trautman charge under extended gauge
invariance.

## Main declarations

* `Papers.arxiv_2112_13440.contDiffAt_eta_zeta_local`,
  `Papers.arxiv_2112_13440.jetPartial_transformed_eq_coordChain`,
  `Papers.arxiv_2112_13440.jetPartial_transformed_eq_dt_mul_variationalSymmetryLHS2`,
  `Papers.arxiv_2112_13440.jetPartial_transformed_eq_zero_iff`,
  `Papers.arxiv_2112_13440.variationalSymmetryCond2_of_transformed`,
  `Papers.arxiv_2112_13440.conservedCharge2_const_of_transformed`.

## Source correspondence

Read against `varsym.tex` (`arXiv:2112.13440v2`,
`varsym.tex:220-241`): variational symmetry reduction of cyclic coordinates and gauge-invariant
conserved quantities, eqs. `(222)`, `(226)`, `(229)`, `(233)`, `(237)-(241)`.

## Formalization Notes

None in the variational symmetry reduction steps of Section 3.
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

private lemma hdComp {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' (f x)) : HasDerivAt (fun s ↦ g (f s)) (g' * f') x := hg.comp x hf

private lemma cdPiSingle {n : ℕ} (k : Fin n) :
    ContDiff ℝ ⊤ (fun s : ℝ ↦ (Pi.single k s : Fin n → ℝ)) :=
  contDiff_pi.2 fun i ↦ by
    by_cases h : i = k
    · subst h; simp only [Pi.single_eq_same]; exact contDiff_id
    · simp [h, contDiff_const]

private lemma update_add_eq {n : ℕ} (q : Fin n → ℝ) (k : Fin n) (s : ℝ) :
    Function.update q k (q k + s) = q + Pi.single k s := by
  ext i; by_cases h : i = k <;> simp [h, add_comm]

/-- Coordinate chain expansion for `∂L'/∂x'_k` via `coordShiftT` and `reparamIteratedDeriv`. -/
theorem jetPartial_transformed_eq_coordChain {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {x' x : ℝ → Fin n → ℝ} {u : ℝ} (k : Fin n)
    (hx_tr : ContDiffAt ℝ 3 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 3 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 3 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r)
    (hL : ContDiffAt ℝ 1 (Function.uncurry L) (jetVec 2 x (t_tr (x' u) u), t_tr (x' u) u)) :
    jetPartial (transformedLagrangian2 L x_tr t_tr) 0 k (jetVec 2 x' u) u =
      L (jetVec 2 x (t_tr (x' u) u)) (t_tr (x' u) u) *
          partialFst (partialSnd (Function.uncurry (coordShiftT t_tr x' k))) (0, u) +
        deriv (fun r ↦ t_tr (x' r) r) u *
          ((∑ i : Fin n,
            (jetPartial L 0 i (jetVec 2 x (t_tr (x' u) u)) (t_tr (x' u) u) *
              partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv 0
                (coordShiftX x_tr x' k) (coordShiftT t_tr x' k) p.1 p.2 i) (0, u) +
            jetPartial L 1 i (jetVec 2 x (t_tr (x' u) u)) (t_tr (x' u) u) *
              partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv 1
                (coordShiftX x_tr x' k) (coordShiftT t_tr x' k) p.1 p.2 i) (0, u) +
            jetPartial L 2 i (jetVec 2 x (t_tr (x' u) u)) (t_tr (x' u) u) *
              partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv 2
                (coordShiftX x_tr x' k) (coordShiftT t_tr x' k) p.1 p.2 i) (0, u))) +
          timePartial L (jetVec 2 x (t_tr (x' u) u)) (t_tr (x' u) u) *
            partialFst (Function.uncurry (coordShiftT t_tr x' k)) (0, u)) := by
  let J' := jetVec 2 x' u; let X := coordShiftX x_tr x' k; let T := coordShiftT t_tr x' k
  let t₀ := t_tr (x' u) u
  have hx_cd : ContDiffAt ℝ 2 x t₀ := by
    exact_mod_cast contDiffAt_of_reparam (m := 2) (by norm_num) (hx_tr.of_le (by norm_num))
      (ht_tr.of_le (by norm_num)) (hx'.of_le (by norm_num)) hτ hcomp
  have hjet_eq := coordJet2_jetVec (hx_tr.of_le (by norm_num)) (ht_tr.of_le (by norm_num)) hx' hτ
    hx_cd hcomp
  have hbridge := coordJet2_patch_eq_reparam (k := k) (hx_tr.of_le (by norm_num))
    (ht_tr.of_le (by norm_num)) hx' hτ
  have hline : ContDiff ℝ ⊤ (fun s : ℝ ↦ (patchJet J' 0 k (x' u k + s), u)) :=
    (contDiff_pi.2 fun m ↦ contDiff_pi.2 fun i ↦ by
      simp only [patchJet_apply]; split_ifs <;> [exact contDiff_const.add contDiff_id;
        exact contDiff_const]).prodMk contDiff_const
  have hp0 : patchJet J' 0 k (x' u k + 0) = J' := by
    rw [add_zero, show x' u k = J' 0 k from (congrFun (jetVec_zero x' u) k).symm, patchJet_self]
  have hcj2 : ContDiffAt ℝ 1 (Function.uncurry (coordJet2 x_tr t_tr)) (J', u) := by
    exact_mod_cast contDiffAt_coordJet2 (m := 1) (J' := J') (u := u)
      (by dsimp [J']; rw [jetVec_zero]; exact_mod_cast hx_tr)
      (by dsimp [J']; rw [jetVec_zero]; exact_mod_cast ht_tr)
      (by dsimp [J']; rw [jetVec_zero, jetVec_one (hx'.differentiableAt (by norm_num))]; exact hτ)
  have hJ_cd : ContDiffAt ℝ 1 (fun s ↦ coordJet2 x_tr t_tr (patchJet J' 0 k (x' u k + s)) u) 0 :=
    (show ContDiffAt ℝ 1 (Function.uncurry (coordJet2 x_tr t_tr))
      (patchJet J' 0 k (x' u k + 0), u) from by rw [hp0]; exact hcj2).comp 0
      ((hline.contDiffAt (x := 0)).of_le le_top)
  have hrep_d : HasDerivAt (fun s (m : Fin 3) ↦ reparamIteratedDeriv (m : ℕ) X T s u)
      (fun m i ↦ partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv (m : ℕ) X T p.1 p.2 i) (0, u))
      0 := by
    have hd := (hJ_cd.differentiableAt one_ne_zero).hasDerivAt.congr_of_eventuallyEq
      (hbridge.mono fun s hs ↦ funext fun m ↦ (hs.1 m).symm)
    refine hasDerivAt_pi.2 fun m ↦ hasDerivAt_pi.2 fun i ↦ ?_
    have hdi := hasDerivAt_pi.1 (hasDerivAt_pi.1 hd m) i
    rw [partialFst_def]; exact hdi.deriv ▸ hdi
  have hT_d : HasDerivAt (fun s ↦ T s u) (partialFst (Function.uncurry T) (0, u)) 0 := by
    have hTeq : (fun s ↦ T s u) = fun s ↦ t_tr (patchJet J' 0 k (x' u k + s) 0) u :=
      funext fun s ↦ by
        simp only [T, coordShiftT_apply, J']; congr 1; ext j
        by_cases h : j = k <;> simp [patchJet_apply, h]
    have ht_at : ContDiffAt ℝ 1 (Function.uncurry t_tr) (patchJet J' 0 k (x' u k + 0) 0, u) := by
      rw [hp0]; dsimp [J']; rw [jetVec_zero]; exact ht_tr.of_le (by norm_num)
    have hd := ((ht_at.comp (f := fun s ↦ (patchJet J' 0 k (x' u k + s) 0, u)) 0
      ((((contDiff_jetProj 3 n 0).comp hline).prodMk contDiff_const).contDiffAt.of_le le_top)
      ).differentiableAt one_ne_zero).hasDerivAt
    rw [partialFst_def]
    simpa only [Function.comp_def, Function.uncurry_apply_pair, ← hTeq] using hd
  have hSnd_d : HasDerivAt (fun s ↦ partialSnd (Function.uncurry T) (s, u))
      (partialFst (partialSnd (Function.uncurry T)) (0, u)) 0 := by
    have hctd_at : ContDiffAt ℝ 1
        (fun p : (Fin 3 → Fin n → ℝ) × ℝ ↦ coordTimeDeriv t_tr (p.1 0) (p.1 1) p.2)
        (patchJet J' 0 k (x' u k + 0), u) := by
      rw [hp0]; exact contDiffAt_coordTimeDeriv3 (J' := jetVec 2 x' u) (u := u)
        (by rw [jetVec_zero]; exact ht_tr.of_le (by norm_num))
    have hd := ((hctd_at.comp (f := fun s ↦ (patchJet J' 0 k (x' u k + s), u)) 0
      ((hline.contDiffAt (x := 0)).of_le le_top)).differentiableAt
      one_ne_zero).hasDerivAt.congr_of_eventuallyEq (hbridge.mono fun s hs ↦ hs.2.symm)
    rw [partialFst_def]; exact hd.deriv ▸ hd
  have hrep0 : (fun (m : Fin 3) ↦ reparamIteratedDeriv (m : ℕ) X T 0 u) = jetVec 2 x t₀ := by
    ext m i; have h := ((mem_of_mem_nhds hbridge).1 m).symm
    rw [add_zero, ← congrFun (jetVec_zero (N := 2) x' u) k, patchJet_self] at h
    exact congrFun (h.trans (congrFun hjet_eq m)) i
  have hT0 : T 0 u = t₀ := by simp [T, coordShiftT_apply, t₀]
  have hSnd0 : partialSnd (Function.uncurry T) (0, u) = deriv (fun r ↦ t_tr (x' r) r) u := by
    have hb := (mem_of_mem_nhds hbridge).2.symm; rw [hp0] at hb
    have hdt := (hasDerivAt_time_coord (ht_tr.of_le (by norm_num))
      (hx'.of_le (by norm_num))).deriv
    simpa [J', jetVec_zero, jetVec_one (hx'.differentiableAt (by norm_num)), hdt] using hb
  have hLHS : jetPartial (transformedLagrangian2 L x_tr t_tr) 0 k J' u =
      deriv (fun s ↦ L (fun m ↦ reparamIteratedDeriv (m : ℕ) X T s u) (T s u) *
        partialSnd (Function.uncurry T) (s, u)) 0 := by
    rw [jetPartial_def, show J' 0 k = x' u k from congrFun (jetVec_zero x' u) k,
      ← add_zero (x' u k),
      ← deriv_comp_const_add (fun v ↦ transformedLagrangian2 L x_tr t_tr (patchJet J' 0 k v) u)
        (x' u k) 0]
    refine Filter.EventuallyEq.deriv_eq (hbridge.mono fun s hs ↦ ?_)
    dsimp only; rw [transformedLagrangian2_def, ← hs.2,
      show coordJet2 x_tr t_tr (patchJet J' 0 k (x' u k + s)) u =
        fun m : Fin 3 ↦ reparamIteratedDeriv (m : ℕ) X T s u from funext fun m ↦ hs.1 m,
      show t_tr (patchJet J' 0 k (x' u k + s) 0) u = T s u from by
        simp only [T, coordShiftT_apply, J']; congr 1; ext j
        by_cases h : j = k <;> simp [patchJet_apply, h]]
  have hL' : ContDiffAt ℝ 1 (Function.uncurry L)
      ((fun m : Fin 3 ↦ reparamIteratedDeriv (m : ℕ) X T 0 u), T 0 u) := by rwa [hrep0, hT0]
  rw [hLHS, (hasDerivAt_lagrangian_mul hrep_d hT_d hSnd_d hL').deriv, hrep0, hT0, hSnd0]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]; ring

private lemma reparam_comp_snd_step {n k : ℕ} {X1 X : ℝ → ℝ → Fin n → ℝ}
    {T1 T : ℝ → ℝ → ℝ} {t_fn : ℝ → ℝ} {Omega1 : Set (ℝ × ℝ)} (hOm : IsOpen Omega1)
    (hT1 : ContDiffOn ℝ 1 (Function.uncurry T1) Omega1)
    (hY1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ reparamIteratedDeriv k X1 T1 p.1 p.2) Omega1)
    {u : ℝ} (ht_d : ∀ᶠ r in 𝓝 u, DifferentiableAt ℝ t_fn r ∧ deriv t_fn r ≠ 0)
    (hmem : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u), (p.1, t_fn p.2) ∈ Omega1)
    (hTeq : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u), T1 p.1 (t_fn p.2) = T p.1 p.2)
    (hYeq : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u),
      reparamIteratedDeriv k X1 T1 p.1 (t_fn p.2) = reparamIteratedDeriv k X T p.1 p.2) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u),
      reparamIteratedDeriv (k + 1) X1 T1 p.1 (t_fn p.2) =
        reparamIteratedDeriv (k + 1) X T p.1 p.2 := by
  filter_upwards [continuousAt_snd.eventually ht_d, hmem,
    hTeq.eventually_nhds, hYeq.eventually_nhds] with p ⟨htd, htn⟩ hpOm hTp hYp
  have hT_sl : (fun r' ↦ T1 p.1 (t_fn r')) =ᶠ[𝓝 p.2] fun r' ↦ T p.1 r' :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hTp
  have hY_sl : (fun r' ↦ reparamIteratedDeriv k X1 T1 p.1 (t_fn r')) =ᶠ[𝓝 p.2]
      fun r' ↦ reparamIteratedDeriv k X T p.1 r' :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually hYp
  have hdT1 := (hT1.differentiableAt_snd hOm le_rfl hpOm).hasDerivAt
  have hdY1 := (hY1.differentiableAt_snd hOm le_rfl hpOm).hasDerivAt
  rw [reparamIteratedDeriv_succ, reparamIteratedDeriv_succ,
    show deriv (fun r' ↦ T p.1 r') p.2 =
      partialSnd (Function.uncurry T1) (p.1, t_fn p.2) * deriv t_fn p.2 from by
      rw [← hT_sl.deriv_eq, partialSnd_def]; exact (hdT1.comp p.2 htd.hasDerivAt).deriv,
    show deriv (fun r' ↦ reparamIteratedDeriv k X T p.1 r') p.2 =
      deriv t_fn p.2 • deriv (fun t' ↦ reparamIteratedDeriv k X1 T1 p.1 t') (t_fn p.2) from by
      rw [← hY_sl.deriv_eq]; exact (hdY1.scomp p.2 htd.hasDerivAt).deriv,
    show deriv (fun u ↦ T1 p.1 u) (t_fn p.2) =
      partialSnd (Function.uncurry T1) (p.1, t_fn p.2) from
      (partialSnd_def (Function.uncurry T1) (p.1, t_fn p.2)).symm,
    mul_inv_rev, smul_smul, mul_right_comm, inv_mul_cancel₀ htn, one_mul]

/-- Local `C^2` regularity of the induced time-dependent generators `(q, t) ↦ η (x t) t` and
`(q, t) ↦ ζ (x t) t` via local time inversion. -/
theorem contDiffAt_eta_zeta_local {n : ℕ} {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {t_tr : (Fin n → ℝ) → ℝ → ℝ} {η : (Fin n → ℝ) → ℝ → Fin n → ℝ}
    {ζ : (Fin n → ℝ) → ℝ → ℝ} {x' x : ℝ → Fin n → ℝ} {u : ℝ} (k : Fin n)
    (hx_tr : ContDiffAt ℝ 3 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 3 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 3 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hη : ∀ᶠ r in 𝓝 u, η (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      fun i ↦ spacePartial (fun q s ↦ x_tr q s i) k (x' r) r)
    (hζ : ∀ᶠ r in 𝓝 u, ζ (x (t_tr (x' r) r)) (t_tr (x' r) r) = spacePartial t_tr k (x' r) r) :
    let t₀ := t_tr (x' u) u
    ContDiffAt ℝ 2 (Function.uncurry fun (_ : Fin n → ℝ) t ↦ η (x t) t) (x t₀, t₀) ∧
      ContDiffAt ℝ 2 (Function.uncurry fun (_ : Fin n → ℝ) t ↦ ζ (x t) t) (x t₀, t₀) := by
  intro t₀
  obtain ⟨σ, hσu, hσ_cd, _, hright⟩ :=
    exists_local_time_inverse (m := 3) (by norm_num) ht_tr hx' hτ
  have harg : ContDiffAt ℝ 2 (fun p : (Fin n → ℝ) × ℝ ↦ (x' (σ p.2), σ p.2)) (x t₀, t₀) :=
    (((hσu ▸ (hx'.of_le (by norm_num))).comp t₀ (hσ_cd.of_le (by norm_num))).comp (x t₀, t₀)
      (contDiffAt_snd (E := Fin n → ℝ) (F := ℝ))).prodMk
      ((hσ_cd.of_le (by norm_num)).comp (x t₀, t₀) (contDiffAt_snd (E := Fin n → ℝ) (F := ℝ)))
  refine ⟨(contDiffAt_pi.2 fun i ↦ (show ContDiffAt ℝ 2 (Function.uncurry
      (spacePartial (fun q s ↦ x_tr q s i) k)) (x' (σ t₀), σ t₀) from by
        rw [hσu]; exact contDiffAt_spacePartial (m := 2) (cdProj hx_tr i) k).comp
      (x t₀, t₀) harg).congr_of_eventuallyEq (by
        filter_upwards [continuousAt_snd.eventually ((hσ_cd.continuousAt.eventually
          (by rw [hσu]; exact hη)).and hright)] with p ⟨hp1, hp2⟩
        simpa [Function.uncurry, hp2] using hp1),
    ((show ContDiffAt ℝ 2 (Function.uncurry (spacePartial t_tr k)) (x' (σ t₀), σ t₀) from by
        rw [hσu]; exact contDiffAt_spacePartial (m := 2) ht_tr k).comp (x t₀, t₀) harg
      ).congr_of_eventuallyEq (by
        filter_upwards [continuousAt_snd.eventually ((hσ_cd.continuousAt.eventually
          (by rw [hσu]; exact hζ)).and hright)] with p ⟨hp1, hp2⟩
        simpa [Function.uncurry, hp2] using hp1)⟩

/-- Second-order variational symmetry reduction:
`∂L'/∂x'_k = (dt/dt') * variationalSymmetryLHS2`. -/
theorem jetPartial_transformed_eq_dt_mul_variationalSymmetryLHS2 {n : ℕ}
    {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → Fin n → ℝ} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {x' x : ℝ → Fin n → ℝ} {u : ℝ} (k : Fin n)
    (hx_tr : ContDiffAt ℝ 4 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 4 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 4 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r)
    (hL : ContDiffAt ℝ 1 (Function.uncurry L) (jetVec 2 x (t_tr (x' u) u), t_tr (x' u) u))
    (hη : ∀ᶠ r in 𝓝 u, η (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      fun i ↦ spacePartial (fun q s ↦ x_tr q s i) k (x' r) r)
    (hζ : ∀ᶠ r in 𝓝 u, ζ (x (t_tr (x' r) r)) (t_tr (x' r) r) = spacePartial t_tr k (x' r) r) :
    jetPartial (transformedLagrangian2 L x_tr t_tr) 0 k (jetVec 2 x' u) u =
      deriv (fun r ↦ t_tr (x' r) r) u * variationalSymmetryLHS2 L η ζ x (t_tr (x' u) u) := by
  let t_fn : ℝ → ℝ := fun r ↦ t_tr (x' r) r; let t₀ := t_fn u
  let X := coordShiftX x_tr x' k; let T := coordShiftT t_tr x' k
  obtain ⟨σ, hσu, hσ_cd, hleft, hright⟩ :=
    exists_local_time_inverse (m := 4) (by norm_num) ht_tr hx' hτ
  let X1 : ℝ → ℝ → Fin n → ℝ := fun s t ↦ X s (σ t); let T1 : ℝ → ℝ → ℝ := fun s t ↦ T s (σ t)
  let eta1 : (Fin n → ℝ) → ℝ → Fin n → ℝ := fun _ t ↦ η (x t) t
  let zeta1 : (Fin n → ℝ) → ℝ → ℝ := fun _ t ↦ ζ (x t) t
  let arg : ℝ × ℝ → (Fin n → ℝ) × ℝ := fun p ↦ (x' (σ p.2) + Pi.single k p.1, σ p.2)
  have harg : ContDiffAt ℝ 4 arg (0, t₀) :=
    (((hσu ▸ hx').comp t₀ hσ_cd).comp (0, t₀) (contDiffAt_snd (E := ℝ) (F := ℝ)) |>.add
      (((cdPiSingle k).contDiffAt.of_le le_top).comp (0, t₀)
        (contDiffAt_fst (E := ℝ) (F := ℝ)))).prodMk
      (hσ_cd.comp (0, t₀) (contDiffAt_snd (E := ℝ) (F := ℝ)))
  have harg0 : arg (0, t₀) = (x' u, u) := by simp [arg, t₀, t_fn, hσu]
  have hX1_cd : ContDiffAt ℝ 4 (Function.uncurry X1) (0, t₀) := by
    rw [show Function.uncurry X1 = Function.uncurry x_tr ∘ arg from by
      funext ⟨s, t⟩; simp [X1, X, arg, update_add_eq]]
    exact (harg0 ▸ hx_tr).comp (0, t₀) harg
  have hT1_cd : ContDiffAt ℝ 4 (Function.uncurry T1) (0, t₀) := by
    rw [show Function.uncurry T1 = Function.uncurry t_tr ∘ arg from by
      funext ⟨s, t⟩; simp [T1, T, arg, update_add_eq]]
    exact (harg0 ▸ ht_tr).comp (0, t₀) harg
  have hT10_ev : ∀ᶠ t in 𝓝 t₀, T1 0 t = t := hright.mono fun t ht ↦ by
    simpa [T1, T, coordShiftT_apply] using ht
  have hT1_snd0 : partialSnd (Function.uncurry T1) (0, t₀) = 1 := by
    rw [partialSnd_def]; change deriv (fun t ↦ T1 0 t) t₀ = 1
    rw [Filter.EventuallyEq.deriv_eq hT10_ev, deriv_id'']
  have hT1_cont : ContinuousAt (partialSnd (Function.uncurry T1)) (0, t₀) := by
    obtain ⟨U, ⟨hU0, hUo⟩, hU⟩ :=
      (nhds_basis_opens (0, t₀)).mem_iff.mp (hT1_cd.eventually (by simp))
    exact ((ContDiffOn.partialSnd (n := (3 : WithTop ℕ∞))
      (fun p hp ↦ (hU hp).contDiffWithinAt) hUo).contDiffAt (hUo.mem_nhds hU0)).continuousAt
  obtain ⟨Omega1, ⟨h0t₀, hOm⟩, hOm_all⟩ := (nhds_basis_opens (0, t₀)).mem_iff.mp
    ((hX1_cd.eventually (by simp)).and ((hT1_cd.eventually (by simp)).and
      (hT1_cont.eventually_ne (by rw [hT1_snd0]; exact one_ne_zero))))
  have hX1_on : ContDiffOn ℝ 4 (Function.uncurry X1) Omega1 :=
    fun _ hp ↦ (hOm_all hp).1.contDiffWithinAt
  have hT1_on : ContDiffOn ℝ 4 (Function.uncurry T1) Omega1 :=
    fun _ hp ↦ (hOm_all hp).2.1.contDiffWithinAt
  have hT1_ne : ∀ p ∈ Omega1, partialSnd (Function.uncurry T1) p ≠ 0 :=
    fun _ hp ↦ (hOm_all hp).2.2
  have hX10 : ∀ᶠ t in 𝓝 t₀, X1 0 t = x t := by
    filter_upwards [hσ_cd.continuousAt.eventually (by rw [hσu]; exact hcomp), hright] with t h1 h2
    simpa [X1, X, coordShiftX_apply, t_fn, h2] using h1.symm
  have hdX1 : ∀ᶠ t in 𝓝 t₀, partialFst (Function.uncurry X1) (0, t) = eta1 (x t) t := by
    have htr_ev := (hx_tr.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).eventually (by simp)
    rw [← hσu] at htr_ev
    filter_upwards [hσ_cd.continuousAt.eventually (by rw [hσu]; exact hη), hright,
      (((hσu ▸ hx'.continuousAt).comp hσ_cd.continuousAt).prodMk hσ_cd.continuousAt).eventually
        htr_ev] with t ht1 ht2 hxt
    ext i; rw [show partialFst (Function.uncurry X1) (0, t) i =
      partialFst (Function.uncurry X) (0, σ t) i from rfl, partialFst_coordShiftX hxt i]
    simpa [eta1, t_fn, ht2] using (congrFun ht1 i).symm
  have hdT1 : ∀ᶠ t in 𝓝 t₀, partialFst (Function.uncurry T1) (0, t) = zeta1 (x t) t := by
    filter_upwards [hσ_cd.continuousAt.eventually (by rw [hσu]; exact hζ), hright] with t ht1 ht2
    rw [show partialFst (Function.uncurry T1) (0, t) = partialFst (Function.uncurry T) (0, σ t)
      from rfl, partialFst_coordShiftT]; simpa [zeta1, t_fn, ht2] using ht1.symm
  have hht_fn_cd : ContDiffAt ℝ 4 t_fn u := cdJet2Comp ht_tr hx'
  have hdt_c : ContinuousAt (deriv t_fn) u := by
    simpa [iteratedDeriv_one] using
      (contDiffAt_iteratedDeriv_of_add (k := 1) (m := 3) hht_fn_cd).continuousAt
  have hht_fn_d : ∀ᶠ r in 𝓝 u, DifferentiableAt ℝ t_fn r ∧ deriv t_fn r ≠ 0 :=
    ((hht_fn_cd.eventually (by simp)).mono fun r hr ↦
      (hr.of_le (by norm_num)).differentiableAt one_ne_zero).and (hdt_c.eventually_ne
        ((hasDerivAt_time_coord (ht_tr.of_le (by norm_num))
          (hx'.of_le (by norm_num))).deriv.symm ▸ hτ))
  have hcomp_c : ContinuousAt (fun p : ℝ × ℝ ↦ (p.1, t_fn p.2)) (0, u) :=
    continuousAt_fst.prodMk (hht_fn_cd.comp (0, u) contDiffAt_snd).continuousAt
  have hmem_p : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u), (p.1, t_fn p.2) ∈ Omega1 :=
    hcomp_c.preimage_mem_nhds (hOm.mem_nhds h0t₀)
  have hTeq_p : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u), T1 p.1 (t_fn p.2) = T p.1 p.2 :=
    (continuousAt_snd.eventually hleft).mono fun p hp ↦ by dsimp [T1, t_fn]; rw [hp]
  have hY0_p : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u),
      reparamIteratedDeriv 0 X1 T1 p.1 (t_fn p.2) = reparamIteratedDeriv 0 X T p.1 p.2 :=
    (continuousAt_snd.eventually hleft).mono fun p hp ↦ by
      simp only [reparamIteratedDeriv_zero]; dsimp [X1, t_fn]; rw [hp]
  have hY1_p := reparam_comp_snd_step (k := 0) hOm
    (hT1_on.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4))
    ((hX1_on.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 4)).congr fun p _ ↦
      reparamIteratedDeriv_zero X1 T1 p.1 p.2) hht_fn_d hmem_p hTeq_p hY0_p
  have hY1_on : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ reparamIteratedDeriv 1 X1 T1 p.1 p.2) Omega1 :=
    (((hT1_on.of_le (by norm_num)).partialSnd hOm |>.inv hT1_ne).smul
      ((hX1_on.of_le (by norm_num)).partialSnd hOm)).congr fun p _ ↦ by
      simp [reparamIteratedDeriv_succ, reparamIteratedDeriv_zero, partialSnd_def]
  have hY2_p := reparam_comp_snd_step (k := 1) hOm (hT1_on.of_le (by norm_num)) hY1_on
    hht_fn_d hmem_p hTeq_p hY1_p
  have hprol (m : Fin 3) (i : Fin n) :
      partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv (m : ℕ) X T p.1 p.2 i) (0, u) =
        prolongationHigh (m : ℕ) eta1 zeta1 x t₀ i := by
    have hm2 : (((m : ℕ) + 2 : ℕ) : WithTop ℕ∞) ≤ 4 := by
      exact_mod_cast (by omega : (m : ℕ) + 2 ≤ 4)
    have hd_s := hasDerivAt_s_reparamIteratedDeriv (m : ℕ) hOm (hX1_on.of_le hm2)
      (hT1_on.of_le hm2) hT1_ne h0t₀ hX10 hT10_ev hdX1 hdT1 i
    have hev_s : (fun s ↦ reparamIteratedDeriv (m : ℕ) X T s u i) =ᶠ[𝓝 0]
        fun s ↦ reparamIteratedDeriv (m : ℕ) X1 T1 s t₀ i := by
      have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, u),
          reparamIteratedDeriv (m : ℕ) X1 T1 p.1 (t_fn p.2) =
            reparamIteratedDeriv (m : ℕ) X T p.1 p.2 := by
        fin_cases m <;> [exact hY0_p; exact hY1_p; exact hY2_p]
      exact ((continuous_id.prodMk continuous_const).continuousAt.eventually hp).mono
        fun s hs ↦ congrFun hs.symm i
    rw [partialFst_def]; exact (hd_s.congr_of_eventuallyEq hev_s).deriv
  have hT_snd : partialFst (partialSnd (Function.uncurry T)) (0, u) =
      deriv t_fn u * deriv (fun t ↦ zeta1 (x t) t) t₀ := by
    have hT_sl : (fun s ↦ partialSnd (Function.uncurry T) (s, u)) =ᶠ[𝓝 0]
        fun s ↦ deriv t_fn u * partialSnd (Function.uncurry T1) (s, t₀) := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
        hTeq_p.eventually_nhds,
        (continuous_id.prodMk continuous_const).continuousAt.eventually hmem_p] with s hTs hmems
      have hTs' : (fun r ↦ T1 s (t_fn r)) =ᶠ[𝓝 u] fun r ↦ T s r :=
        (continuous_const.prodMk continuous_id).continuousAt.eventually hTs
      have hdT1_s : HasDerivAt (fun t' ↦ T1 s t')
          (partialSnd (Function.uncurry T1) (s, t₀)) t₀ := by
        rw [partialSnd_def]
        exact (hT1_on.of_le (by norm_num)).differentiableAt_snd hOm le_rfl hmems |>.hasDerivAt
      have hcmp := (hdComp ((hht_fn_cd.of_le (by norm_num)).differentiableAt
        one_ne_zero).hasDerivAt hdT1_s).deriv
      simp only [partialSnd_def, Function.uncurry_apply_pair] at hcmp ⊢
      rw [← hTs'.deriv_eq, hcmp, mul_comm]
    have hFst_d : HasDerivAt (fun s ↦ partialSnd (Function.uncurry T1) (s, t₀))
        (partialFst (partialSnd (Function.uncurry T1)) (0, t₀)) 0 := by
      rw [partialFst_def]
      exact (((hT1_on.of_le (by norm_num)).partialSnd hOm).differentiableAt_fst hOm le_rfl h0t₀
        ).hasDerivAt
    rw [partialFst_def, hT_sl.deriv_eq, (hFst_d.const_mul (deriv t_fn u)).deriv,
      partialFst_partialSnd_eq_partialSnd_partialFst hOm (hT1_on.of_le (by norm_num)) h0t₀,
      partialSnd_def]
    congr 1; exact Filter.EventuallyEq.deriv_eq hdT1
  obtain ⟨heta_cd, hzeta_cd⟩ := contDiffAt_eta_zeta_local k (hx_tr.of_le (by norm_num))
    (ht_tr.of_le (by norm_num)) (hx'.of_le (by norm_num)) hτ hη hζ
  have hx3 : ContDiffAt ℝ 3 x t₀ := by
    exact_mod_cast contDiffAt_of_reparam (m := 3) (by norm_num) (hx_tr.of_le (by norm_num))
      (ht_tr.of_le (by norm_num)) (hx'.of_le (by norm_num)) hτ hcomp
  have hT_fst : partialFst (Function.uncurry (coordShiftT t_tr x' k)) (0, u) =
      zeta1 (x t₀) t₀ := by
    rw [partialFst_coordShiftT]; exact (mem_of_mem_nhds hζ).symm
  have hp0 (i) : partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv 0 X T p.1 p.2 i) (0, u) =
      prolongationHigh 0 eta1 zeta1 x t₀ i := by simpa using hprol 0 i
  have hp1 (i) : partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv 1 X T p.1 p.2 i) (0, u) =
      prolongationHigh 1 eta1 zeta1 x t₀ i := by simpa using hprol 1 i
  have hp2 (i) : partialFst (fun p : ℝ × ℝ ↦ reparamIteratedDeriv 2 X T p.1 p.2 i) (0, u) =
      prolongationHigh 2 eta1 zeta1 x t₀ i := by simpa using hprol 2 i
  dsimp only [X, T, t₀, t_fn] at hT_snd hT_fst hp0 hp1 hp2
  rw [jetPartial_transformed_eq_coordChain k (hx_tr.of_le (by norm_num))
    (ht_tr.of_le (by norm_num)) (hx'.of_le (by norm_num)) hτ hcomp hL, hT_snd, hT_fst]
  simp_rw [hp0, hp1, hp2]
  rw [show variationalSymmetryLHS2 L η ζ x t₀ = variationalSymmetryLHS2 L eta1 zeta1 x t₀ from by
      rw [variationalSymmetryLHS2_def, variationalSymmetryLHS2_def],
    variationalSymmetryLHS2_eq_high heta_cd hzeta_cd hx3, variationalSymmetryLHS_def,
    show (∑ i : Fin n,
        (jetPartial L 0 i (jetVec 2 x t₀) t₀ * prolongationHigh 0 eta1 zeta1 x t₀ i +
         jetPartial L 1 i (jetVec 2 x t₀) t₀ * prolongationHigh 1 eta1 zeta1 x t₀ i +
         jetPartial L 2 i (jetVec 2 x t₀) t₀ * prolongationHigh 2 eta1 zeta1 x t₀ i)) =
      ∑ i : Fin n, ∑ m : Fin 3,
        jetPartial L m i (jetVec 2 x t₀) t₀ * prolongationHigh (m : ℕ) eta1 zeta1 x t₀ i from
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Fin.sum_univ_three]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two]]
  ring

/-- Primed coordinate cyclicity iff the second-order variational symmetry equation holds. -/
theorem jetPartial_transformed_eq_zero_iff {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → Fin n → ℝ} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {x' x : ℝ → Fin n → ℝ} {u : ℝ} (k : Fin n)
    (hx_tr : ContDiffAt ℝ 4 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ContDiffAt ℝ 4 (Function.uncurry t_tr) (x' u, u)) (hx' : ContDiffAt ℝ 4 x' u)
    (hτ : coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hcomp : ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r)
    (hL : ContDiffAt ℝ 1 (Function.uncurry L) (jetVec 2 x (t_tr (x' u) u), t_tr (x' u) u))
    (hη : ∀ᶠ r in 𝓝 u, η (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      fun i ↦ spacePartial (fun q s ↦ x_tr q s i) k (x' r) r)
    (hζ : ∀ᶠ r in 𝓝 u, ζ (x (t_tr (x' r) r)) (t_tr (x' r) r) = spacePartial t_tr k (x' r) r) :
    jetPartial (transformedLagrangian2 L x_tr t_tr) 0 k (jetVec 2 x' u) u = 0 ↔
      variationalSymmetryLHS2 L η ζ x (t_tr (x' u) u) = 0 := by
  rw [jetPartial_transformed_eq_dt_mul_variationalSymmetryLHS2 k hx_tr ht_tr hx' hτ hcomp hL
    hη hζ, mul_eq_zero,
    (hasDerivAt_time_coord (ht_tr.of_le (by norm_num)) (hx'.of_le (by norm_num))).deriv]
  exact or_iff_right hτ

/-- Extended gauge symmetry: if `∂L'/∂x'_k = dG/dt'` on `I'` covering `I`, then
`VariationalSymmetryCond2` holds on `I`. -/
theorem variationalSymmetryCond2_of_transformed {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → Fin n → ℝ} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {I' I : Set ℝ} {x' x : ℝ → Fin n → ℝ} (k : Fin n)
    (ht : ∀ t ∈ I, ∃ u ∈ I', t_tr (x' u) u = t)
    (hx_tr : ∀ u ∈ I', ContDiffAt ℝ 4 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ∀ u ∈ I', ContDiffAt ℝ 4 (Function.uncurry t_tr) (x' u, u))
    (hx' : ∀ u ∈ I', ContDiffAt ℝ 4 x' u)
    (hτ : ∀ u ∈ I', coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hcomp : ∀ u ∈ I', ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r)
    (hL : ∀ t ∈ I, ContDiffAt ℝ 1 (Function.uncurry L) (jetVec 2 x t, t))
    (hη : ∀ u ∈ I', ∀ᶠ r in 𝓝 u, η (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      fun i ↦ spacePartial (fun q s ↦ x_tr q s i) k (x' r) r)
    (hζ : ∀ u ∈ I', ∀ᶠ r in 𝓝 u, ζ (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      spacePartial t_tr k (x' r) r)
    (hG : ∀ t ∈ I, ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc 2 (jetVec 2 x t), t))
    (hgauge : ∀ u ∈ I',
      jetPartial (transformedLagrangian2 L x_tr t_tr) 0 k (jetVec 2 x' u) u =
        deriv (fun r ↦ G (jetTrunc 2 (jetVec 2 x (t_tr (x' r) r))) (t_tr (x' r) r)) u) :
    VariationalSymmetryCond2 L η ζ G I x := by
  rw [variationalSymmetryCond2_iff]; intro t htI
  rcases ht t htI with ⟨u, hu, rfl⟩
  have h1 := jetPartial_transformed_eq_dt_mul_variationalSymmetryLHS2 k (hx_tr u hu) (ht_tr u hu)
    (hx' u hu) (hτ u hu) (hcomp u hu) (hL _ htI) (hη u hu) (hζ u hu)
  have hx3 : ContDiffAt ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) x (t_tr (x' u) u) := by
    exact_mod_cast contDiffAt_of_reparam (m := 3) (by norm_num) ((hx_tr u hu).of_le (by norm_num))
      ((ht_tr u hu).of_le (by norm_num)) ((hx' u hu).of_le (by norm_num)) (hτ u hu) (hcomp u hu)
  have htr1 : ContDiffAt ℝ 1 (fun s ↦ jetTrunc 2 (jetVec 2 x s)) (t_tr (x' u) u) := by
    exact_mod_cast contDiffAt_jetTrunc_jetVec (N := 2) (m := 1) hx3
  have hGs : HasDerivAt (fun s ↦ G (jetTrunc 2 (jetVec 2 x s)) s)
      (deriv (fun s ↦ G (jetTrunc 2 (jetVec 2 x s)) s) (t_tr (x' u) u)) (t_tr (x' u) u) :=
    ((cdJet2Comp (hG _ htI) htr1).differentiableAt one_ne_zero).hasDerivAt
  have hdt := hasDerivAt_time_coord ((ht_tr u hu).of_le (by norm_num))
    ((hx' u hu).of_le (by norm_num))
  have h2 := (hgauge u hu).symm.trans h1
  rw [(hdComp hdt hGs).deriv, hdt.deriv, mul_comm (coordTimeDeriv _ _ _ _)] at h2
  exact mul_right_cancel₀ (hτ u hu) h2.symm

/-- Conserved Rund–Trautman charge on `I` deduced from extended gauge invariance
`∂L'/∂x'_k = dG/dt'`. -/
theorem conservedCharge2_const_of_transformed {n : ℕ} {L : (Fin 3 → Fin n → ℝ) → ℝ → ℝ}
    {x_tr : (Fin n → ℝ) → ℝ → Fin n → ℝ} {t_tr : (Fin n → ℝ) → ℝ → ℝ}
    {η : (Fin n → ℝ) → ℝ → Fin n → ℝ} {ζ : (Fin n → ℝ) → ℝ → ℝ}
    {G : (Fin 2 → Fin n → ℝ) → ℝ → ℝ} {I' I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    {x' x : ℝ → Fin n → ℝ} (k : Fin n) (hEL : IsEulerLagrange2On L I x)
    (ht : ∀ t ∈ I, ∃ u ∈ I', t_tr (x' u) u = t)
    (hx_tr : ∀ u ∈ I', ContDiffAt ℝ 4 (Function.uncurry x_tr) (x' u, u))
    (ht_tr : ∀ u ∈ I', ContDiffAt ℝ 4 (Function.uncurry t_tr) (x' u, u))
    (hx' : ∀ u ∈ I', ContDiffAt ℝ 4 x' u)
    (hτ : ∀ u ∈ I', coordTimeDeriv t_tr (x' u) (deriv x' u) u ≠ 0)
    (hcomp : ∀ u ∈ I', ∀ᶠ r in 𝓝 u, x (t_tr (x' r) r) = x_tr (x' r) r)
    (hL : ∀ t ∈ I, ContDiffAt ℝ 3 (Function.uncurry L) (jetVec 2 x t, t))
    (hη : ∀ u ∈ I', ∀ᶠ r in 𝓝 u, η (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      fun i ↦ spacePartial (fun q s ↦ x_tr q s i) k (x' r) r)
    (hζ : ∀ u ∈ I', ∀ᶠ r in 𝓝 u, ζ (x (t_tr (x' r) r)) (t_tr (x' r) r) =
      spacePartial t_tr k (x' r) r)
    (hG : ∀ t ∈ I, ContDiffAt ℝ 1 (Function.uncurry G) (jetTrunc 2 (jetVec 2 x t), t))
    (hgauge : ∀ u ∈ I',
      jetPartial (transformedLagrangian2 L x_tr t_tr) 0 k (jetVec 2 x' u) u =
        deriv (fun r ↦ G (jetTrunc 2 (jetVec 2 x (t_tr (x' r) r))) (t_tr (x' r) r)) u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    conservedCharge2 L η ζ G x t₁ = conservedCharge2 L η ζ G x t₂ := by
  let eta1 : (Fin n → ℝ) → ℝ → Fin n → ℝ := fun _ t ↦ η (x t) t
  let zeta1 : (Fin n → ℝ) → ℝ → ℝ := fun _ t ↦ ζ (x t) t
  have hcd : ∀ t ∈ I, ContDiffAt ℝ 2 (Function.uncurry fun q s ↦ eta1 q s) (x t, t) ∧
      ContDiffAt ℝ 2 (Function.uncurry zeta1) (x t, t) := fun t htI ↦ by
    rcases ht t htI with ⟨u, hu, rfl⟩
    exact contDiffAt_eta_zeta_local k ((hx_tr u hu).of_le (by norm_num))
      ((ht_tr u hu).of_le (by norm_num)) ((hx' u hu).of_le (by norm_num)) (hτ u hu)
      (hη u hu) (hζ u hu)
  have hsym := variationalSymmetryCond2_of_transformed k ht hx_tr ht_tr hx' hτ hcomp
    (fun t htI ↦ (hL t htI).of_le (by norm_num)) hη hζ hG hgauge
  have hsym1 : VariationalSymmetryCond2 L eta1 zeta1 G I x := by
    rw [variationalSymmetryCond2_iff] at hsym ⊢; intro t htI
    simpa [variationalSymmetryLHS2_def, eta1, zeta1] using hsym t htI
  simpa [conservedCharge2_def, evoChar_def, eta1, zeta1] using conservedCharge2_const hI hIc hEL
    hsym1 hL (fun t htI ↦ (hcd t htI).1) (fun t htI ↦ (hcd t htI).2) hG ht₁ ht₂

end Papers.arxiv_2112_13440
