module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Bruna, M. Burger, A. Esposito, S. M.
   Schulz, "Phase Separation in Systems of Interacting Active Brownian Particles",
   arXiv:2110.07054 (v4), https://arxiv.org/abs/2110.07054. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07054.NParticleFokkerPlanck

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2110_07054.EntropyDissipation

/-!
# Periodic BBGKY First-Hierarchy Reduction for `N` Active Brownian Particles

This module formalizes the periodic integration-by-parts vanishing of higher-index Fokker–Planck
terms (`integral_nParticle_succ_eq_zero`), the standalone `(interaction_G)` vector-flux identity
(`integral_nParticle_pairGrad_eq_bbgkyInteractionFlux`), and the exact BBGKY first-hierarchy
reduction (`integral_nParticleFokkerPlanckRHS_eq_bbgky`) from the `(k + 2)`-particle Fokker–Planck
equation to the one-particle equation with two-particle marginal `twoParticleMarginal` and
interaction flux `bbgkyInteractionFlux` for *Phase Separation in Systems of Interacting Active
Brownian Particles* (`arXiv:2110.07054v4`), verified under standard Lean axioms.

In `p1_arxivF.tex` (`\label{N_eq}`–`\label{interaction_G}`), particles evolve on the unit-area
spatial torus `SpatialTorus = Ω = (ℝ / ℤ)²` (`|Ω| = 1`) with pair potential
`U_ℓ(x_1, …, x_N) = ∑_{1 ≤ i < j ≤ N} u((x_i - x_j) / ℓ)`. The spatial periodicity scale and
interaction range are normalized to `ℓ = 1` here (equivalently, any periodic interaction scale `ℓ`
is absorbed into `u : SpatialTorus → ℝ`), matching `totalPairPotential` and `bbgkyInteractionFlux`
in `NParticleFokkerPlanck.lean`.

## Main declarations

* `Papers.arxiv_2110_07054.twoParticleMarginal`: two-particle marginal density `F₂(ξ₁, ξ₂)` of
  an `N`-particle (`N = k + 2`) phase-space density on `PhaseTorus`.
* `Papers.arxiv_2110_07054.integral_nParticle_pairGrad_eq_bbgkyInteractionFlux`,
  `Papers.arxiv_2110_07054.integral_nParticle_totalPairPotential_grad_eq_bbgkyInteractionFlux`:
  standalone `Vec2` vector equality identifying the `(k + 1)`-term
  pair-gradient integral directly with `bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F)`.
* `Papers.arxiv_2110_07054.integral_nParticle_succ_eq_zero`: integrating out particles
  `2, …, k + 2` annihilates every `Fin.succ j` single-particle Fokker–Planck term by periodicity.
* `Papers.arxiv_2110_07054.integral_nParticleFokkerPlanckRHS_eq_bbgky`: periodic BBGKY
  first-hierarchy reduction for indistinguishable `C²` densities and even `C²` pair potentials,
  proved through the standalone `Vec2` flux identity.

## Source correspondence

* `p1_arxivF.tex` (`arXiv:2110.07054v4`):
  `\label{sec:derivation}`, `\label{interaction_G}` (lines
  214–219), and `F₂` (lines 220–223).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_07054

open AddCircle Filter MeasureTheory Real Set Topology TauCeti.UnitAddTorus
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

private lemma integrable_compact_phase {g : PhaseTorus → ℝ} (hg : Continuous g) :
    Integrable g volume :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma contDiff_torusLift_mul_local {a b : SpatialTorus → ℝ}
    (ha : ContDiff ℝ 1 (torusLift a)) (hb : ContDiff ℝ 1 (torusLift b)) :
    ContDiff ℝ 1 (torusLift fun y : SpatialTorus ↦ a y * b y) := by
  rw [show torusLift (fun y : SpatialTorus ↦ a y * b y) = fun z ↦ torusLift a z * torusLift b z
    from funext fun _ ↦ by simp [torusLift_apply]]
  exact ha.mul hb

private lemma hcons_upd_zero {N : ℕ} (ξ₁ : PhaseTorus) (y : SpatialTorus) (θ : AngleCircle)
    (η : Fin N → PhaseTorus) :
    Function.update (Fin.cons ξ₁ η : Fin (N + 1) → PhaseTorus) 0 (y, θ) = Fin.cons (y, θ) η := by
  funext m; cases m using Fin.cases <;> simp

private lemma contDiff_torusLift_cons_slice {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F)
    (θ₁ : AngleCircle) (η : Fin (k + 1) → PhaseTorus) :
    ContDiff ℝ 1 (torusLift fun y ↦ F (Fin.cons (y, θ₁) η)) := by
  let p₀ : PhaseTorus := (0, θ₁)
  have hs := ((isSmoothPhase_slice_nParticle hF 0 (Fin.cons p₀ η)).spatialSlice
    θ₁).of_le one_le_two
  rw [show (fun y ↦ F (Function.update (Fin.cons p₀ η) 0 (y, θ₁))) =
      fun y ↦ F (Fin.cons (y, θ₁) η) from
    funext fun y ↦ congrArg F (hcons_upd_zero p₀ y θ₁ η)] at hs
  exact (isSmoothSpatial_iff 1 _).1 hs

private lemma continuous_nParticle_cons_partDeriv1 {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F)
    (θ₁ : AngleCircle) (r : Fin 2) :
    Continuous fun p : SpatialTorus × (Fin (k + 1) → PhaseTorus) ↦
      torusPartDeriv (fun y ↦ F (Fin.cons (y, θ₁) p.2)) r p.1 := by
  have hmap : Continuous fun p : SpatialTorus × (Fin (k + 1) → PhaseTorus) ↦
      (Fin.cons (p.1, θ₁) p.2 : Fin (k + 2) → PhaseTorus) := continuous_pi fun m ↦ by
    cases m using Fin.cases with
    | zero => exact continuous_fst.prodMk continuous_const
    | succ j => exact (continuous_apply j).comp continuous_snd
  have hc := (continuous_nParticle_partDeriv hF 0 r).comp hmap
  refine hc.congr fun p ↦ ?_
  simp only [Function.comp_apply, Fin.cons_zero, hcons_upd_zero]

private lemma continuous_nParticle_cons_partDeriv2 {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F)
    (θ₁ : AngleCircle) (r : Fin 2) :
    Continuous fun p : SpatialTorus × (Fin (k + 1) → PhaseTorus) ↦
      torusPartDeriv (fun y ↦ torusPartDeriv (fun z ↦ F (Fin.cons (z, θ₁) p.2)) r y) r p.1 := by
  have hmap : Continuous fun p : SpatialTorus × (Fin (k + 1) → PhaseTorus) ↦
      (Fin.cons (p.1, θ₁) p.2 : Fin (k + 2) → PhaseTorus) := continuous_pi fun m ↦ by
    cases m using Fin.cases with
    | zero => exact continuous_fst.prodMk continuous_const
    | succ j => exact (continuous_apply j).comp continuous_snd
  have hc := (continuous_nParticle_secondPartDeriv hF 0 r).comp hmap
  refine hc.congr fun p ↦ ?_
  simp only [Function.comp_apply, Fin.cons_zero]
  simp_rw [hcons_upd_zero]

private lemma continuous_nParticle_cons_thetaDeriv1 {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F) (x₁ : SpatialTorus) :
    Continuous fun p : AngleCircle × (Fin (k + 1) → PhaseTorus) ↦
      addCircleDeriv (fun ϕ ↦ F (Fin.cons (x₁, ϕ) p.2)) p.1 := by
  have hmap : Continuous fun p : AngleCircle × (Fin (k + 1) → PhaseTorus) ↦
      (Fin.cons (x₁, p.1) p.2 : Fin (k + 2) → PhaseTorus) := continuous_pi fun m ↦ by
    cases m using Fin.cases with
    | zero => exact continuous_const.prodMk continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  have hc := (continuous_nParticle_thetaDeriv hF 0).comp hmap
  refine hc.congr fun p ↦ ?_
  simp only [Function.comp_apply, Fin.cons_zero, hcons_upd_zero]

private lemma continuous_nParticle_cons_thetaDeriv2 {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F) (x₁ : SpatialTorus) :
    Continuous fun p : AngleCircle × (Fin (k + 1) → PhaseTorus) ↦
      addCircleDeriv (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Fin.cons (x₁, ϕ) p.2)) ψ) p.1 := by
  have hmap : Continuous fun p : AngleCircle × (Fin (k + 1) → PhaseTorus) ↦
      (Fin.cons (x₁, p.1) p.2 : Fin (k + 2) → PhaseTorus) := continuous_pi fun m ↦ by
    cases m using Fin.cases with
    | zero => exact continuous_const.prodMk continuous_fst
    | succ j => exact (continuous_apply j).comp continuous_snd
  have hc := (continuous_nParticle_secondThetaDeriv hF 0).comp hmap
  refine hc.congr fun p ↦ ?_
  simp only [Function.comp_apply, Fin.cons_zero]
  simp_rw [hcons_upd_zero]

/-- Integrating out particles `2, …, k + 2` kills every single-particle Fokker–Planck term for
index `j + 1` (`j : Fin (k + 1)`) by spatial and angular periodicity on `PhaseTorus`. -/
theorem integral_nParticle_succ_eq_zero (v₀ DT DR χ : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    {k : ℕ} {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F)
    (ξ₁ : PhaseTorus) (j : Fin (k + 1)) :
    (∫ η : Fin (k + 1) → PhaseTorus,
      nParticleSingleTerm v₀ DT DR χ u F (Fin.cons ξ₁ η) (Fin.succ j)) = 0 := by
  have : OpensMeasurableSpace PhaseTorus := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin k → PhaseTorus) := Pi.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin (k + 1) → PhaseTorus) := Pi.opensMeasurableSpace
  have : OpensMeasurableSpace (PhaseTorus × (Fin k → PhaseTorus)) := Prod.opensMeasurableSpace
  rw [← (volume_preserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ PhaseTorus) j).symm.integral_comp']
  let ins : PhaseTorus × (Fin k → PhaseTorus) → Fin (k + 2) → PhaseTorus :=
    fun p ↦ Fin.cons ξ₁ (j.insertNth p.1 p.2)
  let G : PhaseTorus × (Fin k → PhaseTorus) → ℝ :=
    fun p ↦ nParticleSingleTerm v₀ DT DR χ u F (ins p) (Fin.succ j)
  have hG_cont : Continuous G :=
    (continuous_nParticle_singleFluxDiv v₀ DT DR χ hu hu_even hF (Fin.succ j)).comp
      (continuous_const.finCons (Continuous.finInsertNth j continuous_fst continuous_snd))
  simp_rw [show ∀ p : PhaseTorus × (Fin k → PhaseTorus),
      nParticleSingleTerm v₀ DT DR χ u F (Fin.cons ξ₁ ((MeasurableEquiv.piFinSuccAbove
        (fun _ ↦ PhaseTorus) j).symm p)) (Fin.succ j) = G p from fun _ ↦ rfl]
  rw [Measure.volume_eq_prod,
    integral_prod_symm G (hG_cont.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have hinner : ∀ ζ : Fin k → PhaseTorus, (∫ p : PhaseTorus, G (p, ζ)) = 0 := fun ζ ↦ by
    let i : Fin (k + 2) := Fin.succ j
    let ξ₀ : Fin (k + 2) → PhaseTorus := Fin.cons ξ₁ (j.insertNth ξ₁ ζ)
    let f : PhaseTorus → ℝ := fun p ↦ F (Function.update ξ₀ i p)
    have hf : IsSmoothPhase 2 f := isSmoothPhase_slice_nParticle hF i ξ₀
    have hins : ∀ p : PhaseTorus, ins (p, ζ) = Function.update ξ₀ i p := fun p ↦ by
      funext m; cases m using Fin.cases with
      | zero => simp [ins, ξ₀, i, (Fin.succ_ne_zero j).symm]
      | succ r =>
        by_cases hr : r = j
        · subst hr; simp [ins, ξ₀, i]
        · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hr
          simp [ins, ξ₀, i, Fin.succAbove_ne, Fin.insertNth_apply_succAbove]
    have hG_pt : (fun p : PhaseTorus ↦ G (p, ζ)) = fun p ↦
        (-v₀ * ∑ r : Fin 2, torusPartDeriv (fun y ↦ f (y, p.2)) r p.1 *
            (orientationVec p.2).ofLp r +
          DT * ∑ r : Fin 2, torusPartDeriv (fun y ↦
            torusPartDeriv (fun z ↦ f (z, p.2)) r y) r p.1 +
          DR * addCircleDeriv (fun ψ ↦ addCircleDeriv (fun ϕ ↦ f (p.1, ϕ)) ψ) p.2) +
          χ * ∑ r : Fin 2, torusPartDeriv (fun y ↦ f (y, p.2) *
            ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1)) r p.1 := funext fun p ↦ by
      dsimp only [G]
      rw [nParticleSingleTerm_eq v₀ DT DR χ hu hu_even hF (ins (p, ζ)) i, hins p]
      have hupd : ∀ q : PhaseTorus, Function.update (Function.update ξ₀ i p) i q =
          Function.update ξ₀ i q := fun q ↦ Function.update_idem (a := i) p q ξ₀
      simp_rw [Function.update_self, hupd]
      congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hfn : (fun y ↦ f (y, p.2) *
          ∑ j ∈ Finset.univ.erase i, torusPartDeriv u r (y - (Function.update ξ₀ i p j).1)) =
          fun y ↦ f (y, p.2) *
            ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1) :=
        funext fun y ↦ congrArg (f (y, p.2) * ·) (Finset.sum_congr rfl fun m hm ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)])
      rw [hfn]
    have hupd_cont : Continuous fun p : PhaseTorus ↦ Function.update ξ₀ i p :=
      continuous_pi fun m ↦ by
        by_cases hm : m = i
        · subst hm; simp only [Function.update_self]; exact continuous_id
        · simp only [Function.update_of_ne hm]; exact continuous_const
    have hc1 : Continuous fun p : PhaseTorus ↦ -v₀ * ∑ r : Fin 2,
        torusPartDeriv (fun y ↦ f (y, p.2)) r p.1 * (orientationVec p.2).ofLp r := by
      refine continuous_const.mul (continuous_finsetSum _ fun r _ ↦ Continuous.mul ?_
        ((continuous_orientationVec_coord r).comp continuous_snd))
      simpa [Function.comp_def, Function.update_idem, Function.update_self, f] using
        (continuous_nParticle_partDeriv hF i r).comp hupd_cont
    have hc2 : Continuous fun p : PhaseTorus ↦ DT * ∑ r : Fin 2,
        torusPartDeriv (fun y ↦ torusPartDeriv (fun z ↦ f (z, p.2)) r y) r p.1 := by
      refine continuous_const.mul (continuous_finsetSum _ fun r _ ↦ ?_)
      simpa [Function.comp_def, Function.update_idem, Function.update_self, f] using
        (continuous_nParticle_secondPartDeriv hF i r).comp hupd_cont
    have hc3 : Continuous fun p : PhaseTorus ↦
        DR * addCircleDeriv (fun ψ ↦ addCircleDeriv (fun ϕ ↦ f (p.1, ϕ)) ψ) p.2 := by
      rw [show (fun p : PhaseTorus ↦
          DR * addCircleDeriv (fun ψ ↦ addCircleDeriv (fun ϕ ↦ f (p.1, ϕ)) ψ) p.2) =
          fun p ↦ DR * phaseDerivTheta (phaseDerivTheta f) p from
        funext fun _ ↦ by simp only [phaseDerivTheta_apply]]
      exact continuous_const.mul (continuous_phaseDerivTheta (isSmoothPhase_one_phaseDerivTheta hf))
    have hc4 : Continuous fun p : PhaseTorus ↦ χ * ∑ r : Fin 2, torusPartDeriv
        (fun y ↦ f (y, p.2) * ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1))
        r p.1 := by
      have hexp : ∀ (p : PhaseTorus) (r : Fin 2), torusPartDeriv (fun y ↦ f (y, p.2) *
          ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1)) r p.1 =
          torusPartDeriv (fun y ↦ f (y, p.2)) r p.1 *
            ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (p.1 - (ξ₀ m).1) +
          f p * ∑ m ∈ Finset.univ.erase i,
            torusPartDeriv (torusPartDeriv u r) r (p.1 - (ξ₀ m).1) := fun p r ↦
        torusPartDeriv_mul_sum_partDeriv_sub (Finset.univ.erase i)
          ((isSmoothSpatial_iff 1 _).1 ((hf.of_le one_le_two).spatialSlice p.2)) hu
          (fun m ↦ (ξ₀ m).1) r p.1
      rw [show (fun p : PhaseTorus ↦ χ * ∑ r : Fin 2, torusPartDeriv (fun y ↦ f (y, p.2) *
          ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1)) r p.1) = fun p ↦
          χ * ∑ r : Fin 2, (torusPartDeriv (fun y ↦ f (y, p.2)) r p.1 *
            ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (p.1 - (ξ₀ m).1) +
          f p * ∑ m ∈ Finset.univ.erase i,
            torusPartDeriv (torusPartDeriv u r) r (p.1 - (ξ₀ m).1)) from
        funext fun p ↦ by congr 1; exact Finset.sum_congr rfl fun r _ ↦ hexp p r]
      have hu1 : ContDiff ℝ 1 (torusLift u) := (isSmoothSpatial_iff 1 u).1 (hu.of_le one_le_two)
      refine continuous_const.mul (continuous_finsetSum _ fun r _ ↦ Continuous.add ?_ ?_)
      · refine Continuous.mul ?_ (continuous_finsetSum _ fun m _ ↦
          (continuous_torusPartDeriv hu1 r).comp (continuous_fst.sub continuous_const))
        simpa [Function.comp_def, Function.update_idem, Function.update_self, f] using
          (continuous_nParticle_partDeriv hF i r).comp hupd_cont
      · exact hf.continuous.mul (continuous_finsetSum _ fun m _ ↦ (continuous_torusPartDeriv
          ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) r).comp
          (continuous_fst.sub continuous_const))
    have hi1 := integrable_compact_phase hc1
    have hi2 := integrable_compact_phase hc2
    have hi3 := integrable_compact_phase hc3
    have hi4 := integrable_compact_phase hc4
    have e34 := integral_add ((hi1.add hi2).add hi3) hi4
    have e23 := integral_add (hi1.add hi2) hi3
    have e12 := integral_add hi1 hi2
    simp only [Pi.add_apply] at e34 e23
    rw [hG_pt, e34, e23, e12]
    have hI1 : (∫ p : PhaseTorus, -v₀ * ∑ r : Fin 2,
        torusPartDeriv (fun y ↦ f (y, p.2)) r p.1 * (orientationVec p.2).ofLp r) = 0 := by
      have hc_div : Continuous fun p : PhaseTorus ↦ ∑ r : Fin 2,
          torusPartDeriv (fun y ↦ f (y, p.2)) r p.1 * (orientationVec p.2).ofLp r :=
        continuous_finsetSum _ fun r _ ↦ Continuous.mul
          (by simpa [Function.comp_def, Function.update_idem, Function.update_self, f] using
            (continuous_nParticle_partDeriv hF i r).comp hupd_cont)
          ((continuous_orientationVec_coord r).comp continuous_snd)
      rw [integral_const_mul, integral_phaseTorus_eq_symm hc_div]
      have hslice : ∀ θ : AngleCircle, (∫ x : SpatialTorus, ∑ r : Fin 2,
          torusPartDeriv (fun y ↦ f (y, θ)) r x * (orientationVec θ).ofLp r) = 0 := fun θ ↦ by
        have hfx := (isSmoothSpatial_iff 1 _).1 ((hf.of_le one_le_two).spatialSlice θ)
        have hint : ∀ r : Fin 2, Integrable (fun x : SpatialTorus ↦
            torusPartDeriv (fun y ↦ f (y, θ)) r x * (orientationVec θ).ofLp r) volume := fun r ↦
          ((continuous_torusPartDeriv hfx r).mul
            continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
        rw [integral_finsetSum Finset.univ fun r _ ↦ hint r]
        exact Finset.sum_eq_zero fun r _ ↦ by
          rw [integral_mul_const, integral_torusPartDeriv_eq_zero hfx r, zero_mul]
      simp_rw [hslice, integral_zero, mul_zero]
    have hI2 : (∫ p : PhaseTorus, DT * ∑ r : Fin 2,
        torusPartDeriv (fun y ↦ torusPartDeriv (fun z ↦ f (z, p.2)) r y) r p.1) = 0 := by
      rw [integral_const_mul, integral_phaseTorus_eq_symm (continuous_finsetSum _ fun r _ ↦ by
        simpa [Function.comp_def, Function.update_idem, Function.update_self, f] using
          (continuous_nParticle_secondPartDeriv hF i r).comp hupd_cont)]
      have hslice : ∀ θ : AngleCircle, (∫ x : SpatialTorus, ∑ r : Fin 2,
          torusPartDeriv (fun y ↦ torusPartDeriv (fun z ↦ f (z, θ)) r y) r x) = 0 := fun θ ↦ by
        have hfx2 : ∀ r : Fin 2, ContDiff ℝ 1 (torusLift (torusPartDeriv (fun z ↦ f (z, θ)) r)) :=
          fun r ↦ (isSmoothSpatial_iff 1 _).1
            (isSmoothSpatial_one_torusPartDeriv (hf.spatialSlice θ) r)
        rw [integral_finsetSum Finset.univ fun r _ ↦
          (continuous_torusPartDeriv (hfx2 r) r).integrable_of_hasCompactSupport
            (.of_compactSpace _)]
        exact Finset.sum_eq_zero fun r _ ↦ integral_torusPartDeriv_eq_zero (hfx2 r) r
      simp_rw [hslice, integral_zero, mul_zero]
    have hI3 : (∫ p : PhaseTorus,
        DR * addCircleDeriv (fun ψ ↦ addCircleDeriv (fun ϕ ↦ f (p.1, ϕ)) ψ) p.2) = 0 := by
      rw [integral_const_mul,
        show (fun p : PhaseTorus ↦ addCircleDeriv (fun ψ ↦
            addCircleDeriv (fun ϕ ↦ f (p.1, ϕ)) ψ) p.2) = phaseDerivTheta (phaseDerivTheta f) from
          funext fun _ ↦ by simp only [phaseDerivTheta_apply],
        integral_phaseTorus_eq (continuous_phaseDerivTheta (isSmoothPhase_one_phaseDerivTheta hf))]
      have hslice : ∀ x : SpatialTorus,
          (∫ θ : AngleCircle, phaseDerivTheta (phaseDerivTheta f) (x, θ)) = 0 := fun x ↦ by
        simp_rw [phaseDerivTheta_apply (phaseDerivTheta f)]
        exact integral_addCircleDeriv_eq_zero ((isSmoothPhase_one_phaseDerivTheta hf).angleSlice x)
      simp_rw [hslice, integral_zero, mul_zero]
    have hI4 : (∫ p : PhaseTorus, χ * ∑ r : Fin 2, torusPartDeriv (fun y ↦ f (y, p.2) *
        ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1)) r p.1) = 0 := by
      rw [integral_const_mul, integral_phaseTorus_eq_symm (by
        exact continuous_finsetSum _ fun r _ ↦ by
            rw [show (fun p : PhaseTorus ↦ torusPartDeriv (fun y ↦ f (y, p.2) *
                ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1)) r p.1) = fun p ↦
                torusPartDeriv (fun y ↦ f (y, p.2)) r p.1 *
                  ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (p.1 - (ξ₀ m).1) +
                f p * ∑ m ∈ Finset.univ.erase i,
                  torusPartDeriv (torusPartDeriv u r) r (p.1 - (ξ₀ m).1) from funext fun p ↦
              torusPartDeriv_mul_sum_partDeriv_sub (Finset.univ.erase i)
                ((isSmoothSpatial_iff 1 _).1 ((hf.of_le one_le_two).spatialSlice p.2)) hu
                (fun m ↦ (ξ₀ m).1) r p.1]
            have hu1 : ContDiff ℝ 1 (torusLift u) :=
              (isSmoothSpatial_iff 1 u).1 (hu.of_le one_le_two)
            exact Continuous.add (Continuous.mul
              (by simpa [Function.comp_def, Function.update_idem, Function.update_self, f] using
                (continuous_nParticle_partDeriv hF i r).comp hupd_cont)
              (continuous_finsetSum _ fun m _ ↦
                (continuous_torusPartDeriv hu1 r).comp (continuous_fst.sub continuous_const)))
              (hf.continuous.mul (continuous_finsetSum _ fun m _ ↦ (continuous_torusPartDeriv
                ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) r).comp
                (continuous_fst.sub continuous_const))))]
      have hslice : ∀ θ : AngleCircle, (∫ x : SpatialTorus, ∑ r : Fin 2, torusPartDeriv
          (fun y ↦ f (y, θ) * ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1))
          r x) = 0 := fun θ ↦ by
        have hcd : ∀ r : Fin 2, ContDiff ℝ 1 (torusLift fun y : SpatialTorus ↦
            f (y, θ) * ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1)) :=
          fun r ↦ contDiff_torusLift_mul_local
            ((isSmoothSpatial_iff 1 _).1 ((hf.of_le one_le_two).spatialSlice θ))
            (by
              rw [show torusLift (fun y : SpatialTorus ↦
                  ∑ m ∈ Finset.univ.erase i, torusPartDeriv u r (y - (ξ₀ m).1)) = fun z ↦
                  ∑ m ∈ Finset.univ.erase i, torusLift (fun y ↦ torusPartDeriv u r (y - (ξ₀ m).1)) z
                from funext fun _ ↦ by simp [torusLift_apply]]
              exact ContDiff.sum fun m _ ↦ contDiff_torusLift_sub_const
                ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) (ξ₀ m).1)
        rw [integral_finsetSum Finset.univ fun r _ ↦
          (continuous_torusPartDeriv (hcd r) r).integrable_of_hasCompactSupport
            (.of_compactSpace _)]
        exact Finset.sum_eq_zero fun r _ ↦ integral_torusPartDeriv_eq_zero (hcd r) r
      simp_rw [hslice, integral_zero, mul_zero]
    rw [hI1, hI2, hI3, hI4]; ring
  simp_rw [hinner, integral_zero]

private lemma integral_nParticle_zero_advection (v₀ : ℝ) {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F) (ξ₁ : PhaseTorus) :
    let f : PhaseTorus → ℝ := fun p ↦ ∫ η : Fin (k + 1) → PhaseTorus, F (Fin.cons p η)
    (∫ η : Fin (k + 1) → PhaseTorus, -v₀ * ∑ r : Fin 2,
        torusPartDeriv (fun y ↦ F (Fin.cons (y, ξ₁.2) η)) r ξ₁.1 *
          (orientationVec ξ₁.2).ofLp r) =
      -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ₁ := by
  intro f
  have : OpensMeasurableSpace PhaseTorus := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin (k + 1) → PhaseTorus) := Pi.opensMeasurableSpace
  have hF_cont : Continuous F := continuous_of_isSmoothNParticle hF
  have hp1 := continuous_nParticle_cons_partDeriv1 hF ξ₁.2
  rw [integral_const_mul, phaseDivX_apply]
  congr 1
  have hterm_int : ∀ r : Fin 2, Integrable (fun η : Fin (k + 1) → PhaseTorus ↦
      torusPartDeriv (fun y ↦ F (Fin.cons (y, ξ₁.2) η)) r ξ₁.1 *
        (orientationVec ξ₁.2).ofLp r) volume := fun r ↦
    (((hp1 r).comp (continuous_const.prodMk continuous_id)).mul
      continuous_const).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_mul_const]
  rw [show (fun x : SpatialTorus ↦ (f (x, ξ₁.2) • orientationVec ξ₁.2).ofLp r) =
      fun x ↦ (orientationVec ξ₁.2).ofLp r * f (x, ξ₁.2) from
    funext fun _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, mul_comm],
    torusPartDeriv_const_mul_left, mul_comm]
  congr 1
  have hcd : ∀ η : Fin (k + 1) → PhaseTorus,
      ContDiff ℝ 1 (torusLift fun y ↦ F (Fin.cons (y, ξ₁.2) η)) :=
    contDiff_torusLift_cons_slice hF ξ₁.2
  exact (torusPartDeriv_integral_compact (g := fun y η ↦ F (Fin.cons (y, ξ₁.2) η))
    (hF_cont.comp ((continuous_fst.prodMk continuous_const).finCons continuous_snd))
    hcd (hp1 r) ξ₁.1).symm

private lemma integral_nParticle_zero_laplacianX (DT : ℝ) {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F) (ξ₁ : PhaseTorus) :
    let f : PhaseTorus → ℝ := fun p ↦ ∫ η : Fin (k + 1) → PhaseTorus, F (Fin.cons p η)
    (∫ η : Fin (k + 1) → PhaseTorus, DT * ∑ r : Fin 2,
        torusPartDeriv (fun y ↦
          torusPartDeriv (fun z ↦ F (Fin.cons (z, ξ₁.2) η)) r y) r ξ₁.1) =
      DT * phaseLaplacianX f ξ₁ := by
  intro f
  have : OpensMeasurableSpace PhaseTorus := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin (k + 1) → PhaseTorus) := Pi.opensMeasurableSpace
  have hF_cont : Continuous F := continuous_of_isSmoothNParticle hF
  have hp1 := continuous_nParticle_cons_partDeriv1 hF ξ₁.2
  have hp2 := continuous_nParticle_cons_partDeriv2 hF ξ₁.2
  rw [integral_const_mul, phaseLaplacianX_apply]
  congr 1
  have hterm_int : ∀ r : Fin 2, Integrable (fun η : Fin (k + 1) → PhaseTorus ↦
      torusPartDeriv (fun y ↦ torusPartDeriv (fun z ↦ F (Fin.cons (z, ξ₁.2) η)) r y) r ξ₁.1)
      volume := fun r ↦
    ((hp2 r).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hcd1 : ∀ η : Fin (k + 1) → PhaseTorus,
      ContDiff ℝ 1 (torusLift fun y ↦ F (Fin.cons (y, ξ₁.2) η)) :=
    contDiff_torusLift_cons_slice hF ξ₁.2
  have hcd2 : ∀ η : Fin (k + 1) → PhaseTorus,
      ContDiff ℝ 1 (torusLift fun y ↦ torusPartDeriv (fun z ↦ F (Fin.cons (z, ξ₁.2) η)) r y) :=
    fun η ↦ by
      have hs := (isSmoothPhase_slice_nParticle hF 0 (Fin.cons ξ₁ η)).spatialSlice ξ₁.2
      rw [show (fun z ↦ F (Function.update (Fin.cons ξ₁ η) 0 (z, ξ₁.2))) =
          fun z ↦ F (Fin.cons (z, ξ₁.2) η) from
        funext fun z ↦ congrArg F (hcons_upd_zero ξ₁ z ξ₁.2 η)] at hs
      exact (isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hs r)
  have hinner : torusPartDeriv (fun x ↦ f (x, ξ₁.2)) r =
      fun y ↦ ∫ η : Fin (k + 1) → PhaseTorus,
        torusPartDeriv (fun z ↦ F (Fin.cons (z, ξ₁.2) η)) r y := funext fun y ↦
    torusPartDeriv_integral_compact (g := fun z η ↦ F (Fin.cons (z, ξ₁.2) η))
      (hF_cont.comp ((continuous_fst.prodMk continuous_const).finCons continuous_snd))
      hcd1 (hp1 r) y
  rw [hinner]
  exact (torusPartDeriv_integral_compact
    (g := fun y η ↦ torusPartDeriv (fun z ↦ F (Fin.cons (z, ξ₁.2) η)) r y)
    (hp1 r) hcd2 (hp2 r) ξ₁.1).symm

private lemma integral_nParticle_zero_laplacianTheta (DR : ℝ) {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F) (ξ₁ : PhaseTorus) :
    let f : PhaseTorus → ℝ := fun p ↦ ∫ η : Fin (k + 1) → PhaseTorus, F (Fin.cons p η)
    (∫ η : Fin (k + 1) → PhaseTorus,
        DR * addCircleDeriv (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Fin.cons (ξ₁.1, ϕ) η)) ψ) ξ₁.2) =
      DR * phaseLaplacianTheta f ξ₁ := by
  intro f
  have : OpensMeasurableSpace PhaseTorus := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin (k + 1) → PhaseTorus) := Pi.opensMeasurableSpace
  have hF_cont : Continuous F := continuous_of_isSmoothNParticle hF
  have hth1 := continuous_nParticle_cons_thetaDeriv1 hF ξ₁.1
  have hth2 := continuous_nParticle_cons_thetaDeriv2 hF ξ₁.1
  rw [integral_const_mul, phaseLaplacianTheta_apply]
  congr 1
  have hcd_F_th : ∀ η : Fin (k + 1) → PhaseTorus,
      ContDiff ℝ 1 fun s : ℝ ↦ F (Fin.cons (ξ₁.1, (s : AngleCircle)) η) := fun η ↦ by
    have hs := ((isSmoothPhase_slice_nParticle hF 0 (Fin.cons ξ₁ η)).of_le one_le_two).angleSlice
      ξ₁.1
    simpa [hcons_upd_zero] using hs
  have hinner : (fun θ : AngleCircle ↦ addCircleDeriv (fun ϕ ↦ f (ξ₁.1, ϕ)) θ) =
      fun θ ↦ ∫ η : Fin (k + 1) → PhaseTorus,
        addCircleDeriv (fun ϕ ↦ F (Fin.cons (ξ₁.1, ϕ) η)) θ := funext fun θ ↦
    addCircleDeriv_integral_compact (g := fun ϕ η ↦ F (Fin.cons (ξ₁.1, ϕ) η))
      (hF_cont.comp ((continuous_const.prodMk continuous_fst).finCons continuous_snd))
      hcd_F_th hth1 θ
  rw [hinner]
  refine (addCircleDeriv_integral_compact
    (g := fun ψ η ↦ addCircleDeriv (fun ϕ ↦ F (Fin.cons (ξ₁.1, ϕ) η)) ψ)
    hth1 (fun η ↦ ?_) hth2 ξ₁.2).symm
  have hs := isSmoothPhase_one_phaseDerivTheta (isSmoothPhase_slice_nParticle hF 0 (Fin.cons ξ₁ η))
  have heq : (fun s : ℝ ↦ addCircleDeriv (fun ϕ ↦ F (Fin.cons (ξ₁.1, ϕ) η)) (s : AngleCircle)) =
      fun s : ℝ ↦ phaseDerivTheta (fun p ↦ F (Function.update (Fin.cons ξ₁ η) 0 p))
        (ξ₁.1, (s : AngleCircle)) := funext fun s ↦ by
    rw [phaseDerivTheta_apply]; congr 1; funext ϕ
    exact congrArg F (hcons_upd_zero ξ₁ ξ₁.1 ϕ η).symm
  rw [heq]; exact hs.angleSlice ξ₁.1

/-- Two-particle marginal `F₂(ξ₁, ξ₂) = ∫_{Υ^k} F(ξ₁, ξ₂, ζ) dζ` of a `(k + 2)`-particle
phase-space density on `PhaseTorus`. -/
def twoParticleMarginal {k : ℕ} (F : (Fin (k + 2) → PhaseTorus) → ℝ)
    (q : PhaseTorus × PhaseTorus) : ℝ :=
  ∫ ζ : Fin k → PhaseTorus, F (Fin.cons q.1 (Fin.cons q.2 ζ))

theorem twoParticleMarginal_def {k : ℕ} (F : (Fin (k + 2) → PhaseTorus) → ℝ) :
    twoParticleMarginal F =
      fun q ↦ ∫ ζ : Fin k → PhaseTorus, F (Fin.cons q.1 (Fin.cons q.2 ζ)) := by
  rfl

@[simp, grind =]
theorem twoParticleMarginal_apply {k : ℕ} (F : (Fin (k + 2) → PhaseTorus) → ℝ)
    (q : PhaseTorus × PhaseTorus) :
    twoParticleMarginal F q =
      ∫ ζ : Fin k → PhaseTorus, F (Fin.cons q.1 (Fin.cons q.2 ζ)) := by
  rfl

private lemma continuous_spatialGrad_of_isSmooth {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 1 u) : Continuous (spatialGrad u) := by
  have hu1 : ContDiff ℝ 1 (torusLift u) := (isSmoothSpatial_iff 1 u).1 hu
  rw [show spatialGrad u = fun y ↦ WithLp.toLp 2 fun j ↦ torusPartDeriv u j y from
    funext fun y ↦ by ext j; simp [spatialGrad_apply_coord]]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    (continuous_pi fun j ↦ continuous_torusPartDeriv hu1 j)

private lemma integral_nParticle_pairGrad_perm {k : ℕ} {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 1 u) {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : Continuous F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin (k + 2))) (ξ : Fin (k + 2) → PhaseTorus), F (ξ ∘ σ) = F ξ)
    (ξ₁ : PhaseTorus) (j : Fin (k + 1)) :
    (∫ η : Fin (k + 1) → PhaseTorus, F (Fin.cons ξ₁ η) • spatialGrad u (ξ₁.1 - (η j).1)) =
      ∫ ξ₂ : PhaseTorus, twoParticleMarginal F (ξ₁, ξ₂) • spatialGrad u (ξ₁.1 - ξ₂.1) := by
  have : OpensMeasurableSpace PhaseTorus := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin k → PhaseTorus) := Pi.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin (k + 1) → PhaseTorus) := Pi.opensMeasurableSpace
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 j
  have hmp_perm := volume_measurePreserving_piCongrLeft (fun _ : Fin (k + 1) ↦ PhaseTorus) σ
  have hF_perm : ∀ η : Fin (k + 1) → PhaseTorus,
      F (Fin.cons ξ₁ (fun m ↦ η (σ.symm m))) = F (Fin.cons ξ₁ η) := fun η ↦ by
    let τ : Equiv.Perm (Fin (k + 2)) :=
      { toFun := Fin.cases 0 (fun m ↦ Fin.succ (σ.symm m))
        invFun := Fin.cases 0 (fun m ↦ Fin.succ (σ m))
        left_inv := fun m ↦ by cases m using Fin.cases <;> simp [σ]
        right_inv := fun m ↦ by cases m using Fin.cases <;> simp [σ] }
    have hcomp : Fin.cons ξ₁ (fun m ↦ η (σ.symm m)) = Fin.cons ξ₁ η ∘ τ := by
      funext m; cases m using Fin.cases <;> simp [τ]
    rw [hcomp, hF_symm]
  rw [← hmp_perm.integral_comp']
  have hperm_int : (∫ η : Fin (k + 1) → PhaseTorus,
        F (Fin.cons ξ₁ (MeasurableEquiv.piCongrLeft (fun _ ↦ PhaseTorus) σ η)) •
          spatialGrad u (ξ₁.1 -
            (MeasurableEquiv.piCongrLeft (fun _ ↦ PhaseTorus) σ η j).1)) =
      ∫ η : Fin (k + 1) → PhaseTorus,
        F (Fin.cons ξ₁ η) • spatialGrad u (ξ₁.1 - (η 0).1) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
    dsimp only
    have hpi : MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ PhaseTorus) σ η =
        fun m ↦ η (σ.symm m) := funext fun m ↦ by
      simp only [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply, eq_rec_constant]
    rw [hpi, hF_perm η]
    simp only [Equiv.symm_swap, Equiv.swap_apply_right, σ]
  rw [hperm_int, ← (volume_preserving_piFinSuccAbove
    (fun _ : Fin (k + 1) ↦ PhaseTorus) 0).symm.integral_comp']
  have hcons_int : (∫ p : PhaseTorus × (Fin k → PhaseTorus),
        F (Fin.cons ξ₁ ((MeasurableEquiv.piFinSuccAbove
            (fun _ ↦ PhaseTorus) 0).symm p)) •
          spatialGrad u (ξ₁.1 - ((MeasurableEquiv.piFinSuccAbove
            (fun _ ↦ PhaseTorus) 0).symm p 0).1)) =
      ∫ p : PhaseTorus × (Fin k → PhaseTorus),
        F (Fin.cons ξ₁ (Fin.cons p.1 p.2)) • spatialGrad u (ξ₁.1 - p.1.1) :=
    integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by
      simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Fin.insertNth_zero]; rfl)
  have hc_prod : Continuous fun p : PhaseTorus × (Fin k → PhaseTorus) ↦
      F (Fin.cons ξ₁ (Fin.cons p.1 p.2)) • spatialGrad u (ξ₁.1 - p.1.1) :=
    (hF.comp (continuous_const.finCons (continuous_fst.finCons continuous_snd))).smul
      ((continuous_spatialGrad_of_isSmooth hu).comp
        (continuous_const.sub (continuous_fst.comp continuous_fst)))
  rw [hcons_int, Measure.volume_eq_prod,
    integral_prod _ (hc_prod.integrable_of_hasCompactSupport (.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ₂ ↦ ?_)
  exact integral_smul_const (fun ζ : Fin k → PhaseTorus ↦ F (Fin.cons ξ₁ (Fin.cons ξ₂ ζ)))
    (spatialGrad u (ξ₁.1 - ξ₂.1))

/-- Standalone vector-flux identity: for an indistinguishable
continuous `(k + 2)`-particle density `F` and a `C¹` pair potential `u` (with `ℓ = 1`),
integrating `χ F(ξ₁, η) ∑_j ∇_{x₁} u(x₁ - x_{j+2})` over `η : Fin (k + 1) → PhaseTorus`
equals `bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F) ξ₁` directly in `Vec2`. -/
theorem integral_nParticle_pairGrad_eq_bbgkyInteractionFlux (χ : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 1 u) {k : ℕ} {F : (Fin (k + 2) → PhaseTorus) → ℝ}
    (hF : Continuous F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin (k + 2))) (ξ : Fin (k + 2) → PhaseTorus), F (ξ ∘ σ) = F ξ)
    (ξ₁ : PhaseTorus) :
    χ • ∫ η : Fin (k + 1) → PhaseTorus,
        F (Fin.cons ξ₁ η) •
          (∑ j : Fin (k + 1), spatialGrad (fun x ↦ u (x - (η j).1)) ξ₁.1) =
      bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F) ξ₁ := by
  have : OpensMeasurableSpace (Fin (k + 1) → PhaseTorus) := Pi.opensMeasurableSpace
  have hgrad_c := continuous_spatialGrad_of_isSmooth hu
  have hshift : ∀ η : Fin (k + 1) → PhaseTorus,
      F (Fin.cons ξ₁ η) • (∑ j : Fin (k + 1), spatialGrad (fun x ↦ u (x - (η j).1)) ξ₁.1) =
        ∑ j : Fin (k + 1), F (Fin.cons ξ₁ η) • spatialGrad u (ξ₁.1 - (η j).1) := fun η ↦ by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg (F (Fin.cons ξ₁ η) • ·) ?_
    ext r
    simp only [spatialGrad_apply_coord, torusPartDeriv_shift_sub]
  have hint : ∀ j : Fin (k + 1), Integrable (fun η : Fin (k + 1) → PhaseTorus ↦
      F (Fin.cons ξ₁ η) • spatialGrad u (ξ₁.1 - (η j).1)) volume := fun j ↦
    ((hF.comp (continuous_const.finCons continuous_id)).smul
      (hgrad_c.comp (continuous_const.sub (continuous_fst.comp (continuous_apply j)))))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [hshift]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  simp_rw [integral_nParticle_pairGrad_perm hu hF hF_symm ξ₁, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, bbgkyInteractionFlux_apply]
  congr 2
  push_cast
  ring

/-- Tagged-particle total pair-potential interaction flux identity: for an indistinguishable
continuous `(k + 2)`-particle density `F` and an even `C¹` pair potential `u`, integrating
`χ F(ξ₁, η) ∇_{x₁} U(x₁, η)` equals `bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F) ξ₁`
directly in `Vec2`. -/
theorem integral_nParticle_totalPairPotential_grad_eq_bbgkyInteractionFlux
    (χ : ℝ) {u : SpatialTorus → ℝ} (hu : IsSmoothSpatial 1 u)
    (hu_even : ∀ z : SpatialTorus, u (-z) = u z)
    {k : ℕ} {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : Continuous F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin (k + 2))) (ξ : Fin (k + 2) → PhaseTorus), F (ξ ∘ σ) = F ξ)
    (ξ₁ : PhaseTorus) :
    χ • ∫ η : Fin (k + 1) → PhaseTorus,
        F (Fin.cons ξ₁ η) •
          spatialGrad (fun y ↦ totalPairPotential u
            (Function.update (fun m ↦ ((Fin.cons ξ₁ η : Fin (k + 2) → PhaseTorus) m).1) 0 y))
            ξ₁.1 =
      bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F) ξ₁ := by
  have hpt : ∀ η : Fin (k + 1) → PhaseTorus,
      spatialGrad (fun y ↦ totalPairPotential u
        (Function.update (fun m ↦ ((Fin.cons ξ₁ η : Fin (k + 2) → PhaseTorus) m).1) 0 y))
          ξ₁.1 =
        ∑ j : Fin (k + 1), spatialGrad (fun x ↦ u (x - (η j).1)) ξ₁.1 := fun η ↦ by
    have hs := spatialGrad_totalPairPotential_update hu hu_even
      (fun m ↦ ((Fin.cons ξ₁ η : Fin (k + 2) → PhaseTorus) m).1) 0
    simp only [Fin.cons_zero] at hs
    rw [hs]
    have huniv : (Finset.univ : Finset (Fin (k + 2))).erase 0 = Finset.univ.image Fin.succ := by
      ext m; cases m using Fin.cases <;> simp
    rw [huniv, Finset.sum_image fun a _ b _ h ↦ Fin.succ_injective _ h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext r
    simp only [Fin.cons_succ, spatialGrad_apply_coord, torusPartDeriv_shift_sub]
  simp_rw [hpt]
  exact integral_nParticle_pairGrad_eq_bbgkyInteractionFlux χ hu hF hF_symm ξ₁

private lemma integral_nParticle_pairFlux_eq_bbgky (χ : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) {k : ℕ} {F : (Fin (k + 2) → PhaseTorus) → ℝ}
    (hF : IsSmoothNParticle 2 F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin (k + 2))) (ξ : Fin (k + 2) → PhaseTorus), F (ξ ∘ σ) = F ξ)
    (ξ₁ : PhaseTorus) :
    (∫ η : Fin (k + 1) → PhaseTorus, χ * ∑ r : Fin 2, torusPartDeriv
        (fun y ↦ F (Fin.cons (y, ξ₁.2) η) * ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1))
        r ξ₁.1) =
      phaseDivX (bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F)) ξ₁ := by
  have : OpensMeasurableSpace (Fin (k + 1) → PhaseTorus) := Pi.opensMeasurableSpace
  have hF_cont : Continuous F := continuous_of_isSmoothNParticle hF
  have hu1 : ContDiff ℝ 1 (torusLift u) := (isSmoothSpatial_iff 1 u).1 (hu.of_le one_le_two)
  have hgrad_c := continuous_spatialGrad_of_isSmooth (hu.of_le one_le_two)
  have hp1 := continuous_nParticle_cons_partDeriv1 hF ξ₁.2
  have hF_y : ∀ η : Fin (k + 1) → PhaseTorus,
      ContDiff ℝ 1 (torusLift fun y ↦ F (Fin.cons (y, ξ₁.2) η)) :=
    contDiff_torusLift_cons_slice hF ξ₁.2
  have hdu : ∀ r : Fin 2, Continuous (torusPartDeriv u r) := fun r ↦
    continuous_torusPartDeriv hu1 r
  have hd2u : ∀ r : Fin 2, Continuous (torusPartDeriv (torusPartDeriv u r) r) := fun r ↦
    continuous_torusPartDeriv
      ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) r
  have hp_sub : ∀ j : Fin (k + 1),
      Continuous fun p : SpatialTorus × (Fin (k + 1) → PhaseTorus) ↦ p.1 - (p.2 j).1 := fun j ↦
    continuous_fst.sub (continuous_fst.comp ((continuous_apply j).comp continuous_snd))
  have hflux_coord : ∀ (r : Fin 2) (x : SpatialTorus),
      (bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F) (x, ξ₁.2)).ofLp r =
        χ * ∫ η : Fin (k + 1) → PhaseTorus,
          F (Fin.cons (x, ξ₁.2) η) * ∑ j : Fin (k + 1), torusPartDeriv u r (x - (η j).1) :=
    fun r x ↦ by
      rw [← integral_nParticle_pairGrad_eq_bbgkyInteractionFlux χ (hu.of_le one_le_two)
        hF_cont hF_symm (x, ξ₁.2), PiLp.smul_apply, smul_eq_mul]
      congr 1
      have hint_vec : Integrable (fun η : Fin (k + 1) → PhaseTorus ↦
          F (Fin.cons (x, ξ₁.2) η) •
            ∑ j : Fin (k + 1), spatialGrad (fun z ↦ u (z - (η j).1)) x) volume := by
        have hpt : (fun η : Fin (k + 1) → PhaseTorus ↦ F (Fin.cons (x, ξ₁.2) η) •
              ∑ j : Fin (k + 1), spatialGrad (fun z ↦ u (z - (η j).1)) x) =
            fun η ↦ F (Fin.cons (x, ξ₁.2) η) •
              ∑ j : Fin (k + 1), spatialGrad u (x - (η j).1) := funext fun η ↦ by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          ext i; simp only [spatialGrad_apply_coord, torusPartDeriv_shift_sub]
        rw [hpt]
        exact ((hF_cont.comp (continuous_const.finCons continuous_id)).smul
          (continuous_finsetSum _ fun j _ ↦
            hgrad_c.comp (continuous_const.sub (continuous_fst.comp (continuous_apply j)))))
          |>.integrable_of_hasCompactSupport (.of_compactSpace _)
      have heval : (∫ η : Fin (k + 1) → PhaseTorus, F (Fin.cons (x, ξ₁.2) η) •
            ∑ j : Fin (k + 1), spatialGrad (fun z ↦ u (z - (η j).1)) x).ofLp r =
          ∫ η : Fin (k + 1) → PhaseTorus, (F (Fin.cons (x, ξ₁.2) η) •
            ∑ j : Fin (k + 1), spatialGrad (fun z ↦ u (z - (η j).1)) x).ofLp r :=
        ((ContinuousLinearMap.proj r).comp
          (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap).integral_comp_comm hint_vec
          |>.symm
      rw [heval]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)
      simp only [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
        spatialGrad_apply_coord, torusPartDeriv_shift_sub]
  have hdiff_comm : ∀ r : Fin 2,
      torusPartDeriv (fun x ↦
        (bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F) (x, ξ₁.2)).ofLp r) r ξ₁.1 =
      χ * ∫ η : Fin (k + 1) → PhaseTorus, torusPartDeriv
        (fun y ↦ F (Fin.cons (y, ξ₁.2) η) * ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1))
        r ξ₁.1 := fun r ↦ by
    rw [show (fun x : SpatialTorus ↦
          (bbgkyInteractionFlux χ (k + 2) u (twoParticleMarginal F) (x, ξ₁.2)).ofLp r) =
        fun x ↦ χ * ∫ η : Fin (k + 1) → PhaseTorus,
          F (Fin.cons (x, ξ₁.2) η) * ∑ j : Fin (k + 1), torusPartDeriv u r (x - (η j).1) from
        funext (hflux_coord r), torusPartDeriv_const_mul_left]
    congr 1
    refine torusPartDeriv_integral_compact
      (g := fun y η ↦ F (Fin.cons (y, ξ₁.2) η) *
        ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1)) ?_ (fun η ↦ ?_) ?_ ξ₁.1
    · exact (hF_cont.comp ((continuous_fst.prodMk continuous_const).finCons continuous_snd)).mul
        (continuous_finsetSum _ fun j _ ↦ (hdu r).comp (hp_sub j))
    · refine contDiff_torusLift_mul_local (hF_y η) ?_
      rw [show torusLift (fun y : SpatialTorus ↦
            ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1)) =
          fun z ↦ ∑ j : Fin (k + 1), torusLift (fun y ↦ torusPartDeriv u r (y - (η j).1)) z from
        funext fun _ ↦ by simp [torusLift_apply]]
      exact ContDiff.sum fun j _ ↦ contDiff_torusLift_sub_const
        ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) (η j).1
    · rw [show (fun p : SpatialTorus × (Fin (k + 1) → PhaseTorus) ↦ torusPartDeriv
            (fun y ↦ F (Fin.cons (y, ξ₁.2) p.2) *
              ∑ j : Fin (k + 1), torusPartDeriv u r (y - (p.2 j).1)) r p.1) = fun p ↦
          torusPartDeriv (fun y ↦ F (Fin.cons (y, ξ₁.2) p.2)) r p.1 *
              ∑ j : Fin (k + 1), torusPartDeriv u r (p.1 - (p.2 j).1) +
            F (Fin.cons (p.1, ξ₁.2) p.2) *
              ∑ j : Fin (k + 1), torusPartDeriv (torusPartDeriv u r) r (p.1 - (p.2 j).1) from
        funext fun p ↦ torusPartDeriv_mul_sum_partDeriv_sub Finset.univ (hF_y p.2) hu
          (fun j ↦ (p.2 j).1) r p.1]
      exact ((hp1 r).mul (continuous_finsetSum _ fun j _ ↦ (hdu r).comp (hp_sub j))).add
        ((hF_cont.comp ((continuous_fst.prodMk continuous_const).finCons continuous_snd)).mul
          (continuous_finsetSum _ fun j _ ↦ (hd2u r).comp (hp_sub j)))
  have hint1 : ∀ r : Fin 2, Integrable (fun η : Fin (k + 1) → PhaseTorus ↦
      torusPartDeriv (fun y ↦ F (Fin.cons (y, ξ₁.2) η) *
        ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1)) r ξ₁.1) volume := fun r ↦ by
    rw [show (fun η : Fin (k + 1) → PhaseTorus ↦ torusPartDeriv (fun y ↦
          F (Fin.cons (y, ξ₁.2) η) * ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1))
          r ξ₁.1) = fun η ↦
        torusPartDeriv (fun y ↦ F (Fin.cons (y, ξ₁.2) η)) r ξ₁.1 *
            ∑ j : Fin (k + 1), torusPartDeriv u r (ξ₁.1 - (η j).1) +
          F (Fin.cons ξ₁ η) *
            ∑ j : Fin (k + 1), torusPartDeriv (torusPartDeriv u r) r (ξ₁.1 - (η j).1) from
      funext fun η ↦ torusPartDeriv_mul_sum_partDeriv_sub Finset.univ (hF_y η) hu
        (fun j ↦ (η j).1) r ξ₁.1]
    exact ((((hp1 r).comp (continuous_const.prodMk continuous_id)).mul
      (continuous_finsetSum _ fun j _ ↦ (hdu r).comp
        (continuous_const.sub (continuous_fst.comp (continuous_apply j))))).add
      ((hF_cont.comp (continuous_const.finCons continuous_id)).mul
        (continuous_finsetSum _ fun j _ ↦ (hd2u r).comp
          (continuous_const.sub (continuous_fst.comp
            (continuous_apply j)))))).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [phaseDivX_apply]
  simp_rw [hdiff_comm, ← Finset.mul_sum, ← integral_finsetSum Finset.univ fun r _ ↦ hint1 r,
    ← integral_const_mul]

/-- Periodic BBGKY first-hierarchy reduction: integrating the `(k + 2)`-particle Fokker–Planck
right-hand side for an indistinguishable `C²` density `F` and an even `C²` pair potential `u`
over particles `2, …, k + 2` produces the one-particle Fokker–Planck equation with interaction flux
`bbgkyInteractionFlux χ (k + 2) u F₂`. -/
theorem integral_nParticleFokkerPlanckRHS_eq_bbgky (v₀ DT DR χ : ℝ) {u : SpatialTorus → ℝ}
    (hu : IsSmoothSpatial 2 u) (hu_even : ∀ z : SpatialTorus, u (-z) = u z) {k : ℕ}
    {F : (Fin (k + 2) → PhaseTorus) → ℝ} (hF : IsSmoothNParticle 2 F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin (k + 2))) (ξ : Fin (k + 2) → PhaseTorus),
      F (ξ ∘ σ) = F ξ) (ξ₁ : PhaseTorus) :
    let f : PhaseTorus → ℝ := fun p ↦ ∫ η : Fin (k + 1) → PhaseTorus, F (Fin.cons p η)
    let F₂ : PhaseTorus × PhaseTorus → ℝ :=
      fun q ↦ ∫ ζ : Fin k → PhaseTorus, F (Fin.cons q.1 (Fin.cons q.2 ζ))
    (∫ η : Fin (k + 1) → PhaseTorus, nParticleFokkerPlanckRHS v₀ DT DR χ u F (Fin.cons ξ₁ η)) =
      -v₀ * phaseDivX (fun η ↦ f η • orientationVec η.2) ξ₁ +
        DT * phaseLaplacianX f ξ₁ +
        DR * phaseLaplacianTheta f ξ₁ +
        phaseDivX (bbgkyInteractionFlux χ (k + 2) u F₂) ξ₁ := by
  intro f F₂
  have : OpensMeasurableSpace PhaseTorus := Prod.opensMeasurableSpace
  have : OpensMeasurableSpace (Fin (k + 1) → PhaseTorus) := Pi.opensMeasurableSpace
  have hF_cont : Continuous F := continuous_of_isSmoothNParticle hF
  have hu1 : ContDiff ℝ 1 (torusLift u) := (isSmoothSpatial_iff 1 u).1 (hu.of_le one_le_two)
  simp_rw [nParticleFokkerPlanckRHS_eq_sum_nParticleSingleTerm]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_nParticle_term v₀ DT DR χ hu hu_even hF ξ₁ i,
    Fin.sum_univ_succ]
  simp_rw [integral_nParticle_succ_eq_zero v₀ DT DR χ hu hu_even hF ξ₁,
    Finset.sum_const_zero, add_zero]
  have hpt0 : (fun η : Fin (k + 1) → PhaseTorus ↦
      nParticleSingleTerm v₀ DT DR χ u F (Fin.cons ξ₁ η) 0) = fun η ↦
      -v₀ * ∑ r : Fin 2,
          torusPartDeriv (fun y ↦ F (Fin.cons (y, ξ₁.2) η)) r ξ₁.1 *
            (orientationVec ξ₁.2).ofLp r +
        DT * ∑ r : Fin 2,
          torusPartDeriv (fun y ↦
            torusPartDeriv (fun z ↦ F (Fin.cons (z, ξ₁.2) η)) r y) r ξ₁.1 +
        DR * addCircleDeriv (fun ψ ↦
          addCircleDeriv (fun ϕ ↦ F (Fin.cons (ξ₁.1, ϕ) η)) ψ) ξ₁.2 +
        χ * ∑ r : Fin 2, torusPartDeriv (fun y ↦
          F (Fin.cons (y, ξ₁.2) η) * ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1))
          r ξ₁.1 := funext fun η ↦ by
    rw [nParticleSingleTerm_eq v₀ DT DR χ hu hu_even hF (Fin.cons ξ₁ η) 0]
    simp_rw [Fin.cons_zero, hcons_upd_zero]
    congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1; funext y; congr 1
    have huniv : (Finset.univ : Finset (Fin (k + 2))).erase 0 = Finset.univ.image Fin.succ := by
      ext m; cases m using Fin.cases <;> simp
    rw [huniv, Finset.sum_image fun a _ b _ h ↦ Fin.succ_injective _ h]
    exact Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hpt0]
  have hp1 := continuous_nParticle_cons_partDeriv1 hF ξ₁.2
  have hp2 := continuous_nParticle_cons_partDeriv2 hF ξ₁.2
  have hth2 := continuous_nParticle_cons_thetaDeriv2 hF ξ₁.1
  have hcA : Continuous fun η : Fin (k + 1) → PhaseTorus ↦ -v₀ * ∑ r : Fin 2,
      torusPartDeriv (fun y ↦ F (Fin.cons (y, ξ₁.2) η)) r ξ₁.1 *
        (orientationVec ξ₁.2).ofLp r :=
    continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      ((hp1 r).comp (continuous_const.prodMk continuous_id)).mul continuous_const)
  have hcB : Continuous fun η : Fin (k + 1) → PhaseTorus ↦ DT * ∑ r : Fin 2,
      torusPartDeriv (fun y ↦ torusPartDeriv (fun z ↦ F (Fin.cons (z, ξ₁.2) η)) r y) r ξ₁.1 :=
    continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      (hp2 r).comp (continuous_const.prodMk continuous_id))
  have hcC : Continuous fun η : Fin (k + 1) → PhaseTorus ↦
      DR * addCircleDeriv (fun ψ ↦ addCircleDeriv (fun ϕ ↦ F (Fin.cons (ξ₁.1, ϕ) η)) ψ) ξ₁.2 :=
    continuous_const.mul (hth2.comp (continuous_const.prodMk continuous_id))
  have hcD : Continuous fun η : Fin (k + 1) → PhaseTorus ↦ χ * ∑ r : Fin 2, torusPartDeriv
      (fun y ↦ F (Fin.cons (y, ξ₁.2) η) * ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1))
      r ξ₁.1 := by
    have hF_y : ∀ η : Fin (k + 1) → PhaseTorus,
        ContDiff ℝ 1 (torusLift fun y ↦ F (Fin.cons (y, ξ₁.2) η)) :=
      contDiff_torusLift_cons_slice hF ξ₁.2
    rw [show (fun η : Fin (k + 1) → PhaseTorus ↦ χ * ∑ r : Fin 2, torusPartDeriv (fun y ↦
          F (Fin.cons (y, ξ₁.2) η) * ∑ j : Fin (k + 1), torusPartDeriv u r (y - (η j).1)) r ξ₁.1) =
        fun η ↦ χ * ∑ r : Fin 2, (torusPartDeriv (fun y ↦ F (Fin.cons (y, ξ₁.2) η)) r ξ₁.1 *
            ∑ j : Fin (k + 1), torusPartDeriv u r (ξ₁.1 - (η j).1) +
          F (Fin.cons ξ₁ η) *
            ∑ j : Fin (k + 1), torusPartDeriv (torusPartDeriv u r) r (ξ₁.1 - (η j).1)) from
      funext fun η ↦ by
        congr 1; exact Finset.sum_congr rfl fun r _ ↦
          torusPartDeriv_mul_sum_partDeriv_sub Finset.univ (hF_y η) hu (fun j ↦ (η j).1) r ξ₁.1]
    exact continuous_const.mul (continuous_finsetSum _ fun r _ ↦
      (((hp1 r).comp (continuous_const.prodMk continuous_id)).mul (continuous_finsetSum _ fun j _ ↦
        (continuous_torusPartDeriv hu1 r).comp
          (continuous_const.sub (continuous_fst.comp (continuous_apply j))))).add
        ((hF_cont.comp (continuous_pi fun m ↦ by
          cases m using Fin.cases with
          | zero => exact continuous_const
          | succ j => exact continuous_apply j)).mul
          (continuous_finsetSum _ fun j _ ↦ (continuous_torusPartDeriv
            ((isSmoothSpatial_iff 1 _).1 (isSmoothSpatial_one_torusPartDeriv hu r)) r).comp
            (continuous_const.sub (continuous_fst.comp (continuous_apply j))))))
  have hiA := hcA.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hiB := hcB.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hiC := hcC.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hiD := hcD.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have eCD := integral_add ((hiA.add hiB).add hiC) hiD
  have eBC := integral_add (hiA.add hiB) hiC
  have eAB := integral_add hiA hiB
  simp only [Pi.add_apply] at eCD eBC
  rw [eCD, eBC, eAB, integral_nParticle_zero_advection v₀ hF ξ₁,
    integral_nParticle_zero_laplacianX DT hF ξ₁, integral_nParticle_zero_laplacianTheta DR hF ξ₁,
    integral_nParticle_pairFlux_eq_bbgky χ hu hF hF_symm ξ₁]
  rfl

end Papers.arxiv_2110_07054
end
