module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose Guadalupe Romero, Bowen Yi, "Immersion
   and invariance orbital stabilization of underactuated mechanical systems with collocated
   pre-feedback", arXiv:2109.06724 (v2), https://arxiv.org/abs/2109.06724. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LyapunovComparison
public import PaperLib.Analysis.ODE.OmegaLimitCompact
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Papers.arxiv_2109_06724.Defs
public import Papers.arxiv_2109_06724.ImmersionDesign
public import Papers.arxiv_2109_06724.TargetPotentialWell

/-!
# Damped Port-Hamiltonian Comparison System

Formalizes the damped port-Hamiltonian system (`\eqref{aux_syst}`, Section 3, lines 612–626) from
Romero and Yi (`arXiv:2109.06724v2`), introduced in the proof of **Y1** to exhibit the strict
Lyapunov dissipation structure `dℋ/dt = -r ‖∇ℋ(η)‖²` and local asymptotic stability of `(ξ₁*, 0)`
inside the potential well `(a_min, b_min)` under standard Lean axioms.

## Main declarations

- `IIOrbitalDesign.targetHamiltonianGrad`: coordinate gradient `∇ℋ(η)` of
  `ℋ(η) = ½ m(η₁) η₂² + U(η₁)`.
- `IIOrbitalDesign.dampedPortHamiltonianField`: damped port-Hamiltonian vector field
  `[J(η) - r I₂] ∇ℋ(η)` (`\eqref{aux_syst}`).
- `IIOrbitalDesign.dampedPortHamiltonianField_zero_eq_targetVectorField`: recovery of
  `targetVectorField` at `r = 0`.
- `IIOrbitalDesign.dampedPortHamiltonianField_lyapunov_deriv`: exact dissipation identity
  `dℋ(η(t))/dt = -r ‖∇ℋ(η(t))‖²`.
- `IIOrbitalDesign.dampedPortHamiltonianField_equilibrium_iff_in_well`: uniqueness of the
  equilibrium `(ξ₁*, 0)` in `(a_min, b_min)` for `r > 0`.
- `IIOrbitalDesign.dampedPortHamiltonianField_asymptotic_stability_in_well`: forward well trapping,
  energy monotonicity, and convergence `η(t) → (ξ₁*, 0)` for sub-barrier trajectories.

## Source correspondence

- Section 3 (`\label{sec4}`, `\eqref{aux_syst}`, lines 612–626) of `arXiv:2109.06724v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_06724

open Filter Topology
open scoped Matrix NNReal

namespace IIOrbitalDesign

variable {sys : Underactuated2DOFSystem} (design : IIOrbitalDesign sys)

/-- Coordinate gradient `∇ℋ(η)` of `ℋ(η) = ½ m(η₁) η₂² + U(η₁)` on `dom`. -/
noncomputable def targetHamiltonianGrad (η : StateVec 2) : StateVec 2 :=
  statePt2 (-design.m_fn (η 0) * (design.beta (η 0) * (η 1) ^ 2 + design.rho (η 0)))
    (design.m_fn (η 0) * η 1)

theorem targetHamiltonianGrad_def (η : StateVec 2) :
    design.targetHamiltonianGrad η =
      statePt2 (-design.m_fn (η 0) * (design.beta (η 0) * (η 1) ^ 2 + design.rho (η 0)))
        (design.m_fn (η 0) * η 1) := by rfl

@[simp] theorem targetHamiltonianGrad_apply_0 (η : StateVec 2) :
    design.targetHamiltonianGrad η 0 =
      -design.m_fn (η 0) * (design.beta (η 0) * (η 1) ^ 2 + design.rho (η 0)) := by
  simp [targetHamiltonianGrad_def]

@[simp] theorem targetHamiltonianGrad_apply_1 (η : StateVec 2) :
    design.targetHamiltonianGrad η 1 = design.m_fn (η 0) * η 1 := by
  simp [targetHamiltonianGrad_def]

/-- Damped port-Hamiltonian vector field `[J(η) - r I₂] ∇ℋ(η)` (`\eqref{aux_syst}`). -/
noncomputable def dampedPortHamiltonianField (r : ℝ) (η : StateVec 2) : StateVec 2 :=
  mulVecState (design.targetSymplecticMat η - r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (design.targetHamiltonianGrad η)

theorem dampedPortHamiltonianField_def (r : ℝ) (η : StateVec 2) :
    design.dampedPortHamiltonianField r η =
      mulVecState (design.targetSymplecticMat η - r • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (design.targetHamiltonianGrad η) := by rfl

@[simp] theorem dampedPortHamiltonianField_apply_0 (r : ℝ) (η : StateVec 2) :
    design.dampedPortHamiltonianField r η 0 = -r * design.targetHamiltonianGrad η 0 +
      (1 / design.m_fn (η 0)) * design.targetHamiltonianGrad η 1 := by
  simp [dampedPortHamiltonianField_def, mulVecState_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]

@[simp] theorem dampedPortHamiltonianField_apply_1 (r : ℝ) (η : StateVec 2) :
    design.dampedPortHamiltonianField r η 1 =
      -(1 / design.m_fn (η 0)) * design.targetHamiltonianGrad η 0 -
        r * design.targetHamiltonianGrad η 1 := by
  simp [dampedPortHamiltonianField_def, mulVecState_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  ring

/-- At zero damping `r = 0`, `dampedPortHamiltonianField` coincides with `targetVectorField` on
`dom`. -/
theorem dampedPortHamiltonianField_zero_eq_targetVectorField {η : StateVec 2}
    (hdom : η 0 ∈ design.dom) :
    design.dampedPortHamiltonianField 0 η = design.targetVectorField η := by
  rw [design.target_hamiltonian_representation hdom, dampedPortHamiltonianField_def, zero_smul,
    sub_zero, targetHamiltonianGrad_def]

/-- Exact Lyapunov dissipation identity `dℋ(η(t))/dt = -r ‖∇ℋ(η(t))‖²` along trajectories in `dom`.
-/
theorem dampedPortHamiltonianField_lyapunov_deriv {r : ℝ} {η : ℝ → StateVec 2} {t : ℝ}
    (hdom : η t 0 ∈ design.dom)
    (hη : HasDerivAt η (design.dampedPortHamiltonianField r (η t)) t) :
    HasDerivAt (fun s ↦ design.targetHamiltonian (η s))
      (-r * ‖design.targetHamiltonianGrad (η t)‖ ^ 2) t := by
  have h0 := (hasDerivAt_stateVec_iff.mp hη) 0
  have h1 := (hasDerivAt_stateVec_iff.mp hη) 1
  have hm : HasDerivAt design.m_fn (-2 * design.beta (η t 0) * design.m_fn (η t 0)) (η t 0) := by
    rw [beta_def]; exact design.hasDerivAt_m (η t 0) hdom
  have hU : HasDerivAt design.U_fn (-design.rho (η t 0) * design.m_fn (η t 0)) (η t 0) := by
    rw [rho_def, neg_neg]; exact design.hasDerivAt_U (η t 0) hdom
  have hsq : HasDerivAt (fun s ↦ (η s 1) ^ 2)
      (design.dampedPortHamiltonianField r (η t) 1 * η t 1 +
        η t 1 * design.dampedPortHamiltonianField r (η t) 1) t := by
    simpa [sq] using h1.fun_mul h1
  have hkin := (((hm.comp t h0).fun_mul hsq).const_mul (1 / 2)).fun_add (hU.comp t h0)
  have hnorm : ‖design.targetHamiltonianGrad (η t)‖ ^ 2 =
      (design.targetHamiltonianGrad (η t) 0) ^ 2 + (design.targetHamiltonianGrad (η t) 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  convert hkin using 1
  · ext s; dsimp only [Function.comp_apply]; rw [design.targetHamiltonian_def]; ring
  · dsimp only [Function.comp_apply]
    rw [hnorm, dampedPortHamiltonianField_apply_0, dampedPortHamiltonianField_apply_1,
      targetHamiltonianGrad_apply_0, targetHamiltonianGrad_apply_1]
    have hm_ne := (design.m_pos (η t 0) hdom).ne'; field_simp [hm_ne]; ring

/-- Inside `(a_min, b_min)` with `r > 0`, `(ξ₁*, 0)` is the unique equilibrium of
`dampedPortHamiltonianField r`, and `-r ‖∇ℋ(η)‖² < 0` at every non-equilibrium state. -/
theorem dampedPortHamiltonianField_equilibrium_iff_in_well {r : ℝ} (hr : 0 < r) {η : StateVec 2}
    (hη : η 0 ∈ Set.Ioo design.a_min design.b_min) :
    (design.dampedPortHamiltonianField r η = 0 ↔ η = statePt2 design.ξ₁_star 0) ∧
      (η ≠ statePt2 design.ξ₁_star 0 → -r * ‖design.targetHamiltonianGrad η‖ ^ 2 < 0) := by
  have hm_pos := design.m_pos (η 0) (design.Icc_sub_dom ⟨hη.1.le, hη.2.le⟩)
  have hdom_s := design.Icc_sub_dom ⟨design.a_min_lt.le, design.lt_b_min.le⟩
  have hmin : IsLocalMin design.U_fn design.ξ₁_star :=
    Filter.eventually_of_mem (design.dom_open.mem_nhds hdom_s) design.U_min_le
  have hdU_s : -design.rho design.ξ₁_star * design.m_fn design.ξ₁_star = 0 := by
    rw [rho_def, neg_neg, ← (design.hasDerivAt_U _ hdom_s).deriv]; exact hmin.deriv_eq_zero
  have hρ_star := neg_eq_zero.mp ((mul_eq_zero.mp hdU_s).resolve_right (design.m_pos _ hdom_s).ne')
  have hgrad_iff : design.targetHamiltonianGrad η = 0 ↔ η = statePt2 design.ξ₁_star 0 := by
    refine ⟨fun hg ↦ ?_, fun h ↦ by rw [h]; ext i; fin_cases i <;> simp [hρ_star]⟩
    have hg0 : -design.m_fn (η 0) * (design.beta (η 0) * (η 1) ^ 2 + design.rho (η 0)) = 0 := by
      simpa using congrArg (fun w : StateVec 2 ↦ w 0) hg
    have hη1 : η 1 = 0 := (mul_eq_zero.mp
      (by simpa using congrArg (fun w : StateVec 2 ↦ w 1) hg)).resolve_left hm_pos.ne'
    have hρ0 : design.rho (η 0) = 0 := by
      simpa [hη1] using (mul_eq_zero.mp hg0).resolve_left (neg_ne_zero.mpr hm_pos.ne')
    have hdU0 : (sys.gradU_V (η 0) (design.K_fn (η 0)) / design.s_fn (η 0)) *
        design.m_fn (η 0) = 0 := by
      simpa [rho_def] using congrArg (fun v ↦ -v * design.m_fn (η 0)) hρ0
    have hη0 : η 0 = design.ξ₁_star := by
      rcases lt_trichotomy (η 0) design.ξ₁_star with hlt | heq | hgt
      · exact absurd hdU0 (design.U_deriv_neg_left (η 0) ⟨hη.1, hlt⟩).ne
      · exact heq
      · exact absurd hdU0 (design.U_deriv_pos_right (η 0) ⟨hgt, hη.2⟩).ne'
    ext i; fin_cases i <;> simp [hη0, hη1]
  have hdamp_iff :
      design.dampedPortHamiltonianField r η = 0 ↔ design.targetHamiltonianGrad η = 0 := by
    refine ⟨fun hd ↦ ?_,
      fun hg ↦ by rw [dampedPortHamiltonianField_def, hg]; ext i; simp [mulVecState_apply]⟩
    have hd0 := congrArg (fun w : StateVec 2 ↦ w 0) hd
    have hd1 := congrArg (fun w : StateVec 2 ↦ w 1) hd
    simp only [dampedPortHamiltonianField_apply_0, dampedPortHamiltonianField_apply_1,
      PiLp.zero_apply] at hd0 hd1
    have hsq0 := (mul_eq_zero.mp (show
      r * ((design.targetHamiltonianGrad η 0) ^ 2 + (design.targetHamiltonianGrad η 1) ^ 2) = 0 by
        nlinarith [congrArg (· * design.targetHamiltonianGrad η 0) hd0,
          congrArg (· * design.targetHamiltonianGrad η 1) hd1])).resolve_left hr.ne'
    have hg0_eq : design.targetHamiltonianGrad η 0 = 0 := by
      nlinarith [sq_nonneg (design.targetHamiltonianGrad η 0),
        sq_nonneg (design.targetHamiltonianGrad η 1)]
    have hg1_eq : design.targetHamiltonianGrad η 1 = 0 := by
      nlinarith [sq_nonneg (design.targetHamiltonianGrad η 0),
        sq_nonneg (design.targetHamiltonianGrad η 1)]
    ext i; fin_cases i <;> simp [hg0_eq, hg1_eq]
  exact ⟨hdamp_iff.trans hgrad_iff,
    fun hne ↦ by nlinarith [sq_pos_of_pos (norm_pos_iff.mpr (mt hgrad_iff.mp hne))]⟩

private lemma continuousAt_stateVec2 {f : StateVec 2 → StateVec 2} {ξ : StateVec 2}
    (h0 : ContinuousAt (fun ζ ↦ f ζ 0) ξ) (h1 : ContinuousAt (fun ζ ↦ f ζ 1) ξ) :
    ContinuousAt f ξ := by
  rw [show f = fun ζ ↦ (f ζ 0) • statePt2 1 0 + (f ζ 1) • statePt2 0 1 by
    ext ζ i; fin_cases i <;> simp]
  exact (h0.smul continuousAt_const).add (h1.smul continuousAt_const)

private lemma continuousAt_H_grad_damped (r : ℝ) {ξ : StateVec 2} (hξ : ξ 0 ∈ design.dom) :
    ContinuousAt design.targetHamiltonian ξ ∧ ContinuousAt design.targetHamiltonianGrad ξ ∧
      ContinuousAt (design.dampedPortHamiltonianField r) ξ := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.continuousAt (x := ξ)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.continuousAt (x := ξ)
  have hm_c := ContinuousAt.comp (f := fun ζ : StateVec 2 ↦ ζ 0)
    (design.hasDerivAt_m (ξ 0) hξ).continuousAt hp0
  have hU_c := ContinuousAt.comp (f := fun ζ : StateVec 2 ↦ ζ 0)
    (design.hasDerivAt_U (ξ 0) hξ).continuousAt hp0
  have hH : ContinuousAt design.targetHamiltonian ξ := by
    rw [show design.targetHamiltonian = fun ζ ↦ (1 / 2) * design.m_fn (ζ 0) * (ζ 1) ^ 2 +
      design.U_fn (ζ 0) by ext ζ; exact design.targetHamiltonian_def ζ]
    exact ((continuousAt_const.mul hm_c).mul (hp1.pow 2)).add hU_c
  have hnhds := design.dom_open.mem_nhds hξ
  have hρ0 : ContinuousAt design.rho (ξ 0) := by
    rw [show design.rho = _ by ext x₁; exact design.rho_def x₁]
    exact (design.contDiff_rho.continuousOn (ξ 0) hξ).continuousAt hnhds
  have hβ0 : ContinuousAt design.beta (ξ 0) := by
    rw [show design.beta = _ by ext x₁; exact design.beta_def x₁]
    exact (design.contDiff_beta.continuousOn (ξ 0) hξ).continuousAt hnhds
  have hρ_c := ContinuousAt.comp (f := fun ζ : StateVec 2 ↦ ζ 0) hρ0 hp0
  have hβ_c := ContinuousAt.comp (f := fun ζ : StateVec 2 ↦ ζ 0) hβ0 hp0
  have hg0 : ContinuousAt (fun ζ ↦ design.targetHamiltonianGrad ζ 0) ξ := by
    simp only [targetHamiltonianGrad_apply_0]
    exact (hm_c.neg).mul ((hβ_c.mul (hp1.pow 2)).add hρ_c)
  have hg1 : ContinuousAt (fun ζ ↦ design.targetHamiltonianGrad ζ 1) ξ := by
    simp only [targetHamiltonianGrad_apply_1]; exact hm_c.mul hp1
  have hminv : ContinuousAt (fun ζ : StateVec 2 ↦ 1 / design.m_fn (ζ 0)) ξ :=
    continuousAt_const.div hm_c (design.m_pos (ξ 0) hξ).ne'
  refine ⟨hH, continuousAt_stateVec2 hg0 hg1, continuousAt_stateVec2 ?_ ?_⟩
  · simp only [dampedPortHamiltonianField_apply_0]
    exact (continuousAt_const.mul hg0).add (hminv.mul hg1)
  · simp only [dampedPortHamiltonianField_apply_1]
    exact (hminv.neg.mul hg0).sub (continuousAt_const.mul hg1)

/-- Sub-barrier trajectories of the damped port-Hamiltonian system (`r > 0`) starting in
`(a_min, b_min)` remain in `(a_min, b_min)` for all `t ≥ 0`, have non-increasing energy, and
converge to `(ξ₁*, 0)`. -/
theorem dampedPortHamiltonianField_asymptotic_stability_in_well {r : ℝ} (hr : 0 < r)
    {η : ℝ → StateVec 2} (hη0 : η 0 0 ∈ Set.Ioo design.a_min design.b_min)
    (hH0 : design.targetHamiltonian (η 0) <
      min (design.U_fn design.a_min) (design.U_fn design.b_min))
    (hη_cont : ContinuousOn η (Set.Ici 0))
    (hη : ∀ t ≥ 0, η t 0 ∈ design.dom →
      HasDerivAt η (design.dampedPortHamiltonianField r (η t)) t) :
    (∀ t ≥ 0, η t 0 ∈ Set.Ioo design.a_min design.b_min) ∧
      AntitoneOn (fun t ↦ design.targetHamiltonian (η t)) (Set.Ici 0) ∧
      Tendsto η atTop (𝓝 (statePt2 design.ξ₁_star 0)) := by
  have htrap : ∀ t ≥ 0, η t 0 ∈ Set.Ioo design.a_min design.b_min := by
    by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hout⟩ := hnot
    let S : Set ℝ := Set.Ici 0 ∩ (fun t ↦ η t 0) ⁻¹' (Set.Ioo design.a_min design.b_min)ᶜ
    have hη0_c := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp_continuousOn hη_cont
    have hS_cl : IsClosed S :=
      hη0_c.preimage_isClosed_of_isClosed isClosed_Ici isOpen_Ioo.isClosed_compl
    have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1⟩
    set T := sInf S; have hT_mem : T ∈ S := hS_cl.csInf_mem ⟨t₁, ht₁, hout⟩ hS_bdd
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h0 ↦ (h0.symm ▸ hT_mem).2 hη0
    have hIco : ∀ s ∈ Set.Ico 0 T, η s 0 ∈ Set.Ioo design.a_min design.b_min := fun s hs ↦ by
      by_contra hs'; exact not_lt_of_ge (csInf_le hS_bdd ⟨hs.1, hs'⟩) hs.2
    have hne : (𝓝[Set.Ico (0 : ℝ) T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ico hT_pos.ne]; exact ⟨hT_pos.le, le_rfl⟩)
    have hT_Icc : η T 0 ∈ Set.Icc design.a_min design.b_min := isClosed_Icc.mem_of_tendsto
      ((hη0_c T hT_mem.1).mono_left (nhdsWithin_mono T Set.Ico_subset_Ici_self))
      (eventually_nhdsWithin_of_forall fun s hs ↦ ⟨(hIco s hs).1.le, (hIco s hs).2.le⟩)
    have hdom_Icc : ∀ s ∈ Set.Icc 0 T, η s 0 ∈ design.dom := fun s hs ↦ design.Icc_sub_dom
      (if h : s = T then h ▸ hT_Icc else
        ⟨(hIco s ⟨hs.1, lt_of_le_of_ne hs.2 h⟩).1.le, (hIco s ⟨hs.1, lt_of_le_of_ne hs.2 h⟩).2.le⟩)
    have hH_d : ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun u ↦ design.targetHamiltonian (η u))
        (-r * ‖design.targetHamiltonianGrad (η s)‖ ^ 2) s := fun s hs ↦
      design.dampedPortHamiltonianField_lyapunov_deriv (hdom_Icc s hs) (hη s hs.1 (hdom_Icc s hs))
    have hHT_le := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hH_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hH_d s (interior_subset hs)).hasDerivWithinAt)
      (fun s _ ↦ by nlinarith [sq_nonneg ‖design.targetHamiltonianGrad (η s)‖])
      ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    have hU_bd : min (design.U_fn design.a_min) (design.U_fn design.b_min) ≤
        design.U_fn (η T 0) := by
      rcases eq_or_lt_of_le hT_Icc.1 with ha | ha
      · rw [← ha]; exact min_le_left _ _
      · rw [eq_of_le_of_not_lt hT_Icc.2 fun hb ↦ hT_mem.2 ⟨ha, hb⟩]; exact min_le_right _ _
    have hmT := design.m_pos (η T 0) (hdom_Icc T ⟨hT_pos.le, le_rfl⟩)
    dsimp only at hHT_le; rw [targetHamiltonian_def] at hHT_le; nlinarith [sq_nonneg (η T 1)]
  have hdom_all : ∀ t ≥ 0, η t 0 ∈ design.dom := fun t ht ↦
    design.Icc_sub_dom ⟨(htrap t ht).1.le, (htrap t ht).2.le⟩
  have hH_d : ∀ t ≥ 0, HasDerivAt (fun u ↦ design.targetHamiltonian (η u))
      (-r * ‖design.targetHamiltonianGrad (η t)‖ ^ 2) t := fun t ht ↦
    design.dampedPortHamiltonianField_lyapunov_deriv (hdom_all t ht) (hη t ht (hdom_all t ht))
  have hH_anti : AntitoneOn (fun t ↦ design.targetHamiltonian (η t)) (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t ht ↦ (hH_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hH_d t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ by nlinarith [sq_nonneg ‖design.targetHamiltonianGrad (η t)‖])
  obtain ⟨y_m, hy_m_mem, hy_m_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨η 0 0, (htrap 0 le_rfl).1.le, (htrap 0 le_rfl).2.le⟩
    (fun y hy ↦ (design.hasDerivAt_m y (design.Icc_sub_dom hy)).continuousAt.continuousWithinAt)
  have hm_min_pos : 0 < design.m_fn y_m := design.m_pos y_m (design.Icc_sub_dom hy_m_mem)
  set V_max := Real.sqrt (2 / design.m_fn y_m) *
    Real.sqrt (design.targetHamiltonian (η 0) - design.U_fn design.ξ₁_star)
  let K : Set (StateVec 2) := closure (η '' Set.Ici 0)
  have hK_Icc : ∀ ξ ∈ K, ξ 0 ∈ Set.Icc design.a_min design.b_min :=
    closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact ⟨(htrap t ht).1.le, (htrap t ht).2.le⟩)
      (isClosed_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous)
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : StateVec 2)
    (max |design.a_min| |design.b_min| + V_max)).of_isClosed_subset isClosed_closure
    (closure_minimal (by
      rintro _ ⟨t, ht, rfl⟩; simp only [Metric.mem_closedBall, dist_zero_right]
      have hIcc : η t 0 ∈ Set.Icc design.a_min design.b_min :=
        ⟨(htrap t ht).1.le, (htrap t ht).2.le⟩
      obtain ⟨_, _, hsqrt⟩ := conservative_1dof_energy_shifted_bounds (ξ₂ := η t 1) hm_min_pos
        (hy_m_min hIcc) (design.U_min_le (η t 0) (hdom_all t ht))
      rw [← design.targetHamiltonian_eq_val] at hsqrt
      have hHt := hH_anti (Set.mem_Ici.mpr le_rfl) ht ht
      have h1 : |η t 1| ≤ V_max := hsqrt.trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (by dsimp only at hHt; linarith)) (Real.sqrt_nonneg _))
      have h0 : |η t 0| ≤ max |design.a_min| |design.b_min| := abs_le.mpr
        ⟨(neg_le_neg (le_max_left |design.a_min| |design.b_min|)).trans
          ((neg_abs_le design.a_min).trans hIcc.1),
         hIcc.2.trans ((le_abs_self design.b_min).trans (le_max_right _ _))⟩
      exact (norm_stateVec2_le (η t)).trans (add_le_add h0 h1)) Metric.isClosed_closedBall)
  obtain ⟨C_v, hC_v⟩ := (hK_comp.image_of_continuousOn (fun ξ hξ ↦
    (design.continuousAt_H_grad_damped r
      (design.Icc_sub_dom (hK_Icc ξ hξ))).2.2.nnNorm.continuousWithinAt)).bddAbove
  have hη_uc : UniformContinuousOn η (Set.Ici 0) :=
    ((convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun t ht ↦ (hη t ht (hdom_all t ht)).hasDerivWithinAt)
      (fun t ht ↦ hC_v ⟨η t, subset_closure ⟨t, ht, rfl⟩, rfl⟩)).uniformContinuousOn
  have hW_cont : ∀ ξ ∈ K, ContinuousAt (fun ζ ↦ -r * ‖design.targetHamiltonianGrad ζ‖ ^ 2) ξ :=
    fun ξ hξ ↦ continuousAt_const.mul
      (((design.continuousAt_H_grad_damped r (design.Icc_sub_dom (hK_Icc ξ hξ))).2.1.norm).pow 2)
  have hW_uc := (hK_comp.uniformContinuousOn_of_continuous
    (fun ξ hξ ↦ (hW_cont ξ hξ).continuousWithinAt)).comp hη_uc
      fun t ht ↦ subset_closure ⟨t, ht, rfl⟩
  let H : ℝ → ℝ := fun t ↦ design.targetHamiltonian (η t)
  have hH_bdd : BddBelow (H '' Set.Ici 0) := ⟨design.U_fn design.ξ₁_star, by
    rintro _ ⟨t, ht, rfl⟩; dsimp [H]; rw [targetHamiltonian_def]
    nlinarith [design.m_pos (η t 0) (hdom_all t ht), design.U_min_le (η t 0) (hdom_all t ht),
      sq_nonneg (η t 1)]⟩
  have hH_lim : Tendsto H atTop (𝓝 (sInf (H '' Set.Ici 0))) := tendsto_order.mpr
    ⟨fun a ha ↦ (eventually_ge_atTop 0).mono fun t ht ↦ ha.trans_le (csInf_le hH_bdd ⟨t, ht, rfl⟩),
     fun b hb ↦ by
      obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (Set.nonempty_Ici.image H) hb
      exact (eventually_ge_atTop t₁).mono fun t ht ↦ (hH_anti ht₁ (ht₁.trans ht) ht).trans_lt hlt⟩
  have hWd_lim := ODE.tendsto_zero_of_uniformContinuousOn_of_hasDerivAt hH_lim hH_d hW_uc
  set ξ_star := statePt2 design.ξ₁_star 0
  have hΩ_sub : ODE.omegaLimitSet η ⊆ {ξ_star} := fun p hp ↦ by
    rw [Set.mem_singleton_iff]; by_contra hp_ne
    have hp_K : p ∈ K := by
      rw [ODE.omegaLimitSet_eq_iInter_closure] at hp
      exact Set.mem_iInter.mp hp 0
    have hp_Icc := hK_Icc p hp_K; have hp_dom := design.Icc_sub_dom hp_Icc
    obtain ⟨tseq, htseq_ge, htseq_top, htseq_lim⟩ :=
      (ODE.mem_omegaLimitSet_iff_exists_seq_ge (γ := η) (x := p) 0).mp hp
    have hHp_le : design.targetHamiltonian p ≤ H 0 := le_of_tendsto
      ((design.continuousAt_H_grad_damped r hp_dom).1.tendsto.comp htseq_lim)
      (Eventually.of_forall fun k ↦ hH_anti (Set.mem_Ici.mpr le_rfl) (htseq_ge k) (htseq_ge k))
    have hp_Ioo : p 0 ∈ Set.Ioo design.a_min design.b_min := by
      have hUp : design.U_fn (p 0) < min (design.U_fn design.a_min) (design.U_fn design.b_min) := by
        have hmp := design.m_pos (p 0) hp_dom
        dsimp [H] at hHp_le; rw [targetHamiltonian_def] at hHp_le; nlinarith [sq_nonneg (p 1)]
      exact ⟨lt_of_le_of_ne hp_Icc.1 fun h ↦ not_le_of_gt hUp (h ▸ min_le_left _ _),
        lt_of_le_of_ne hp_Icc.2 fun h ↦ not_le_of_gt hUp (h.symm ▸ min_le_right _ _)⟩
    have hWp0 : -r * ‖design.targetHamiltonianGrad p‖ ^ 2 = 0 :=
      tendsto_nhds_unique ((hW_cont p hp_K).tendsto.comp htseq_lim) (hWd_lim.comp htseq_top)
    linarith [(design.dampedPortHamiltonianField_equilibrium_iff_in_well hr hp_Ioo).2 hp_ne]
  obtain ⟨q, hq⟩ := ODE.nonempty_omegaLimitSet_of_isCompact_closure hK_comp
  have hΩ_eq : ODE.omegaLimitSet η = {ξ_star} := Set.Subset.antisymm hΩ_sub
    (Set.singleton_subset_iff.mpr (Set.mem_singleton_iff.mp (hΩ_sub hq) ▸ hq))
  refine ⟨htrap, hH_anti, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hinf := ODE.tendsto_infDist_omegaLimitSet_zero_of_isCompact_closure hK_comp
  simp_rw [hΩ_eq, Metric.infDist_singleton] at hinf; exact hinf

end IIOrbitalDesign

end Papers.arxiv_2109_06724
