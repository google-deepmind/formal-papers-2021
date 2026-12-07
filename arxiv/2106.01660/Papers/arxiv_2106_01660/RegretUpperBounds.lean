module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tor Lattimore, Botao Hao, "Bandit Phase
   Retrieval", arXiv:2106.01660 (v2), https://arxiv.org/abs/2106.01660. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01660.Defs
public import Papers.arxiv_2106_01660.ExploreThenCommit
public import Papers.arxiv_2106_01660.LeastSquares
public import Papers.arxiv_2106_01660.SphericalMoments
public import Papers.arxiv_2106_01660.WarmStart
public import Papers.arxiv_2106_01660.WarmStartExecution
public import Papers.arxiv_2106_01660.WarmStartLoop
public import Papers.arxiv_2106_01660.WarmStartSubspace
public import Papers.arxiv_2106_01660.WarmStartTheorem

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Bandit Phase Retrieval: Full Two-Stage Upper Bounds on Minimax Regret

This module constructs the complete two-stage bandit phase retrieval policy `warmStartETCPolicy`
combining the causal adaptive warm-start phase (`WarmStartExecution`) with the rotated
explore-then-commit phase (`ExploreThenCommit`), and proves the minimax cumulative regret upper
bound (`thm_main`, ``) and minimax simple regret upper bound (`thm_simple_upper`,
``) of *Bandit Phase Retrieval* (`arXiv:2106.01660v2`, Section 6, lines
609–638) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2106_01660.unitVecExchange`: explicit Borel-measurable Householder reflection
  swapping the warm-start direction $u \in \mathbb{S}^{d-1}_1$ and the first standard basis vector
  $e_0$.
- `Papers.arxiv_2106_01660.warmStartETCAct`,
  `Papers.arxiv_2106_01660.warmStartETCBasePolicy`,
  `Papers.arxiv_2106_01660.warmStartETCPolicy`,
  `Papers.arxiv_2106_01660.isActionSeedOnlyPolicy_warmStartETCBasePolicy`: full two-stage causal
  bandit policy and its online-to-batch simple-regret counterpart.
- `Papers.arxiv_2106_01660.C_main`,
  `Papers.arxiv_2106_01660.warmStartETCPolicy_cumulativeRegret_le`,
  `Papers.arxiv_2106_01660.thm_main`, `Papers.arxiv_2106_01660.thm_main_exists`: minimax
  cumulative regret bound $\mathrm{Reg}_n^\star \le C_{\mathrm{main}} d \sqrt{n \log n \log d}$.
- `Papers.arxiv_2106_01660.warmStartETCPolicy_simpleRegret_le`,
  `Papers.arxiv_2106_01660.thm_simple_upper`, `Papers.arxiv_2106_01660.thm_simple_upper_exists`:
  minimax simple regret bound
  $\mathrm{reg}_n^\star \le C_{\mathrm{main}} d \sqrt{\log n \log d / n}$.

## Source correspondence

- `rank-1.tex`: Section 1 (``,
  ``, lines 217–228) and Section 6 (lines 610–638).
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2106_01660

/-! ### 1. Measurable Coordinate-Exchange Householder Reflection -/

/-- Explicit Householder reflection mapping $u \in \mathbb{S}^{d-1}_1$ to the first standard
basis vector $e_0 = \mathrm{stdBasisVec}\, d\, \langle 0, \mathrm{hd} \rangle$ and vice versa
(acting as the identity when $u = e_0$). -/
@[expose] noncomputable def unitVecExchange {d : ℕ} (hd : 0 < d)
    (u x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let w := u - stdBasisVec d ⟨0, hd⟩
  x - ((2 * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2) • w

/-- Definitional equality for `unitVecExchange`. -/
lemma unitVecExchange_def {d : ℕ} (hd : 0 < d) (u x : EuclideanSpace ℝ (Fin d)) :
    unitVecExchange hd u x =
      let w := u - stdBasisVec d ⟨0, hd⟩
      x - ((2 * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2) • w := rfl

/-- Joint Borel measurability of `unitVecExchange` in $(u, x)$. -/
@[fun_prop] theorem measurable_unitVecExchange {d : ℕ} (hd : 0 < d) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      unitVecExchange hd p.1 p.2) := by
  let w : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ p.1 - stdBasisVec d ⟨0, hd⟩
  have hw : Measurable w := measurable_fst.sub measurable_const
  have hnum : Measurable (fun p ↦ 2 * ⟪w p, p.2⟫_ℝ) :=
    measurable_const.mul ((Continuous.inner continuous_fst continuous_snd).measurable.comp
      (hw.prodMk measurable_snd))
  have hden : Measurable (fun p ↦ ‖w p‖ ^ 2) :=
    ((continuous_norm.measurable.comp hw).pow_const 2)
  change Measurable (fun p ↦ p.2 - ((2 * ⟪w p, p.2⟫_ℝ) / ‖w p‖ ^ 2) • w p)
  exact measurable_snd.sub ((hnum.div hden).smul hw)

/-- `unitVecExchange hd u` is self-adjoint with respect to the real inner product. -/
lemma unitVecExchange_self_adjoint {d : ℕ} (hd : 0 < d)
    (u x y : EuclideanSpace ℝ (Fin d)) :
    ⟪unitVecExchange hd u x, y⟫_ℝ = ⟪x, unitVecExchange hd u y⟫_ℝ := by
  unfold unitVecExchange
  dsimp only
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x (u - stdBasisVec d ⟨0, hd⟩)]
  ring

/-- `unitVecExchange hd u` is an involution: applying it twice yields the identity. -/
@[simp] lemma unitVecExchange_involutive {d : ℕ} (hd : 0 < d)
    (u x : EuclideanSpace ℝ (Fin d)) :
    unitVecExchange hd u (unitVecExchange hd u x) = x := by
  let w := u - stdBasisVec d ⟨0, hd⟩
  by_cases hw : w = 0
  · simp [unitVecExchange, w, hw]
  · have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have hinner : ⟪w, unitVecExchange hd u x⟫_ℝ = -⟪w, x⟫_ℝ := by
      unfold unitVecExchange
      dsimp only
      change ⟪w, x - ((2 * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2) • w⟫_ℝ = -⟪w, x⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hwn]
      ring
    unfold unitVecExchange
    dsimp only
    change (x - ((2 * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2) • w) -
        ((2 * ⟪w, unitVecExchange hd u x⟫_ℝ) / ‖w‖ ^ 2) • w = x
    rw [hinner, sub_sub, ← add_smul]
    have hzero : (2 * ⟪w, x⟫_ℝ) / ‖w‖ ^ 2 + (2 * -⟪w, x⟫_ℝ) / ‖w‖ ^ 2 = 0 := by ring
    rw [hzero, zero_smul, sub_zero]

/-- `unitVecExchange hd u` preserves the real inner product. -/
@[simp] lemma inner_unitVecExchange {d : ℕ} (hd : 0 < d)
    (u x y : EuclideanSpace ℝ (Fin d)) :
    ⟪unitVecExchange hd u x, unitVecExchange hd u y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [unitVecExchange_self_adjoint, unitVecExchange_involutive]

/-- `unitVecExchange hd u` is an isometry preserving the Euclidean norm. -/
@[simp] lemma norm_unitVecExchange {d : ℕ} (hd : 0 < d)
    (u x : EuclideanSpace ℝ (Fin d)) :
    ‖unitVecExchange hd u x‖ = ‖x‖ := by
  have hsq : ‖unitVecExchange hd u x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_unitVecExchange]
  nlinarith [norm_nonneg (unitVecExchange hd u x), norm_nonneg x]

/-- `unitVecExchange hd u` preserves membership in `euclideanBall d R`. -/
lemma unitVecExchange_mem_euclideanBall {d : ℕ} (hd : 0 < d) (R : ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) :
    unitVecExchange hd u x ∈ euclideanBall d R ↔ x ∈ euclideanBall d R := by
  simp [mem_euclideanBall_iff]

/-- `unitVecExchange hd u` preserves membership in `euclideanSphere d R`. -/
lemma unitVecExchange_mem_euclideanSphere {d : ℕ} (hd : 0 < d) (R : ℝ)
    (u x : EuclideanSpace ℝ (Fin d)) :
    unitVecExchange hd u x ∈ euclideanSphere d R ↔ x ∈ euclideanSphere d R := by
  simp [mem_euclideanSphere_iff]

/-- When $u \in \mathbb{S}^{d-1}_1$, `unitVecExchange hd u` maps $u$ to the first standard basis
vector $e_0$. -/
@[simp] lemma unitVecExchange_apply_self {d : ℕ} (hd : 0 < d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ euclideanSphere d 1) :
    unitVecExchange hd u u = stdBasisVec d ⟨0, hd⟩ := by
  let e₀ := stdBasisVec d ⟨0, hd⟩
  let w := u - e₀
  by_cases hw : w = 0
  · have hue : u = e₀ := sub_eq_zero.mp hw
    simp [unitVecExchange, e₀, hue]
  · have hu1 : ‖u‖ = 1 := mem_euclideanSphere_iff.mp hu
    have he1 : ‖e₀‖ = 1 := norm_stdBasisVec d ⟨0, hd⟩
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - ⟪u, e₀⟫_ℝ) := by
      dsimp only [w]
      rw [norm_sub_sq_real, hu1, he1]
      ring
    have hwu : ⟪w, u⟫_ℝ = 1 - ⟪u, e₀⟫_ℝ := by
      dsimp only [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, hu1, real_inner_comm e₀ u]
      ring
    have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    have h1ne : 1 - ⟪u, e₀⟫_ℝ ≠ 0 := by
      intro h0
      apply hwn
      rw [hw_sq, h0, mul_zero]
    have hcoeff : (2 * ⟪w, u⟫_ℝ) / ‖w‖ ^ 2 = 1 := by
      rw [hw_sq, hwu]
      field_simp [h1ne]
    unfold unitVecExchange
    change u - ((2 * ⟪w, u⟫_ℝ) / ‖w‖ ^ 2) • w = e₀
    rw [hcoeff, one_smul]
    dsimp only [w, e₀]
    abel

/-- When $u \in \mathbb{S}^{d-1}_1$, `unitVecExchange hd u` maps $e_0$ to $u$. -/
@[simp] lemma unitVecExchange_apply_stdBasisVec {d : ℕ} (hd : 0 < d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ euclideanSphere d 1) :
    unitVecExchange hd u (stdBasisVec d ⟨0, hd⟩) = u := by
  rw [← unitVecExchange_apply_self hd hu, unitVecExchange_involutive]

/-! ### 2. Full Two-Stage Warm-Start + Explore-Then-Commit Policy -/

/-- Stage-2 rotated Explore-Then-Commit action rule evaluated at a fixed stopping round $t_0$ and
warm-start direction $\widehat{A}_w$. -/
@[expose] noncomputable def stage2FixedAct {d n : ℕ} (hd : 0 < d) (r : ℝ)
    (t : Fin n) (t₀ : ℕ) (A_w : EuclideanSpace ℝ (Fin d)) (hist : Fin t.val → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  if h : t₀ ≤ t.val then
    let hist' : Fin (t.val - t₀) → ℝ := fun i ↦ hist ⟨t₀ + i.val, by omega⟩
    unitVecExchange hd A_w
      ((etcBasePolicy d (n - t₀) r (1 / 64) (stdBasisVec d ⟨0, hd⟩)).act
        ((fun _ ↦ 0), 0) ⟨t.val - t₀, by omega⟩ hist')
  else 0

/-- Causal action selection rule combining the Stage-1 adaptive warm-start procedure
(`warmCausalPhaseAction`) with the Stage-2 rotated Explore-Then-Commit rule (`etcAct` around $e_0$,
mapped back via `unitVecExchange` to align $e_0$ with the warm-start output $\widehat{A}_w$). -/
@[expose] noncomputable def warmStartETCAct (d n : ℕ) (r : ℝ) (ζ : PolicySeed d n)
    (t : Fin n) (hist : Fin t.val → ℝ) : EuclideanSpace ℝ (Fin d) :=
  if hd : 0 < d then
    if warmCausalHasHalted r ζ.1 t.val hist = false then
      warmCausalPhaseAction r t ζ.1 hist
    else
      stage2FixedAct hd r t (warmCausalStopRound r ζ.1 t.val hist)
        (warmCausalOutput r ζ.1 t.val hist) hist
  else 0

/-- `warmStartETCAct` always produces actions in $\mathbb{B}^d_1$. -/
lemma warmStartETCAct_mem (d n : ℕ) (r : ℝ) (ζ : PolicySeed d n)
    (t : Fin n) (hist : Fin t.val → ℝ) :
    warmStartETCAct d n r ζ t hist ∈ euclideanBall d 1 := by
  unfold warmStartETCAct
  split_ifs with hd hhalt
  · exact warmCausalPhaseAction_mem_euclideanBall r t ζ.1 hist
  · unfold stage2FixedAct
    split_ifs with hle
    · rw [unitVecExchange_mem_euclideanBall]
      exact (etcBasePolicy d _ r (1 / 64) (stdBasisVec d ⟨0, hd⟩)).act_mem _ _ _
    · exact zero_mem_euclideanBall zero_le_one
  · exact zero_mem_euclideanBall zero_le_one

private lemma measurable_policy_act_const_seed {d m : ℕ} (π : Policy d m)
    (ζ₀ : PolicySeed d m) (s : Fin m)
    {α : Type*} [MeasurableSpace α] {g : α → (Fin s.val → ℝ)} (hg : Measurable g) :
    Measurable (fun a ↦ π.act ζ₀ s (g a)) := by
  have h1 : Measurable (fun p : PolicySeed d m × (Fin s.val → ℝ) ↦ π.act p.1 s p.2) :=
    π.act_measurable s
  exact h1.comp (measurable_const.prodMk hg)

private lemma measurable_stage2_fixed {d n : ℕ} (hd : 0 < d) (r : ℝ) (t : Fin n) (t₀ : ℕ)
    {Awfn : PolicySeed d n × (Fin t.val → ℝ) → EuclideanSpace ℝ (Fin d)}
    (hAw : Measurable Awfn) :
    Measurable (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
      stage2FixedAct hd r t t₀ (Awfn p) p.2) := by
  unfold stage2FixedAct
  by_cases h : t₀ ≤ t.val
  · simp only [h, ↓reduceDIte]
    have hs_lt : t.val - t₀ < n - t₀ := by omega
    have hhist : Measurable (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
        (fun i : Fin (t.val - t₀) ↦ p.2 ⟨t₀ + i.val, by omega⟩)) :=
      Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_snd
    have hetc := measurable_policy_act_const_seed
      (etcBasePolicy d (n - t₀) r (1 / 64) (stdBasisVec d ⟨0, hd⟩))
      ((fun _ ↦ 0), 0) ⟨t.val - t₀, hs_lt⟩ hhist
    exact (measurable_unitVecExchange hd).comp (hAw.prodMk hetc)
  · simp only [h, ↓reduceDIte]
    exact measurable_const

/-- Joint Borel measurability of `warmStartETCAct` in `(ζ, hist)`. -/
@[fun_prop] theorem measurable_warmStartETCAct (d n : ℕ) (r : ℝ) (t : Fin n) :
    Measurable (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
      warmStartETCAct d n r p.1 t p.2) := by
  by_cases hd : 0 < d
  · let halted : PolicySeed d n × (Fin t.val → ℝ) → Bool :=
      fun p ↦ warmCausalHasHalted r p.1.1 t.val p.2
    let t₀fn : PolicySeed d n × (Fin t.val → ℝ) → ℕ :=
      fun p ↦ warmCausalStopRound r p.1.1 t.val p.2
    let Awfn : PolicySeed d n × (Fin t.val → ℝ) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ warmCausalOutput r p.1.1 t.val p.2
    have hhalted : Measurable halted := measurable_warmCausalHasHalted r d n t.val
    have ht₀ : Measurable t₀fn := measurable_warmCausalStopRound r d n t.val
    have hAw : Measurable Awfn := measurable_warmCausalOutput r d n t.val
    have hstage2 : Measurable (fun p ↦ stage2FixedAct hd r t (t₀fn p) (Awfn p) p.2) :=
      measurable_of_nat_index ht₀ fun t₀ ↦ measurable_stage2_fixed hd r t t₀ hAw
    have h_eq : (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
          warmStartETCAct d n r p.1 t p.2) = fun p ↦
        if halted p = false then warmCausalPhaseAction r t p.1.1 p.2
        else stage2FixedAct hd r t (t₀fn p) (Awfn p) p.2 := by
      funext p
      unfold warmStartETCAct
      simp only [hd, ↓reduceDIte]
      rfl
    rw [h_eq]
    exact Measurable.ite (hhalted (MeasurableSet.singleton false))
      (measurable_warmCausalPhaseAction r t) hstage2
  · have h_eq : (fun p : PolicySeed d n × (Fin t.val → ℝ) ↦
        warmStartETCAct d n r p.1 t p.2) = fun _ ↦ 0 := by
      funext p; unfold warmStartETCAct; simp [hd]
    rw [h_eq]
    exact measurable_const

/-- Base causal two-stage policy before online-to-batch recommendation wrapping. -/
@[expose] noncomputable def warmStartETCBasePolicy (d n : ℕ) (r : ℝ) : Policy d n where
  act := warmStartETCAct d n r
  act_mem := warmStartETCAct_mem d n r
  act_measurable := measurable_warmStartETCAct d n r
  recommend _ _ := 0
  recommend_mem _ _ := zero_mem_euclideanBall zero_le_one
  recommend_measurable := measurable_const

/-- Definitional action lemma for `warmStartETCBasePolicy`. -/
lemma warmStartETCBasePolicy_act (d n : ℕ) (r : ℝ) (ζ : PolicySeed d n)
    (t : Fin n) (hist : Fin t.val → ℝ) :
    (warmStartETCBasePolicy d n r).act ζ t hist = warmStartETCAct d n r ζ t hist := rfl

/-- `warmStartETCBasePolicy` uses only the primary vector seed $\zeta.1$. -/
lemma isActionSeedOnlyPolicy_warmStartETCBasePolicy (d n : ℕ) (r : ℝ) :
    IsActionSeedOnlyPolicy (warmStartETCBasePolicy d n r) := by
  intro _ _ _ _ _; rfl

/-- Full two-stage Warm-Start + Explore-Then-Commit policy (``,
``, Section 6, lines 613–638), equipped with uniform online-to-batch
recommendation. -/
@[expose] noncomputable def warmStartETCPolicy (d n : ℕ) (r : ℝ) : Policy d n :=
  onlineToBatchPolicy (warmStartETCBasePolicy d n r)

/-- `warmStartETCPolicy` uses only the primary vector seed $\zeta.1$. -/
lemma isActionSeedOnlyPolicy_warmStartETCPolicy (d n : ℕ) (r : ℝ) :
    IsActionSeedOnlyPolicy (warmStartETCPolicy d n r) := by
  intro _ _ _ _ _; rfl

/-! ### 3. Stage-2 Prefix Factorization and Conditional Explore-Then-Commit Synchronization -/

private def noiseSplitPreEquiv {n : ℕ} (t₀ : Fin n) :
    {i : Fin n // i.val < t₀.val} ≃ Fin t₀.val where
  toFun i := ⟨i.1.val, i.2⟩
  invFun j := ⟨⟨j.val, lt_trans j.isLt t₀.isLt⟩, j.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def noiseSplitSufEquiv {n : ℕ} (t₀ : Fin n) :
    {i : Fin n // ¬ i.val < t₀.val} ≃ Fin (n - t₀.val) where
  toFun i := ⟨i.1.val - t₀.val, by have hi := i.1.isLt; have hni := i.2; omega⟩
  invFun s := ⟨⟨t₀.val + s.val, by omega⟩, by simp only; omega⟩
  left_inv i := by ext; dsimp only; have hni := i.2; omega
  right_inv s := by ext; dsimp only; omega

private noncomputable def noiseSplitEquiv {n : ℕ} (t₀ : Fin n) :
    (Fin n → ℝ) ≃ᵐ ((Fin t₀.val → ℝ) × (Fin (n - t₀.val) → ℝ)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) (fun i ↦ i.val < t₀.val)).trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (noiseSplitPreEquiv t₀)).prodCongr
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (noiseSplitSufEquiv t₀)))

private lemma measurePreserving_noiseSplitEquiv {n : ℕ} (t₀ : Fin n) :
    MeasurePreserving (noiseSplitEquiv t₀) (stdGaussianSeqMeasure n)
      ((stdGaussianSeqMeasure t₀.val).prod (stdGaussianSeqMeasure (n - t₀.val))) := by
  let p : Fin n → Prop := fun i ↦ i.val < t₀.val
  have h1 : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ ℝ) p)
      (stdGaussianSeqMeasure n)
      ((Measure.pi fun _ : {i : Fin n // p i} ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : {i : Fin n // ¬ p i} ↦ gaussianReal 0 1)) := by
    simpa [stdGaussianSeqMeasure_def] using
      measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ gaussianReal 0 1) p
  have h2 : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (noiseSplitPreEquiv t₀)).prodCongr
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) (noiseSplitSufEquiv t₀)))
      ((Measure.pi fun _ : {i : Fin n // p i} ↦ gaussianReal 0 1).prod
        (Measure.pi fun _ : {i : Fin n // ¬ p i} ↦ gaussianReal 0 1))
      ((stdGaussianSeqMeasure t₀.val).prod (stdGaussianSeqMeasure (n - t₀.val))) :=
    (measurePreserving_piCongrLeft (fun _ : Fin t₀.val ↦ gaussianReal 0 1)
      (noiseSplitPreEquiv t₀)).prod
      (measurePreserving_piCongrLeft (fun _ : Fin (n - t₀.val) ↦ gaussianReal 0 1)
        (noiseSplitSufEquiv t₀))
  exact h2.comp h1

private lemma noiseSplitEquiv_symm_apply_lt {n : ℕ} (t₀ : Fin n)
    (η_pre : Fin t₀.val → ℝ) (η_suf : Fin (n - t₀.val) → ℝ)
    {i : Fin n} (hi : i.val < t₀.val) :
    (noiseSplitEquiv t₀).symm (η_pre, η_suf) i = η_pre ⟨i.val, hi⟩ := by
  change (Equiv.piEquivPiSubtypeProd (fun j : Fin n ↦ j.val < t₀.val) (fun _ : Fin n ↦ ℝ)).symm
      ((Equiv.piCongrLeft (fun _ ↦ ℝ) (noiseSplitPreEquiv t₀)).symm η_pre,
       (Equiv.piCongrLeft (fun _ ↦ ℝ) (noiseSplitSufEquiv t₀)).symm η_suf) i = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  simp [hi, noiseSplitPreEquiv]

private lemma noiseSplitEquiv_symm_apply_add {n : ℕ} (t₀ : Fin n)
    (η_pre : Fin t₀.val → ℝ) (η_suf : Fin (n - t₀.val) → ℝ)
    (s : Fin (n - t₀.val)) :
    (noiseSplitEquiv t₀).symm (η_pre, η_suf) ⟨t₀.val + s.val, by omega⟩ = η_suf s := by
  change (Equiv.piEquivPiSubtypeProd (fun j : Fin n ↦ j.val < t₀.val) (fun _ : Fin n ↦ ℝ)).symm
      ((Equiv.piCongrLeft (fun _ ↦ ℝ) (noiseSplitPreEquiv t₀)).symm η_pre,
       (Equiv.piCongrLeft (fun _ ↦ ℝ) (noiseSplitSufEquiv t₀)).symm η_suf)
      ⟨t₀.val + s.val, by omega⟩ = _
  rw [Equiv.piEquivPiSubtypeProd_symm_apply]
  have hnot : ¬ (t₀.val + s.val < t₀.val) := by omega
  simp only [hnot, ↓reduceDIte]
  change η_suf (noiseSplitSufEquiv t₀ ⟨⟨t₀.val + s.val, by omega⟩, hnot⟩) = η_suf s
  congr 1
  ext
  simp [noiseSplitSufEquiv]

private noncomputable def envSplitEquiv {d n : ℕ} (t₀ : Fin n) :
    (PolicySeed d n × (Fin n → ℝ)) ≃ᵐ
      ((PolicySeed d n × (Fin t₀.val → ℝ)) × (Fin (n - t₀.val) → ℝ)) :=
  ((MeasurableEquiv.refl (PolicySeed d n)).prodCongr (noiseSplitEquiv t₀)).trans
    (MeasurableEquiv.prodAssoc :
      ((PolicySeed d n × (Fin t₀.val → ℝ)) × (Fin (n - t₀.val) → ℝ)) ≃ᵐ
        (PolicySeed d n × ((Fin t₀.val → ℝ) × (Fin (n - t₀.val) → ℝ)))).symm

private lemma measurePreserving_envSplitEquiv {d n : ℕ} (t₀ : Fin n) :
    MeasurePreserving (envSplitEquiv t₀) (envMeasure d n)
      (((policySeedMeasure d n).prod (stdGaussianSeqMeasure t₀.val)).prod
        (stdGaussianSeqMeasure (n - t₀.val))) := by
  rw [envMeasure_def]
  have h1 : MeasurePreserving
      ((MeasurableEquiv.refl (PolicySeed d n)).prodCongr (noiseSplitEquiv t₀))
      ((policySeedMeasure d n).prod (stdGaussianSeqMeasure n))
      ((policySeedMeasure d n).prod
        ((stdGaussianSeqMeasure t₀.val).prod (stdGaussianSeqMeasure (n - t₀.val)))) :=
    (MeasurePreserving.id (policySeedMeasure d n)).prod (measurePreserving_noiseSplitEquiv t₀)
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        ((PolicySeed d n × (Fin t₀.val → ℝ)) × (Fin (n - t₀.val) → ℝ)) ≃ᵐ
          (PolicySeed d n × ((Fin t₀.val → ℝ) × (Fin (n - t₀.val) → ℝ)))).symm
      ((policySeedMeasure d n).prod
        ((stdGaussianSeqMeasure t₀.val).prod (stdGaussianSeqMeasure (n - t₀.val))))
      (((policySeedMeasure d n).prod (stdGaussianSeqMeasure t₀.val)).prod
        (stdGaussianSeqMeasure (n - t₀.val))) :=
    (measurePreserving_prodAssoc (policySeedMeasure d n) (stdGaussianSeqMeasure t₀.val)
      (stdGaussianSeqMeasure (n - t₀.val))).symm
  exact h2.comp h1

private lemma envSplitEquiv_symm_fst {d n : ℕ} (t₀ : Fin n)
    (ω_pre : PolicySeed d n × (Fin t₀.val → ℝ)) (η_suf : Fin (n - t₀.val) → ℝ) :
    ((envSplitEquiv t₀).symm (ω_pre, η_suf)).1 = ω_pre.1 := rfl

private lemma envSplitEquiv_symm_snd {d n : ℕ} (t₀ : Fin n)
    (ω_pre : PolicySeed d n × (Fin t₀.val → ℝ)) (η_suf : Fin (n - t₀.val) → ℝ) :
    ((envSplitEquiv t₀).symm (ω_pre, η_suf)).2 = (noiseSplitEquiv t₀).symm (ω_pre.2, η_suf) := rfl

private lemma envSplitEquiv_symm_snd_lt {d n : ℕ} (t₀ : Fin n)
    (ω_pre : PolicySeed d n × (Fin t₀.val → ℝ)) (η_suf : Fin (n - t₀.val) → ℝ)
    {i : Fin n} (hi : i.val < t₀.val) :
    ((envSplitEquiv t₀).symm (ω_pre, η_suf)).2 i = ω_pre.2 ⟨i.val, hi⟩ := by
  rw [envSplitEquiv_symm_snd]
  exact noiseSplitEquiv_symm_apply_lt t₀ ω_pre.2 η_suf hi

private lemma envSplitEquiv_symm_snd_add {d n : ℕ} (t₀ : Fin n)
    (ω_pre : PolicySeed d n × (Fin t₀.val → ℝ)) (η_suf : Fin (n - t₀.val) → ℝ)
    (s : Fin (n - t₀.val)) :
    ((envSplitEquiv t₀).symm (ω_pre, η_suf)).2 ⟨t₀.val + s.val, by omega⟩ = η_suf s := by
  rw [envSplitEquiv_symm_snd]
  exact noiseSplitEquiv_symm_apply_add t₀ ω_pre.2 η_suf s

private lemma policy_act_cast {d m : ℕ} (π : Policy d m) (ζ : PolicySeed d m)
    {t₁ t₂ : Fin m} (ht : t₁ = t₂) {h₁ : Fin t₁.val → ℝ} {h₂ : Fin t₂.val → ℝ}
    (hh : ∀ i (hi₁ : i < t₁.val) (hi₂ : i < t₂.val), h₁ ⟨i, hi₁⟩ = h₂ ⟨i, hi₂⟩) :
    π.act ζ t₁ h₁ = π.act ζ t₂ h₂ := by
  subst ht
  congr 1
  funext i
  exact hh i.val i.isLt i.isLt

private lemma playedAction_etcBasePolicy_seed_indep {d m : ℕ} (r α : ℝ)
    (A_w θ : EuclideanSpace ℝ (Fin d)) (ζ₁ ζ₂ : PolicySeed d m) (η : Fin m → ℝ) :
    (∀ (k : ℕ) (hk : k ≤ m),
      rewardPrefix (etcBasePolicy d m r α A_w) θ ζ₁ η k hk =
        rewardPrefix (etcBasePolicy d m r α A_w) θ ζ₂ η k hk) ∧
    (∀ s : Fin m,
      playedAction (etcBasePolicy d m r α A_w) θ s (ζ₁, η) =
        playedAction (etcBasePolicy d m r α A_w) θ s (ζ₂, η)) := by
  have hact_indep : ∀ (s : Fin m) (h : Fin s.val → ℝ),
      (etcBasePolicy d m r α A_w).act ζ₁ s h = (etcBasePolicy d m r α A_w).act ζ₂ s h :=
    fun _ _ ↦ rfl
  have hpref : ∀ (k : ℕ) (hk : k ≤ m),
      rewardPrefix (etcBasePolicy d m r α A_w) θ ζ₁ η k hk =
        rewardPrefix (etcBasePolicy d m r α A_w) θ ζ₂ η k hk := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      ext i
      rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward,
        observedReward_def, observedReward_def, playedAction_def, playedAction_def,
        ih i.val i.isLt (lt_of_lt_of_le i.isLt hk).le, hact_indep]
  refine ⟨hpref, fun s ↦ ?_⟩
  rw [playedAction_def, playedAction_def, hpref s.val s.isLt.le, hact_indep]

private lemma stage2_playedAction_eq_unitVecExchange {r : ℝ} {d n : ℕ} (hr : 0 < r) (hd : 0 < d)
    (hn : 0 < n) (θ_star : EuclideanSpace ℝ (Fin d)) (t₀ : Fin n)
    (ω_pre : PolicySeed d n × (Fin t₀.val → ℝ))
    (hstop : warmStoppingTime r d n θ_star ((envSplitEquiv t₀).symm (ω_pre, 0)) = t₀.val)
    (η_suf : Fin (n - t₀.val) → ℝ) :
    let ω := (envSplitEquiv t₀).symm (ω_pre, η_suf)
    let u := warmOutputAction r d n θ_star ((envSplitEquiv t₀).symm (ω_pre, 0))
    let U := unitVecExchange hd u
    let ζ_m : PolicySeed d (n - t₀.val) := ((fun _ ↦ 0), 0)
    let π := warmStartETCBasePolicy d n r
    let π_etc := etcBasePolicy d (n - t₀.val) r (1 / 64) (stdBasisVec d ⟨0, hd⟩)
    ∀ s : Fin (n - t₀.val),
      playedAction π θ_star ⟨t₀.val + s.val, by omega⟩ ω =
        U (playedAction π_etc (U θ_star) s (ζ_m, η_suf)) := by
  intro ω u U ζ_m π π_etc
  have hseed_eq : ((envSplitEquiv t₀).symm (ω_pre, 0)).1.1 = ω.1.1 := by
    dsimp only [ω]
    rw [envSplitEquiv_symm_fst, envSplitEquiv_symm_fst]
  have hagree_ω : warmStoppingTime r d n θ_star ω = t₀.val ∧
      warmOutputAction r d n θ_star ω = u := by
    have hinv := warmStoppingTime_eq_iff_agree_lt (r := r) t₀.isLt θ_star
      (ω₁ := (envSplitEquiv t₀).symm (ω_pre, 0)) (ω₂ := ω) hseed_eq
      (fun i hi ↦ by
        dsimp only [ω]
        rw [envSplitEquiv_symm_snd_lt t₀ ω_pre 0 hi, envSplitEquiv_symm_snd_lt t₀ ω_pre η_suf hi])
    exact ⟨hinv.1.mp hstop, (hinv.2 hstop).symm⟩
  have hsync := warmCausal_prefix_sync (r := r) hr hd hn π (fun ζ t hist hh ↦ by
    dsimp only [π]
    rw [warmStartETCBasePolicy_act]
    unfold warmStartETCAct
    simp [hd, hh]) θ_star ω
  have hclaim : ∀ s : ℕ, ∀ hs : s < n - t₀.val,
      playedAction π θ_star ⟨t₀.val + s, by omega⟩ ω =
        U (playedAction π_etc (U θ_star) ⟨s, hs⟩ (ζ_m, η_suf)) := by
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro hs
      let t : Fin n := ⟨t₀.val + s, by omega⟩
      have hsync_t := hsync.2.2 t (by dsimp only [t]; rw [hagree_ω.1]; omega)
      have hhalt : warmCausalHasHalted r ω.1.1 t.val
          (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = true := hsync_t.1
      have hstop_t : warmCausalStopRound r ω.1.1 t.val
          (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = t₀.val :=
        hsync_t.2.1.trans hagree_ω.1
      have hout_t : warmCausalOutput r ω.1.1 t.val
          (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = u :=
        hsync_t.2.2.trans hagree_ω.2
      have hle_t : t₀.val ≤ t.val := by dsimp only [t]; omega
      change playedAction π θ_star t ω = _
      rw [playedAction_def]
      change (warmStartETCBasePolicy d n r).act ω.1 t
          (rewardPrefix π θ_star ω.1 ω.2 t.val t.isLt.le) = _
      rw [warmStartETCBasePolicy_act]
      unfold warmStartETCAct
      dsimp only [π] at hhalt hstop_t hout_t ⊢
      rw [dite_eq_left_of_eq_true (eq_true hd),
        ite_eq_right_iff.mpr (fun hh ↦ by rw [hhalt] at hh; exact Bool.noConfusion hh),
        hstop_t, hout_t]
      unfold stage2FixedAct
      rw [dite_eq_left_of_eq_true (eq_true hle_t)]
      dsimp only [U]
      congr 1
      rw [playedAction_def]
      have ht_eq : (⟨t.val - t₀.val, by omega⟩ : Fin (n - t₀.val)) = ⟨s, hs⟩ := by
        ext; dsimp only [t]; omega
      refine policy_act_cast π_etc ζ_m ht_eq fun i hi₁ hi₂ ↦ ?_
      rw [rewardPrefix_eq_observedReward, rewardPrefix_eq_observedReward,
        observedReward_def, observedReward_def]
      have hsnd : ω.2 ⟨t₀.val + i, by omega⟩ = η_suf ⟨i, lt_trans hi₂ hs⟩ :=
        envSplitEquiv_symm_snd_add t₀ ω_pre η_suf ⟨i, lt_trans hi₂ hs⟩
      rw [hsnd]
      have hih := ih i hi₂ (lt_trans hi₂ hs)
      dsimp only [U, π] at hih
      rw [hih, unitVecExchange_self_adjoint]
  exact fun s ↦ hclaim s.val s.isLt

private lemma integral_etcBasePolicy_suffix_eq {d m : ℕ} (r α : ℝ)
    (A_w θ : EuclideanSpace ℝ (Fin d)) :
    let ζ_m : PolicySeed d m := ((fun _ ↦ 0), 0)
    (∫ η_suf : Fin m → ℝ,
      (∑ s : Fin m, (‖θ‖ ^ 2 -
        ⟪playedAction (etcBasePolicy d m r α A_w) θ s (ζ_m, η_suf), θ⟫_ℝ ^ 2))
      ∂(stdGaussianSeqMeasure m)) =
      cumulativeRegret (etcBasePolicy d m r α A_w) θ := by
  intro ζ_m
  rw [cumulativeRegret_eq_integral_sum_sub, envMeasure_def]
  let π_etc := etcBasePolicy d m r α A_w
  let f : PolicySeed d m × (Fin m → ℝ) → ℝ := fun ω' ↦
    ∑ s : Fin m, (‖θ‖ ^ 2 - ⟪playedAction π_etc θ s ω', θ⟫_ℝ ^ 2)
  have hf_int : Integrable f ((policySeedMeasure d m).prod (stdGaussianSeqMeasure m)) := by
    refine integrable_finsetSum _ fun s _ ↦ ?_
    exact (integrable_const (‖θ‖ ^ 2)).sub (by
      simpa [← envMeasure_def] using integrable_inner_playedAction_sq π_etc θ s)
  have hf_const : ∀ ω' : PolicySeed d m × (Fin m → ℝ),
      f ω' = ∑ s : Fin m, (‖θ‖ ^ 2 - ⟪playedAction π_etc θ s (ζ_m, ω'.2), θ⟫_ℝ ^ 2) := by
    intro ω'
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [(playedAction_etcBasePolicy_seed_indep r α A_w θ ω'.1 ζ_m ω'.2).2 s]
  rw [integral_prod _ hf_int]
  simp_rw [hf_const]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2 ^ 2)
  rw [Real.log_exp, Real.log_pow, Nat.cast_ofNat] at h
  linarith

private lemma stage2_goodStopEvent_integral_le {r : ℝ} {d n : ℕ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hd : 2 ≤ d) (hn : 2 ≤ n) (θ_star : EuclideanSpace ℝ (Fin d))
    (hθ : θ_star ∈ euclideanSphere d r) (t₀ : Fin n) (ht₀_m : 2 ≤ n - t₀.val) :
    let π := warmStartETCBasePolicy d n r
    let E : Set (PolicySeed d n × (Fin n → ℝ)) :=
      {ω | warmStoppingTime r d n θ_star ω = t₀.val ∧
        r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star ω, θ_star⟫_ℝ ^ 2}
    ∫ ω in E, (∑ s : Fin (n - t₀.val),
        (‖θ_star‖ ^ 2 - ⟪playedAction π θ_star ⟨t₀.val + s.val, by omega⟩ ω, θ_star⟫_ℝ ^ 2))
      ∂(envMeasure d n) ≤
      (envMeasure d n).real E *
        (C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
  intro π E
  have hd0 : 0 < d := by omega
  let e := envSplitEquiv (d := d) t₀
  let μ_pre := (policySeedMeasure d n).prod (stdGaussianSeqMeasure t₀.val)
  let ν_suf := stdGaussianSeqMeasure (n - t₀.val)
  have _ : IsProbabilityMeasure μ_pre := by unfold μ_pre; infer_instance
  have hmp : MeasurePreserving e (envMeasure d n) (μ_pre.prod ν_suf) :=
    measurePreserving_envSplitEquiv t₀
  let anchor : PolicySeed d n × (Fin t₀.val → ℝ) → PolicySeed d n × (Fin n → ℝ) :=
    fun ω_pre ↦ e.symm (ω_pre, 0)
  let E_pre : Set (PolicySeed d n × (Fin t₀.val → ℝ)) :=
    {ω_pre | warmStoppingTime r d n θ_star (anchor ω_pre) = t₀.val ∧
      r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star (anchor ω_pre), θ_star⟫_ℝ ^ 2}
  have hanchor_meas : Measurable anchor :=
    e.symm.measurable.comp (measurable_id.prodMk measurable_const)
  have hAw_sq_meas : Measurable (fun ω : PolicySeed d n × (Fin n → ℝ) ↦
      ⟪warmOutputAction r d n θ_star ω, θ_star⟫_ℝ ^ 2) :=
    (((Continuous.inner continuous_id continuous_const).measurable.comp
      (measurable_warmOutputAction r d n θ_star)).pow_const 2)
  have hE_meas : MeasurableSet E := by
    change MeasurableSet (warmStoppingTime r d n θ_star ⁻¹' {t₀.val} ∩
      {ω | r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star ω, θ_star⟫_ℝ ^ 2})
    exact MeasurableSet.inter
      ((measurableSet_singleton t₀.val).preimage (measurable_warmStoppingTime r d n θ_star))
      (measurableSet_le measurable_const hAw_sq_meas)
  have hE_pre_meas : MeasurableSet E_pre := by
    change MeasurableSet ((fun ω_pre ↦ warmStoppingTime r d n θ_star (anchor ω_pre)) ⁻¹' {t₀.val} ∩
      {ω_pre | r ^ 2 / 64 ≤ ⟪warmOutputAction r d n θ_star (anchor ω_pre), θ_star⟫_ℝ ^ 2})
    exact MeasurableSet.inter
      ((measurableSet_singleton t₀.val).preimage
        ((measurable_warmStoppingTime r d n θ_star).comp hanchor_meas))
      (measurableSet_le measurable_const (hAw_sq_meas.comp hanchor_meas))
  have h_pre_iff : ∀ (ω_pre : PolicySeed d n × (Fin t₀.val → ℝ))
      (η_suf : Fin (n - t₀.val) → ℝ),
      e.symm (ω_pre, η_suf) ∈ E ↔ ω_pre ∈ E_pre := fun ω_pre η_suf ↦ by
    have hseed_eq : (anchor ω_pre).1.1 = (e.symm (ω_pre, η_suf)).1.1 := by
      dsimp only [anchor, e]
      rw [envSplitEquiv_symm_fst, envSplitEquiv_symm_fst]
    have hinv := warmStoppingTime_eq_iff_agree_lt (r := r) t₀.isLt θ_star
      (ω₁ := anchor ω_pre) (ω₂ := e.symm (ω_pre, η_suf)) hseed_eq
      (fun i hi ↦ by
        dsimp only [anchor, e]
        rw [envSplitEquiv_symm_snd_lt t₀ ω_pre 0 hi, envSplitEquiv_symm_snd_lt t₀ ω_pre η_suf hi])
    simp only [E, E_pre, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : warmStoppingTime r d n θ_star (anchor ω_pre) = t₀.val := hinv.1.mpr h1
      exact ⟨h1', by rwa [hinv.2 h1']⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hinv.1.mp h1, by rwa [← hinv.2 h1]⟩
  have hE_eq_preimage : e.symm ⁻¹' E = E_pre ×ˢ Set.univ := by
    ext ⟨ω_pre, η_suf⟩
    simp [h_pre_iff]
  have h_real_E : (envMeasure d n).real E = μ_pre.real E_pre := by
    have hm1 : (envMeasure d n) E = (μ_pre.prod ν_suf) (E_pre ×ˢ Set.univ) := by
      rw [← hE_eq_preimage, hmp.symm.measure_preimage hE_meas.nullMeasurableSet]
    rw [Measure.real, hm1, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real, ← Measure.real,
      probReal_univ, mul_one]
  let g : (PolicySeed d n × (Fin n → ℝ)) → ℝ := fun ω ↦
    ∑ s : Fin (n - t₀.val),
      (‖θ_star‖ ^ 2 - ⟪playedAction π θ_star ⟨t₀.val + s.val, by omega⟩ ω, θ_star⟫_ℝ ^ 2)
  have hg_int : Integrable g (envMeasure d n) := by
    refine integrable_finsetSum _ fun s _ ↦ ?_
    exact (integrable_const _).sub
      (integrable_inner_playedAction_sq π θ_star ⟨t₀.val + s.val, by omega⟩)
  have h_ind_eq : (fun z : (PolicySeed d n × (Fin t₀.val → ℝ)) × (Fin (n - t₀.val) → ℝ) ↦
      E.indicator g (e.symm z)) =
      (E_pre ×ˢ Set.univ).indicator (fun z ↦ g (e.symm z)) := by
    ext ⟨ω_pre, η_suf⟩
    by_cases hmem : ω_pre ∈ E_pre
    · have hmem' : e.symm (ω_pre, η_suf) ∈ E := (h_pre_iff ω_pre η_suf).mpr hmem
      simp [Set.indicator_of_mem hmem',
        Set.indicator_of_mem (Set.mk_mem_prod hmem (Set.mem_univ _))]
    · have hmem' : e.symm (ω_pre, η_suf) ∉ E := by rwa [h_pre_iff]
      simp [Set.indicator_of_notMem hmem',
        Set.indicator_of_notMem (fun h : (ω_pre, η_suf) ∈ E_pre ×ˢ Set.univ ↦ hmem h.1)]
  have h_comp_int : Integrable (fun z ↦ g (e.symm z)) (μ_pre.prod ν_suf) :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg_int
  have h_set_eq : ∫ ω in E, g ω ∂(envMeasure d n) =
      ∫ ω_pre in E_pre, (∫ η_suf, g (e.symm (ω_pre, η_suf)) ∂ν_suf) ∂μ_pre := by
    rw [← integral_indicator hE_meas, ← hmp.symm.integral_comp' (E.indicator g), h_ind_eq,
      integral_indicator (hE_pre_meas.prod MeasurableSet.univ),
      setIntegral_prod _ h_comp_int.integrableOn]
    simp_rw [setIntegral_univ]
  have h_sqrt_monotone :
      C_opt_64 * (d : ℝ) * Real.sqrt (((n - t₀.val : ℕ) : ℝ) * Real.log ((n - t₀.val : ℕ) : ℝ)) ≤
        C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
    have hm_pos : (0 : ℝ) < ((n - t₀.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmn : ((n - t₀.val : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t₀.val
    have hm2 : (2 : ℝ) ≤ ((n - t₀.val : ℕ) : ℝ) := by exact_mod_cast ht₀_m
    have hlog_pos : 0 ≤ Real.log ((n - t₀.val : ℕ) : ℝ) := by
      linarith [half_lt_log_two, Real.log_le_log zero_lt_two hm2]
    have hlog_le : Real.log ((n - t₀.val : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hm_pos hmn
    have hmul : ((n - t₀.val : ℕ) : ℝ) * Real.log ((n - t₀.val : ℕ) : ℝ) ≤
        (n : ℝ) * Real.log (n : ℝ) :=
      mul_le_mul hmn hlog_le hlog_pos (Nat.cast_nonneg n)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmul)
      (mul_nonneg C_opt_64_pos.le (Nat.cast_nonneg d))
  have h_inner_le : ∀ ω_pre ∈ E_pre,
      ∫ η_suf, g (e.symm (ω_pre, η_suf)) ∂ν_suf ≤
        C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := fun ω_pre hω_pre ↦ by
    let u := warmOutputAction r d n θ_star (anchor ω_pre)
    let U := unitVecExchange hd0 u
    let ζ_m : PolicySeed d (n - t₀.val) := ((fun _ ↦ 0), 0)
    let π_etc := etcBasePolicy d (n - t₀.val) r (1 / 64) (stdBasisVec d ⟨0, hd0⟩)
    have hu_sph : u ∈ euclideanSphere d 1 := warmOutputAction_mem_euclideanSphere r hd0 n θ_star _
    have h_inner_eq : ∀ η_suf : Fin (n - t₀.val) → ℝ,
        g (e.symm (ω_pre, η_suf)) =
          ∑ s : Fin (n - t₀.val),
            (‖U θ_star‖ ^ 2 - ⟪playedAction π_etc (U θ_star) s (ζ_m, η_suf),
              U θ_star⟫_ℝ ^ 2) := fun η_suf ↦ by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hnorm_U : ‖U θ_star‖ = ‖θ_star‖ := norm_unitVecExchange hd0 u θ_star
      have hact_U := stage2_playedAction_eq_unitVecExchange hr0 hd0 (by omega)
        θ_star t₀ ω_pre hω_pre.1 η_suf s
      dsimp only [π, e, U, u, ζ_m, π_etc] at hact_U ⊢
      rw [hnorm_U, hact_U, unitVecExchange_self_adjoint]
    simp_rw [h_inner_eq]
    dsimp only [ν_suf]
    rw [integral_etcBasePolicy_suffix_eq r (1 / 64) (stdBasisVec d ⟨0, hd0⟩) (U θ_star),
      ← cumulativeRegret_onlineToBatchPolicy]
    have hUθ_sph : U θ_star ∈ euclideanSphere d r :=
      (unitVecExchange_mem_euclideanSphere hd0 r u θ_star).mpr hθ
    have h_align : (1 / 64 : ℝ) * r ^ 2 ≤ ⟪stdBasisVec d ⟨0, hd0⟩, U θ_star⟫_ℝ ^ 2 := by
      rw [← unitVecExchange_self_adjoint, unitVecExchange_apply_stdBasisVec hd0 hu_sph]
      linarith [hω_pre.2]
    exact (thm_opt_sixty_four hd0 ht₀_m hr0.le hr1 hUθ_sph (stdBasisVec_mem_euclideanBall d _)
      h_align).trans h_sqrt_monotone
  have h_outer_int : IntegrableOn (fun ω_pre ↦ ∫ η_suf, g (e.symm (ω_pre, η_suf)) ∂ν_suf)
      E_pre μ_pre :=
    h_comp_int.integral_prod_left.integrableOn
  let B : ℝ := C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
  have h_const_int : IntegrableOn (fun _ : PolicySeed d n × (Fin t₀.val → ℝ) ↦ B) E_pre μ_pre :=
    integrableOn_const
  calc ∫ ω in E, g ω ∂(envMeasure d n)
    _ = ∫ ω_pre in E_pre, (∫ η_suf, g (e.symm (ω_pre, η_suf)) ∂ν_suf) ∂μ_pre := h_set_eq
    _ ≤ ∫ _ in E_pre, B ∂μ_pre := setIntegral_mono_on h_outer_int h_const_int hE_pre_meas h_inner_le
    _ = μ_pre.real E_pre * B := by rw [setIntegral_const, smul_eq_mul]
    _ = (envMeasure d n).real E * B := by rw [h_real_E]

/-! ### 4. Section 6 Regret Upper Bounds (`` and ``) -/

/-- Universal constant $C_{\mathrm{main}} = C_{\mathrm{warm}} + 2 C_{\mathrm{opt}, 64} + 3 > 0$
for `` and ``. -/
noncomputable def C_main : ℝ := warmConst + 2 * C_opt_64 + 3

/-- `C_main` is strictly positive. -/
lemma C_main_pos : 0 < C_main := by
  unfold C_main
  linarith [warmConst_pos, C_opt_64_pos]

private lemma sqrt_n_log_n_le_sqrt_two_mul {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
      Real.sqrt 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogd : (1 / 2 : ℝ) < Real.log (d : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two hd2)
  have hlogn : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two hn2)
  have h_le : (n : ℝ) * Real.log (n : ℝ) ≤
      2 * ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
    have hprod : 0 ≤ (n : ℝ) * Real.log (n : ℝ) := by positivity
    nlinarith
  calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
    _ ≤ Real.sqrt (2 * ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ))) :=
      Real.sqrt_le_sqrt h_le
    _ = Real.sqrt 2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) :=
      Real.sqrt_mul (by norm_num) _

private lemma one_le_d_sqrt_n_log_n_log_d {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) :
    1 ≤ (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlogd : (1 / 2 : ℝ) < Real.log (d : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two hd2)
  have hlogn : (1 / 2 : ℝ) < Real.log (n : ℝ) :=
    half_lt_log_two.trans_le (Real.log_le_log zero_lt_two hn2)
  have hprod : (1 / 2 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    nlinarith
  have hsq : (1 : ℝ) ≤ (d : ℝ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
    have hd_sq : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    nlinarith
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ Real.sqrt ((d : ℝ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ))) :=
      Real.sqrt_le_sqrt hsq
    _ = (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg d)]

private lemma warmStartETCBasePolicy_cumulativeRegret_le_pos {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ_star ∈ euclideanSphere d r) :
    cumulativeRegret (warmStartETCBasePolicy d n r) θ_star ≤
      C_main * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
  let π := warmStartETCBasePolicy d n r
  let T : PolicySeed d n × (Fin n → ℝ) → ℕ := warmStoppingTime r d n θ_star
  let Aw : PolicySeed d n × (Fin n → ℝ) → EuclideanSpace ℝ (Fin d) := warmOutputAction r d n θ_star
  let f1 : PolicySeed d n × (Fin n → ℝ) → ℝ := fun ω ↦
    ∑ t : Fin n, if t.val < T ω then ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0
  let f2 : PolicySeed d n × (Fin n → ℝ) → ℝ := fun ω ↦
    ∑ t : Fin n, if T ω ≤ t.val then ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0
  have hT_meas : Measurable T := measurable_warmStoppingTime r d n θ_star
  have hAw_meas : Measurable Aw := measurable_warmOutputAction r d n θ_star
  have hAw_sq_meas : Measurable (fun ω ↦ ⟪Aw ω, θ_star⟫_ℝ ^ 2) :=
    (((Continuous.inner continuous_id continuous_const).measurable.comp hAw_meas).pow_const 2)
  have hnorm : ‖θ_star‖ = r := mem_euclideanSphere_iff.mp hθ
  have h_sum_split : ∀ ω,
      (∑ t : Fin n, (‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2)) =
        f1 ω + f2 ω := fun ω ↦ by
    dsimp only [f1, f2]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : t.val < T ω
    · have hnot : ¬ T ω ≤ t.val := not_le_of_gt ht
      simp [ht, hnot]
    · have hle : T ω ≤ t.val := not_lt.mp ht
      simp [ht, hle]
  have hf1_int : Integrable f1 (envMeasure d n) := by
    refine integrable_finsetSum _ fun t _ ↦ ?_
    have hm : Measurable (fun ω ↦ if t.val < T ω then
        ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0) :=
      Measurable.ite (measurableSet_lt measurable_const hT_meas)
        (measurable_const.sub (((Continuous.inner continuous_id continuous_const).measurable.comp
          (measurable_playedAction π θ_star t)).pow_const 2))
        measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (r ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hnonneg : 0 ≤ ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 :=
      sub_nonneg.mpr (inner_playedAction_sq_le π θ_star t ω)
    have hle : ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 ≤ r ^ 2 := by
      rw [hnorm]; linarith [sq_nonneg ⟪playedAction π θ_star t ω, θ_star⟫_ℝ]
    split_ifs
    · rw [Real.norm_of_nonneg hnonneg]; exact hle
    · rw [norm_zero]; exact sq_nonneg r
  have hf2_int : Integrable f2 (envMeasure d n) := by
    refine integrable_finsetSum _ fun t _ ↦ ?_
    have hm : Measurable (fun ω ↦ if T ω ≤ t.val then
        ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 else 0) :=
      Measurable.ite (measurableSet_le hT_meas measurable_const)
        (measurable_const.sub (((Continuous.inner continuous_id continuous_const).measurable.comp
          (measurable_playedAction π θ_star t)).pow_const 2))
        measurable_const
    refine Integrable.of_bound hm.aestronglyMeasurable (r ^ 2) (ae_of_all _ fun ω ↦ ?_)
    have hnonneg : 0 ≤ ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 :=
      sub_nonneg.mpr (inner_playedAction_sq_le π θ_star t ω)
    have hle : ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2 ≤ r ^ 2 := by
      rw [hnorm]; linarith [sq_nonneg ⟪playedAction π θ_star t ω, θ_star⟫_ℝ]
    split_ifs
    · rw [Real.norm_of_nonneg hnonneg]; exact hle
    · rw [norm_zero]; exact sq_nonneg r
  have h_reg_split : cumulativeRegret π θ_star =
      (∫ ω, f1 ω ∂(envMeasure d n)) + (∫ ω, f2 ω ∂(envMeasure d n)) := by
    rw [cumulativeRegret_eq_integral_sum_sub]
    simp_rw [h_sum_split]
    exact integral_add hf1_int hf2_int
  have h_s1_a : ∫ ω, f1 ω ∂(envMeasure d n) ≤ (n : ℝ) * r ^ 2 := by
    have hpt : ∀ ω, f1 ω ≤ (n : ℝ) * r ^ 2 := fun ω ↦ by
      calc f1 ω
        _ ≤ ∑ _t : Fin n, r ^ 2 := Finset.sum_le_sum fun t _ ↦ by
            split_ifs
            · rw [hnorm]; linarith [sq_nonneg ⟪playedAction π θ_star t ω, θ_star⟫_ℝ]
            · exact sq_nonneg r
        _ = (n : ℝ) * r ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∫ ω, f1 ω ∂(envMeasure d n)
      _ ≤ ∫ _, (n : ℝ) * r ^ 2 ∂(envMeasure d n) :=
        integral_mono hf1_int (integrable_const _) hpt
      _ = (n : ℝ) * r ^ 2 := by rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have h_s1_b : ∫ ω, f1 ω ∂(envMeasure d n) ≤
      warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 2 :=
    stage1_warm_regret_le hd hn hr0 hr1 hθ π
  have h_s1_nonneg : 0 ≤ ∫ ω, f1 ω ∂(envMeasure d n) :=
    integral_nonneg fun ω ↦ Finset.sum_nonneg fun t _ ↦ by
      split_ifs
      · exact sub_nonneg.mpr (inner_playedAction_sq_le π θ_star t ω)
      · exact le_rfl
  have h_s1_le : ∫ ω, f1 ω ∂(envMeasure d n) ≤
      Real.sqrt warmConst * (d : ℝ) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
    have hsq : (∫ ω, f1 ω ∂(envMeasure d n)) ^ 2 ≤
        warmConst * (d : ℝ) ^ 2 * (n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ) := by
      have hmul := mul_le_mul h_s1_a h_s1_b h_s1_nonneg (by positivity)
      have hr_ne : r ≠ 0 := hr0.ne'
      have heq : (n : ℝ) * r ^ 2 *
          (warmConst * (d : ℝ) ^ 2 * Real.log (n : ℝ) * Real.log (d : ℝ) / r ^ 2) =
          warmConst * (d : ℝ) ^ 2 * (n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ) := by
        field_simp [hr_ne]
      rw [← sq] at hmul
      exact hmul.trans_eq heq
    calc ∫ ω, f1 ω ∂(envMeasure d n)
      _ = Real.sqrt ((∫ ω, f1 ω ∂(envMeasure d n)) ^ 2) := (Real.sqrt_sq h_s1_nonneg).symm
      _ ≤ Real.sqrt (warmConst * (d : ℝ) ^ 2 * (n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) :=
        Real.sqrt_le_sqrt hsq
      _ = Real.sqrt warmConst * (d : ℝ) *
            Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
        have hrew : warmConst * (d : ℝ) ^ 2 * (n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ) =
            warmConst * (d : ℝ) ^ 2 * ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by ring
        rw [hrew, Real.sqrt_mul (mul_nonneg warmConst_pos.le (sq_nonneg _)),
          Real.sqrt_mul warmConst_pos.le, Real.sqrt_sq (Nat.cast_nonneg d)]
  let goodStop : Fin n → Set (PolicySeed d n × (Fin n → ℝ)) := fun t₀ ↦
    {ω | T ω = t₀.val ∧ r ^ 2 / 64 ≤ ⟪Aw ω, θ_star⟫_ℝ ^ 2}
  let failAlign : Set (PolicySeed d n × (Fin n → ℝ)) :=
    {ω | T ω + 2 ≤ n ∧ ⟪Aw ω, θ_star⟫_ℝ ^ 2 < r ^ 2 / 64}
  let termStop : Fin n → (PolicySeed d n × (Fin n → ℝ)) → ℝ := fun t₀ ω ↦
    if _ : t₀.val + 2 ≤ n then
      (goodStop t₀).indicator (fun ω' ↦ ∑ s : Fin (n - t₀.val),
        (‖θ_star‖ ^ 2 - ⟪playedAction π θ_star ⟨t₀.val + s.val, by omega⟩ ω', θ_star⟫_ℝ ^ 2)) ω
    else 0
  have hgood_meas : ∀ t₀ : Fin n, MeasurableSet (goodStop t₀) := fun t₀ ↦
    MeasurableSet.inter
      ((measurableSet_singleton t₀.val).preimage hT_meas)
      (measurableSet_le measurable_const hAw_sq_meas)
  have hfail_meas : MeasurableSet failAlign :=
    MeasurableSet.inter
      (measurableSet_le ((measurable_of_countable (fun k : ℕ ↦ k + 2)).comp hT_meas)
        measurable_const)
      (measurableSet_lt hAw_sq_meas measurable_const)
  have hterm_int : ∀ t₀ : Fin n, Integrable (termStop t₀) (envMeasure d n) := fun t₀ ↦ by
    dsimp only [termStop]
    split_ifs with h
    · refine Integrable.indicator ?_ (hgood_meas t₀)
      refine integrable_finsetSum _ fun s _ ↦ ?_
      exact (integrable_const _).sub
        (integrable_inner_playedAction_sq π θ_star ⟨t₀.val + s.val, by omega⟩)
    · exact integrable_zero _ _ _
  have h_pt_f2 : ∀ ω,
      f2 ω ≤ (∑ t₀ : Fin n, termStop t₀ ω) + 1 + failAlign.indicator (fun _ ↦ (n : ℝ) * r ^ 2) ω :=
    fun ω ↦ by
      have hterm_nonneg : ∀ t₀ : Fin n, 0 ≤ termStop t₀ ω := fun t₀ ↦ by
        dsimp only [termStop]
        split_ifs
        · exact Set.indicator_nonneg (fun ω' _ ↦ Finset.sum_nonneg fun s _ ↦
            sub_nonneg.mpr (inner_playedAction_sq_le π θ_star ⟨t₀.val + s.val, by omega⟩ ω')) ω
        · exact le_rfl
      have hsum_nonneg : 0 ≤ ∑ t₀ : Fin n, termStop t₀ ω :=
        Finset.sum_nonneg fun t₀ _ ↦ hterm_nonneg t₀
      have hfail_nonneg : 0 ≤ failAlign.indicator (fun _ ↦ (n : ℝ) * r ^ 2) ω :=
        Set.indicator_nonneg (fun _ _ ↦ by positivity) ω
      have hf2_le_nr2 : f2 ω ≤ (n : ℝ) * r ^ 2 := by
        calc f2 ω
          _ ≤ ∑ _t : Fin n, r ^ 2 := Finset.sum_le_sum fun t _ ↦ by
              split_ifs
              · rw [hnorm]; linarith [sq_nonneg ⟪playedAction π θ_star t ω, θ_star⟫_ℝ]
              · exact sq_nonneg r
          _ = (n : ℝ) * r ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hT2 : T ω + 2 ≤ n
      · by_cases hal : r ^ 2 / 64 ≤ ⟪Aw ω, θ_star⟫_ℝ ^ 2
        · let t₀ : Fin n := ⟨T ω, by omega⟩
          have hmem : ω ∈ goodStop t₀ := ⟨rfl, hal⟩
          let q : ℕ → ℝ := fun k ↦
            if hk : k < n then
              if T ω ≤ k then ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star ⟨k, hk⟩ ω, θ_star⟫_ℝ ^ 2
              else 0
            else 0
          have hq_fin : ∀ t : Fin n,
              (if T ω ≤ t.val then ‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2
               else 0) = q t.val := fun t ↦ by
            simp [q, t.isLt]
          have htail_eq : f2 ω = ∑ s : Fin (n - t₀.val),
              (‖θ_star‖ ^ 2 - ⟪playedAction π θ_star ⟨t₀.val + s.val, by omega⟩ ω,
                θ_star⟫_ℝ ^ 2) := by
            dsimp only [f2]
            simp_rw [hq_fin]
            rw [Fin.sum_univ_eq_sum_range q n]
            have h_split : n = t₀.val + (n - t₀.val) := (Nat.add_sub_of_le (by omega)).symm
            conv_lhs => rw [h_split, Finset.sum_range_add]
            have h_zero : (∑ x ∈ Finset.range t₀.val, q x) = 0 :=
              Finset.sum_eq_zero fun x hx ↦ by
                have hx_lt : x < T ω := Finset.mem_range.mp hx
                have hxn : x < n := lt_of_lt_of_le hx_lt (by omega)
                simp [q, hxn, not_le_of_gt hx_lt]
            rw [h_zero, zero_add, ← Fin.sum_univ_eq_sum_range _ (n - t₀.val)]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hsn : t₀.val + s.val < n := by omega
            have hst : T ω ≤ t₀.val + s.val := by dsimp only [t₀]; omega
            simp [q, hsn, hst]
          have hterm_t₀ : f2 ω = termStop t₀ ω := by
            dsimp only [termStop, t₀]
            simp only [hT2, ↓reduceDIte]
            change f2 ω = (goodStop t₀).indicator _ ω
            rw [Set.indicator_of_mem hmem, htail_eq]
          have hle_sum : termStop t₀ ω ≤ ∑ t₁ : Fin n, termStop t₁ ω :=
            Finset.single_le_sum (fun t₁ _ ↦ hterm_nonneg t₁) (Finset.mem_univ t₀)
          linarith
        · push Not at hal
          have hmem : ω ∈ failAlign := ⟨hT2, hal⟩
          rw [Set.indicator_of_mem hmem]
          linarith
      · push Not at hT2
        have hlt_last : n - 1 < n := by omega
        let t_last : Fin n := ⟨n - 1, hlt_last⟩
        have h_one : f2 ω ≤ 1 := by
          have hcount : (Finset.univ.filter (fun t : Fin n ↦ T ω ≤ t.val)).card ≤ 1 := by
            have hsub : Finset.univ.filter (fun t : Fin n ↦ T ω ≤ t.val) ⊆ {t_last} :=
              fun t ht ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
                rw [Finset.mem_singleton]
                ext
                dsimp only [t_last]
                omega
            exact (Finset.card_le_card hsub).trans (by simp)
          calc f2 ω
            _ = ∑ t ∈ Finset.univ.filter (fun t : Fin n ↦ T ω ≤ t.val),
                  (‖θ_star‖ ^ 2 - ⟪playedAction π θ_star t ω, θ_star⟫_ℝ ^ 2) := by
              dsimp only [f2]; rw [← Finset.sum_filter]
            _ ≤ ∑ _t ∈ Finset.univ.filter (fun t : Fin n ↦ T ω ≤ t.val), r ^ 2 :=
              Finset.sum_le_sum fun t _ ↦ by
                rw [hnorm]; linarith [sq_nonneg ⟪playedAction π θ_star t ω, θ_star⟫_ℝ]
            _ = ((Finset.univ.filter (fun t : Fin n ↦ T ω ≤ t.val)).card : ℝ) * r ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 1 * 1 := mul_le_mul (by exact_mod_cast hcount) (by nlinarith)
              (sq_nonneg r) zero_le_one
            _ = 1 := one_mul 1
        linarith
  have h_term_int_le : ∀ t₀ : Fin n,
      ∫ ω, termStop t₀ ω ∂(envMeasure d n) ≤
        (envMeasure d n).real (goodStop t₀) *
          (C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := fun t₀ ↦ by
    dsimp only [termStop]
    by_cases h : t₀.val + 2 ≤ n
    · simp only [h, ↓reduceDIte]
      rw [integral_indicator (hgood_meas t₀)]
      exact stage2_goodStopEvent_integral_le hr0 hr1 hd hn θ_star hθ t₀ (by omega)
    · simp only [h, ↓reduceDIte, integral_zero]
      exact mul_nonneg measureReal_nonneg
        (mul_nonneg (mul_nonneg C_opt_64_pos.le (Nat.cast_nonneg d)) (Real.sqrt_nonneg _))
  have hgood_disj : Pairwise (Function.onFun Disjoint goodStop) := by
    intro t₁ t₂ hne
    rw [Function.onFun, Set.disjoint_iff]
    rintro ω ⟨⟨h1, _⟩, ⟨h2, _⟩⟩
    exact hne (Fin.ext (h1.symm.trans h2))
  have h_sum_real_le : (∑ t₀ : Fin n, (envMeasure d n).real (goodStop t₀)) ≤ 1 := by
    rw [← measureReal_iUnion_fintype hgood_disj hgood_meas]
    exact measureReal_le_one
  have h_fail_prob_le : (envMeasure d n).real failAlign ≤ 1 / (n : ℝ) := by
    let S : Set (PolicySeed d n × (Fin n → ℝ)) :=
      {ω | T ω = n ∨ r ^ 2 / 64 ≤ ⟪Aw ω, θ_star⟫_ℝ ^ 2}
    have hsub : failAlign ⊆ Sᶜ := by
      rintro ω ⟨h1, h2⟩ hS
      rcases hS with hTn | halign
      · omega
      · linarith
    have hw := thm_warm_part2 hd hn hr0 hr1 hθ
    have hS_meas : MeasurableSet S :=
      MeasurableSet.union ((measurableSet_singleton n).preimage hT_meas)
        (measurableSet_le measurable_const hAw_sq_meas)
    have hcomp : (envMeasure d n).real Sᶜ = 1 - (envMeasure d n).real S := by
      rw [measureReal_compl hS_meas, probReal_univ]
    calc (envMeasure d n).real failAlign
      _ ≤ (envMeasure d n).real Sᶜ := measureReal_mono hsub (measure_ne_top _ _)
      _ = 1 - (envMeasure d n).real S := hcomp
      _ ≤ 1 / (n : ℝ) := by linarith
  have h_fail_int_le :
      ∫ ω, failAlign.indicator (fun _ ↦ (n : ℝ) * r ^ 2) ω ∂(envMeasure d n) ≤ 1 := by
    rw [integral_indicator_const _ hfail_meas, smul_eq_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    calc (envMeasure d n).real failAlign * ((n : ℝ) * r ^ 2)
      _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * 1) :=
        mul_le_mul h_fail_prob_le (mul_le_mul_of_nonneg_left (by nlinarith) hn_pos.le)
          (by positivity) (by positivity)
      _ = 1 := by field_simp [hn_pos.ne']
  have h_s2_le : ∫ ω, f2 ω ∂(envMeasure d n) ≤
      C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 2 := by
    let h_sum_fn : PolicySeed d n × (Fin n → ℝ) → ℝ := fun ω ↦ ∑ t₀ : Fin n, termStop t₀ ω
    let h_fail_fn : PolicySeed d n × (Fin n → ℝ) → ℝ :=
      failAlign.indicator (fun _ ↦ (n : ℝ) * r ^ 2)
    have hint_sum : Integrable h_sum_fn (envMeasure d n) :=
      integrable_finsetSum _ fun t₀ _ ↦ hterm_int t₀
    have hint_fail : Integrable h_fail_fn (envMeasure d n) :=
      (integrable_const ((n : ℝ) * r ^ 2)).indicator hfail_meas
    have h_rhs_int : Integrable (fun ω ↦ (h_sum_fn ω + 1) + h_fail_fn ω) (envMeasure d n) :=
      (hint_sum.add (integrable_const 1)).add hint_fail
    have hmono : ∫ ω, f2 ω ∂(envMeasure d n) ≤
        ∫ ω, ((h_sum_fn ω + 1) + h_fail_fn ω) ∂(envMeasure d n) :=
      integral_mono hf2_int h_rhs_int h_pt_f2
    have h_rhs_eval : ∫ ω, ((h_sum_fn ω + 1) + h_fail_fn ω) ∂(envMeasure d n) =
        (∑ t₀ : Fin n, ∫ ω, termStop t₀ ω ∂(envMeasure d n)) + 1 +
          ∫ ω, h_fail_fn ω ∂(envMeasure d n) := by
      have h1 := integral_add (μ := envMeasure d n) (hint_sum.add (integrable_const 1)) hint_fail
      have h2 := integral_add (μ := envMeasure d n) hint_sum (integrable_const 1)
      dsimp only [Pi.add_apply] at h1 h2
      rw [h1, h2, integral_finsetSum _ fun t₀ _ ↦ hterm_int t₀,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hsum_terms : (∑ t₀ : Fin n, ∫ ω, termStop t₀ ω ∂(envMeasure d n)) ≤
        C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
      have hC_nonneg : 0 ≤ C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
        mul_nonneg (mul_nonneg C_opt_64_pos.le (Nat.cast_nonneg d)) (Real.sqrt_nonneg _)
      calc (∑ t₀ : Fin n, ∫ ω, termStop t₀ ω ∂(envMeasure d n))
        _ ≤ ∑ t₀ : Fin n, (envMeasure d n).real (goodStop t₀) *
              (C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          Finset.sum_le_sum fun t₀ _ ↦ h_term_int_le t₀
        _ = (∑ t₀ : Fin n, (envMeasure d n).real (goodStop t₀)) *
              (C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) := by
          rw [← Finset.sum_mul]
        _ ≤ 1 * (C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h_sum_real_le hC_nonneg
        _ = C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := one_mul _
    linarith
  have hsqrt_wc : Real.sqrt warmConst ≤ warmConst + 1 := by
    have h1 : warmConst ≤ (warmConst + 1) ^ 2 := by
      nlinarith [warmConst_pos]
    calc Real.sqrt warmConst
      _ ≤ Real.sqrt ((warmConst + 1) ^ 2) := Real.sqrt_le_sqrt h1
      _ = warmConst + 1 := Real.sqrt_sq (by linarith [warmConst_pos])
  have hsqrt_2 : Real.sqrt 2 ≤ 2 := by
    calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 2 := Real.sqrt_sq zero_le_two
  let S : ℝ := (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ))
  have hS_ge : 1 ≤ S := one_le_d_sqrt_n_log_n_log_d hd hn
  have h_s1_S : ∫ ω, f1 ω ∂(envMeasure d n) ≤ (warmConst + 1) * S := by
    have h0 : Real.sqrt warmConst * (d : ℝ) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) = Real.sqrt warmConst * S := by
      dsimp only [S]; ring
    exact h_s1_le.trans (h0 ▸ mul_le_mul_of_nonneg_right hsqrt_wc (by linarith))
  have h_s2_S : ∫ ω, f2 ω ∂(envMeasure d n) ≤ (2 * C_opt_64 + 2) * S := by
    have hmul : C_opt_64 * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤
        2 * C_opt_64 * S := by
      have h1 := mul_le_mul_of_nonneg_left (sqrt_n_log_n_le_sqrt_two_mul hd hn)
        (mul_nonneg C_opt_64_pos.le (Nat.cast_nonneg d))
      have h2 : C_opt_64 * (d : ℝ) * (Real.sqrt 2 *
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ))) =
          (C_opt_64 * Real.sqrt 2) * S := by dsimp only [S]; ring
      have h3 : (C_opt_64 * Real.sqrt 2) * S ≤ (C_opt_64 * 2) * S :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_2 C_opt_64_pos.le)
          (by linarith)
      linarith
    linarith
  calc cumulativeRegret π θ_star
    _ = (∫ ω, f1 ω ∂(envMeasure d n)) + (∫ ω, f2 ω ∂(envMeasure d n)) := h_reg_split
    _ ≤ (warmConst + 1) * S + (2 * C_opt_64 + 2) * S := add_le_add h_s1_S h_s2_S
    _ = C_main * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
      unfold C_main; dsimp only [S]; ring

/-- Cumulative regret bound for `warmStartETCPolicy` when $d \ge 2, n \ge 2, r \in [0, 1]$
and $\theta_\star \in \mathbb{S}^{d-1}_r$ (Section 6, lines 613–624). -/
theorem warmStartETCPolicy_cumulativeRegret_le {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ_star ∈ euclideanSphere d r) :
    cumulativeRegret (warmStartETCPolicy d n r) θ_star ≤
      C_main * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
  rw [warmStartETCPolicy, cumulativeRegret_onlineToBatchPolicy]
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · have hnorm0 : ‖θ_star‖ = 0 := mem_euclideanSphere_iff.mp hθ
    refine (cumulativeRegret_le (warmStartETCBasePolicy d n 0) θ_star).trans ?_
    rw [hnorm0, sq, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg C_main_pos.le (Nat.cast_nonneg d)) (Real.sqrt_nonneg _)
  · exact warmStartETCBasePolicy_cumulativeRegret_le_pos hd hn hr_pos hr1 hθ

/-- Simple regret bound for `warmStartETCPolicy` when $d \ge 2, n \ge 2, r \in [0, 1]$
and $\theta_\star \in \mathbb{S}^{d-1}_r$ (Section 6, lines 629–638). -/
theorem warmStartETCPolicy_simpleRegret_le {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {θ_star : EuclideanSpace ℝ (Fin d)}
    (hθ : θ_star ∈ euclideanSphere d r) :
    simpleRegret (warmStartETCPolicy d n r) θ_star ≤
      C_main * (d : ℝ) * Real.sqrt (Real.log (n : ℝ) * Real.log (d : ℝ) / (n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have hn_cast_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogn : 0 ≤ Real.log (n : ℝ) := by
    linarith [half_lt_log_two, Real.log_le_log zero_lt_two hn2]
  have hlogd : 0 ≤ Real.log (d : ℝ) := by
    linarith [half_lt_log_two, Real.log_le_log zero_lt_two hd2]
  rw [warmStartETCPolicy,
    simpleRegret_uniformSample_eq_cumulativeRegret_div hn_pos
      (isActionSeedOnlyPolicy_warmStartETCBasePolicy d n r) θ_star]
  have h_cum := warmStartETCPolicy_cumulativeRegret_le hd hn hr0 hr1 hθ
  rw [warmStartETCPolicy, cumulativeRegret_onlineToBatchPolicy] at h_cum
  calc cumulativeRegret (warmStartETCBasePolicy d n r) θ_star / (n : ℝ)
    _ ≤ (C_main * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ))) /
          (n : ℝ) :=
      div_le_div_of_nonneg_right h_cum hn_cast_pos.le
    _ = C_main * (d : ℝ) * Real.sqrt (Real.log (n : ℝ) * Real.log (d : ℝ) / (n : ℝ)) := by
      have h_sqrt :
          Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) / (n : ℝ) =
            Real.sqrt (Real.log (n : ℝ) * Real.log (d : ℝ) / (n : ℝ)) := by
        calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) / (n : ℝ)
          _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) /
                Real.sqrt ((n : ℝ) ^ 2) := by
            rw [Real.sqrt_sq hn_cast_pos.le]
          _ = Real.sqrt (((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) / (n : ℝ) ^ 2) :=
            (Real.sqrt_div (by positivity) _).symm
          _ = Real.sqrt (Real.log (n : ℝ) * Real.log (d : ℝ) / (n : ℝ)) := by
            congr 1; field_simp [hn_cast_pos.ne']
      rw [mul_div_assoc, h_sqrt]

private noncomputable def constBasisPolicy {d : ℕ} (hd : 0 < d) (n : ℕ) : Policy d n where
  act _ _ _ := stdBasisVec d ⟨0, hd⟩
  act_mem _ _ _ := stdBasisVec_mem_euclideanBall d ⟨0, hd⟩
  act_measurable _ := measurable_const
  recommend _ _ := stdBasisVec d ⟨0, hd⟩
  recommend_mem _ _ := stdBasisVec_mem_euclideanBall d ⟨0, hd⟩
  recommend_measurable := measurable_const

private lemma isActionSeedOnlyPolicy_constBasisPolicy {d : ℕ} (hd : 0 < d) (n : ℕ) :
    IsActionSeedOnlyPolicy (constBasisPolicy hd n) := by
  intro _ _ _ _ _; rfl

private lemma cumulativeRegret_constBasisPolicy_dim_one (n : ℕ)
    (θ_star : EuclideanSpace ℝ (Fin 1)) :
    cumulativeRegret (constBasisPolicy (d := 1) Nat.one_pos n) θ_star ≤ 0 := by
  rw [cumulativeRegret_eq_integral_sum_sub]
  have hzero : ∀ ω : PolicySeed 1 n × (Fin n → ℝ),
      (∑ t : Fin n,
        (‖θ_star‖ ^ 2 -
          ⟪playedAction (constBasisPolicy (d := 1) Nat.one_pos n) θ_star t ω, θ_star⟫_ℝ ^ 2)) =
      (0 : ℝ) := fun ω ↦ by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have h_act : playedAction (constBasisPolicy (d := 1) Nat.one_pos n) θ_star t ω =
        stdBasisVec 1 0 := rfl
    rw [h_act, inner_stdBasisVec_left]
    have hnorm : ‖θ_star‖ ^ 2 = θ_star 0 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp
    rw [hnorm, sub_self]
  simp_rw [hzero]
  rw [integral_zero]

/-- Minimax cumulative regret upper bound (``, `rank-1.tex` line 217):
for all $d \in \mathbb{N}$ and $n \ge 2$,
$$\mathrm{Reg}_n^\star \le C_{\mathrm{main}} d \sqrt{n \log n \log d}.$$ -/
theorem thm_main {d n : ℕ} (hn : 2 ≤ n) :
    minimaxRegret d n ≤
      C_main * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) := by
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_eq : d = 0 := by omega
    subst hd_eq
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    refine minimaxRegret_le_of_cumulativeRegret_le le_rfl fun r _ ↦ ⟨zeroPolicy 0 n, fun θ _ ↦ ?_⟩
    have h0 : θ = 0 := Subsingleton.elim θ 0
    simpa [h0] using cumulativeRegret_le (zeroPolicy 0 n) 0
  · simp only [Nat.cast_one, Real.log_one, mul_zero, Real.sqrt_zero]
    refine minimaxRegret_le_of_cumulativeRegret_le le_rfl fun r _ ↦
      ⟨constBasisPolicy Nat.one_pos n, fun θ _ ↦ cumulativeRegret_constBasisPolicy_dim_one n θ⟩
  · have hB0 : 0 ≤ C_main * (d : ℝ) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) :=
      mul_nonneg (mul_nonneg C_main_pos.le (Nat.cast_nonneg d)) (Real.sqrt_nonneg _)
    refine minimaxRegret_le_of_cumulativeRegret_le hB0 fun r hr ↦
      ⟨warmStartETCBasePolicy d n r, fun θ hθ ↦ ?_⟩
    have h := warmStartETCPolicy_cumulativeRegret_le hd2 hn hr.1 hr.2 hθ
    rwa [warmStartETCPolicy, cumulativeRegret_onlineToBatchPolicy] at h

/-- Existential universal-constant form of `` (`rank-1.tex` line 217). -/
theorem thm_main_exists :
    ∃ C > 0, ∀ {d n : ℕ}, 2 ≤ n →
      minimaxRegret d n ≤
        C * (d : ℝ) * Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) :=
  ⟨C_main, C_main_pos, fun hn ↦ thm_main hn⟩

/-- Minimax simple regret upper bound (``, `rank-1.tex` line 226):
for all $d \in \mathbb{N}$ and $n \ge 2$,
$$\mathrm{reg}_n^\star \le C_{\mathrm{main}} d \sqrt{\frac{\log n \log d}{n}}.$$ -/
theorem thm_simple_upper {d n : ℕ} (hn : 2 ≤ n) :
    minimaxSimpleRegret d n ≤
      C_main * (d : ℝ) * Real.sqrt (Real.log (n : ℝ) * Real.log (d : ℝ) / (n : ℝ)) := by
  have hn_pos : 0 < n := by omega
  have hn_cast_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
  · have hd_eq : d = 0 := by omega
    subst hd_eq
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    rw [show (0 : ℝ) = 0 / (n : ℝ) from (zero_div _).symm]
    refine minimaxSimpleRegret_le_div_of_cumulativeRegret_le hn_pos le_rfl fun r _ ↦
      ⟨zeroPolicy 0 n, fun _ _ _ _ _ ↦ rfl, fun θ _ ↦ ?_⟩
    have h0 : θ = 0 := Subsingleton.elim θ 0
    simpa [h0] using cumulativeRegret_le (zeroPolicy 0 n) 0
  · simp only [Nat.cast_one, Real.log_one, mul_zero, zero_div, Real.sqrt_zero]
    rw [show (0 : ℝ) = 0 / (n : ℝ) from (zero_div _).symm]
    refine minimaxSimpleRegret_le_div_of_cumulativeRegret_le hn_pos le_rfl fun r _ ↦
      ⟨constBasisPolicy Nat.one_pos n, isActionSeedOnlyPolicy_constBasisPolicy Nat.one_pos n,
        fun θ _ ↦ cumulativeRegret_constBasisPolicy_dim_one n θ⟩
  · have h_sqrt :
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) / (n : ℝ) =
          Real.sqrt (Real.log (n : ℝ) * Real.log (d : ℝ) / (n : ℝ)) := by
      calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) / (n : ℝ)
        _ = Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) /
              Real.sqrt ((n : ℝ) ^ 2) := by
          rw [Real.sqrt_sq hn_cast_pos.le]
        _ = Real.sqrt (((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) / (n : ℝ) ^ 2) :=
          (Real.sqrt_div (by positivity) _).symm
        _ = Real.sqrt (Real.log (n : ℝ) * Real.log (d : ℝ) / (n : ℝ)) := by
          congr 1; field_simp [hn_cast_pos.ne']
    have hB0 : 0 ≤ C_main * (d : ℝ) *
        Real.sqrt ((n : ℝ) * Real.log (n : ℝ) * Real.log (d : ℝ)) :=
      mul_nonneg (mul_nonneg C_main_pos.le (Nat.cast_nonneg d)) (Real.sqrt_nonneg _)
    have hdiv := minimaxSimpleRegret_le_div_of_cumulativeRegret_le hn_pos hB0 fun r hr ↦
      ⟨warmStartETCBasePolicy d n r, isActionSeedOnlyPolicy_warmStartETCBasePolicy d n r,
        fun θ hθ ↦ by
          have h := warmStartETCPolicy_cumulativeRegret_le hd2 hn hr.1 hr.2 hθ
          rwa [warmStartETCPolicy, cumulativeRegret_onlineToBatchPolicy] at h⟩
    refine hdiv.trans_eq ?_
    rw [mul_div_assoc, h_sqrt]

/-- Existential universal-constant form of `` (`rank-1.tex` line 226). -/
theorem thm_simple_upper_exists :
    ∃ C > 0, ∀ {d n : ℕ}, 2 ≤ n →
      minimaxSimpleRegret d n ≤
        C * (d : ℝ) * Real.sqrt (Real.log (n : ℝ) * Real.log (d : ℝ) / (n : ℝ)) :=
  ⟨C_main, C_main_pos, fun hn ↦ thm_simple_upper hn⟩

end Papers.arxiv_2106_01660
