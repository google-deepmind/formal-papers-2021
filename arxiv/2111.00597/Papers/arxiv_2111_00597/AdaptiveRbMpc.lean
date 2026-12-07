module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00597.MpcStability

/-!
# Certified RB-MPC Suboptimality Bounds and Adaptive Horizon Selection

Formalizes Section 3 (`3.1`, `3.2`, `3.3`) and the stability-margin threshold analysis of Section
5.2.1 (line 1754) of Saskia Dietze and Martin A. Grepl, *"Reduced Order Model Predictive Control
for Parametrized Parabolic Partial Differential Equations"* (`arXiv:2111.00597v2`, updated
`2022-10-25`, compiled source `rb_mpc_arxiv.tex`), under standard Lean axioms:

- Unconstrained online-computable RB-MPC suboptimality estimate `rbSuboptimalityDegreeUC` and
  certified Lyapunov decrease (`prop:Alpha_UC`, `eq:omegatilde_uc`).
- Constrained lower bound chain `reducedOptimalValue_sub_delta_le_optimalValue`
  (`eq:Alpha_C_add_est`), constrained suboptimality estimate `rbSuboptimalityDegreeC`, and
  certified Lyapunov decrease (`prop:Alpha_C`, `eq:omegatilde_c`).
- Adaptive prediction-horizon search `adaptiveHorizon`, fallback `adaptiveHorizonOrMax`, and exact
  `while`-loop output `adaptiveWhileLoop` (`alg:Adaptive_RB_MPC`), with minimality and threshold
  monotonicity in `ω_min` (Section 3.3 L1046, Section 5.2.1 L1754).
- Horizon monotonicity of `optimalValue` when `σ₂ = 0`, single-step certified decrease, and
  closed-loop fixed-horizon and adaptive-horizon RB-MPC suboptimality and global asymptotic
  stability along trajectories (Section 3.3 L956).
-/

public section

noncomputable section

open scoped InnerProductSpace BigOperators ENNReal Topology

namespace Papers.arxiv_2111_00597

/-! ### 1. Adaptive Prediction-Horizon Search (`alg:Adaptive_RB_MPC`) and Reference Windows -/

/-- Certified minimal stabilizing horizon search (`alg:Adaptive_RB_MPC`, lines 1001–1038 & L1046):
returns the smallest `K ∈ {1, ..., K_max}` with `ω_min < ω_tilde K`, or `none` if none exists. -/
def adaptiveHorizon (ω_min : ℝ) (K_max : ℕ) (ω_tilde : ℕ → ℝ) : Option ℕ :=
  let S_qual := @Finset.filter ℕ (fun K ↦ ω_min < ω_tilde K) (fun _ ↦ Classical.dec _)
    (Finset.Icc 1 K_max)
  if h : S_qual.Nonempty then some (S_qual.min' h) else none

theorem adaptiveHorizon_def (ω_min : ℝ) (K_max : ℕ) (ω_tilde : ℕ → ℝ) :
    adaptiveHorizon ω_min K_max ω_tilde =
      let S_qual := @Finset.filter ℕ (fun K ↦ ω_min < ω_tilde K) (fun _ ↦ Classical.dec _)
        (Finset.Icc 1 K_max)
      if h : S_qual.Nonempty then some (S_qual.min' h) else none := by rfl

theorem adaptiveHorizon_mem_of_eq_some {ω_min : ℝ} {K_max K : ℕ} {ω_tilde : ℕ → ℝ}
    (h : adaptiveHorizon ω_min K_max ω_tilde = some K) :
    1 ≤ K ∧ K ≤ K_max ∧ ω_min < ω_tilde K := by
  rw [adaptiveHorizon_def] at h
  dsimp only at h
  split_ifs at h with hne
  · injection h with hK
    have hmem := Finset.min'_mem _ hne
    rw [hK, @Finset.mem_filter _ _ (fun _ ↦ Classical.dec _), Finset.mem_Icc] at hmem
    exact ⟨hmem.1.1, hmem.1.2, hmem.2⟩

/-- Minimality of `adaptiveHorizon`: every `1 ≤ K' < K` fails `ω_min < ω_tilde K'`. -/
theorem adaptiveHorizon_minimal {ω_min : ℝ} {K_max K : ℕ} {ω_tilde : ℕ → ℝ}
    (h : adaptiveHorizon ω_min K_max ω_tilde = some K) {K' : ℕ} (h1 : 1 ≤ K') (hlt : K' < K) :
    ω_tilde K' ≤ ω_min := by
  have hmem := adaptiveHorizon_mem_of_eq_some h
  rw [adaptiveHorizon_def] at h
  dsimp only at h
  split_ifs at h with hne
  injection h with hmin
  by_contra hgt
  push Not at hgt
  have hK'_mem : K' ∈ @Finset.filter ℕ (fun j ↦ ω_min < ω_tilde j) (fun _ ↦ Classical.dec _)
      (Finset.Icc 1 K_max) :=
    (@Finset.mem_filter _ _ (fun _ ↦ Classical.dec _) _ _).mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, hlt.le.trans hmem.2.1⟩, hgt⟩
  have hle := Finset.min'_le _ K' hK'_mem
  omega

theorem adaptiveHorizon_eq_some_iff {ω_min : ℝ} {K_max K : ℕ} {ω_tilde : ℕ → ℝ} :
    adaptiveHorizon ω_min K_max ω_tilde = some K ↔
      1 ≤ K ∧ K ≤ K_max ∧ ω_min < ω_tilde K ∧ ∀ K', 1 ≤ K' → K' < K → ω_tilde K' ≤ ω_min := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, hmax, hgt, hmin⟩ ↦ ?_⟩
  · obtain ⟨ha, hb, hc⟩ := adaptiveHorizon_mem_of_eq_some h
    exact ⟨ha, hb, hc, fun K' h1' hlt ↦ adaptiveHorizon_minimal h h1' hlt⟩
  · rw [adaptiveHorizon_def]; dsimp only
    have hK_mem : K ∈ @Finset.filter ℕ (fun j ↦ ω_min < ω_tilde j) (fun _ ↦ Classical.dec _)
        (Finset.Icc 1 K_max) :=
      (@Finset.mem_filter _ _ (fun _ ↦ Classical.dec _) _ _).mpr
        ⟨Finset.mem_Icc.mpr ⟨h1, hmax⟩, hgt⟩
    split_ifs with hne
    · congr 1
      have hle := Finset.min'_le _ K hK_mem
      have hm_mem := Finset.min'_mem _ hne
      rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.dec _), Finset.mem_Icc] at hm_mem
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact heq
      · linarith [hmin _ hm_mem.1.1 hlt, hm_mem.2]
    · exact absurd ⟨K, hK_mem⟩ hne

theorem adaptiveHorizon_eq_none_iff {ω_min : ℝ} {K_max : ℕ} {ω_tilde : ℕ → ℝ} :
    adaptiveHorizon ω_min K_max ω_tilde = none ↔
      ∀ K, 1 ≤ K → K ≤ K_max → ω_tilde K ≤ ω_min := by
  rw [adaptiveHorizon_def]; dsimp only
  split_ifs with hne
  · simp only [false_iff]
    obtain ⟨K, hK⟩ := hne
    rw [@Finset.mem_filter _ _ (fun _ ↦ Classical.dec _), Finset.mem_Icc] at hK
    push Not; exact ⟨K, hK.1.1, hK.1.2, hK.2⟩
  · simp only [true_iff]
    intro K h1 hmax
    by_contra hgt; push Not at hgt
    exact hne ⟨K, (@Finset.mem_filter _ _ (fun _ ↦ Classical.dec _) _ _).mpr
      ⟨Finset.mem_Icc.mpr ⟨h1, hmax⟩, hgt⟩⟩

theorem exists_adaptiveHorizon_eq_some_of_lt {ω_min : ℝ} {K_max K : ℕ} {ω_tilde : ℕ → ℝ}
    (h1 : 1 ≤ K) (hmax : K ≤ K_max) (hgt : ω_min < ω_tilde K) :
    ∃ K₀, adaptiveHorizon ω_min K_max ω_tilde = some K₀ ∧ K₀ ≤ K := by
  have hK_mem : K ∈ @Finset.filter ℕ (fun j ↦ ω_min < ω_tilde j) (fun _ ↦ Classical.dec _)
      (Finset.Icc 1 K_max) :=
    (@Finset.mem_filter _ _ (fun _ ↦ Classical.dec _) _ _).mpr ⟨Finset.mem_Icc.mpr ⟨h1, hmax⟩, hgt⟩
  rw [adaptiveHorizon_def]; dsimp only
  split_ifs with hne
  · exact ⟨_, rfl, Finset.min'_le _ K hK_mem⟩
  · exact absurd ⟨K, hK_mem⟩ hne

/-- **Threshold monotonicity of the minimal stabilizing horizon** (Section 3.3 L1046, Section 5.2.1
L1754): increasing the acceptance threshold from `ω_min₁` to `ω_min₂ ≥ ω_min₁` cannot decrease the
minimal qualifying horizon `K`. -/
theorem adaptiveHorizon_mono_threshold {ω_min₁ ω_min₂ : ℝ} {K_max K₂ : ℕ} {ω_tilde : ℕ → ℝ}
    (hω : ω_min₁ ≤ ω_min₂) (h₂ : adaptiveHorizon ω_min₂ K_max ω_tilde = some K₂) :
    ∃ K₁, adaptiveHorizon ω_min₁ K_max ω_tilde = some K₁ ∧ K₁ ≤ K₂ := by
  obtain ⟨h1, hmax, hgt⟩ := adaptiveHorizon_mem_of_eq_some h₂
  exact exists_adaptiveHorizon_eq_some_of_lt h1 hmax (lt_of_le_of_lt hω hgt)

/-- Totalized horizon selector returning `K_max` as fallback if no `K ≤ K_max` exceeds `ω_min`. -/
def adaptiveHorizonOrMax (ω_min : ℝ) (K_max : ℕ) (ω_tilde : ℕ → ℝ) : ℕ :=
  (adaptiveHorizon ω_min K_max ω_tilde).getD K_max

theorem adaptiveHorizonOrMax_def (ω_min : ℝ) (K_max : ℕ) (ω_tilde : ℕ → ℝ) :
    adaptiveHorizonOrMax ω_min K_max ω_tilde =
      (adaptiveHorizon ω_min K_max ω_tilde).getD K_max := by rfl

theorem adaptiveHorizonOrMax_eq_of_some {ω_min : ℝ} {K_max K : ℕ} {ω_tilde : ℕ → ℝ}
    (h : adaptiveHorizon ω_min K_max ω_tilde = some K) :
    adaptiveHorizonOrMax ω_min K_max ω_tilde = K := by
  rw [adaptiveHorizonOrMax_def, h]; rfl

theorem adaptiveHorizonOrMax_pos {ω_min : ℝ} {K_max : ℕ} (hK_max : 0 < K_max)
    (ω_tilde : ℕ → ℝ) : 0 < adaptiveHorizonOrMax ω_min K_max ω_tilde := by
  rw [adaptiveHorizonOrMax_def]
  cases h : adaptiveHorizon ω_min K_max ω_tilde with
  | none => exact hK_max
  | some K => exact (adaptiveHorizon_mem_of_eq_some h).1

theorem adaptiveHorizonOrMax_le {ω_min : ℝ} (K_max : ℕ) (ω_tilde : ℕ → ℝ) :
    adaptiveHorizonOrMax ω_min K_max ω_tilde ≤ K_max := by
  rw [adaptiveHorizonOrMax_def]
  cases h : adaptiveHorizon ω_min K_max ω_tilde with
  | none => exact le_rfl
  | some K => exact (adaptiveHorizon_mem_of_eq_some h).2.1

/-- Unconditional threshold monotonicity of `adaptiveHorizonOrMax`. -/
theorem adaptiveHorizonOrMax_mono_threshold {ω_min₁ ω_min₂ : ℝ} (hω : ω_min₁ ≤ ω_min₂)
    (K_max : ℕ) (ω_tilde : ℕ → ℝ) :
    adaptiveHorizonOrMax ω_min₁ K_max ω_tilde ≤ adaptiveHorizonOrMax ω_min₂ K_max ω_tilde := by
  cases h₂ : adaptiveHorizon ω_min₂ K_max ω_tilde with
  | none =>
    rw [adaptiveHorizonOrMax_def ω_min₂, h₂]; exact adaptiveHorizonOrMax_le K_max ω_tilde
  | some K₂ =>
    obtain ⟨K₁, h₁, hle⟩ := adaptiveHorizon_mono_threshold hω h₂
    rw [adaptiveHorizonOrMax_eq_of_some h₁, adaptiveHorizonOrMax_eq_of_some h₂]; exact hle

/-- Fuel-bounded execution of the literal `while` loop in lines 1009–1034 of `alg:Adaptive_RB_MPC`
(`while ω_tilde K ≤ ω_min and K ≤ K_max do K ← K + 1`, starting from the first tested `K = 1`). -/
def adaptiveWhileAux (ω_min : ℝ) (ω_tilde : ℕ → ℝ) : ℕ → ℕ → ℕ
  | 0, K => K
  | fuel + 1, K =>
    @ite _ (ω_min < ω_tilde K) (Classical.dec _) K (adaptiveWhileAux ω_min ω_tilde fuel (K + 1))

/-- Exact loop output of lines 1009–1034 of `alg:Adaptive_RB_MPC` (generalized to `ω_min ≥ 0`). -/
def adaptiveWhileLoop (ω_min : ℝ) (K_max : ℕ) (ω_tilde : ℕ → ℝ) : ℕ :=
  adaptiveWhileAux ω_min ω_tilde K_max 1

theorem adaptiveWhileLoop_def (ω_min : ℝ) (K_max : ℕ) (ω_tilde : ℕ → ℝ) :
    adaptiveWhileLoop ω_min K_max ω_tilde = adaptiveWhileAux ω_min ω_tilde K_max 1 := by rfl

private lemma adaptiveWhileAux_eq (ω_min : ℝ) (ω_tilde : ℕ → ℝ) :
    ∀ (fuel K : ℕ), 1 ≤ K → (∀ j, 1 ≤ j → j < K → ω_tilde j ≤ ω_min) →
      adaptiveWhileAux ω_min ω_tilde fuel K =
        adaptiveHorizonOrMax ω_min (K + fuel) ω_tilde
  | 0, K, h1, hprev => by
    rw [adaptiveWhileAux, Nat.add_zero, adaptiveHorizonOrMax_def]
    cases h : adaptiveHorizon ω_min K ω_tilde with
    | none => rfl
    | some K₀ =>
      obtain ⟨h1₀, hle₀, hgt₀⟩ := adaptiveHorizon_mem_of_eq_some h
      rcases eq_or_lt_of_le hle₀ with rfl | hlt
      · rfl
      · linarith [hprev K₀ h1₀ hlt]
  | fuel + 1, K, h1, hprev => by
    rw [adaptiveWhileAux]
    split_ifs with hgt
    · have hsome : adaptiveHorizon ω_min (K + (fuel + 1)) ω_tilde = some K :=
        adaptiveHorizon_eq_some_iff.mpr ⟨h1, by omega, hgt, hprev⟩
      exact (adaptiveHorizonOrMax_eq_of_some hsome).symm
    · push Not at hgt
      have hprev' : ∀ j, 1 ≤ j → j < K + 1 → ω_tilde j ≤ ω_min := fun j hj1 hjlt ↦ by
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hjlt) with rfl | hlt
        · exact hgt
        · exact hprev j hj1 hlt
      rw [adaptiveWhileAux_eq ω_min ω_tilde fuel (K + 1) (by omega) hprev',
        show K + 1 + fuel = K + (fuel + 1) by omega]

/-- The `while` loop in lines 1009–1034 of `alg:Adaptive_RB_MPC` computes
`adaptiveHorizonOrMax ω_min (K_max + 1) ω_tilde` (returning `K` when `adaptiveHorizon ω_min K_max`
succeeds at `K ≤ K_max`). -/
theorem adaptiveWhileLoop_eq (ω_min : ℝ) (K_max : ℕ) (ω_tilde : ℕ → ℝ) :
    adaptiveWhileLoop ω_min K_max ω_tilde =
      adaptiveHorizonOrMax ω_min (K_max + 1) ω_tilde := by
  rw [adaptiveWhileLoop_def, adaptiveWhileAux_eq ω_min ω_tilde K_max 1 le_rfl (by omega),
    Nat.add_comm]

/-- Finite-horizon desired-state window `[t^{i+1}, ..., t^{i+K}]` sliced from `y_d : ℕ → Y`. -/
def windowState {Y : Type*} (y_d : ℕ → Y) (i K : ℕ) (k : Fin K) : Y :=
  y_d (i + k.val + 1)

theorem windowState_def {Y : Type*} (y_d : ℕ → Y) (i K : ℕ) :
    windowState y_d i K = fun k : Fin K ↦ y_d (i + k.val + 1) := by rfl

@[simp, grind =]
theorem windowState_apply {Y : Type*} (y_d : ℕ → Y) (i K : ℕ) (k : Fin K) :
    windowState y_d i K k = y_d (i + k.val + 1) := by rfl

/-- Finite-horizon desired-control window `[u_d^{i+1}, ..., u_d^{i+K}]` sliced from `u_d : ℕ → _`,
where `u_d i` is the desired control on `[t^i, t^{i+1}]`. -/
def windowControl {m : ℕ} (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i K : ℕ) (k : Fin K) :
    EuclideanSpace ℝ (Fin m) :=
  u_d (i + k.val)

theorem windowControl_def {m : ℕ} (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i K : ℕ) :
    windowControl u_d i K = fun k : Fin K ↦ u_d (i + k.val) := by rfl

@[simp, grind =]
theorem windowControl_apply {m : ℕ} (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i K : ℕ) (k : Fin K) :
    windowControl u_d i K k = u_d (i + k.val) := by rfl

namespace ParabolicOcp

variable {Y H H_D : Type*} {m K : ℕ}
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]
variable (S : ParabolicOcp Y H H_D m)

/-! ### 2. Certified RB-MPC Suboptimality (`prop:Alpha_UC` & `prop:Alpha_C`) -/

section RbMpcStability

variable (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
variable (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL)) (hK : 0 < K)
variable {U_ad U_ad_next : Set (Fin K → EuclideanSpace ℝ (Fin m))}
variable (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
variable (hne_next : U_ad_next.Nonempty) (hclosed_next : IsClosed U_ad_next)
  (hconv_next : Convex ℝ U_ad_next)

/-- `(reducedOptimalTriple ... y₀).1 0 = reducedInitProj Y_N hm y₀` (`y_{N,0}` in Section 3). -/
theorem reducedOptimalTriple_zero_eq_reducedInitProj (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    (S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).1 0 =
      S.reducedInitProj Y_N hm y₀ := by
  set t := S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d
  have hspec := S.reducedOptimalTriple_spec Y_N hm hK hne hclosed hconv y₀ y_d u_d
  have hdiff := Y_N.sub_mem (hspec.1.1 0) (S.reducedInitProj_mem Y_N hm y₀)
  have hm0 : S.mass (t.1 0 - S.reducedInitProj Y_N hm y₀)
      (t.1 0 - S.reducedInitProj Y_N hm y₀) = 0 := by
    rw [S.mass_sub_left, hspec.1.2.1 _ hdiff, S.apply_reducedInitProj_eq Y_N hm y₀ hdiff, sub_self]
  rcases id hm with ⟨c, hc_pos, hc⟩
  have h1 := hc ⟨t.1 0 - S.reducedInitProj Y_N hm y₀, hdiff⟩
  simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply, massBilin_apply,
    hm0] at h1
  have hsq : ‖(⟨t.1 0 - S.reducedInitProj Y_N hm y₀, hdiff⟩ : Y_N)‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  exact sub_eq_zero.mp (congr_arg Subtype.val (norm_eq_zero.mp hnorm0))

/-- Numerator of `eq:omegatilde_uc` (`prop:Alpha_UC`, eq. (68), L900). -/
def rbSuboptimalityNumUC (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_d_next : Fin K → Y) (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let t_N := S.reducedOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d
  let y₁ := S.stateStep y₀
    (S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y_d u_d y₀)
  let t_N1 := S.reducedOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
    y₁ y_d_next u_d_next
  S.reducedOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d -
    S.deltaOptCostUnconstrained hK y₀ y_d t_N.1 t_N.2.1 t_N.2.2 -
    S.reducedOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
      y₁ y_d_next u_d_next -
    S.deltaOptCostUnconstrained hK y₁ y_d_next t_N1.1 t_N1.2.1 t_N1.2.2

theorem rbSuboptimalityNumUC_def (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_d_next : Fin K → Y)
    (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.rbSuboptimalityNumUC Y_N hm hK y₀ y_d u_d y_d_next u_d_next =
      let t_N := S.reducedOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
        y₀ y_d u_d
      let y₁ := S.stateStep y₀
        (S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y_d u_d y₀)
      let t_N1 := S.reducedOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
        y₁ y_d_next u_d_next
      S.reducedOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d -
        S.deltaOptCostUnconstrained hK y₀ y_d t_N.1 t_N.2.1 t_N.2.2 -
        S.reducedOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
          y₁ y_d_next u_d_next -
        S.deltaOptCostUnconstrained hK y₁ y_d_next t_N1.1 t_N1.2.1 t_N1.2.2 := by rfl

/-- Unconstrained RB-MPC certified suboptimality degree `\tilde{\omega}_{N,K}(\mu)` (`L900`). -/
def rbSuboptimalityDegreeUC (y_d0 y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_d_next : Fin K → Y)
    (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  S.rbSuboptimalityNumUC Y_N hm hK y₀ y_d u_d y_d_next u_d_next /
    S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀
      (S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y_d u_d y₀)

theorem rbSuboptimalityDegreeUC_def (y_d0 y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_d_next : Fin K → Y)
    (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.rbSuboptimalityDegreeUC Y_N hm hK y_d0 y₀ y_d u_d y_d_next u_d_next =
      S.rbSuboptimalityNumUC Y_N hm hK y₀ y_d u_d y_d_next u_d_next /
        S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀
          (S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
            y_d u_d y₀) := by rfl

/-- Unconditional numerator bound `rbSuboptimalityNumUC ≤ J^{*,uc}(y₀) - J^{*,uc}(y^1_{u_N*})`. -/
theorem rbSuboptimalityNumUC_le (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_d_next : Fin K → Y) (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) :
    let y₁ := S.stateStep y₀
      (S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y_d u_d y₀)
    S.rbSuboptimalityNumUC Y_N hm hK y₀ y_d u_d y_d_next u_d_next ≤
      S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d -
        S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₁ y_d_next u_d_next := by
  intro y₁
  have h0 := abs_le.mp (S.abs_optimalValue_sub_reducedOptimalValue_le_univ Y_N hm hK y₀ y_d u_d)
  have h1 := abs_le.mp
    (S.abs_optimalValue_sub_reducedOptimalValue_le_univ Y_N hm hK y₁ y_d_next u_d_next)
  rw [rbSuboptimalityNumUC_def]; dsimp only at h0 h1 ⊢; linarith [h0.1, h1.2]

theorem runningCost_pos_of_rbSuboptimalityDegreeUC_pos {y_d0 y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y_d_next : Fin K → Y}
    {u_d_next : Fin K → EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < S.rbSuboptimalityDegreeUC Y_N hm hK y_d0 y₀ y_d u_d y_d_next u_d_next) :
    0 < S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀
      (S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
        y_d u_d y₀) := by
  rcases eq_or_lt_of_le (S.runningCost_nonneg y_d0 (u_d ⟨0, hK⟩) y₀
      (S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
        y_d u_d y₀)) with h0 | hlt
  · rw [rbSuboptimalityDegreeUC_def, ← h0, div_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  · exact hlt

/-- **Proposition 3.3 (`prop:Alpha_UC`, L897–932)**. -/
theorem rbSuboptimalityDegreeUC_lyapunov {y_d0 y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y_d_next : Fin K → Y}
    {u_d_next : Fin K → EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < S.rbSuboptimalityDegreeUC Y_N hm hK y_d0 y₀ y_d u_d y_d_next u_d_next) :
    let ω_tilde := S.rbSuboptimalityDegreeUC Y_N hm hK y_d0 y₀ y_d u_d y_d_next u_d_next
    let ω := min ω_tilde 1
    let u_N1 := S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
      y_d u_d y₀
    let y₁ := S.stateStep y₀ u_N1
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₁ y_d_next u_d_next +
          ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 ≤
        S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d ∧
      S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₁ y_d_next u_d_next +
          ω * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 ≤
        S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d := by
  intro ω_tilde ω u_N1 y₁
  have hl_pos := S.runningCost_pos_of_rbSuboptimalityDegreeUC_pos Y_N hm hK hpos
  have hnum := S.rbSuboptimalityNumUC_le Y_N hm hK y₀ y_d u_d y_d_next u_d_next
  have heq : ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 =
      S.rbSuboptimalityNumUC Y_N hm hK y₀ y_d u_d y_d_next u_d_next := by
    dsimp only [ω_tilde, u_N1]; rw [rbSuboptimalityDegreeUC_def, div_mul_cancel₀ _ hl_pos.ne']
  have h_tilde : S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ
        y₁ y_d_next u_d_next + ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 ≤
      S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d := by
    dsimp only [y₁, u_N1] at hnum ⊢; linarith
  have h_min : ω * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 ≤
      ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hl_pos.le
  exact ⟨⟨lt_min hpos zero_lt_one, min_le_right _ _⟩, h_tilde, by linarith⟩

/-- **Lower bound chain `eq:Alpha_C_add_est` (Section 3.2, eq. (74), L938)**. -/
theorem reducedOptimalValue_sub_delta_le_optimalValue (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) :
    let t_N_uc := S.reducedOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
      y₀ y_d u_d
    S.reducedOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d -
        S.deltaOptCostUnconstrained hK y₀ y_d t_N_uc.1 t_N_uc.2.1 t_N_uc.2.2 ≤
      S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d ∧
    S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d ≤
      S.optimalValue hK hne hclosed hconv y₀ y_d u_d := by
  intro t_N_uc
  have h0 := abs_le.mp (S.abs_optimalValue_sub_reducedOptimalValue_le_univ Y_N hm hK y₀ y_d u_d)
  have hmono := S.optimalValue_mono_set hK hne hclosed hconv
    Set.univ_nonempty isClosed_univ convex_univ (Set.subset_univ U_ad) y₀ y_d u_d
  exact ⟨by dsimp only [t_N_uc] at h0 ⊢; linarith [h0.1], hmono⟩

/-- Numerator of `eq:omegatilde_c` (`prop:Alpha_C`, eq. (75), L945). -/
def rbSuboptimalityNumC (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_d_next : Fin K → Y) (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let t_N_uc := S.reducedOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
    y₀ y_d u_d
  let y₁ := S.stateStep y₀ (S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀)
  let t_N1_c := S.reducedOptimalTriple Y_N hm hK hne_next hclosed_next hconv_next
    y₁ y_d_next u_d_next
  S.reducedOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d -
    S.deltaOptCostUnconstrained hK y₀ y_d t_N_uc.1 t_N_uc.2.1 t_N_uc.2.2 -
    S.reducedOptimalValue Y_N hm hK hne_next hclosed_next hconv_next y₁ y_d_next u_d_next -
    S.deltaOptCostConstrained hK y₁ y_d_next u_d_next t_N1_c.1 t_N1_c.2.1 t_N1_c.2.2

theorem rbSuboptimalityNumC_def (y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_d_next : Fin K → Y)
    (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.rbSuboptimalityNumC Y_N hm hK hne hclosed hconv hne_next hclosed_next hconv_next
        y₀ y_d u_d y_d_next u_d_next =
      let t_N_uc := S.reducedOptimalTriple Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
        y₀ y_d u_d
      let y₁ := S.stateStep y₀ (S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀)
      let t_N1_c := S.reducedOptimalTriple Y_N hm hK hne_next hclosed_next hconv_next
        y₁ y_d_next u_d_next
      S.reducedOptimalValue Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d u_d -
        S.deltaOptCostUnconstrained hK y₀ y_d t_N_uc.1 t_N_uc.2.1 t_N_uc.2.2 -
        S.reducedOptimalValue Y_N hm hK hne_next hclosed_next hconv_next y₁ y_d_next u_d_next -
        S.deltaOptCostConstrained hK y₁ y_d_next u_d_next t_N1_c.1 t_N1_c.2.1 t_N1_c.2.2 := by rfl

/-- Control-constrained RB-MPC certified suboptimality degree `\tilde{\omega}_{N,K}(\mu)` (`L945`).
-/
def rbSuboptimalityDegreeC (y_d0 y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_d_next : Fin K → Y)
    (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  S.rbSuboptimalityNumC Y_N hm hK hne hclosed hconv hne_next hclosed_next hconv_next
      y₀ y_d u_d y_d_next u_d_next /
    S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀
      (S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀)

theorem rbSuboptimalityDegreeC_def (y_d0 y₀ : Y) (y_d : Fin K → Y)
    (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_d_next : Fin K → Y)
    (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) :
    S.rbSuboptimalityDegreeC Y_N hm hK hne hclosed hconv hne_next hclosed_next hconv_next
        y_d0 y₀ y_d u_d y_d_next u_d_next =
      S.rbSuboptimalityNumC Y_N hm hK hne hclosed hconv hne_next hclosed_next hconv_next
          y₀ y_d u_d y_d_next u_d_next /
        S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀
          (S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀) := by rfl

/-- Unconditional numerator bound `rbSuboptimalityNumC ≤ J^{*,c}(y₀) - J^{*,c}(y^1_{u_N*})`. -/
theorem rbSuboptimalityNumC_le (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y_d_next : Fin K → Y) (u_d_next : Fin K → EuclideanSpace ℝ (Fin m)) :
    let y₁ := S.stateStep y₀ (S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀)
    S.rbSuboptimalityNumC Y_N hm hK hne hclosed hconv hne_next hclosed_next hconv_next
        y₀ y_d u_d y_d_next u_d_next ≤
      S.optimalValue hK hne hclosed hconv y₀ y_d u_d -
        S.optimalValue hK hne_next hclosed_next hconv_next y₁ y_d_next u_d_next := by
  intro y₁
  have hlo := S.reducedOptimalValue_sub_delta_le_optimalValue Y_N hm hK hne hclosed hconv y₀ y_d u_d
  have hhi := S.optimalValue_sub_reducedOptimalValue_le Y_N hm hK hne_next hclosed_next hconv_next
    y₁ y_d_next u_d_next
  rw [rbSuboptimalityNumC_def]; dsimp only at hlo hhi ⊢; linarith [hlo.1, hlo.2, hhi]

theorem runningCost_pos_of_rbSuboptimalityDegreeC_pos {y_d0 y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y_d_next : Fin K → Y}
    {u_d_next : Fin K → EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < S.rbSuboptimalityDegreeC Y_N hm hK hne hclosed hconv
      hne_next hclosed_next hconv_next y_d0 y₀ y_d u_d y_d_next u_d_next) :
    0 < S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀
      (S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀) := by
  rcases eq_or_lt_of_le (S.runningCost_nonneg y_d0 (u_d ⟨0, hK⟩) y₀
      (S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀)) with h0 | hlt
  · rw [rbSuboptimalityDegreeC_def, ← h0, div_zero] at hpos; exact absurd hpos (lt_irrefl 0)
  · exact hlt

/-- **Proposition 3.4 (`prop:Alpha_C`, L942–949)**. -/
theorem rbSuboptimalityDegreeC_lyapunov {y_d0 y₀ : Y} {y_d : Fin K → Y}
    {u_d : Fin K → EuclideanSpace ℝ (Fin m)} {y_d_next : Fin K → Y}
    {u_d_next : Fin K → EuclideanSpace ℝ (Fin m)}
    (hpos : 0 < S.rbSuboptimalityDegreeC Y_N hm hK hne hclosed hconv
      hne_next hclosed_next hconv_next y_d0 y₀ y_d u_d y_d_next u_d_next) :
    let ω_tilde := S.rbSuboptimalityDegreeC Y_N hm hK hne hclosed hconv
      hne_next hclosed_next hconv_next y_d0 y₀ y_d u_d y_d_next u_d_next
    let ω := min ω_tilde 1
    let u_N1 := S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀
    let y₁ := S.stateStep y₀ u_N1
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      S.optimalValue hK hne_next hclosed_next hconv_next y₁ y_d_next u_d_next +
          ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 ≤
        S.optimalValue hK hne hclosed hconv y₀ y_d u_d ∧
      S.optimalValue hK hne_next hclosed_next hconv_next y₁ y_d_next u_d_next +
          ω * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 ≤
        S.optimalValue hK hne hclosed hconv y₀ y_d u_d := by
  intro ω_tilde ω u_N1 y₁
  have hl_pos := S.runningCost_pos_of_rbSuboptimalityDegreeC_pos Y_N hm hK hne hclosed hconv
    hne_next hclosed_next hconv_next hpos
  have hnum := S.rbSuboptimalityNumC_le Y_N hm hK hne hclosed hconv
    hne_next hclosed_next hconv_next y₀ y_d u_d y_d_next u_d_next
  have heq : ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 =
      S.rbSuboptimalityNumC Y_N hm hK hne hclosed hconv hne_next hclosed_next hconv_next
        y₀ y_d u_d y_d_next u_d_next := by
    dsimp only [ω_tilde, u_N1]; rw [rbSuboptimalityDegreeC_def, div_mul_cancel₀ _ hl_pos.ne']
  have h_tilde : S.optimalValue hK hne_next hclosed_next hconv_next y₁ y_d_next u_d_next +
        ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 ≤
      S.optimalValue hK hne hclosed hconv y₀ y_d u_d := by
    dsimp only [y₁, u_N1] at hnum ⊢; linarith
  have h_min : ω * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 ≤
      ω_tilde * S.runningCost y_d0 (u_d ⟨0, hK⟩) y₀ u_N1 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hl_pos.le
  exact ⟨⟨lt_min hpos zero_lt_one, min_le_right _ _⟩, h_tilde, by linarith⟩

end RbMpcStability

/-! ### 3. Horizon Monotonicity (`σ₂ = 0`) and Adaptive RB-MPC Stability (`alg:Adaptive_RB_MPC`) -/

private lemma stateTrajectory_castLE {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (y₀ : Y)
    (v : Fin K₂ → EuclideanSpace ℝ (Fin m)) (j : Fin (K₁ + 1)) :
    S.stateTrajectory y₀ (fun k : Fin K₁ ↦ v (Fin.castLE hK k)) j =
      S.stateTrajectory y₀ v (Fin.castLE (Nat.succ_le_succ hK) j) := by
  rcases j with ⟨r, hr⟩
  induction r with
  | zero =>
    change S.stateTrajectory y₀ _ 0 = S.stateTrajectory y₀ v 0
    rw [S.stateTrajectory_zero, S.stateTrajectory_zero]
  | succ r ihr =>
    have hr₁ : r < K₁ := Nat.lt_of_succ_lt_succ hr
    have ih := ihr (Nat.lt_succ_of_lt hr₁)
    change S.stateTrajectory y₀ _ (⟨r, hr₁⟩ : Fin K₁).succ =
      S.stateTrajectory y₀ v (⟨r, lt_of_lt_of_le hr₁ hK⟩ : Fin K₂).succ
    rw [S.stateTrajectory_succ, S.stateTrajectory_succ,
      show (⟨r, hr₁⟩ : Fin K₁).castSucc = ⟨r, Nat.lt_succ_of_lt hr₁⟩ from rfl, ih]
    rfl

/-- When `S.σ₂ = 0`, `optimalValue` is monotonically nondecreasing in the prediction horizon `K`
under restriction-compatible control sets (`K₁ ≤ K₂ → J*_{K₁}(y₀) ≤ J*_{K₂}(y₀)`). -/
theorem optimalValue_mono_horizon_of_sigma2_zero (hσ₂ : S.σ₂ = 0) {K₁ K₂ : ℕ}
    (hK₁ : 0 < K₁) (hK : K₁ ≤ K₂)
    {U_ad₁ : Set (Fin K₁ → EuclideanSpace ℝ (Fin m))}
    {U_ad₂ : Set (Fin K₂ → EuclideanSpace ℝ (Fin m))}
    (hne₁ : U_ad₁.Nonempty) (hclosed₁ : IsClosed U_ad₁) (hconv₁ : Convex ℝ U_ad₁)
    (hne₂ : U_ad₂.Nonempty) (hclosed₂ : IsClosed U_ad₂) (hconv₂ : Convex ℝ U_ad₂)
    (hres : ∀ v ∈ U_ad₂, (fun k : Fin K₁ ↦ v (Fin.castLE hK k)) ∈ U_ad₁)
    (y₀ : Y) (y_d₂ : Fin K₂ → Y) (u_d₂ : Fin K₂ → EuclideanSpace ℝ (Fin m)) :
    S.optimalValue hK₁ hne₁ hclosed₁ hconv₁ y₀
        (fun k ↦ y_d₂ (Fin.castLE hK k)) (fun k ↦ u_d₂ (Fin.castLE hK k)) ≤
      S.optimalValue (lt_of_lt_of_le hK₁ hK) hne₂ hclosed₂ hconv₂ y₀ y_d₂ u_d₂ := by
  have hK₂ : 0 < K₂ := lt_of_lt_of_le hK₁ hK
  set t₂ := S.optimalTriple hK₂ hne₂ hclosed₂ hconv₂ y₀ y_d₂ u_d₂
  have hspec₂ := S.optimalTriple_spec hK₂ hne₂ hclosed₂ hconv₂ y₀ y_d₂ u_d₂
  have hy₂ := (S.isStateSolution_iff_eq_stateTrajectory y₀ _ _).mp hspec₂.1
  let v₁ : Fin K₁ → EuclideanSpace ℝ (Fin m) := fun k ↦ t₂.2.2 (Fin.castLE hK k)
  have hv₁ : v₁ ∈ U_ad₁ := hres t₂.2.2 hspec₂.2.2.1
  have hle₁ := S.optimalValue_le_costFunctional hK₁ hne₁ hclosed₁ hconv₁ y₀
    (fun k ↦ y_d₂ (Fin.castLE hK k)) (fun k ↦ u_d₂ (Fin.castLE hK k)) hv₁
  refine hle₁.trans ?_
  rw [optimalValue_def, hy₂, costFunctional_def, costFunctional_def]
  simp only [hσ₂, zero_div, zero_mul, add_zero, controlNormSq_def]
  have hsum_le : ∀ (f : Fin K₂ → ℝ), (∀ k, 0 ≤ f k) →
      ∑ k : Fin K₁, f (Fin.castLE hK k) ≤ ∑ k : Fin K₂, f k := fun f hf ↦ by
    change ∑ k : Fin K₁, f (Fin.castLEEmb hK k) ≤ ∑ k : Fin K₂, f k
    rw [← Finset.sum_map Finset.univ (Fin.castLEEmb hK)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hf k
  have hobs : ∑ k : Fin K₁, S.obsInner (S.stateTrajectory y₀ v₁ k.succ - y_d₂ (Fin.castLE hK k))
        (S.stateTrajectory y₀ v₁ k.succ - y_d₂ (Fin.castLE hK k)) ≤
      ∑ k : Fin K₂, S.obsInner (S.stateTrajectory y₀ t₂.2.2 k.succ - y_d₂ k)
        (S.stateTrajectory y₀ t₂.2.2 k.succ - y_d₂ k) := by
    have heq : ∀ k : Fin K₁, S.stateTrajectory y₀ v₁ k.succ =
        S.stateTrajectory y₀ t₂.2.2 (Fin.castLE hK k).succ := fun k ↦
      S.stateTrajectory_castLE hK y₀ t₂.2.2 k.succ
    simp_rw [heq]
    exact hsum_le (fun k ↦ S.obsInner (S.stateTrajectory y₀ t₂.2.2 k.succ - y_d₂ k)
      (S.stateTrajectory y₀ t₂.2.2 k.succ - y_d₂ k)) fun k ↦ S.obsInner_self_nonneg _
  have hctrl : ∑ k : Fin K₁, ‖(v₁ - fun k ↦ u_d₂ (Fin.castLE hK k)) k‖ ^ 2 ≤
      ∑ k : Fin K₂, ‖(t₂.2.2 - u_d₂) k‖ ^ 2 :=
    hsum_le (fun k ↦ ‖(t₂.2.2 - u_d₂) k‖ ^ 2) fun k ↦ sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hobs
    (mul_nonneg (div_nonneg S.hσ₁_nonneg zero_le_two) S.hτ_pos.le)
  have h2 := mul_le_mul_of_nonneg_left hctrl
    (mul_nonneg (div_nonneg S.hlam_pos.le zero_le_two) S.hτ_pos.le)
  linarith

section AdaptiveAlg

variable (Y_N : Submodule ℝ Y) [CompleteSpace Y_N]
variable (hm : IsCoercive (S.massBilin.bilinearComp Y_N.subtypeL Y_N.subtypeL))

/-- Horizon-candidate unconstrained RB-MPC suboptimality degree at discrete step `i` and state `y`
(`alg:Adaptive_RB_MPC`, line 1030). -/
def rbCandidateDegreeUC (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) (y : Y)
    (K : ℕ) : ℝ :=
  if hK : 0 < K then
    S.rbSuboptimalityDegreeUC Y_N hm hK (y_d i) y (windowState y_d i K) (windowControl u_d i K)
      (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K)
  else 0

theorem rbCandidateDegreeUC_def (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ)
    (y : Y) (K : ℕ) :
    S.rbCandidateDegreeUC Y_N hm y_d u_d i y K =
      if hK : 0 < K then
        S.rbSuboptimalityDegreeUC Y_N hm hK (y_d i) y (windowState y_d i K) (windowControl u_d i K)
          (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K)
      else 0 := by rfl

/-- Horizon-candidate constrained RB-MPC suboptimality degree at discrete step `i` and state `y`. -/
def rbCandidateDegreeC
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) (y : Y) (K : ℕ) : ℝ :=
  if hK : 0 < K then
    S.rbSuboptimalityDegreeC Y_N hm hK (hne i K hK) (hclosed i K hK) (hconv i K hK)
      (hne (i + 1) K hK) (hclosed (i + 1) K hK) (hconv (i + 1) K hK) (y_d i) y
      (windowState y_d i K) (windowControl u_d i K)
      (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K)
  else 0

theorem rbCandidateDegreeC_def
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) (y : Y) (K : ℕ) :
    S.rbCandidateDegreeC Y_N hm hne hclosed hconv y_d u_d i y K =
      if hK : 0 < K then
        S.rbSuboptimalityDegreeC Y_N hm hK (hne i K hK) (hclosed i K hK) (hconv i K hK)
          (hne (i + 1) K hK) (hclosed (i + 1) K hK) (hconv (i + 1) K hK) (y_d i) y
          (windowState y_d i K) (windowControl u_d i K)
          (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K)
      else 0 := by rfl

/-- **Single-step certified decrease of `alg:Adaptive_RB_MPC` (Unconstrained)**:
whenever `0 ≤ ω_min` and `adaptiveHorizon` selects `some K`, the horizon-`K` truth value
decreases by at least `min(ω_min, 1) * l(y_i, u_{N,K}^{*,1})` (strictly when `ω_min > 0`). -/
theorem adaptiveRbMpcUC_step_lyapunov {ω_min : ℝ} (hω_min : 0 ≤ ω_min) {K_max K : ℕ}
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {i : ℕ} {y : Y}
    (hsel : adaptiveHorizon ω_min K_max (S.rbCandidateDegreeUC Y_N hm y_d u_d i y) = some K) :
    1 ≤ K ∧ K ≤ K_max ∧ ∀ (hK : 0 < K),
      let u_N1 := S.reducedOptimalFeedback Y_N hm hK Set.univ_nonempty isClosed_univ convex_univ
        (windowState y_d i K) (windowControl u_d i K) y
      let y₁ := S.stateStep y u_N1
      S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₁
          (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K) +
        min ω_min 1 * S.runningCost (y_d i) (u_d i) y u_N1 ≤
      S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y
        (windowState y_d i K) (windowControl u_d i K) := by
  obtain ⟨h1, hmax, hgt⟩ := adaptiveHorizon_mem_of_eq_some hsel
  refine ⟨h1, hmax, fun hK ↦ ?_⟩
  intro u_N1 y₁
  rw [rbCandidateDegreeUC_def] at hgt
  simp only [hK, ↓reduceDIte] at hgt
  have hpos : 0 < S.rbSuboptimalityDegreeUC Y_N hm hK (y_d i) y
      (windowState y_d i K) (windowControl u_d i K)
      (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K) := lt_of_le_of_lt hω_min hgt
  have hlyap := (S.rbSuboptimalityDegreeUC_lyapunov Y_N hm hK hpos).2.2
  have hmin : min ω_min 1 * S.runningCost (y_d i) (u_d i) y u_N1 ≤
      min (S.rbSuboptimalityDegreeUC Y_N hm hK (y_d i) y
        (windowState y_d i K) (windowControl u_d i K)
        (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K)) 1 *
        S.runningCost (y_d i) (u_d i) y u_N1 :=
    mul_le_mul_of_nonneg_right (min_le_min_right 1 hgt.le) (S.runningCost_nonneg _ _ _ _)
  have hu0 : windowControl u_d i K ⟨0, hK⟩ = u_d i := by simp
  dsimp only [u_N1, y₁] at hlyap hmin ⊢
  rw [hu0] at hlyap
  linarith

/-- **Single-step certified decrease of `alg:Adaptive_RB_MPC` (Constrained)**. -/
theorem adaptiveRbMpcC_step_lyapunov
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    {ω_min : ℝ} (hω_min : 0 ≤ ω_min) {K_max K : ℕ}
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {i : ℕ} {y : Y}
    (hsel : adaptiveHorizon ω_min K_max
      (S.rbCandidateDegreeC Y_N hm hne hclosed hconv y_d u_d i y) = some K) :
    1 ≤ K ∧ K ≤ K_max ∧ ∀ (hK : 0 < K),
      let u_N1 := S.reducedOptimalFeedback Y_N hm hK (hne i K hK) (hclosed i K hK) (hconv i K hK)
        (windowState y_d i K) (windowControl u_d i K) y
      let y₁ := S.stateStep y u_N1
      S.optimalValue hK (hne (i + 1) K hK) (hclosed (i + 1) K hK) (hconv (i + 1) K hK) y₁
          (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K) +
        min ω_min 1 * S.runningCost (y_d i) (u_d i) y u_N1 ≤
      S.optimalValue hK (hne i K hK) (hclosed i K hK) (hconv i K hK) y
        (windowState y_d i K) (windowControl u_d i K) := by
  obtain ⟨h1, hmax, hgt⟩ := adaptiveHorizon_mem_of_eq_some hsel
  refine ⟨h1, hmax, fun hK ↦ ?_⟩
  intro u_N1 y₁
  rw [rbCandidateDegreeC_def] at hgt
  simp only [hK, ↓reduceDIte] at hgt
  have hpos : 0 < S.rbSuboptimalityDegreeC Y_N hm hK (hne i K hK) (hclosed i K hK) (hconv i K hK)
      (hne (i + 1) K hK) (hclosed (i + 1) K hK) (hconv (i + 1) K hK) (y_d i) y
      (windowState y_d i K) (windowControl u_d i K)
      (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K) := lt_of_le_of_lt hω_min hgt
  have hlyap := (S.rbSuboptimalityDegreeC_lyapunov Y_N hm hK (hne i K hK) (hclosed i K hK)
    (hconv i K hK) (hne (i + 1) K hK) (hclosed (i + 1) K hK) (hconv (i + 1) K hK) hpos).2.2
  have hmin : min ω_min 1 * S.runningCost (y_d i) (u_d i) y u_N1 ≤
      min (S.rbSuboptimalityDegreeC Y_N hm hK (hne i K hK) (hclosed i K hK) (hconv i K hK)
        (hne (i + 1) K hK) (hclosed (i + 1) K hK) (hconv (i + 1) K hK) (y_d i) y
        (windowState y_d i K) (windowControl u_d i K)
        (windowState y_d (i + 1) K) (windowControl u_d (i + 1) K)) 1 *
        S.runningCost (y_d i) (u_d i) y u_N1 :=
    mul_le_mul_of_nonneg_right (min_le_min_right 1 hgt.le) (S.runningCost_nonneg _ _ _ _)
  have hu0 : windowControl u_d i K ⟨0, hK⟩ = u_d i := by simp
  dsimp only [u_N1, y₁] at hlyap hmin ⊢
  rw [hu0] at hlyap
  linarith

/-- Unconstrained RB-MPC feedback control selected by `alg:Adaptive_RB_MPC` at step `i`. -/
def adaptiveRbMpcFeedbackUC (ω_min : ℝ) {K_max : ℕ} (hK_max : 0 < K_max)
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) (y : Y) :
    EuclideanSpace ℝ (Fin m) :=
  let K_i := adaptiveHorizonOrMax ω_min K_max (S.rbCandidateDegreeUC Y_N hm y_d u_d i y)
  have hKi : 0 < K_i := adaptiveHorizonOrMax_pos hK_max _
  S.reducedOptimalFeedback Y_N hm hKi Set.univ_nonempty isClosed_univ convex_univ
    (windowState y_d i K_i) (windowControl u_d i K_i) y

theorem adaptiveRbMpcFeedbackUC_def (ω_min : ℝ) {K_max : ℕ} (hK_max : 0 < K_max)
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) (y : Y) :
    S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d i y =
      let K_i := adaptiveHorizonOrMax ω_min K_max (S.rbCandidateDegreeUC Y_N hm y_d u_d i y)
      S.reducedOptimalFeedback Y_N hm (adaptiveHorizonOrMax_pos hK_max _)
        Set.univ_nonempty isClosed_univ convex_univ
        (windowState y_d i K_i) (windowControl u_d i K_i) y := by rfl

/-- Constrained RB-MPC feedback control selected by `alg:Adaptive_RB_MPC` at step `i`. -/
def adaptiveRbMpcFeedbackC
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    (ω_min : ℝ) {K_max : ℕ} (hK_max : 0 < K_max)
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) (y : Y) :
    EuclideanSpace ℝ (Fin m) :=
  let K_i := adaptiveHorizonOrMax ω_min K_max
    (S.rbCandidateDegreeC Y_N hm hne hclosed hconv y_d u_d i y)
  have hKi : 0 < K_i := adaptiveHorizonOrMax_pos hK_max _
  S.reducedOptimalFeedback Y_N hm hKi (hne i K_i hKi) (hclosed i K_i hKi) (hconv i K_i hKi)
    (windowState y_d i K_i) (windowControl u_d i K_i) y

theorem adaptiveRbMpcFeedbackC_def
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    (ω_min : ℝ) {K_max : ℕ} (hK_max : 0 < K_max)
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) (y : Y) :
    S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d i y =
      let K_i := adaptiveHorizonOrMax ω_min K_max
        (S.rbCandidateDegreeC Y_N hm hne hclosed hconv y_d u_d i y)
      have hKi : 0 < K_i := adaptiveHorizonOrMax_pos hK_max _
      S.reducedOptimalFeedback Y_N hm hKi (hne i K_i hKi) (hclosed i K_i hKi) (hconv i K_i hKi)
        (windowState y_d i K_i) (windowControl u_d i K_i) y := by rfl

private lemma reducedOptimalFeedback_congr_horizon
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    (y_d : ℕ → Y) (u_d : ℕ → EuclideanSpace ℝ (Fin m)) (i : ℕ) (y : Y)
    {K₁ K₂ : ℕ} (hK_eq : K₁ = K₂) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    S.reducedOptimalFeedback Y_N hm hK₁ (hne i K₁ hK₁) (hclosed i K₁ hK₁) (hconv i K₁ hK₁)
        (windowState y_d i K₁) (windowControl u_d i K₁) y =
      S.reducedOptimalFeedback Y_N hm hK₂ (hne i K₂ hK₂) (hclosed i K₂ hK₂) (hconv i K₂ hK₂)
        (windowState y_d i K₂) (windowControl u_d i K₂) y := by
  subst hK_eq; rfl

/-- Closed-loop state trajectory under a time-indexed feedback law `κ_tv : ℕ → Y → ℝ^m`. -/
def timeVaryingClosedLoop (κ_tv : ℕ → Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) : ℕ → Y :=
  PaperLib.Dynamics.stateRollout (fun i y _ ↦ S.stateStep y (κ_tv i y)) y₀ (fun _ ↦ 0)

theorem timeVaryingClosedLoop_def (κ_tv : ℕ → Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.timeVaryingClosedLoop κ_tv y₀ =
      PaperLib.Dynamics.stateRollout (fun i y _ ↦ S.stateStep y (κ_tv i y)) y₀
        (fun _ ↦ 0) := by rfl

@[simp, grind =]
theorem timeVaryingClosedLoop_zero (κ_tv : ℕ → Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.timeVaryingClosedLoop κ_tv y₀ 0 = y₀ := by rfl

@[simp, grind =]
theorem timeVaryingClosedLoop_succ (κ_tv : ℕ → Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) (i : ℕ) :
    S.timeVaryingClosedLoop κ_tv y₀ (i + 1) =
      S.stateStep (S.timeVaryingClosedLoop κ_tv y₀ i)
        (κ_tv i (S.timeVaryingClosedLoop κ_tv y₀ i)) := by rfl

theorem timeVaryingClosedLoop_eq_infiniteStateTrajectory
    (κ_tv : ℕ → Y → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.timeVaryingClosedLoop κ_tv y₀ =
      S.infiniteStateTrajectory y₀ (fun i ↦ κ_tv i (S.timeVaryingClosedLoop κ_tv y₀ i)) := by
  funext i; induction i with
  | zero => rw [timeVaryingClosedLoop_zero, infiniteStateTrajectory_zero]
  | succ i ih => rw [timeVaryingClosedLoop_succ, infiniteStateTrajectory_succ, ih]

/-- **Closed-Loop Trajectory Suboptimality and GAS of `alg:Adaptive_RB_MPC` (Constrained, L956)**:
if along the adaptive RB-MPC closed-loop trajectory `y`, at each step `i` `adaptiveHorizon`
succeeds at `K_sel i` for threshold `ω_min > 0` with compatible value transition
`J*_{K_{i+1}}(y_{i+1}) ≤ J*_{K_i}(y_{i+1})` (automatic when `K_sel` is constant, or when `S.σ₂ = 0`
and `K_sel (i + 1) ≤ K_sel i`), then `ω = min(ω_min, 1) ∈ (0, 1]` certifies both infinite-horizon
suboptimality and global asymptotic stability. -/
theorem adaptiveRbMpcC_trajectory_stability
    {U_step : Set (EuclideanSpace ℝ (Fin m))}
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    (hU_step : ∀ i K hK, ∀ v ∈ U_ad i K hK, v ⟨0, hK⟩ ∈ U_step)
    {ω_min : ℝ} (hω_pos : 0 < ω_min) {K_max : ℕ} (hK_max : 0 < K_max)
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : Y}
    {K_sel : ℕ → ℕ} (hK_pos : ∀ i, 0 < K_sel i)
    (hsel : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d) y₀ i
      adaptiveHorizon ω_min K_max
        (S.rbCandidateDegreeC Y_N hm hne hclosed hconv y_d u_d i y_i) = some (K_sel i))
    (hcompat : ∀ i,
      let y_next := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d) y₀ (i + 1)
      S.optimalValue (hK_pos (i + 1)) (hne (i + 1) (K_sel (i + 1)) (hK_pos (i + 1)))
          (hclosed (i + 1) (K_sel (i + 1)) (hK_pos (i + 1)))
          (hconv (i + 1) (K_sel (i + 1)) (hK_pos (i + 1))) y_next
          (windowState y_d (i + 1) (K_sel (i + 1))) (windowControl u_d (i + 1) (K_sel (i + 1))) ≤
        S.optimalValue (hK_pos i) (hne (i + 1) (K_sel i) (hK_pos i))
          (hclosed (i + 1) (K_sel i) (hK_pos i)) (hconv (i + 1) (K_sel i) (hK_pos i)) y_next
          (windowState y_d (i + 1) (K_sel i)) (windowControl u_d (i + 1) (K_sel i)))
    {ρ₁ ρ₂ ρ₃ : ℝ → ℝ}
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hV_upper : S.optimalValue (hK_pos 0) (hne 0 (K_sel 0) (hK_pos 0))
        (hclosed 0 (K_sel 0) (hK_pos 0)) (hconv 0 (K_sel 0) (hK_pos 0)) y₀
        (windowState y_d 0 (K_sel 0)) (windowControl u_d 0 (K_sel 0)) ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d) y₀ i
      ρ₂ ‖y_i - y_d i‖ ≤
        S.optimalValue (hK_pos i) (hne i (K_sel i) (hK_pos i))
          (hclosed i (K_sel i) (hK_pos i)) (hconv i (K_sel i) (hK_pos i)) y_i
          (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i)))
    (hl_lower : ∀ i y, ∀ u ∈ U_step, ρ₃ ‖y - y_d i‖ ≤ S.runningCost (y_d i) (u_d i) y u) :
    let κ_tv := S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d
    let y := S.timeVaryingClosedLoop κ_tv y₀
    let u := fun i ↦ κ_tv i (y i)
    let ω := min ω_min 1
    let V₀ := S.optimalValue (hK_pos 0) (hne 0 (K_sel 0) (hK_pos 0))
      (hclosed 0 (K_sel 0) (hK_pos 0)) (hconv 0 (K_sel 0) (hK_pos 0)) y₀
      (windowState y_d 0 (K_sel 0)) (windowControl u_d 0 (K_sel 0))
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
          ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ∧
        ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ≤ ENNReal.ofReal V₀) ∧
      (∀ k : ℕ, ‖y k - y_d k‖ ≤ Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖y k - y_d k‖) Filter.atTop (nhds 0) := by
  intro κ_tv y u ω V₀
  have hω : ω ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hω_pos zero_lt_one, min_le_right _ _⟩
  have hy_eq : y = S.infiniteStateTrajectory y₀ u :=
    S.timeVaryingClosedLoop_eq_infiniteStateTrajectory κ_tv y₀
  have hu_eq : ∀ i, u i = S.reducedOptimalFeedback Y_N hm (hK_pos i)
      (hne i (K_sel i) (hK_pos i)) (hclosed i (K_sel i) (hK_pos i))
      (hconv i (K_sel i) (hK_pos i))
      (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i)) (y i) := fun i ↦ by
    dsimp only [u, κ_tv]
    rw [adaptiveRbMpcFeedbackC_def]
    exact S.reducedOptimalFeedback_congr_horizon Y_N hm hne hclosed hconv y_d u_d i (y i)
      (adaptiveHorizonOrMax_eq_of_some (hsel i)) (adaptiveHorizonOrMax_pos hK_max _) (hK_pos i)
  have hu_mem : ∀ i, u i ∈ U_step := fun i ↦ by
    rw [hu_eq i, reducedOptimalFeedback_def]
    have hspec := S.reducedOptimalTriple_spec Y_N hm (hK_pos i)
      (hne i (K_sel i) (hK_pos i)) (hclosed i (K_sel i) (hK_pos i))
      (hconv i (K_sel i) (hK_pos i)) (y i)
      (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i))
    exact hU_step i (K_sel i) (hK_pos i) _ hspec.2.2.1
  let V : ℕ → ℝ := fun i ↦ S.optimalValue (hK_pos i) (hne i (K_sel i) (hK_pos i))
    (hclosed i (K_sel i) (hK_pos i)) (hconv i (K_sel i) (hK_pos i)) (y i)
    (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i))
  have hV_nn : ∀ i, 0 ≤ V i := fun i ↦ S.optimalValue_nonneg _ _ _ _ _ _ _
  have hlyap : ∀ i,
      V (i + 1) + ω * S.runningCost (y_d i) (u_d i) (S.infiniteStateTrajectory y₀ u i) (u i) ≤
        V i := fun i ↦ by
    have hstep := (S.adaptiveRbMpcC_step_lyapunov Y_N hm hne hclosed hconv hω_pos.le (hsel i)).2.2
      (hK_pos i)
    have hy_succ : y (i + 1) = S.stateStep (y i) (u i) := S.timeVaryingClosedLoop_succ κ_tv y₀ i
    dsimp only at hstep
    rw [← hu_eq i, ← hy_succ] at hstep
    have hc : V (i + 1) ≤ S.optimalValue (hK_pos i) (hne (i + 1) (K_sel i) (hK_pos i))
        (hclosed (i + 1) (K_sel i) (hK_pos i)) (hconv (i + 1) (K_sel i) (hK_pos i)) (y (i + 1))
        (windowState y_d (i + 1) (K_sel i)) (windowControl u_d (i + 1) (K_sel i)) := hcompat i
    have hy_i : S.infiniteStateTrajectory y₀ u i = y i := congrFun hy_eq.symm i
    rw [hy_i]
    linarith [hc, hstep]
  have hsub := S.infiniteTrajectory_suboptimality (U_step := U_step) (V := V) hω hu_mem hV_nn hlyap
  have hgas := S.infiniteTrajectory_globalAsymptoticStability (V := V) hω hρ₁ hρ₂ hρ₃ hlyap
    (by simpa only [V, y, timeVaryingClosedLoop_zero] using hV_upper)
    (fun i ↦ by rw [← hy_eq]; exact hV_lower i)
    (fun i ↦ by rw [← hy_eq]; exact hl_lower i (y i) (u i) (hu_mem i))
  rw [← hy_eq] at hsub hgas
  have hV0 : V 0 = V₀ := by dsimp only [V, V₀, y]; rw [timeVaryingClosedLoop_zero]
  rw [hV0] at hsub
  exact ⟨hω, hsub, hgas⟩

/-- **Unconstrained specialization of `alg:Adaptive_RB_MPC` trajectory stability** (`U_ad = univ`).
-/
theorem adaptiveRbMpcUC_trajectory_stability
    {ω_min : ℝ} (hω_pos : 0 < ω_min) {K_max : ℕ} (hK_max : 0 < K_max)
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : Y}
    {K_sel : ℕ → ℕ} (hK_pos : ∀ i, 0 < K_sel i)
    (hsel : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d) y₀ i
      adaptiveHorizon ω_min K_max
        (S.rbCandidateDegreeUC Y_N hm y_d u_d i y_i) = some (K_sel i))
    (hcompat : ∀ i,
      let y_next := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d) y₀ (i + 1)
      S.optimalValue (hK_pos (i + 1)) Set.univ_nonempty isClosed_univ convex_univ y_next
          (windowState y_d (i + 1) (K_sel (i + 1))) (windowControl u_d (i + 1) (K_sel (i + 1))) ≤
        S.optimalValue (hK_pos i) Set.univ_nonempty isClosed_univ convex_univ y_next
          (windowState y_d (i + 1) (K_sel i)) (windowControl u_d (i + 1) (K_sel i)))
    {ρ₁ ρ₂ ρ₃ : ℝ → ℝ}
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hV_upper : S.optimalValue (hK_pos 0) Set.univ_nonempty isClosed_univ convex_univ y₀
        (windowState y_d 0 (K_sel 0)) (windowControl u_d 0 (K_sel 0)) ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d) y₀ i
      ρ₂ ‖y_i - y_d i‖ ≤ S.optimalValue (hK_pos i) Set.univ_nonempty isClosed_univ convex_univ y_i
        (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i)))
    (hl_lower : ∀ i y u, ρ₃ ‖y - y_d i‖ ≤ S.runningCost (y_d i) (u_d i) y u) :
    let κ_tv := S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d
    let y := S.timeVaryingClosedLoop κ_tv y₀
    let u := fun i ↦ κ_tv i (y i)
    let ω := min ω_min 1
    let V₀ := S.optimalValue (hK_pos 0) Set.univ_nonempty isClosed_univ convex_univ y₀
      (windowState y_d 0 (K_sel 0)) (windowControl u_d 0 (K_sel 0))
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ENNReal.ofReal ω * S.infiniteOptimalValue Set.univ y_d u_d y₀ ≤
          ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ∧
        ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ≤ ENNReal.ofReal V₀) ∧
      (∀ k : ℕ, ‖y k - y_d k‖ ≤ Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖y k - y_d k‖) Filter.atTop (nhds 0) := by
  intro κ_tv y u ω V₀
  have hω : ω ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hω_pos zero_lt_one, min_le_right _ _⟩
  have hy_eq : y = S.infiniteStateTrajectory y₀ u :=
    S.timeVaryingClosedLoop_eq_infiniteStateTrajectory κ_tv y₀
  have hu_eq : ∀ i, u i = S.reducedOptimalFeedback Y_N hm (hK_pos i)
      Set.univ_nonempty isClosed_univ convex_univ
      (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i)) (y i) := fun i ↦ by
    dsimp only [u, κ_tv]
    rw [adaptiveRbMpcFeedbackUC_def]
    exact S.reducedOptimalFeedback_congr_horizon Y_N hm
      (U_ad := fun _ _ _ ↦ Set.univ) (fun _ _ _ ↦ Set.univ_nonempty) (fun _ _ _ ↦ isClosed_univ)
      (fun _ _ _ ↦ convex_univ) y_d u_d i (y i)
      (adaptiveHorizonOrMax_eq_of_some (hsel i)) (adaptiveHorizonOrMax_pos hK_max _) (hK_pos i)
  let V : ℕ → ℝ := fun i ↦ S.optimalValue (hK_pos i) Set.univ_nonempty isClosed_univ convex_univ
    (y i) (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i))
  have hV_nn : ∀ i, 0 ≤ V i := fun i ↦ S.optimalValue_nonneg _ _ _ _ _ _ _
  have hlyap : ∀ i,
      V (i + 1) + ω * S.runningCost (y_d i) (u_d i) (S.infiniteStateTrajectory y₀ u i) (u i) ≤
        V i := fun i ↦ by
    have hstep := (S.adaptiveRbMpcUC_step_lyapunov Y_N hm hω_pos.le (hsel i)).2.2 (hK_pos i)
    have hy_succ : y (i + 1) = S.stateStep (y i) (u i) := S.timeVaryingClosedLoop_succ κ_tv y₀ i
    dsimp only at hstep
    rw [← hu_eq i, ← hy_succ] at hstep
    have hc : V (i + 1) ≤ S.optimalValue (hK_pos i) Set.univ_nonempty isClosed_univ convex_univ
        (y (i + 1)) (windowState y_d (i + 1) (K_sel i))
        (windowControl u_d (i + 1) (K_sel i)) := hcompat i
    have hy_i : S.infiniteStateTrajectory y₀ u i = y i := congrFun hy_eq.symm i
    rw [hy_i]
    linarith [hc, hstep]
  have hsub := S.infiniteTrajectory_suboptimality (U_step := Set.univ) (V := V) hω
    (fun _ ↦ Set.mem_univ _) hV_nn hlyap
  have hgas := S.infiniteTrajectory_globalAsymptoticStability (V := V) hω hρ₁ hρ₂ hρ₃ hlyap
    (by simpa only [V, y, timeVaryingClosedLoop_zero] using hV_upper)
    (fun i ↦ by rw [← hy_eq]; exact hV_lower i)
    (fun i ↦ by rw [← hy_eq]; exact hl_lower i (y i) (u i))
  rw [← hy_eq] at hsub hgas
  have hV0 : V 0 = V₀ := by dsimp only [V, V₀, y]; rw [timeVaryingClosedLoop_zero]
  rw [hV0] at hsub
  exact ⟨hω, hsub, hgas⟩

/-- **Constant-horizon specialization of `adaptiveRbMpcC_trajectory_stability`**: when every
adaptive step selects the same horizon `K`, `hcompat` holds trivially and is omitted. -/
theorem adaptiveRbMpcC_trajectory_stability_constHorizon
    {U_step : Set (EuclideanSpace ℝ (Fin m))}
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    (hU_step : ∀ i K hK, ∀ v ∈ U_ad i K hK, v ⟨0, hK⟩ ∈ U_step)
    {ω_min : ℝ} (hω_pos : 0 < ω_min) {K_max K : ℕ} (hK_max : 0 < K_max) (hK : 0 < K)
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : Y}
    (hsel : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d) y₀ i
      adaptiveHorizon ω_min K_max
        (S.rbCandidateDegreeC Y_N hm hne hclosed hconv y_d u_d i y_i) = some K)
    {ρ₁ ρ₂ ρ₃ : ℝ → ℝ}
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hV_upper : S.optimalValue hK (hne 0 K hK) (hclosed 0 K hK) (hconv 0 K hK) y₀
        (windowState y_d 0 K) (windowControl u_d 0 K) ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d) y₀ i
      ρ₂ ‖y_i - y_d i‖ ≤
        S.optimalValue hK (hne i K hK) (hclosed i K hK) (hconv i K hK) y_i
          (windowState y_d i K) (windowControl u_d i K))
    (hl_lower : ∀ i y, ∀ u ∈ U_step, ρ₃ ‖y - y_d i‖ ≤ S.runningCost (y_d i) (u_d i) y u) :
    (let κ_tv := S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d
    let y := S.timeVaryingClosedLoop κ_tv y₀
    let u := fun i ↦ κ_tv i (y i)
    let ω := min ω_min 1
    let V₀ := S.optimalValue hK (hne 0 K hK) (hclosed 0 K hK) (hconv 0 K hK) y₀
      (windowState y_d 0 K) (windowControl u_d 0 K)
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
          ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ∧
        ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ≤ ENNReal.ofReal V₀) ∧
      (∀ k : ℕ, ‖y k - y_d k‖ ≤ Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖y k - y_d k‖) Filter.atTop (nhds 0)) :=
  S.adaptiveRbMpcC_trajectory_stability Y_N hm hne hclosed hconv hU_step hω_pos hK_max
    (K_sel := fun _ ↦ K) (fun _ ↦ hK) hsel (fun _ ↦ le_rfl)
    hρ₁ hρ₂ hρ₃ hV_upper hV_lower hl_lower

/-- **Constant-horizon specialization of `adaptiveRbMpcUC_trajectory_stability`**: when every
adaptive step selects the same horizon `K`, `hcompat` holds trivially and is omitted. -/
theorem adaptiveRbMpcUC_trajectory_stability_constHorizon
    {ω_min : ℝ} (hω_pos : 0 < ω_min) {K_max K : ℕ} (hK_max : 0 < K_max) (hK : 0 < K)
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : Y}
    (hsel : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d) y₀ i
      adaptiveHorizon ω_min K_max
        (S.rbCandidateDegreeUC Y_N hm y_d u_d i y_i) = some K)
    {ρ₁ ρ₂ ρ₃ : ℝ → ℝ}
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hV_upper : S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀
        (windowState y_d 0 K) (windowControl u_d 0 K) ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d) y₀ i
      ρ₂ ‖y_i - y_d i‖ ≤ S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y_i
        (windowState y_d i K) (windowControl u_d i K))
    (hl_lower : ∀ i y u, ρ₃ ‖y - y_d i‖ ≤ S.runningCost (y_d i) (u_d i) y u) :
    (let κ_tv := S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d
    let y := S.timeVaryingClosedLoop κ_tv y₀
    let u := fun i ↦ κ_tv i (y i)
    let ω := min ω_min 1
    let V₀ := S.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀
      (windowState y_d 0 K) (windowControl u_d 0 K)
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ENNReal.ofReal ω * S.infiniteOptimalValue Set.univ y_d u_d y₀ ≤
          ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ∧
        ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ≤ ENNReal.ofReal V₀) ∧
      (∀ k : ℕ, ‖y k - y_d k‖ ≤ Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖y k - y_d k‖) Filter.atTop (nhds 0)) :=
  S.adaptiveRbMpcUC_trajectory_stability Y_N hm hω_pos hK_max
    (K_sel := fun _ ↦ K) (fun _ ↦ hK) hsel (fun _ ↦ le_rfl)
    hρ₁ hρ₂ hρ₃ hV_upper hV_lower hl_lower

/-- **Non-increasing-horizon specialization of `adaptiveRbMpcC_trajectory_stability` (`σ₂ = 0`)**:
when `S.σ₂ = 0`, `K_sel (i + 1) ≤ K_sel i`, and the constraint sets are restriction-compatible,
`optimalValue_mono_horizon_of_sigma2_zero` discharges `hcompat` automatically. -/
theorem adaptiveRbMpcC_trajectory_stability_nonincreasing_of_sigma2_zero
    (hσ₂ : S.σ₂ = 0) {U_step : Set (EuclideanSpace ℝ (Fin m))}
    {U_ad : ℕ → ∀ K : ℕ, 0 < K → Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : ∀ i K hK, (U_ad i K hK).Nonempty)
    (hclosed : ∀ i K hK, IsClosed (U_ad i K hK))
    (hconv : ∀ i K hK, Convex ℝ (U_ad i K hK))
    (hU_step : ∀ i K hK, ∀ v ∈ U_ad i K hK, v ⟨0, hK⟩ ∈ U_step)
    {ω_min : ℝ} (hω_pos : 0 < ω_min) {K_max : ℕ} (hK_max : 0 < K_max)
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : Y}
    {K_sel : ℕ → ℕ} (hK_pos : ∀ i, 0 < K_sel i) (hdec : ∀ i, K_sel (i + 1) ≤ K_sel i)
    (hres : ∀ i, ∀ v ∈ U_ad (i + 1) (K_sel i) (hK_pos i),
      (fun k : Fin (K_sel (i + 1)) ↦ v (Fin.castLE (hdec i) k)) ∈
        U_ad (i + 1) (K_sel (i + 1)) (hK_pos (i + 1)))
    (hsel : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d) y₀ i
      adaptiveHorizon ω_min K_max
        (S.rbCandidateDegreeC Y_N hm hne hclosed hconv y_d u_d i y_i) = some (K_sel i))
    {ρ₁ ρ₂ ρ₃ : ℝ → ℝ}
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hV_upper : S.optimalValue (hK_pos 0) (hne 0 (K_sel 0) (hK_pos 0))
        (hclosed 0 (K_sel 0) (hK_pos 0)) (hconv 0 (K_sel 0) (hK_pos 0)) y₀
        (windowState y_d 0 (K_sel 0)) (windowControl u_d 0 (K_sel 0)) ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d) y₀ i
      ρ₂ ‖y_i - y_d i‖ ≤
        S.optimalValue (hK_pos i) (hne i (K_sel i) (hK_pos i))
          (hclosed i (K_sel i) (hK_pos i)) (hconv i (K_sel i) (hK_pos i)) y_i
          (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i)))
    (hl_lower : ∀ i y, ∀ u ∈ U_step, ρ₃ ‖y - y_d i‖ ≤ S.runningCost (y_d i) (u_d i) y u) :
    (let κ_tv := S.adaptiveRbMpcFeedbackC Y_N hm hne hclosed hconv ω_min hK_max y_d u_d
    let y := S.timeVaryingClosedLoop κ_tv y₀
    let u := fun i ↦ κ_tv i (y i)
    let ω := min ω_min 1
    let V₀ := S.optimalValue (hK_pos 0) (hne 0 (K_sel 0) (hK_pos 0))
      (hclosed 0 (K_sel 0) (hK_pos 0)) (hconv 0 (K_sel 0) (hK_pos 0)) y₀
      (windowState y_d 0 (K_sel 0)) (windowControl u_d 0 (K_sel 0))
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ENNReal.ofReal ω * S.infiniteOptimalValue U_step y_d u_d y₀ ≤
          ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ∧
        ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ≤ ENNReal.ofReal V₀) ∧
      (∀ k : ℕ, ‖y k - y_d k‖ ≤ Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖y k - y_d k‖) Filter.atTop (nhds 0)) :=
  S.adaptiveRbMpcC_trajectory_stability Y_N hm hne hclosed hconv hU_step hω_pos hK_max
    hK_pos hsel (fun i ↦ S.optimalValue_mono_horizon_of_sigma2_zero hσ₂ (hK_pos (i + 1)) (hdec i)
      (hne (i + 1) (K_sel (i + 1)) (hK_pos (i + 1)))
      (hclosed (i + 1) (K_sel (i + 1)) (hK_pos (i + 1)))
      (hconv (i + 1) (K_sel (i + 1)) (hK_pos (i + 1)))
      (hne (i + 1) (K_sel i) (hK_pos i)) (hclosed (i + 1) (K_sel i) (hK_pos i))
      (hconv (i + 1) (K_sel i) (hK_pos i)) (hres i) _
      (windowState y_d (i + 1) (K_sel i)) (windowControl u_d (i + 1) (K_sel i)))
    hρ₁ hρ₂ hρ₃ hV_upper hV_lower hl_lower

/-- **Non-increasing-horizon specialization of `adaptiveRbMpcUC_trajectory_stability` (`σ₂ = 0`)**:
when `S.σ₂ = 0` and `K_sel (i + 1) ≤ K_sel i`, `optimalValue_mono_horizon_of_sigma2_zero`
discharges `hcompat` automatically. -/
theorem adaptiveRbMpcUC_trajectory_stability_nonincreasing_of_sigma2_zero
    (hσ₂ : S.σ₂ = 0) {ω_min : ℝ} (hω_pos : 0 < ω_min) {K_max : ℕ} (hK_max : 0 < K_max)
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {y₀ : Y}
    {K_sel : ℕ → ℕ} (hK_pos : ∀ i, 0 < K_sel i) (hdec : ∀ i, K_sel (i + 1) ≤ K_sel i)
    (hsel : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d) y₀ i
      adaptiveHorizon ω_min K_max
        (S.rbCandidateDegreeUC Y_N hm y_d u_d i y_i) = some (K_sel i))
    {ρ₁ ρ₂ ρ₃ : ℝ → ℝ}
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hV_upper : S.optimalValue (hK_pos 0) Set.univ_nonempty isClosed_univ convex_univ y₀
        (windowState y_d 0 (K_sel 0)) (windowControl u_d 0 (K_sel 0)) ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ i,
      let y_i := S.timeVaryingClosedLoop
        (S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d) y₀ i
      ρ₂ ‖y_i - y_d i‖ ≤ S.optimalValue (hK_pos i) Set.univ_nonempty isClosed_univ convex_univ y_i
        (windowState y_d i (K_sel i)) (windowControl u_d i (K_sel i)))
    (hl_lower : ∀ i y u, ρ₃ ‖y - y_d i‖ ≤ S.runningCost (y_d i) (u_d i) y u) :
    (let κ_tv := S.adaptiveRbMpcFeedbackUC Y_N hm ω_min hK_max y_d u_d
    let y := S.timeVaryingClosedLoop κ_tv y₀
    let u := fun i ↦ κ_tv i (y i)
    let ω := min ω_min 1
    let V₀ := S.optimalValue (hK_pos 0) Set.univ_nonempty isClosed_univ convex_univ y₀
      (windowState y_d 0 (K_sel 0)) (windowControl u_d 0 (K_sel 0))
    ω ∈ Set.Ioc (0 : ℝ) 1 ∧
      (ENNReal.ofReal ω * S.infiniteOptimalValue Set.univ y_d u_d y₀ ≤
          ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ∧
        ENNReal.ofReal ω * S.infiniteCost y_d u_d y u ≤ ENNReal.ofReal V₀) ∧
      (∀ k : ℕ, ‖y k - y_d k‖ ≤ Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖y k - y_d k‖) Filter.atTop (nhds 0)) :=
  S.adaptiveRbMpcUC_trajectory_stability Y_N hm hω_pos hK_max
    hK_pos hsel (fun i ↦ S.optimalValue_mono_horizon_of_sigma2_zero hσ₂ (hK_pos (i + 1)) (hdec i)
      Set.univ_nonempty isClosed_univ convex_univ Set.univ_nonempty isClosed_univ convex_univ
      (fun _ _ ↦ Set.mem_univ _) _
      (windowState y_d (i + 1) (K_sel i)) (windowControl u_d (i + 1) (K_sel i)))
    hρ₁ hρ₂ hρ₃ hV_upper hV_lower hl_lower

/-- Reduced basis `n`-step MPC feedback law (`κ_N : Y → Fin n → ℝ^m`, Section 5.2.1 L1758,
applying the first `n ≤ K` controls of `(y_N*, p_N*, u_N*)`). -/
def nStepReducedFeedback {n K : ℕ} (hnK : n ≤ K) (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y₀ : Y) (i : Fin n) : EuclideanSpace ℝ (Fin m) :=
  (S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).2.2 (Fin.castLE hnK i)

theorem nStepReducedFeedback_def {n K : ℕ} (hnK : n ≤ K) (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m))
    (y₀ : Y) (i : Fin n) :
    S.nStepReducedFeedback Y_N hm hnK hK hne hclosed hconv y_d u_d y₀ i =
      (S.reducedOptimalTriple Y_N hm hK hne hclosed hconv y₀ y_d u_d).2.2 (Fin.castLE hnK i) := by
  rfl

@[simp, grind =]
theorem nStepReducedFeedback_one_zero {K : ℕ} (h1K : 1 ≤ K) (hK : 0 < K)
    {U_ad : Set (Fin K → EuclideanSpace ℝ (Fin m))}
    (hne : U_ad.Nonempty) (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y₀ : Y) :
    S.nStepReducedFeedback Y_N hm h1K hK hne hclosed hconv y_d u_d y₀ 0 =
      S.reducedOptimalFeedback Y_N hm hK hne hclosed hconv y_d u_d y₀ := by
  rw [nStepReducedFeedback_def, reducedOptimalFeedback_def]; rfl

end AdaptiveAlg

/-- **Multi-step Relaxed Dynamic Programming Global Asymptotic Stability** (`eq:Multistep_Lyapunov`,
L538–546): under the `n`-step Lyapunov inequality, macro-step deviations `‖y(q n τ) - y_d(q n)‖`
are uniformly bounded by `invClassKInf ρ₂ (ρ₁ ‖y₀ - y_d 0‖)` and the fine-step trajectory
`‖y(k) - y_d(k)‖` converges to `0` as `k → ∞`. -/
theorem nStepRelaxedDpp_globalAsymptoticStability {n : ℕ} (hn : 0 < n)
    {κ_n : ℕ → Y → Fin n → EuclideanSpace ℝ (Fin m)}
    {y_d : ℕ → Y} {u_d : ℕ → EuclideanSpace ℝ (Fin m)} {V : ℕ → ℝ} {y₀ : Y} {ω : ℝ}
    (hω : ω ∈ Set.Ioc (0 : ℝ) 1)
    {ρ₁ ρ₂ ρ₃ : ℝ → ℝ}
    (hρ₁ : ODE.IsClassKInf ρ₁) (hρ₂ : ODE.IsClassKInf ρ₂) (hρ₃ : ODE.IsClassKInf ρ₃)
    (hlyap : ∀ q, let y_q := S.nStepMacroTrajectory κ_n y₀ q; let v_q := κ_n q y_q
      V (q + 1) + ω * ∑ i : Fin n, S.runningCost (y_d (q * n + i.val)) (u_d (q * n + i.val))
        (S.stateTrajectory y_q v_q i.castSucc) (v_q i) ≤ V q)
    (hV_upper : V 0 ≤ ρ₁ ‖y₀ - y_d 0‖)
    (hV_lower : ∀ q, ρ₂ ‖S.nStepMacroTrajectory κ_n y₀ q - y_d (q * n)‖ ≤ V q)
    (hl_lower : ∀ k, ρ₃ ‖S.nStepClosedLoopTrajectory hn κ_n y₀ k - y_d k‖ ≤
      S.runningCost (y_d k) (u_d k)
        (S.nStepClosedLoopTrajectory hn κ_n y₀ k) (S.nStepControlSeq hn κ_n y₀ k)) :
    (∀ q : ℕ, ‖S.nStepMacroTrajectory κ_n y₀ q - y_d (q * n)‖ ≤
        Dynamics.invClassKInf ρ₂ hρ₂ (ρ₁ ‖y₀ - y_d 0‖)) ∧
      Filter.Tendsto (fun k ↦ ‖S.nStepClosedLoopTrajectory hn κ_n y₀ k - y_d k‖)
        Filter.atTop (nhds 0) := by
  have hV_nn : ∀ q, 0 ≤ V q := fun q ↦ (hρ₂.isClassK.nonneg (norm_nonneg _)).trans (hV_lower q)
  have hblock : ∀ q : ℕ, ∑ r ∈ Finset.range n, S.runningCost (y_d (q * n + r)) (u_d (q * n + r))
        (S.nStepClosedLoopTrajectory hn κ_n y₀ (q * n + r))
        (S.nStepControlSeq hn κ_n y₀ (q * n + r)) =
      ∑ i : Fin n, S.runningCost (y_d (q * n + i.val)) (u_d (q * n + i.val))
        (S.stateTrajectory (S.nStepMacroTrajectory κ_n y₀ q)
          (κ_n q (S.nStepMacroTrajectory κ_n y₀ q)) i.castSucc)
        (κ_n q (S.nStepMacroTrajectory κ_n y₀ q) i) := fun q ↦ by
    rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hy := S.nStepClosedLoopTrajectory_mul_add hn κ_n y₀ q i.isLt.le
    have hdiv : (q * n + i.val) / n = q := by
      rw [Nat.mul_comm q n, Nat.mul_add_div hn, Nat.div_eq_of_lt i.isLt, add_zero]
    have hmod : (q * n + i.val) % n = i.val := by
      rw [Nat.mul_comm q n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    rw [hy, nStepControlSeq_def]; simp only [hdiv, hmod, Fin.eta]; rfl
  have hmacro_sum : ∀ Q : ℕ, V Q + ω * ∑ k ∈ Finset.range (Q * n), S.runningCost (y_d k) (u_d k)
      (S.nStepClosedLoopTrajectory hn κ_n y₀ k) (S.nStepControlSeq hn κ_n y₀ k) ≤ V 0 := fun Q ↦ by
    induction Q with
    | zero => simp
    | succ Q ih => rw [Nat.succ_mul, Finset.sum_range_add, mul_add, hblock Q]; linarith [hlyap Q]
  refine ⟨fun q ↦ ?_, ?_⟩
  · have hsum_nn : 0 ≤ ω * ∑ k ∈ Finset.range (q * n), S.runningCost (y_d k) (u_d k)
        (S.nStepClosedLoopTrajectory hn κ_n y₀ k) (S.nStepControlSeq hn κ_n y₀ k) :=
      mul_nonneg hω.1.le (Finset.sum_nonneg fun k _ ↦ S.runningCost_nonneg _ _ _ _)
    have hVq_le : V q ≤ V 0 := by linarith [hmacro_sum q]
    exact Dynamics.le_invClassKInf_of_le hρ₂ (norm_nonneg _)
      (hρ₁.isClassK.nonneg (norm_nonneg _)) ((hV_lower q).trans (hVq_le.trans hV_upper))
  · have hsum_ρ₃ : Summable (fun k ↦ ρ₃ ‖S.nStepClosedLoopTrajectory hn κ_n y₀ k - y_d k‖) := by
      refine summable_of_sum_range_le (c := V 0 / ω)
        (fun k ↦ hρ₃.isClassK.nonneg (norm_nonneg _)) fun M ↦ ?_
      rw [le_div_iff₀' hω.1]
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_mul_of_pos_right M hn)) fun k _ _ ↦ S.runningCost_nonneg (y_d k)
          (u_d k) (S.nStepClosedLoopTrajectory hn κ_n y₀ k) (S.nStepControlSeq hn κ_n y₀ k)
      have hρ_le := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (s := Finset.range M) fun k _ ↦ hl_lower k) hω.1.le
      linarith [mul_le_mul_of_nonneg_left hle_sum hω.1.le, hmacro_sum M, hV_nn M]
    have htend_ρ₃ := hsum_ρ₃.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend_ρ₃ ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend_ρ₃ (ρ₃ ε) (hρ₃.isClassK.pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_lt : ρ₃ ‖S.nStepClosedLoopTrajectory hn κ_n y₀ k - y_d k‖ < ρ₃ ε := by
      have hd := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hρ₃.isClassK.nonneg (norm_nonneg _))] at hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact hρ₃.isClassK.lt_of_apply_lt (norm_nonneg _) hε.le hk_lt

end ParabolicOcp

end Papers.arxiv_2111_00597
