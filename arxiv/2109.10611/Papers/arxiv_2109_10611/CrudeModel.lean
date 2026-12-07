module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamad T. Shahab and Daniel E. Miller, "Model Reference Adaptive Control with Linear-like
Closed-loop Behavior", arXiv:2109.10611 (v2), https://arxiv.org/abs/2109.10611. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2109_10611.EstimatorControl
public import Papers.arxiv_2109_10611.GoodModel
import Papers.arxiv_2109_10611.Setup

/-!
# Section III.B: Crude Closed-Loop Models and Uniform Norm Bounds (Proposition 2)

This module formalizes Subsection III.B ("Crude Models") and Proposition 2 of Shahab and Miller
(`arXiv:2109.10611v2`), deriving parameter-estimate-dependent linear time-varying (LTV) state-space
models for the regressor vector $\phi(t)$ and the augmented state
$\overline{\phi}(t) = [\phi(t)^\top, \overline{\zeta}(t)^\top]^\top$, together with uniform norm
bounds across admissible parameter sets $\mathcal{S}_{ab}$ and $\mathcal{S}$.

## Main declarations

- `Papers.arxiv_2109_10611.crudeRowY`, `Papers.arxiv_2109_10611.crudeMatA1`,
  `Papers.arxiv_2109_10611.crudeMatB1`, `Papers.arxiv_2109_10611.crudeMatB2`,
  `Papers.arxiv_2109_10611.regressorVec_add_one_crude`: one-step crude model matrices
  $A_1(\theta, \hat{\theta}_{t+1})$, $B_1(\hat{\theta}_{t+1})$, $B_2(\theta, \hat{\theta}_{t+1})$
  and regressor update identity Eq. (26).
- `Papers.arxiv_2109_10611.crudeDiagA1Lifted`, `Papers.arxiv_2109_10611.crudeMatB3`,
  `Papers.arxiv_2109_10611.crudeMatB4`,
  `Papers.arxiv_2109_10611.augRegressorVec_add_one_crude_intermediate`: intermediate augmented
  crude model Eq. (28).
- `Papers.arxiv_2109_10611.crudeMatA2`, `Papers.arxiv_2109_10611.crudeMatB5`,
  `Papers.arxiv_2109_10611.crudeMatB6`, `Papers.arxiv_2109_10611.crudeMatB7`,
  `Papers.arxiv_2109_10611.crudeMatB8`, `Papers.arxiv_2109_10611.augRegressorVec_add_one_crude`,
  `Papers.arxiv_2109_10611.SatisfiesClosedLoop.augRegressorVec_add_one_crude`: full augmented
  crude model Eq. (29) eliminating $\overline{\varepsilon}(t + d + 2)$.
- `Papers.arxiv_2109_10611.exists_crudeModel_norm_bound`: uniform operator and Euclidean norm
  bound $c_1 \ge 1$ on $A_1(t), A_2(t), B_1(t), B_2(t), B_5(t), B_6(t), B_7(t), B_8(t)$ along
  closed-loop trajectories (Proposition 2).

## Source correspondence

- Subsection III.B (Eq. (26), lines 1126–1145):
  `Papers.arxiv_2109_10611.crudeMatA1`, `Papers.arxiv_2109_10611.crudeMatB1`,
  `Papers.arxiv_2109_10611.crudeMatB2`, `Papers.arxiv_2109_10611.regressorVec_add_one_crude`.
- Subsection III.B (Eq. (28), lines 1146–1169):
  `Papers.arxiv_2109_10611.crudeDiagA1Lifted`, `Papers.arxiv_2109_10611.crudeMatB3`,
  `Papers.arxiv_2109_10611.crudeMatB4`,
  `Papers.arxiv_2109_10611.augRegressorVec_add_one_crude_intermediate`.
- Subsection III.B (Eq. (29), lines 1170–1201):
  `Papers.arxiv_2109_10611.crudeMatA2`, `Papers.arxiv_2109_10611.crudeMatB5`,
  `Papers.arxiv_2109_10611.crudeMatB6`, `Papers.arxiv_2109_10611.crudeMatB7`,
  `Papers.arxiv_2109_10611.crudeMatB8`, `Papers.arxiv_2109_10611.augRegressorVec_add_one_crude`.
- Proposition 2 (lines 1202–1230):
  `Papers.arxiv_2109_10611.exists_crudeModel_norm_bound`.

## Formalization notes

None.
-/

public section

open Filter Set
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace Topology

namespace Papers.arxiv_2109_10611

private theorem augDim_eq (n m d n' : ℕ) : augDim n m d n' = n + m + d + n' * (d + 1) :=
  rfl

private theorem liftedErrorFilterMat_entry {n' d : ℕ} (ref : RefModelParams n' d)
    (i j : Fin (n' * (d + 1))) :
    liftedErrorFilterMat ref i j =
      if hi : i.1 < n' then
        if hj : j.1 < n' then errorFilterMat ref ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if j.1 + n' = i.1 then 1 else 0 :=
  rfl

private theorem alphaCoord_eq {n m d : ℕ} (v : EuclideanSpace ℝ (Fin (n + m + d))) (i : ℕ) :
    alphaCoord v i = if h : i < n then v.ofLp ⟨i, by omega⟩ else 0 :=
  rfl

private theorem betaCoord_eq {n m d : ℕ} (v : EuclideanSpace ℝ (Fin (n + m + d))) (i : ℕ) :
    betaCoord v i = if h : i < m + d then v.ofLp ⟨n + i, by omega⟩ else 0 :=
  rfl

private theorem mracControlLaw_eq {n m d n' : ℕ} (hd : 1 ≤ d) (ref : RefModelParams n' d)
    (y u r : ℤ → ℝ) (θHat_t : EuclideanSpace ℝ (Fin (n + m + d))) (t : ℤ) :
    mracControlLaw hd ref y u r θHat_t t =
      (1 / beta0Coord hd θHat_t) *
        (-(∑ i ∈ Finset.range n, alphaCoord θHat_t i * y (t - i)) -
          (∑ i ∈ Finset.Ico 1 (m + d), betaCoord θHat_t i * u (t - i)) +
          (∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (t - i))) :=
  rfl

private lemma sum_fin_augDim {n m d n' : ℕ} (f : Fin (augDim n m d n') → ℝ) :
    ∑ j : Fin (augDim n m d n'), f j =
      (∑ j : Fin (n + m + d), f ⟨j.1, by have h := augDim_eq n m d n'; omega⟩) +
        ∑ q : Fin (n' * (d + 1)), f ⟨n + m + d + q.1, by have h := augDim_eq n m d n'; omega⟩ := by
  have hdim := augDim_eq n m d n'
  have h1 : ∑ j : Fin (augDim n m d n'), f j =
      ∑ k ∈ Finset.range ((n + m + d) + n' * (d + 1)),
        if hk : k < augDim n m d n' then f ⟨k, hk⟩ else 0 := by
    have h2 := Fin.sum_univ_eq_sum_range
      (fun k ↦ if hk : k < augDim n m d n' then f ⟨k, hk⟩ else 0) (augDim n m d n')
    have h2' : ∑ j : Fin (augDim n m d n'), f j =
        ∑ k ∈ Finset.range (augDim n m d n'),
          if hk : k < augDim n m d n' then f ⟨k, hk⟩ else 0 := by
      simpa only [Fin.is_lt, ↓reduceDIte, Fin.eta] using h2
    rw [h2']
    exact Finset.sum_congr (by rw [hdim]) fun _ _ ↦ rfl
  rw [h1, Finset.sum_range_add, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : j.1 < augDim n m d n' := by omega
    simp only [hj, ↓reduceDIte]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hq : n + m + d + q.1 < augDim n m d n' := by omega
    simp only [hq, ↓reduceDIte]

private lemma continuousOn_finset_sum_vec {X : Type*} [TopologicalSpace X]
    {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {ι : Type*} (s : Finset ι) {S : Set X} {f : ι → X → E}
    (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using (continuousOn_const : ContinuousOn (fun _ : X ↦ (0 : E)) S)
  | @insert a s ha ih =>
    have ha_cont : ContinuousOn (f a) S := hf a (Finset.mem_insert_self a s)
    have hs_cont : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) S :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact ha_cont.add hs_cont

private lemma continuousOn_matrix_of_entries {p q : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {M : X → Matrix (Fin p) (Fin q) ℝ}
    (h : ∀ i j, ContinuousOn (fun x ↦ M x i j) s) :
    ContinuousOn M s := by
  change ContinuousOn (fun x ↦ fun i j ↦ M x i j) s
  rw [continuousOn_pi]
  intro i
  rw [continuousOn_pi]
  intro j
  exact h i j

private lemma continuousOn_euclideanSpace_of_coords {p : ℕ} {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → EuclideanSpace ℝ (Fin p)}
    (h : ∀ idx : Fin p, ContinuousOn (fun x ↦ (f x).ofLp idx) s) :
    ContinuousOn f s := by
  have hsum : f = fun x ↦ ∑ idx : Fin p, (f x).ofLp idx • stdBasisVec p idx := by
    ext x i
    exact (congr_fun (congr_arg WithLp.ofLp (sum_ofLp_smul_stdBasisVec (f x))) i).symm
  rw [hsum]
  exact continuousOn_finset_sum_vec Finset.univ fun idx _ ↦
    (h idx).smul (continuousOn_const : ContinuousOn (fun _ : X ↦ stdBasisVec p idx) s)

private lemma continuous_euclideanSpace_coord {p : ℕ} (i : Fin p) :
    Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp i) :=
  (continuous_euclideanSpace_iff id).mp continuous_id i

private lemma continuous_alphaCoord {n m d : ℕ} (i : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (n + m + d)) ↦ alphaCoord v i) := by
  by_cases h : i < n
  · simpa only [alphaCoord_eq, h, ↓reduceDIte] using
      continuous_euclideanSpace_coord (p := n + m + d) ⟨i, by omega⟩
  · simpa only [alphaCoord_eq, h, ↓reduceDIte] using
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin (n + m + d)) ↦ (0 : ℝ)))

private lemma continuous_betaCoord {n m d : ℕ} (i : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ (Fin (n + m + d)) ↦ betaCoord v i) := by
  by_cases h : i < m + d
  · simpa only [betaCoord_eq, h, ↓reduceDIte] using
      continuous_euclideanSpace_coord (p := n + m + d) ⟨n + i, by omega⟩
  · simpa only [betaCoord_eq, h, ↓reduceDIte] using
      (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin (n + m + d)) ↦ (0 : ℝ)))

/-! ### Part 1: One-Step Crude Model for $\phi(t + 1)$ -/

/-- Row $0$ coefficients of the crude state matrix $A_1(\theta, \hat{\theta}_{t+1})$ expressing
$y(t + 1) - w(t + 1)$ as a linear functional of $\phi(t)$ from Eq. (1):
$-a_{j+1}$ for $0 \le j < n$, $b_{j - n - (d - 1)}$ for $n + d - 1 \le j \le n + m + d - 1$, and
$0$ otherwise. -/
def crudeRowY {n m : ℕ} (d : ℕ) (θ : PlantParams n m) (j : Fin (n + m + d)) : ℝ :=
  if j.1 < n then -θ.aCoeff (j.1 + 1)
  else if d - 1 ≤ j.1 - n ∧ j.1 - n - (d - 1) ≤ m then θ.bCoeff (j.1 - n - (d - 1))
  else 0

/-- Explicit formula for `crudeRowY`. -/
theorem crudeRowY_def {n m : ℕ} (d : ℕ) (θ : PlantParams n m) (j : Fin (n + m + d)) :
    crudeRowY d θ j =
      if j.1 < n then -θ.aCoeff (j.1 + 1)
      else if d - 1 ≤ j.1 - n ∧ j.1 - n - (d - 1) ≤ m then θ.bCoeff (j.1 - n - (d - 1))
      else 0 := by
  unfold crudeRowY
  rfl

/-- Continuity of $\theta \mapsto \mathrm{crudeRowY}(d, \theta, j)$. -/
theorem continuous_crudeRowY {n m : ℕ} (d : ℕ) (j : Fin (n + m + d)) :
    Continuous (fun θ : PlantParams n m ↦ crudeRowY d θ j) := by
  by_cases h1 : j.1 < n
  · have heq : (fun θ : PlantParams n m ↦ crudeRowY d θ j) = fun θ ↦ -θ.aCoeff (j.1 + 1) := by
      ext θ
      simp only [crudeRowY_def, h1, ↓reduceIte]
    rw [heq]
    exact (PlantParams.continuous_aCoeff (j.1 + 1)).neg
  · by_cases h2 : d - 1 ≤ j.1 - n ∧ j.1 - n - (d - 1) ≤ m
    · have heq : (fun θ : PlantParams n m ↦ crudeRowY d θ j) =
          fun θ ↦ θ.bCoeff (j.1 - n - (d - 1)) := by
        ext θ
        simp only [crudeRowY_def, h1, h2, and_self, ↓reduceIte]
      rw [heq]
      exact PlantParams.continuous_bCoeff (j.1 - n - (d - 1))
    · have heq : (fun θ : PlantParams n m ↦ crudeRowY d θ j) = fun _ ↦ 0 := by
        ext θ
        simp only [crudeRowY_def, h1, h2, ↓reduceIte]
      rw [heq]
      exact continuous_const

/-- Expansion of $y(t + 1)$ from the plant difference equation Eq. (1) at time $t + 1$
in terms of $\phi(t)$ and $w(t + 1)$. -/
theorem y_add_one_eq_dot_crudeRowY {n m d : ℕ} (hd : 1 ≤ d) {θ : PlantParams n m}
    {y u w : ℤ → ℝ} {t : ℤ} (hplant : SatisfiesPlant d θ y u w (t + 1)) :
    y (t + 1) =
      (∑ j : Fin (n + m + d), crudeRowY d θ j * (regressorVec n m d y u t).ofLp j) +
        w (t + 1) := by
  rw [satisfiesPlant_iff_solve_y] at hplant
  rw [hplant]
  congr 1
  simp only [crudeRowY_def, regressorVec_apply]
  rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦
    (if x < n then -θ.aCoeff (x + 1)
     else if d - 1 ≤ x - n ∧ x - n - (d - 1) ≤ m then θ.bCoeff (x - n - (d - 1))
     else 0) * (if x < n then y (t - x) else u (t - (x - n : ℕ))))]
  rw [show n + m + d = n + (m + d) by omega, Finset.sum_range_add]
  have hleft :
      ∑ k ∈ Finset.range n,
        (if k < n then -θ.aCoeff (k + 1)
         else if d - 1 ≤ k - n ∧ k - n - (d - 1) ≤ m then θ.bCoeff (k - n - (d - 1))
         else 0) * (if k < n then y (t - (k : ℤ)) else u (t - (k - n : ℕ))) =
      -(∑ i : Fin n, θ.a i * y (t + 1 - (i.1 + 1))) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have harg : t - (i.1 : ℤ) = t + 1 - ((i.1 : ℤ) + 1) := by ring
    simp only [i.2, ↓reduceIte, neg_mul, harg]
    simp
  have hright :
      ∑ r ∈ Finset.range (m + d),
        (if n + r < n then -θ.aCoeff (n + r + 1)
         else if d - 1 ≤ n + r - n ∧ n + r - n - (d - 1) ≤ m then
           θ.bCoeff (n + r - n - (d - 1))
         else 0) * (if n + r < n then y (t - ((n + r : ℕ) : ℤ)) else u (t - (n + r - n : ℕ))) =
      ∑ i : Fin (m + 1), θ.b i * u (t + 1 - d - i.1) := by
    rw [show m + d = (d - 1) + (m + 1) by omega, Finset.sum_range_add]
    have hhead :
        ∑ r ∈ Finset.range (d - 1),
          (if n + r < n then -θ.aCoeff (n + r + 1)
           else if d - 1 ≤ n + r - n ∧ n + r - n - (d - 1) ≤ m then
             θ.bCoeff (n + r - n - (d - 1))
           else 0) * (if n + r < n then y (t - ((n + r : ℕ) : ℤ)) else u (t - (n + r - n : ℕ))) =
          0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_lt : r < d - 1 := Finset.mem_range.mp hr
      have h1 : ¬(n + r < n) := by omega
      have h2 : ¬(d - 1 ≤ n + r - n ∧ n + r - n - (d - 1) ≤ m) := by omega
      simp only [h1, h2, ↓reduceIte, zero_mul]
    rw [hhead, zero_add, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1 : ¬(n + ((d - 1) + i.1) < n) := by omega
    have h4 : n + ((d - 1) + i.1) - n = (d - 1) + i.1 := by omega
    have harg : t - (((d - 1) + i.1 : ℕ) : ℤ) = t + 1 - (d : ℤ) - (i.1 : ℤ) := by omega
    have hle1 : d - 1 ≤ (d - 1) + i.1 := Nat.le_add_right _ _
    have hsub : (d - 1) + i.1 - (d - 1) = i.1 := Nat.add_sub_cancel_left _ _
    have hle2 : i.1 ≤ m := Nat.lt_succ_iff.mp i.2
    simp only [h1, ↓reduceIte, h4, harg, hle1, hsub, hle2, and_self]
    rw [θ.bCoeff_of_lt i.2]
  rw [hleft, hright]

/-- The $(n + m + d) \times (n + m + d)$ crude state transition matrix
$A_1(\theta, \hat{\theta}_{t+1})$ from Eq. (26):
- row $0$ (when $n \ge 1$) equals `crudeRowY d θ`;
- rows $1, \dots, n - 1$ shift $y$ down;
- row $n$ implements the certainty-equivalence control update for $u(t + 1)$ upon substituting
  $y(t + 1)$;
- rows $n + 1, \dots, n + m + d - 1$ shift $u$ down. -/
noncomputable def crudeMatA1 {n m d : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) :
    Matrix (Fin (n + m + d)) (Fin (n + m + d)) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = n then
      (-(alphaCoord θHatNext 0 * crudeRowY d θ j) -
          (if j.1 < n then alphaCoord θHatNext (j.1 + 1)
           else betaCoord θHatNext (j.1 - n + 1))) /
        θHatNext.ofLp ⟨n, by omega⟩
    else if i.1 = 0 then crudeRowY d θ j
    else if j.1 + 1 = i.1 then 1
    else 0

/-- Entrywise formula for `crudeMatA1`. -/
@[simp]
theorem crudeMatA1_apply {n m d : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) (i j : Fin (n + m + d)) :
    crudeMatA1 hd θ θHatNext i j =
      if i.1 = n then
        (-(alphaCoord θHatNext 0 * crudeRowY d θ j) -
            (if j.1 < n then alphaCoord θHatNext (j.1 + 1)
             else betaCoord θHatNext (j.1 - n + 1))) /
          beta0Coord hd θHatNext
      else if i.1 = 0 then crudeRowY d θ j
      else if j.1 + 1 = i.1 then 1
      else 0 := by
  unfold crudeMatA1
  simp [beta0Coord_apply]

private lemma continuousOn_crudeMatA1_entry {n m d : ℕ} (hd : 1 ≤ d) {X : Type*}
    [TopologicalSpace X] {S : Set X} {θ : X → PlantParams n m}
    {v : X → EuclideanSpace ℝ (Fin (n + m + d))} (hθ : Continuous θ) (hv : Continuous v)
    (hβ : ∀ x ∈ S, beta0Coord hd (v x) ≠ 0) (i j : Fin (n + m + d)) :
    ContinuousOn (fun x ↦ crudeMatA1 hd (θ x) (v x) i j) S := by
  have heq :
      (fun x ↦ crudeMatA1 hd (θ x) (v x) i j) =
        fun x ↦
          if i.1 = n then
            (-(alphaCoord (v x) 0 * crudeRowY d (θ x) j) -
                (if j.1 < n then alphaCoord (v x) (j.1 + 1)
                 else betaCoord (v x) (j.1 - n + 1))) /
              beta0Coord hd (v x)
          else if i.1 = 0 then crudeRowY d (θ x) j
          else if j.1 + 1 = i.1 then 1
          else 0 := by
    ext x
    exact crudeMatA1_apply hd (θ x) (v x) i j
  rw [heq]
  by_cases hin : i.1 = n
  · simp only [hin, ↓reduceIte]
    refine ContinuousOn.div ?_ ((continuous_beta0Coord hd).comp hv).continuousOn hβ
    refine ContinuousOn.sub ?_ ?_
    · exact (((continuous_alphaCoord 0).comp hv).mul
        ((continuous_crudeRowY d j).comp hθ)).neg.continuousOn
    · by_cases hjn : j.1 < n
      · simp only [hjn, ↓reduceIte]
        exact ((continuous_alphaCoord (j.1 + 1)).comp hv).continuousOn
      · simp only [hjn, ↓reduceIte]
        exact ((continuous_betaCoord (j.1 - n + 1)).comp hv).continuousOn
  · by_cases hi0 : i.1 = 0
    · have h0n : (0 : ℕ) ≠ n := by omega
      simp only [hi0, h0n, ↓reduceIte]
      exact ((continuous_crudeRowY d j).comp hθ).continuousOn
    · simp only [hin, hi0, ↓reduceIte]
      exact continuousOn_const

/-- Continuity of $(\theta, \hat{\theta}_{t+1}) \mapsto A_1(\theta, \hat{\theta}_{t+1})$ on the
locus $\{\hat{\beta}_0(\hat{\theta}_{t+1}) \ne 0\}$. -/
theorem continuousOn_crudeMatA1 {n m d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦ crudeMatA1 hd p.1 p.2)
      {p | beta0Coord hd p.2 ≠ 0} :=
  continuousOn_matrix_of_entries fun i j ↦
    continuousOn_crudeMatA1_entry hd continuous_fst continuous_snd (fun _ hp ↦ hp) i j

/-- The $(n + m + d)$-dimensional reference input vector
$B_1(\hat{\theta}_{t+1}) = \frac{1}{\hat{\beta}_0(t+1)} \boldsymbol{\mathsf{e}}_{n+1}$ from
Eq. (26). -/
noncomputable def crudeMatB1 {n m d : ℕ} (hd : 1 ≤ d)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  WithLp.toLp 2 fun i : Fin (n + m + d) ↦
    if i.1 = n then 1 / θHatNext.ofLp ⟨n, by omega⟩ else 0

/-- Coordinate formula for `crudeMatB1`. -/
@[simp]
theorem crudeMatB1_apply {n m d : ℕ} (hd : 1 ≤ d)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) (i : Fin (n + m + d)) :
    (crudeMatB1 hd θHatNext).ofLp i = if i.1 = n then 1 / beta0Coord hd θHatNext else 0 := by
  unfold crudeMatB1
  simp [beta0Coord_apply]

private lemma continuousOn_crudeMatB1_coord {n m d : ℕ} (hd : 1 ≤ d) {X : Type*}
    [TopologicalSpace X] {S : Set X} {v : X → EuclideanSpace ℝ (Fin (n + m + d))}
    (hv : Continuous v) (hβ : ∀ x ∈ S, beta0Coord hd (v x) ≠ 0) (i : Fin (n + m + d)) :
    ContinuousOn (fun x ↦ (crudeMatB1 hd (v x)).ofLp i) S := by
  have heq : (fun x ↦ (crudeMatB1 hd (v x)).ofLp i) =
      fun x ↦ if i.1 = n then 1 / beta0Coord hd (v x) else 0 := by
    ext x
    exact crudeMatB1_apply hd (v x) i
  rw [heq]
  by_cases hin : i.1 = n
  · simp only [hin, ↓reduceIte]
    exact continuousOn_const.div ((continuous_beta0Coord hd).comp hv).continuousOn hβ
  · simp only [hin, ↓reduceIte]
    exact continuousOn_const

/-- Continuity of $\hat{\theta}_{t+1} \mapsto B_1(\hat{\theta}_{t+1})$ on
$\{\hat{\beta}_0(\hat{\theta}_{t+1}) \ne 0\}$. -/
theorem continuousOn_crudeMatB1 {n m d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn (fun θHatNext : EuclideanSpace ℝ (Fin (n + m + d)) ↦ crudeMatB1 hd θHatNext)
      {v | beta0Coord hd v ≠ 0} :=
  continuousOn_euclideanSpace_of_coords fun i ↦
    continuousOn_crudeMatB1_coord hd continuous_id (fun _ hv ↦ hv) i

/-- The $(n + m + d)$-dimensional disturbance input vector
$B_2(\theta, \hat{\theta}_{t+1}) = \boldsymbol{\mathsf{e}}_1 -
\frac{\hat{\alpha}_0(t+1)}{\hat{\beta}_0(t+1)} \boldsymbol{\mathsf{e}}_{n+1}$ from
Eq. (26). -/
noncomputable def crudeMatB2 {n m d : ℕ} (hd : 1 ≤ d) (_θ : PlantParams n m)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (n + m + d)) :=
  WithLp.toLp 2 fun i : Fin (n + m + d) ↦
    if i.1 = n then -(alphaCoord θHatNext 0) / θHatNext.ofLp ⟨n, by omega⟩
    else if i.1 = 0 then 1
    else 0

/-- Coordinate formula for `crudeMatB2`. -/
@[simp]
theorem crudeMatB2_apply {n m d : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) (i : Fin (n + m + d)) :
    (crudeMatB2 hd θ θHatNext).ofLp i =
      if i.1 = n then -(alphaCoord θHatNext 0) / beta0Coord hd θHatNext
      else if i.1 = 0 then 1
      else 0 := by
  unfold crudeMatB2
  simp [beta0Coord_apply]

private lemma continuousOn_crudeMatB2_coord {n m d : ℕ} (hd : 1 ≤ d) {X : Type*}
    [TopologicalSpace X] {S : Set X} (θ : X → PlantParams n m)
    {v : X → EuclideanSpace ℝ (Fin (n + m + d))} (hv : Continuous v)
    (hβ : ∀ x ∈ S, beta0Coord hd (v x) ≠ 0) (i : Fin (n + m + d)) :
    ContinuousOn (fun x ↦ (crudeMatB2 hd (θ x) (v x)).ofLp i) S := by
  have heq : (fun x ↦ (crudeMatB2 hd (θ x) (v x)).ofLp i) =
      fun x ↦
        if i.1 = n then -(alphaCoord (v x) 0) / beta0Coord hd (v x)
        else if i.1 = 0 then 1
        else 0 := by
    ext x
    exact crudeMatB2_apply hd (θ x) (v x) i
  rw [heq]
  by_cases hin : i.1 = n
  · simp only [hin, ↓reduceIte]
    have hnum : ContinuousOn (fun x ↦ -(alphaCoord (v x) 0)) S :=
      ((continuous_alphaCoord 0).comp hv).neg.continuousOn
    have hden : ContinuousOn (fun x ↦ beta0Coord hd (v x)) S :=
      ((continuous_beta0Coord hd).comp hv).continuousOn
    exact hnum.div hden hβ
  · by_cases hi0 : i.1 = 0
    · have h0n : (0 : ℕ) ≠ n := by omega
      simp only [hi0, h0n, ↓reduceIte]
      exact continuousOn_const
    · simp only [hin, hi0, ↓reduceIte]
      exact continuousOn_const

/-- Continuity of $(\theta, \hat{\theta}_{t+1}) \mapsto B_2(\theta, \hat{\theta}_{t+1})$ on
$\{\hat{\beta}_0(\hat{\theta}_{t+1}) \ne 0\}$. -/
theorem continuousOn_crudeMatB2 {n m d : ℕ} (hd : 1 ≤ d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦ crudeMatB2 hd p.1 p.2)
      {p | beta0Coord hd p.2 ≠ 0} :=
  continuousOn_euclideanSpace_of_coords fun i ↦
    continuousOn_crudeMatB2_coord hd Prod.fst continuous_snd (fun _ hp ↦ hp) i

/-- **Crude Model for $\phi(t + 1)$**: when $1 \le d$,
$\hat{\beta}_0(\hat{\theta}_{t+1}) \ne 0$, and the plant, reference model, and certainty-equivalence
control law hold at $t + 1$,
$\phi(t + 1) = A_1(\theta, \hat{\theta}_{t+1})\phi(t) + B_1(\hat{\theta}_{t+1})\overline{y}^*(t+d+1)
+ B_2(\theta, \hat{\theta}_{t+1}) w(t + 1)$. -/
theorem regressorVec_add_one_crude {n m d n' : ℕ} (hd : 1 ≤ d) {θ : PlantParams n m}
    (ref : RefModelParams n' d) {y yStar u r w : ℤ → ℝ}
    {θHatNext : EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hβ0 : beta0Coord hd θHatNext ≠ 0)
    (hplant : SatisfiesPlant d θ y u w (t + 1))
    (href : SatisfiesRefModel ref yStar r (t + d + 1))
    (hctrl : u (t + 1) = mracControlLaw hd ref y u r θHatNext (t + 1)) :
    regressorVec n m d y u (t + 1) =
      matMulVec (crudeMatA1 hd θ θHatNext) (regressorVec n m d y u t) +
        weightedOutput ref yStar (t + d + 1) • crudeMatB1 hd θHatNext +
        w (t + 1) • crudeMatB2 hd θ θHatNext := by
  have hy_next := y_add_one_eq_dot_crudeRowY hd hplant
  ext idx
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    matMulVec_ofLp, Matrix.mulVec, dotProduct, crudeMatA1_apply hd, crudeMatB1_apply hd,
    crudeMatB2_apply hd, regressorVec_apply]
  by_cases hin : idx.1 = n
  · have hnn : ¬(n < n) := Nat.lt_irrefl n
    simp only [hin, ↓reduceIte, hnn, Nat.sub_self, Nat.cast_zero, sub_zero]
    rw [hctrl, mracControlLaw_eq]
    have href_eq := (satisfiesRefModel_iff ref yStar r (t + d + 1)).mp href
    have hr_shift :
        ∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (t + d + 1 - d - i) =
          ∑ i ∈ Finset.range (n' - d + 1), ref.hCoeff i * r (t + 1 - i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 2
      ring
    rw [hr_shift] at href_eq
    have hsum_mat :
        ∑ j : Fin (n + m + d),
          ((-(alphaCoord θHatNext 0 * crudeRowY d θ j) -
              (if j.1 < n then alphaCoord θHatNext (j.1 + 1)
               else betaCoord θHatNext (j.1 - n + 1))) /
            beta0Coord hd θHatNext) *
            (if j.1 < n then y (t - j.1) else u (t - (j.1 - n : ℕ))) =
          (1 / beta0Coord hd θHatNext) *
            (-alphaCoord θHatNext 0 *
                (∑ j : Fin (n + m + d),
                  crudeRowY d θ j * (regressorVec n m d y u t).ofLp j) -
              (∑ j ∈ Finset.range n, alphaCoord θHatNext (j + 1) * y (t - j)) -
              (∑ s ∈ Finset.range (m + d), betaCoord θHatNext (s + 1) * u (t - s))) := by
      have hdiv_pull :
          ∑ j : Fin (n + m + d),
            ((-(alphaCoord θHatNext 0 * crudeRowY d θ j) -
                (if j.1 < n then alphaCoord θHatNext (j.1 + 1)
                 else betaCoord θHatNext (j.1 - n + 1))) /
              beta0Coord hd θHatNext) *
              (if j.1 < n then y (t - j.1) else u (t - (j.1 - n : ℕ))) =
            (1 / beta0Coord hd θHatNext) *
              ∑ j : Fin (n + m + d),
                (-(alphaCoord θHatNext 0 * crudeRowY d θ j) -
                  (if j.1 < n then alphaCoord θHatNext (j.1 + 1)
                   else betaCoord θHatNext (j.1 - n + 1))) *
                  (if j.1 < n then y (t - j.1) else u (t - (j.1 - n : ℕ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hdiv_pull]
      congr 1
      have hsplit_sub :
          ∑ j : Fin (n + m + d),
            (-(alphaCoord θHatNext 0 * crudeRowY d θ j) -
              (if j.1 < n then alphaCoord θHatNext (j.1 + 1)
               else betaCoord θHatNext (j.1 - n + 1))) *
              (if j.1 < n then y (t - j.1) else u (t - (j.1 - n : ℕ))) =
            -alphaCoord θHatNext 0 *
                (∑ j : Fin (n + m + d),
                  crudeRowY d θ j * (regressorVec n m d y u t).ofLp j) -
              ∑ j : Fin (n + m + d),
                (if j.1 < n then alphaCoord θHatNext (j.1 + 1)
                 else betaCoord θHatNext (j.1 - n + 1)) *
                  (regressorVec n m d y u t).ofLp j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [regressorVec_apply]
        ring
      rw [hsplit_sub, sub_sub]
      congr 1
      simp only [regressorVec_apply]
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ ↦
        (if x < n then alphaCoord θHatNext (x + 1) else betaCoord θHatNext (x - n + 1)) *
          (if x < n then y (t - x) else u (t - (x - n : ℕ))))]
      rw [show n + m + d = n + (m + d) by omega, Finset.sum_range_add]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_lt : j < n := Finset.mem_range.mp hj
        simp [hj_lt]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hnot : ¬(n + s < n) := by omega
        have hsub : n + s - n = s := by omega
        simp [hnot, hsub]
    have halpha_sum :
        (∑ i ∈ Finset.range n, alphaCoord θHatNext i * y (t + 1 - i)) =
          alphaCoord θHatNext 0 * y (t + 1) +
            ∑ j ∈ Finset.range n, alphaCoord θHatNext (j + 1) * y (t - j) := by
      rcases n with _ | n₀
      · simp [alphaCoord_eq]
      · rw [Finset.sum_range_succ', Finset.sum_range_succ]
        have hzero : alphaCoord θHatNext (n₀ + 1) = 0 := by simp [alphaCoord_eq]
        rw [hzero, zero_mul, add_zero, Nat.cast_zero, sub_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have harg : t + 1 - ((j + 1 : ℕ) : ℤ) = t - (j : ℤ) := by push_cast; ring
        rw [harg]
    have hbeta_sum :
        (∑ i ∈ Finset.Ico 1 (m + d), betaCoord θHatNext i * u (t + 1 - i)) =
          ∑ s ∈ Finset.range (m + d), betaCoord θHatNext (s + 1) * u (t - s) := by
      have hrange : m + d = (m + d - 1) + 1 := by omega
      have hzero : betaCoord θHatNext (m + d - 1 + 1) = 0 := by
        have hge : ¬(m + d - 1 + 1 < m + d) := by omega
        simp [betaCoord_eq, hge]
      rw [Finset.sum_Ico_eq_sum_range]
      conv_rhs => rw [hrange, Finset.sum_range_succ, hzero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have harg : t + 1 - ((1 + s : ℕ) : ℤ) = t - (s : ℤ) := by push_cast; ring
      have hidx : 1 + s = s + 1 := by omega
      rw [harg, hidx]
    rw [hsum_mat, halpha_sum, hy_next, hbeta_sum, ← href_eq]
    field_simp [hβ0]
    ring
  · by_cases hi0 : idx.1 = 0
    · have h0n : 0 < n := by omega
      have h0_ne : (0 : ℕ) ≠ n := by omega
      simp only [hi0, ↓reduceIte, h0n, h0_ne, Nat.cast_zero, sub_zero, mul_zero, add_zero, mul_one]
      simp only [regressorVec_apply] at hy_next
      exact hy_next
    · simp only [hin, hi0, ↓reduceIte, mul_zero, add_zero]
      have huniq :
          ∑ j : Fin (n + m + d),
            (if j.1 + 1 = idx.1 then (1 : ℝ) else 0) *
              (if j.1 < n then y (t - j.1) else u (t - (j.1 - n : ℕ))) =
            if idx.1 < n then y (t + 1 - idx.1) else u (t + 1 - (idx.1 - n : ℕ)) := by
        rw [Finset.sum_eq_single ⟨idx.1 - 1, by omega⟩]
        · have hj1 : idx.1 - 1 + 1 = idx.1 := by omega
          simp only [hj1, ↓reduceIte, one_mul]
          by_cases hlt : idx.1 < n
          · have hlt1 : idx.1 - 1 < n := by omega
            have harg : t - ((idx.1 - 1 : ℕ) : ℤ) = t + 1 - (idx.1 : ℤ) := by omega
            simp [hlt, hlt1, harg]
          · have hlt1 : ¬(idx.1 - 1 < n) := by omega
            have harg : t - ((idx.1 - 1 - n : ℕ) : ℤ) = t + 1 - ((idx.1 - n : ℕ) : ℤ) := by
              omega
            simp [hlt, hlt1, harg]
        · intro j _ hjne
          have hj1 : j.1 + 1 ≠ idx.1 := fun h ↦ hjne (Fin.ext (by dsimp; omega))
          simp [hj1]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      exact huniq.symm

/-! ### Part 2: Intermediate Crude Model for $\overline{\phi}(t + 1)$ -/

/-- Block-diagonal state matrix $\mathrm{diag}(A_1(\theta, \hat{\theta}_{t+1}), \widetilde{A}_l)$
of dimension $n + m + d + n'(d + 1)$ from Eq. (28). -/
noncomputable def crudeDiagA1Lifted {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) :
    Matrix (Fin (augDim n m d n')) (Fin (augDim n m d n')) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < n + m + d then
      if hj : j.1 < n + m + d then crudeMatA1 hd θ θHatNext ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if hj : j.1 < n + m + d then 0
    else liftedErrorFilterMat ref
      ⟨i.1 - (n + m + d), by have := i.2; have hdim := augDim_eq n m d n'; omega⟩
      ⟨j.1 - (n + m + d), by have := j.2; have hdim := augDim_eq n m d n'; omega⟩

/-- Entrywise formula for `crudeDiagA1Lifted`. -/
@[simp]
theorem crudeDiagA1Lifted_apply {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHatNext : EuclideanSpace ℝ (Fin (n + m + d)))
    (i j : Fin (augDim n m d n')) :
    crudeDiagA1Lifted hd θ ref θHatNext i j =
      if hi : i.1 < n + m + d then
        if hj : j.1 < n + m + d then crudeMatA1 hd θ θHatNext ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else if hj : j.1 < n + m + d then 0
      else liftedErrorFilterMat ref
        ⟨i.1 - (n + m + d), by have := i.2; have hdim := augDim_eq n m d n'; omega⟩
        ⟨j.1 - (n + m + d), by have := j.2; have hdim := augDim_eq n m d n'; omega⟩ := by
  unfold crudeDiagA1Lifted
  rfl

/-- Continuity of $(\theta, \hat{\theta}_{t+1}) \mapsto \mathrm{diag}(A_1, \widetilde{A}_l)$ on
$\{\hat{\beta}_0(\hat{\theta}_{t+1}) \ne 0\}$. -/
theorem continuousOn_crudeDiagA1Lifted {n m d n' : ℕ} (hd : 1 ≤ d) (ref : RefModelParams n' d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦
        crudeDiagA1Lifted hd p.1 ref p.2)
      {p | beta0Coord hd p.2 ≠ 0} := by
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  simp only [crudeDiagA1Lifted_apply]
  split_ifs with hi hj
  · exact continuousOn_crudeMatA1_entry hd continuous_fst continuous_snd
      (fun _ hp ↦ hp) ⟨i.1, hi⟩ ⟨j.1, hj⟩
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const

/-- Zero-padded reference input vector $B_3(\hat{\theta}_{t+1}) = [B_1(\hat{\theta}_{t+1})^\top,
0^\top]^\top \in \mathbb{R}^{n + m + d + n'(d + 1)}$ from Eq. (28). -/
noncomputable def crudeMatB3 {n m d : ℕ} (hd : 1 ≤ d) (n' : ℕ)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
    if hi : i.1 < n + m + d then (crudeMatB1 hd θHatNext).ofLp ⟨i.1, hi⟩ else 0

/-- Coordinate formula for `crudeMatB3`. -/
@[simp]
theorem crudeMatB3_apply {n m d n' : ℕ} (hd : 1 ≤ d)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) (i : Fin (augDim n m d n')) :
    (crudeMatB3 hd n' θHatNext).ofLp i =
      if hi : i.1 < n + m + d then (crudeMatB1 hd θHatNext).ofLp ⟨i.1, hi⟩ else 0 := by
  unfold crudeMatB3
  rfl

/-- Continuity of $\hat{\theta}_{t+1} \mapsto B_3(\hat{\theta}_{t+1})$ on
$\{\hat{\beta}_0(\hat{\theta}_{t+1}) \ne 0\}$. -/
theorem continuousOn_crudeMatB3 {n m d n' : ℕ} (hd : 1 ≤ d) :
    ContinuousOn
      (fun θHatNext : EuclideanSpace ℝ (Fin (n + m + d)) ↦ crudeMatB3 hd n' θHatNext)
      {v | beta0Coord hd v ≠ 0} := by
  refine continuousOn_euclideanSpace_of_coords fun i ↦ ?_
  simp only [crudeMatB3_apply]
  split_ifs with hi
  · exact continuousOn_crudeMatB1_coord hd continuous_id (fun _ hv ↦ hv) ⟨i.1, hi⟩
  · exact continuousOn_const

/-- Zero-padded disturbance input vector $B_4(\theta, \hat{\theta}_{t+1}) =
[B_2(\theta, \hat{\theta}_{t+1})^\top, 0^\top]^\top \in \mathbb{R}^{n + m + d + n'(d + 1)}$ from
Eq. (28). -/
noncomputable def crudeMatB4 {n m d : ℕ} (hd : 1 ≤ d) (n' : ℕ) (θ : PlantParams n m)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
    if hi : i.1 < n + m + d then (crudeMatB2 hd θ θHatNext).ofLp ⟨i.1, hi⟩ else 0

/-- Coordinate formula for `crudeMatB4`. -/
@[simp]
theorem crudeMatB4_apply {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (θHatNext : EuclideanSpace ℝ (Fin (n + m + d))) (i : Fin (augDim n m d n')) :
    (crudeMatB4 hd n' θ θHatNext).ofLp i =
      if hi : i.1 < n + m + d then (crudeMatB2 hd θ θHatNext).ofLp ⟨i.1, hi⟩ else 0 := by
  unfold crudeMatB4
  rfl

/-- Continuity of $(\theta, \hat{\theta}_{t+1}) \mapsto B_4(\theta, \hat{\theta}_{t+1})$ on
$\{\hat{\beta}_0(\hat{\theta}_{t+1}) \ne 0\}$. -/
theorem continuousOn_crudeMatB4 {n m d n' : ℕ} (hd : 1 ≤ d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦ crudeMatB4 hd n' p.1 p.2)
      {p | beta0Coord hd p.2 ≠ 0} := by
  refine continuousOn_euclideanSpace_of_coords fun i ↦ ?_
  simp only [crudeMatB4_apply]
  split_ifs with hi
  · exact continuousOn_crudeMatB2_coord hd Prod.fst continuous_snd (fun _ hp ↦ hp) ⟨i.1, hi⟩
  · exact continuousOn_const

/-- **Intermediate Crude Model for $\overline{\phi}(t + 1)$**: combining
Eq. (26) with Eq. (23),
$\overline{\phi}(t + 1) = \mathrm{diag}(A_1(t), \widetilde{A}_l)\overline{\phi}(t) +
B_3(t)\overline{y}^*(t+d+1) + B_4(t)w(t+1) +
\boldsymbol{\mathsf{e}}_{n+m+d+1}\overline{\varepsilon}(t+d+2)$. -/
theorem augRegressorVec_add_one_crude_intermediate {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n')
    {θ : PlantParams n m} (ref : RefModelParams n' d) {y yStar u r w : ℤ → ℝ}
    {θHatNext : EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hβ0 : beta0Coord hd θHatNext ≠ 0)
    (hplant : SatisfiesPlant d θ y u w (t + 1))
    (href : SatisfiesRefModel ref yStar r (t + d + 1))
    (hctrl : u (t + 1) = mracControlLaw hd ref y u r θHatNext (t + 1)) :
    augRegressorVec n m d n' y yStar u (t + 1) =
      matMulVec (crudeDiagA1Lifted hd θ ref θHatNext) (augRegressorVec n m d n' y yStar u t) +
        weightedOutput ref yStar (t + d + 1) • crudeMatB3 hd n' θHatNext +
        w (t + 1) • crudeMatB4 hd n' θ θHatNext +
        auxTrackingError ref y yStar (t + d + 2) •
          stdBasisVec (augDim n m d n')
            ⟨n + m + d, by
              have hpos : 0 < n' * (d + 1) := by positivity
              have hdim := augDim_eq n m d n'
              omega⟩ := by
  have hdim := augDim_eq n m d n'
  have hphi := regressorVec_add_one_crude hd ref hβ0 hplant href hctrl
  have hzeta := liftedErrorStateVec_add_one hn' ref y yStar t
  ext idx
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    matMulVec_ofLp, Matrix.mulVec, dotProduct, crudeMatB3_apply, crudeMatB4_apply,
    stdBasisVec_apply]
  rw [sum_fin_augDim]
  simp only [augRegressorVec_apply_left, augRegressorVec_apply_right]
  by_cases hi : idx.1 < n + m + d
  · have hi_ne : idx.1 ≠ n + m + d := by omega
    have hidx_eq : idx = ⟨(⟨idx.1, hi⟩ : Fin (n + m + d)).1, by omega⟩ := Fin.ext rfl
    conv_lhs => rw [hidx_eq, augRegressorVec_apply_left]
    have hcomp := congr_fun (congr_arg WithLp.ofLp hphi) ⟨idx.1, hi⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      matMulVec_ofLp, Matrix.mulVec, dotProduct] at hcomp
    rw [hcomp]
    have hleft_sum :
        ∑ j : Fin (n + m + d),
          crudeDiagA1Lifted hd θ ref θHatNext idx ⟨j.1, by omega⟩ *
            (regressorVec n m d y u t).ofLp j =
          ∑ j : Fin (n + m + d),
            crudeMatA1 hd θ θHatNext ⟨idx.1, hi⟩ j * (regressorVec n m d y u t).ofLp j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [crudeDiagA1Lifted_apply, hi, j.2]
    have hright_zero :
        ∑ q : Fin (n' * (d + 1)),
          crudeDiagA1Lifted hd θ ref θHatNext idx ⟨n + m + d + q.1, by omega⟩ *
            (liftedErrorStateVec n' d y yStar t).ofLp q = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      have hnot : ¬(n + m + d + q.1 < n + m + d) := by omega
      simp [crudeDiagA1Lifted_apply, hi, hnot]
    rw [hleft_sum, hright_zero, add_zero]
    simp [hi, hi_ne, Fin.ext_iff]
  · have hidx2 := idx.2
    have hq_lt : idx.1 - (n + m + d) < n' * (d + 1) := by omega
    have hidx_eq :
        idx = ⟨n + m + d + (⟨idx.1 - (n + m + d), hq_lt⟩ : Fin (n' * (d + 1))).1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    conv_lhs => rw [hidx_eq, augRegressorVec_apply_right]
    have hcomp := congr_fun (congr_arg WithLp.ofLp hzeta) ⟨idx.1 - (n + m + d), hq_lt⟩
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      matMulVec_ofLp, Matrix.mulVec, dotProduct, stdBasisVec_apply, Fin.ext_iff] at hcomp
    rw [hcomp]
    have hleft_zero :
        ∑ j : Fin (n + m + d),
          crudeDiagA1Lifted hd θ ref θHatNext idx ⟨j.1, by omega⟩ *
            (regressorVec n m d y u t).ofLp j = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [crudeDiagA1Lifted_apply, hi, j.2]
    have hright_sum :
        ∑ q : Fin (n' * (d + 1)),
          crudeDiagA1Lifted hd θ ref θHatNext idx ⟨n + m + d + q.1, by omega⟩ *
            (liftedErrorStateVec n' d y yStar t).ofLp q =
          ∑ q : Fin (n' * (d + 1)),
            liftedErrorFilterMat ref ⟨idx.1 - (n + m + d), hq_lt⟩ q *
              (liftedErrorStateVec n' d y yStar t).ofLp q := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hnot2 : ¬(n + m + d + q.1 < n + m + d) := by omega
      have hsub2 : n + m + d + q.1 - (n + m + d) = q.1 := by omega
      simp [crudeDiagA1Lifted_apply, hi, hnot2, hsub2]
    have hiff : idx.1 = n + m + d ↔ idx.1 - (n + m + d) = 0 := by omega
    rw [hleft_zero, zero_add, hright_sum]
    simp only [hi, ↓reduceDIte, mul_zero, add_zero, Fin.ext_iff]
    congr 2
    exact if_congr hiff.symm rfl rfl

/-! ### Part 3: Full Crude Model for $\overline{\phi}(t + 1)$ -/

/-- The $(n + m + d + n'(d + 1)) \times (n + m + d + n'(d + 1))$ full crude state transition
matrix $A_2(\theta, \mathrm{ref}, \hat{\theta}_{t+1}, \hat{\theta}_{t+2})$ from Eq. (29),
obtained by substituting $\overline{\varepsilon}(t + d + 2) =
-\tilde{\theta}(t + 2)^\top \phi(t + 2) + \overline{w}(t + 2)$ and the two-step expansion of
$\phi(t + 2)$ into Eq. (28). -/
noncomputable def crudeMatA2 {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat1 θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    Matrix (Fin (augDim n m d n')) (Fin (augDim n m d n')) ℝ :=
  Matrix.of fun i j ↦
    crudeDiagA1Lifted hd θ ref θHat1 i j +
      if i.1 = n + m + d then
        if hj : j.1 < n + m + d then
          -(∑ k : Fin (n + m + d),
            (θHat2 - predictorParam θ ref).ofLp k *
              (crudeMatA1 hd θ θHat2 * crudeMatA1 hd θ θHat1) k ⟨j.1, hj⟩)
        else 0
      else 0

/-- Entrywise formula for `crudeMatA2`. -/
@[simp]
theorem crudeMatA2_apply {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat1 θHat2 : EuclideanSpace ℝ (Fin (n + m + d)))
    (i j : Fin (augDim n m d n')) :
    crudeMatA2 hd θ ref θHat1 θHat2 i j =
      crudeDiagA1Lifted hd θ ref θHat1 i j +
        if i.1 = n + m + d then
          if hj : j.1 < n + m + d then
            -(∑ k : Fin (n + m + d),
              (θHat2 - predictorParam θ ref).ofLp k *
                (crudeMatA1 hd θ θHat2 * crudeMatA1 hd θ θHat1) k ⟨j.1, hj⟩)
          else 0
        else 0 := by
  unfold crudeMatA2
  rfl

private lemma continuous_paramDiff_coord_snd {n m d n' : ℕ} (ref : RefModelParams n' d)
    (k : Fin (n + m + d)) :
    Continuous
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
          EuclideanSpace ℝ (Fin (n + m + d)) ↦
        (p.2.2 - predictorParam p.1 ref).ofLp k) := by
  have heq :
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
          EuclideanSpace ℝ (Fin (n + m + d)) ↦
        (p.2.2 - predictorParam p.1 ref).ofLp k) =
        fun p ↦ p.2.2.ofLp k - (predictorParam p.1 ref).ofLp k := by
    ext p
    rfl
  rw [heq]
  exact ((continuous_euclideanSpace_coord k).comp (continuous_snd.comp continuous_snd)).sub
    ((continuous_euclideanSpace_coord k).comp
      ((continuous_predictorParam ref).comp continuous_fst))

/-- Continuity of $(\theta, \hat{\theta}_1, \hat{\theta}_2) \mapsto
A_2(\theta, \mathrm{ref}, \hat{\theta}_1, \hat{\theta}_2)$ on
$\{\hat{\beta}_0(\hat{\theta}_1) \ne 0 \land \hat{\beta}_0(\hat{\theta}_2) \ne 0\}$. -/
theorem continuousOn_crudeMatA2 {n m d n' : ℕ} (hd : 1 ≤ d) (ref : RefModelParams n' d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
          EuclideanSpace ℝ (Fin (n + m + d)) ↦
        crudeMatA2 hd p.1 ref p.2.1 p.2.2)
      {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0} := by
  let S₂ : Set (PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d))) :=
    {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0}
  have hA1_fst := continuousOn_crudeMatA1_entry (S := S₂) hd continuous_fst
    (continuous_fst.comp continuous_snd) (fun _ hp ↦ hp.1)
  have hA1_snd := continuousOn_crudeMatA1_entry (S := S₂) hd continuous_fst
    (continuous_snd.comp continuous_snd) (fun _ hp ↦ hp.2)
  refine continuousOn_matrix_of_entries fun i j ↦ ?_
  simp only [crudeMatA2_apply]
  refine ContinuousOn.add ?_ ?_
  · simp only [crudeDiagA1Lifted_apply]
    split_ifs with hi hj
    · exact hA1_fst ⟨i.1, hi⟩ ⟨j.1, hj⟩
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
  · split_ifs with hi hj
    · refine ContinuousOn.neg (continuousOn_finset_sum_vec Finset.univ fun k _ ↦ ?_)
      refine (continuous_paramDiff_coord_snd ref k).continuousOn.mul ?_
      simp only [Matrix.mul_apply]
      refine continuousOn_finset_sum_vec Finset.univ fun r _ ↦ ?_
      exact (hA1_snd k r).mul (hA1_fst r ⟨j.1, hj⟩)
    · exact continuousOn_const
    · exact continuousOn_const

/-- Reference input vector $B_5(\theta, \mathrm{ref}, \hat{\theta}_1, \hat{\theta}_2) =
B_3(\hat{\theta}_1) - \langle A_1(\theta, \hat{\theta}_2) B_1(\hat{\theta}_1),
\hat{\theta}_2 - \theta^* \rangle \boldsymbol{\mathsf{e}}_{n+m+d+1}$ from Eq. (29). -/
noncomputable def crudeMatB5 {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat1 θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
    (crudeMatB3 hd n' θHat1).ofLp i -
      if i.1 = n + m + d then
        ⟪matMulVec (crudeMatA1 hd θ θHat2) (crudeMatB1 hd θHat1), θHat2 - predictorParam θ ref⟫
      else 0

/-- Explicit vector formula for `crudeMatB5` when `1 ≤ n'`. -/
theorem crudeMatB5_eq {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n') (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat1 θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    crudeMatB5 hd θ ref θHat1 θHat2 =
      crudeMatB3 hd n' θHat1 -
        ⟪matMulVec (crudeMatA1 hd θ θHat2) (crudeMatB1 hd θHat1), θHat2 - predictorParam θ ref⟫ •
          stdBasisVec (augDim n m d n')
            ⟨n + m + d, by
              have hpos : 0 < n' * (d + 1) := by positivity
              have hdim := augDim_eq n m d n'
              omega⟩ := by
  ext i
  unfold crudeMatB5
  simp [stdBasisVec_apply, Fin.ext_iff]

/-- Disturbance input vector $B_6(\theta, \mathrm{ref}, \hat{\theta}_1, \hat{\theta}_2) =
B_4(\theta, \hat{\theta}_1) - \langle A_1(\theta, \hat{\theta}_2) B_2(\theta, \hat{\theta}_1),
\hat{\theta}_2 - \theta^* \rangle \boldsymbol{\mathsf{e}}_{n+m+d+1}$ from Eq. (29). -/
noncomputable def crudeMatB6 {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat1 θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
    (crudeMatB4 hd n' θ θHat1).ofLp i -
      if i.1 = n + m + d then
        ⟪matMulVec (crudeMatA1 hd θ θHat2) (crudeMatB2 hd θ θHat1), θHat2 - predictorParam θ ref⟫
      else 0

/-- Explicit vector formula for `crudeMatB6` when `1 ≤ n'`. -/
theorem crudeMatB6_eq {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n') (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat1 θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    crudeMatB6 hd θ ref θHat1 θHat2 =
      crudeMatB4 hd n' θ θHat1 -
        ⟪matMulVec (crudeMatA1 hd θ θHat2) (crudeMatB2 hd θ θHat1), θHat2 - predictorParam θ ref⟫ •
          stdBasisVec (augDim n m d n')
            ⟨n + m + d, by
              have hpos : 0 < n' * (d + 1) := by positivity
              have hdim := augDim_eq n m d n'
              omega⟩ := by
  ext i
  unfold crudeMatB6
  simp [stdBasisVec_apply, Fin.ext_iff]

/-- Next-step reference input vector $B_7(\theta, \mathrm{ref}, \hat{\theta}_2) =
-\langle B_1(\hat{\theta}_2), \hat{\theta}_2 - \theta^* \rangle
\boldsymbol{\mathsf{e}}_{n+m+d+1}$ from Eq. (29). -/
noncomputable def crudeMatB7 {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
    if i.1 = n + m + d then -⟪crudeMatB1 hd θHat2, θHat2 - predictorParam θ ref⟫ else 0

/-- Explicit vector formula for `crudeMatB7` when `1 ≤ n'`. -/
theorem crudeMatB7_eq {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n') (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    crudeMatB7 hd θ ref θHat2 =
      (-⟪crudeMatB1 hd θHat2, θHat2 - predictorParam θ ref⟫) •
        stdBasisVec (augDim n m d n')
          ⟨n + m + d, by
            have hpos : 0 < n' * (d + 1) := by positivity
            have hdim := augDim_eq n m d n'
            omega⟩ := by
  ext i
  unfold crudeMatB7
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, stdBasisVec_apply, Fin.ext_iff]
  split_ifs <;> ring

/-- Next-step disturbance input vector $B_8(\theta, \mathrm{ref}, \hat{\theta}_2) =
-\langle B_2(\theta, \hat{\theta}_2), \hat{\theta}_2 - \theta^* \rangle
\boldsymbol{\mathsf{e}}_{n+m+d+1}$ from Eq. (29). -/
noncomputable def crudeMatB8 {n m d n' : ℕ} (hd : 1 ≤ d) (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    EuclideanSpace ℝ (Fin (augDim n m d n')) :=
  WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
    if i.1 = n + m + d then -⟪crudeMatB2 hd θ θHat2, θHat2 - predictorParam θ ref⟫ else 0

/-- Explicit vector formula for `crudeMatB8` when `1 ≤ n'`. -/
theorem crudeMatB8_eq {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n') (θ : PlantParams n m)
    (ref : RefModelParams n' d) (θHat2 : EuclideanSpace ℝ (Fin (n + m + d))) :
    crudeMatB8 hd θ ref θHat2 =
      (-⟪crudeMatB2 hd θ θHat2, θHat2 - predictorParam θ ref⟫) •
        stdBasisVec (augDim n m d n')
          ⟨n + m + d, by
            have hpos : 0 < n' * (d + 1) := by positivity
            have hdim := augDim_eq n m d n'
            omega⟩ := by
  ext i
  unfold crudeMatB8
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, stdBasisVec_apply, Fin.ext_iff]
  split_ifs <;> ring

private lemma continuousOn_crudeMatB_aug_pair {n m d n' : ℕ} (hd : 1 ≤ d)
    (ref : RefModelParams n' d)
    {B_base : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
        EuclideanSpace ℝ (Fin (n + m + d)) → EuclideanSpace ℝ (Fin (augDim n m d n'))}
    {b_small : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
        EuclideanSpace ℝ (Fin (n + m + d)) → EuclideanSpace ℝ (Fin (n + m + d))}
    (hB_base : ∀ i, ContinuousOn (fun p ↦ (B_base p).ofLp i)
      {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0})
    (hb_small : ∀ j, ContinuousOn (fun p ↦ (b_small p).ofLp j)
      {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0}) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
          EuclideanSpace ℝ (Fin (n + m + d)) ↦
        (WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
          (B_base p).ofLp i -
            if i.1 = n + m + d then
              ⟪matMulVec (crudeMatA1 hd p.1 p.2.2) (b_small p),
                p.2.2 - predictorParam p.1 ref⟫
            else 0 : EuclideanSpace ℝ (Fin (augDim n m d n'))))
      {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0} := by
  let S₂ : Set (PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d))) :=
    {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0}
  have hA1_snd := continuousOn_crudeMatA1_entry (S := S₂) hd continuous_fst
    (continuous_snd.comp continuous_snd) (fun _ hp ↦ hp.2)
  refine continuousOn_euclideanSpace_of_coords fun i ↦ ?_
  by_cases hi : i.1 = n + m + d
  · have heq :
        (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
            EuclideanSpace ℝ (Fin (n + m + d)) ↦
          (B_base p).ofLp i -
            if i.1 = n + m + d then
              ⟪matMulVec (crudeMatA1 hd p.1 p.2.2) (b_small p),
                p.2.2 - predictorParam p.1 ref⟫
            else 0) =
          fun p ↦ (B_base p).ofLp i -
            ∑ k : Fin (n + m + d),
              (p.2.2 - predictorParam p.1 ref).ofLp k *
                ∑ j : Fin (n + m + d),
                  crudeMatA1 hd p.1 p.2.2 k j * (b_small p).ofLp j := by
      ext p
      simp [hi, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, matMulVec_ofLp,
        Matrix.mulVec]
    rw [heq]
    refine (hB_base i).sub (continuousOn_finset_sum_vec Finset.univ fun k _ ↦ ?_)
    refine (continuous_paramDiff_coord_snd ref k).continuousOn.mul ?_
    refine continuousOn_finset_sum_vec Finset.univ fun j _ ↦ ?_
    exact (hA1_snd k j).mul (hb_small j)
  · have heq :
        (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
            EuclideanSpace ℝ (Fin (n + m + d)) ↦
          (B_base p).ofLp i -
            if i.1 = n + m + d then
              ⟪matMulVec (crudeMatA1 hd p.1 p.2.2) (b_small p),
                p.2.2 - predictorParam p.1 ref⟫
            else 0) =
          fun p ↦ (B_base p).ofLp i := by
      ext p
      simp [hi]
    rw [heq]
    exact hB_base i

/-- Continuity of $(\theta, \hat{\theta}_1, \hat{\theta}_2) \mapsto B_5$ on
$\{\hat{\beta}_0(\hat{\theta}_1) \ne 0 \land \hat{\beta}_0(\hat{\theta}_2) \ne 0\}$. -/
theorem continuousOn_crudeMatB5 {n m d n' : ℕ} (hd : 1 ≤ d) (ref : RefModelParams n' d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
          EuclideanSpace ℝ (Fin (n + m + d)) ↦
        crudeMatB5 hd p.1 ref p.2.1 p.2.2)
      {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0} := by
  let S₂ : Set (PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d))) :=
    {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0}
  have hB1_fst := continuousOn_crudeMatB1_coord (S := S₂) hd (continuous_fst.comp continuous_snd)
    (fun _ hp ↦ hp.1)
  refine continuousOn_crudeMatB_aug_pair hd ref ?_ hB1_fst
  intro i
  simp only [crudeMatB3_apply]
  split_ifs with hi
  · exact hB1_fst ⟨i.1, hi⟩
  · exact continuousOn_const

/-- Continuity of $(\theta, \hat{\theta}_1, \hat{\theta}_2) \mapsto B_6$ on
$\{\hat{\beta}_0(\hat{\theta}_1) \ne 0 \land \hat{\beta}_0(\hat{\theta}_2) \ne 0\}$. -/
theorem continuousOn_crudeMatB6 {n m d n' : ℕ} (hd : 1 ≤ d) (ref : RefModelParams n' d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
          EuclideanSpace ℝ (Fin (n + m + d)) ↦
        crudeMatB6 hd p.1 ref p.2.1 p.2.2)
      {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0} := by
  let S₂ : Set (PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d))) :=
    {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0}
  have hB2_fst := continuousOn_crudeMatB2_coord (S := S₂) hd Prod.fst
    (continuous_fst.comp continuous_snd) (fun _ hp ↦ hp.1)
  refine continuousOn_crudeMatB_aug_pair hd ref ?_ hB2_fst
  intro i
  simp only [crudeMatB4_apply]
  split_ifs with hi
  · exact hB2_fst ⟨i.1, hi⟩
  · exact continuousOn_const

private lemma continuousOn_crudeMatB_last_coord {n m d n' : ℕ} (hd : 1 ≤ d)
    (ref : RefModelParams n' d)
    {b_small : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) →
        EuclideanSpace ℝ (Fin (n + m + d))}
    (hb_small : ContinuousOn b_small {p | beta0Coord hd p.2 ≠ 0}) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦
        (WithLp.toLp 2 fun i : Fin (augDim n m d n') ↦
          if i.1 = n + m + d then -⟪b_small p, p.2 - predictorParam p.1 ref⟫ else 0 :
            EuclideanSpace ℝ (Fin (augDim n m d n'))))
      {p | beta0Coord hd p.2 ≠ 0} := by
  have hdiff : ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦
        p.2 - predictorParam p.1 ref) {p | beta0Coord hd p.2 ≠ 0} :=
    continuousOn_snd.sub ((continuous_predictorParam ref).comp_continuousOn continuousOn_fst)
  refine continuousOn_euclideanSpace_of_coords fun i ↦ ?_
  by_cases hi : i.1 = n + m + d
  · have heq :
        (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦
          if i.1 = n + m + d then -⟪b_small p, p.2 - predictorParam p.1 ref⟫ else 0) =
          fun p ↦ -⟪b_small p, p.2 - predictorParam p.1 ref⟫ := by
      ext p
      simp only [hi, ↓reduceIte]
    rw [heq]
    exact (hb_small.inner hdiff).neg
  · simpa only [hi, ↓reduceIte] using
      (continuousOn_const : ContinuousOn
        (fun _ : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦ (0 : ℝ))
        {p | beta0Coord hd p.2 ≠ 0})

/-- Continuity of $(\theta, \hat{\theta}_2) \mapsto B_7$ on
$\{\hat{\beta}_0(\hat{\theta}_2) \ne 0\}$. -/
theorem continuousOn_crudeMatB7 {n m d n' : ℕ} (hd : 1 ≤ d) (ref : RefModelParams n' d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦
        crudeMatB7 hd p.1 ref p.2)
      {p | beta0Coord hd p.2 ≠ 0} :=
  continuousOn_crudeMatB_last_coord hd ref
    ((continuousOn_crudeMatB1 hd).comp continuousOn_snd fun _ hp ↦ hp)

/-- Continuity of $(\theta, \hat{\theta}_2) \mapsto B_8$ on
$\{\hat{\beta}_0(\hat{\theta}_2) \ne 0\}$. -/
theorem continuousOn_crudeMatB8 {n m d n' : ℕ} (hd : 1 ≤ d) (ref : RefModelParams n' d) :
    ContinuousOn
      (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ↦
        crudeMatB8 hd p.1 ref p.2)
      {p | beta0Coord hd p.2 ≠ 0} :=
  continuousOn_crudeMatB_last_coord hd ref (continuousOn_crudeMatB2 hd)

/-- **Full Crude Model for $\overline{\phi}(t + 1)$**: eliminating
$\overline{\varepsilon}(t + d + 2) = -\tilde{\theta}(t + 2)^\top \phi(t + 2) + \overline{w}(t + 2)$
via two applications of Eq. (26),
$\overline{\phi}(t + 1) = A_2(t)\overline{\phi}(t) + B_5(t)\overline{y}^*(t+d+1) +
B_6(t)w(t+1) + B_7(t)\overline{y}^*(t+d+2) + B_8(t)w(t+2) +
\boldsymbol{\mathsf{e}}_{n+m+d+1}\overline{w}(t+2)$. -/
theorem augRegressorVec_add_one_crude {n m d n' : ℕ} (hd : 1 ≤ d) (hn' : 1 ≤ n')
    (hn'n : n' ≤ n) {θ : PlantParams n m} (ref : RefModelParams n' d)
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))} {t : ℤ}
    (hβ0_1 : beta0Coord hd (θHat (t + 1)) ≠ 0)
    (hβ0_2 : beta0Coord hd (θHat (t + 2)) ≠ 0)
    (hplant : ∀ k < d + 2, SatisfiesPlant d θ y u w (t + d + 2 - k))
    (href1 : SatisfiesRefModel ref yStar r (t + d + 1))
    (href2 : SatisfiesRefModel ref yStar r (t + d + 2))
    (hctrl1 : u (t + 1) = mracControlLaw hd ref y u r (θHat (t + 1)) (t + 1))
    (hctrl2 : u (t + 2) = mracControlLaw hd ref y u r (θHat (t + 2)) (t + 2)) :
    augRegressorVec n m d n' y yStar u (t + 1) =
      matMulVec (crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
          (augRegressorVec n m d n' y yStar u t) +
        weightedOutput ref yStar (t + d + 1) •
          crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
        w (t + 1) • crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
        weightedOutput ref yStar (t + d + 2) • crudeMatB7 hd θ ref (θHat (t + 2)) +
        w (t + 2) • crudeMatB8 hd θ ref (θHat (t + 2)) +
        filteredDisturbance θ ref w (t + 2) •
          stdBasisVec (augDim n m d n')
            ⟨n + m + d, by
              have hpos : 0 < n' * (d + 1) := by positivity
              have hdim := augDim_eq n m d n'
              omega⟩ := by
  have hdim := augDim_eq n m d n'
  have hplant_t1 : SatisfiesPlant d θ y u w (t + 1) := by
    have hp := hplant (d + 1) (by omega)
    have harg : t + (d : ℤ) + 2 - ((d + 1 : ℕ) : ℤ) = t + 1 := by push_cast; ring
    rwa [harg] at hp
  have hplant_t2 : SatisfiesPlant d θ y u w (t + 2) := by
    have hp := hplant d (by omega)
    have harg : t + (d : ℤ) + 2 - (d : ℤ) = t + 2 := by ring
    rwa [harg] at hp
  have hinter :=
    augRegressorVec_add_one_crude_intermediate hd hn' ref hβ0_1 hplant_t1 href1 hctrl1
  have herr2 :
      auxTrackingError ref y yStar (t + d + 2) =
        -⟪regressorVec n m d y u (t + 2), paramError θ ref θHat (t + 2)⟫ +
          filteredDisturbance θ ref w (t + 2) := by
    have harg : t + (d : ℤ) + 2 - (d : ℤ) = t + 2 := by ring
    have he := auxTrackingError_eq_neg_inner_paramError_add θ ref hd hn'n
      (fun k hk ↦ hplant k (by omega)) href2
      (by rwa [harg]) (by rwa [harg])
    rwa [harg] at he
  have hphi1 :
      regressorVec n m d y u (t + 1) =
        matMulVec (crudeMatA1 hd θ (θHat (t + 1))) (regressorVec n m d y u t) +
          weightedOutput ref yStar (t + d + 1) • crudeMatB1 hd (θHat (t + 1)) +
          w (t + 1) • crudeMatB2 hd θ (θHat (t + 1)) :=
    regressorVec_add_one_crude hd ref hβ0_1 hplant_t1 href1 hctrl1
  have hphi2 :
      regressorVec n m d y u (t + 2) =
        matMulVec (crudeMatA1 hd θ (θHat (t + 2))) (regressorVec n m d y u (t + 1)) +
          weightedOutput ref yStar (t + d + 2) • crudeMatB1 hd (θHat (t + 2)) +
          w (t + 2) • crudeMatB2 hd θ (θHat (t + 2)) := by
    have h1 : t + 1 + 1 = t + 2 := by ring
    have h2 : t + 1 + (d : ℤ) + 1 = t + (d : ℤ) + 2 := by ring
    have hstep := regressorVec_add_one_crude hd ref (θHatNext := θHat (t + 2)) (t := t + 1)
      hβ0_2 (by rw [h1]; exact hplant_t2)
      (by rw [h2]; exact href2) (by rw [h1]; exact hctrl2)
    rwa [h1, h2] at hstep
  have hphi2_expand :
      regressorVec n m d y u (t + 2) =
        matMulVec (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1)))
            (regressorVec n m d y u t) +
          weightedOutput ref yStar (t + d + 1) •
            matMulVec (crudeMatA1 hd θ (θHat (t + 2))) (crudeMatB1 hd (θHat (t + 1))) +
          w (t + 1) •
            matMulVec (crudeMatA1 hd θ (θHat (t + 2))) (crudeMatB2 hd θ (θHat (t + 1))) +
          weightedOutput ref yStar (t + d + 2) • crudeMatB1 hd (θHat (t + 2)) +
          w (t + 2) • crudeMatB2 hd θ (θHat (t + 2)) := by
    rw [hphi2, hphi1, matMulVec_add, matMulVec_add, matMulVec_smul, matMulVec_smul,
      ← matMulVec_mul]
  set eTop : EuclideanSpace ℝ (Fin (augDim n m d n')) :=
    stdBasisVec (augDim n m d n')
      ⟨n + m + d, by
        have hpos : 0 < n' * (d + 1) := by positivity
        omega⟩
  set θTilde2 : EuclideanSpace ℝ (Fin (n + m + d)) := θHat (t + 2) - predictorParam θ ref
  have hparam2 : paramError θ ref θHat (t + 2) = θTilde2 := rfl
  have hmat_diff :
      matMulVec (crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
          (augRegressorVec n m d n' y yStar u t) =
        matMulVec (crudeDiagA1Lifted hd θ ref (θHat (t + 1)))
            (augRegressorVec n m d n' y yStar u t) +
          (-⟪matMulVec (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1)))
              (regressorVec n m d y u t), θTilde2⟫) • eTop := by
    ext idx
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      matMulVec_ofLp, Matrix.mulVec, dotProduct, eTop, stdBasisVec_apply, Fin.ext_iff]
    by_cases hi : idx.1 = n + m + d
    · simp only [hi, ↓reduceIte, mul_one]
      rw [sum_fin_augDim, sum_fin_augDim]
      simp only [augRegressorVec_apply_left, augRegressorVec_apply_right, crudeMatA2_apply, hi,
        ↓reduceIte]
      have hleft_eq :
          ∑ j : Fin (n + m + d),
            (crudeDiagA1Lifted hd θ ref (θHat (t + 1)) idx ⟨j.1, by omega⟩ +
              if hj : j.1 < n + m + d then
                -(∑ k : Fin (n + m + d),
                  (θHat (t + 2) - predictorParam θ ref).ofLp k *
                    (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1))) k
                      ⟨j.1, hj⟩)
              else 0) * (regressorVec n m d y u t).ofLp j =
            (∑ j : Fin (n + m + d),
              crudeDiagA1Lifted hd θ ref (θHat (t + 1)) idx ⟨j.1, by omega⟩ *
                (regressorVec n m d y u t).ofLp j) +
              -(∑ j : Fin (n + m + d),
                (∑ k : Fin (n + m + d),
                  θTilde2.ofLp k *
                    (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1))) k j) *
                  (regressorVec n m d y u t).ofLp j) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [j.2, ↓reduceDIte, θTilde2]
        ring
      have hright_eq :
          ∑ q : Fin (n' * (d + 1)),
            (crudeDiagA1Lifted hd θ ref (θHat (t + 1)) idx ⟨n + m + d + q.1, by omega⟩ +
              if h : n + m + d + q.1 < n + m + d then
                -(∑ k : Fin (n + m + d),
                  (θHat (t + 2) - predictorParam θ ref).ofLp k *
                    (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1))) k
                      ⟨n + m + d + q.1, h⟩)
              else 0) *
              (liftedErrorStateVec n' d y yStar t).ofLp q =
            ∑ q : Fin (n' * (d + 1)),
              crudeDiagA1Lifted hd θ ref (θHat (t + 1)) idx ⟨n + m + d + q.1, by omega⟩ *
                (liftedErrorStateVec n' d y yStar t).ofLp q := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hnot : ¬(n + m + d + q.1 < n + m + d) := by omega
        simp only [hnot, ↓reduceDIte, add_zero]
      have hinner_swap :
          ⟪matMulVec (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1)))
              (regressorVec n m d y u t), θTilde2⟫ =
            ∑ j : Fin (n + m + d),
              (∑ k : Fin (n + m + d),
                θTilde2.ofLp k *
                  (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1))) k j) *
                (regressorVec n m d y u t).ofLp j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [dotProduct, star_trivial, matMulVec_ofLp, Matrix.mulVec]
        calc
          ∑ k : Fin (n + m + d),
              θTilde2.ofLp k *
                ∑ j : Fin (n + m + d),
                  (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1))) k j *
                    (regressorVec n m d y u t).ofLp j
            = ∑ k : Fin (n + m + d), ∑ j : Fin (n + m + d),
                θTilde2.ofLp k *
                  ((crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1))) k j *
                    (regressorVec n m d y u t).ofLp j) := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
          _ = ∑ j : Fin (n + m + d), ∑ k : Fin (n + m + d),
                θTilde2.ofLp k *
                  ((crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1))) k j *
                    (regressorVec n m d y u t).ofLp j) := Finset.sum_comm
          _ = ∑ j : Fin (n + m + d),
                (∑ k : Fin (n + m + d),
                  θTilde2.ofLp k *
                    (crudeMatA1 hd θ (θHat (t + 2)) * crudeMatA1 hd θ (θHat (t + 1))) k j) *
                  (regressorVec n m d y u t).ofLp j := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hleft_eq, hright_eq, hinner_swap]
      ring
    · simp only [crudeMatA2_apply, hi, ↓reduceIte, add_zero, mul_zero]
  rw [hinter, herr2, hparam2, hphi2_expand, hmat_diff, crudeMatB5_eq hd hn', crudeMatB6_eq hd hn',
    crudeMatB7_eq hd hn', crudeMatB8_eq hd hn']
  simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, add_smul, smul_sub,
    smul_smul, neg_smul]
  module

/-- Closed-loop specialization of `augRegressorVec_add_one_crude` for `SatisfiesClosedLoop` at
$t \ge t_0$. -/
theorem SatisfiesClosedLoop.augRegressorVec_add_one_crude {n m d n' : ℕ}
    {hd : 1 ≤ d} {θ : PlantParams n m} {ref : RefModelParams n' d}
    {S_αβ S : Set (EuclideanSpace ℝ (Fin (n + m + d)))} {δ : WithTop ℝ}
    {t₀ : ℤ} {θ₀ : EuclideanSpace ℝ (Fin (n + m + d))}
    {y yStar u r w : ℤ → ℝ} {θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))}
    (hcl : SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat)
    (hn' : 1 ≤ n') (hn'n : n' ≤ n)
    (hS : IsAdmissiblePredictorSet hd S_αβ S) (hθ₀ : θ₀ ∈ S)
    {t : ℤ} (ht : t₀ ≤ t) :
    augRegressorVec n m d n' y yStar u (t + 1) =
      matMulVec (crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2)))
          (augRegressorVec n m d n' y yStar u t) +
        weightedOutput ref yStar (t + d + 1) •
          crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
        w (t + 1) • crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2)) +
        weightedOutput ref yStar (t + d + 2) • crudeMatB7 hd θ ref (θHat (t + 2)) +
        w (t + 2) • crudeMatB8 hd θ ref (θHat (t + 2)) +
        filteredDisturbance θ ref w (t + 2) •
          stdBasisVec (augDim n m d n')
            ⟨n + m + d, by
              have hpos : 0 < n' * (d + 1) := by positivity
              have hdim := augDim_eq n m d n'
              omega⟩ := by
  rcases (isAdmissiblePredictorSet_iff hd S_αβ S).mp hS with ⟨hS_comp, hS_conv, _, hS_β0⟩
  have hSne : S.Nonempty := ⟨θ₀, hθ₀⟩
  have hmem1 : θHat (t + 1) ∈ S :=
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl.estimator (by omega)
  have hmem2 : θHat (t + 2) ∈ S :=
    thetaHat_mem_of_satisfiesEstimator hSne hS_comp.isClosed hS_conv hθ₀ hcl.estimator (by omega)
  exact Papers.arxiv_2109_10611.augRegressorVec_add_one_crude hd hn' hn'n ref
    (hS_β0 (θHat (t + 1)) hmem1)
    (hS_β0 (θHat (t + 2)) hmem2)
    (fun k hk ↦ hcl.plant (t + d + 2 - k) (by omega))
    (hcl.refModel (t + d + 1) (by omega))
    (hcl.refModel (t + d + 2) (by omega))
    (hcl.control (t + 1) (by omega))
    (hcl.control (t + 2) (by omega))

/-! ### Part 4: Proposition 2 -/

private lemma exists_upper_bound_on_isCompact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ C : ℝ, ∀ x ∈ K, f x ≤ C := by
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hf).bddAbove
  refine ⟨C, fun x hx ↦ hC ⟨x, hx, rfl⟩⟩

private lemma max8_bounds (C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ : ℝ) :
    let M := max 1 (max (max (max C₁ C₂) (max C₃ C₄)) (max (max C₅ C₆) (max C₇ C₈)))
    1 ≤ M ∧ C₁ ≤ M ∧ C₂ ≤ M ∧ C₃ ≤ M ∧ C₄ ≤ M ∧ C₅ ≤ M ∧ C₆ ≤ M ∧ C₇ ≤ M ∧ C₈ ≤ M := by
  dsimp only
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
      (le_max_right _ _)
  · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans
      (le_max_right _ _)
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
      (le_max_right _ _)
  · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans
      (le_max_right _ _)
  · exact ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  · exact ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  · exact ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)
  · exact ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
      (le_max_right _ _)

/-- **Proposition 2**: due to the compactness of $\mathcal{S}_{ab}$ and
$\mathcal{S}$ and the nonvanishing of $\hat{\beta}_0$ on $\mathcal{S}$, there exists a uniform
constant $c_1 \ge 1$ bounding $\|A_1(t)\|, \|A_2(t)\|, \|B_1(t)\|, \|B_2(t)\|, \|B_5(t)\|,
\|B_6(t)\|, \|B_7(t)\|, \|B_8(t)\| \le c_1$ for all $t \ge t_0$ along every closed-loop
trajectory. -/
theorem exists_crudeModel_norm_bound {n m d n' : ℕ} (hd : 1 ≤ d)
    {S_ab : Set (PlantParams n m)} (hSab : IsAdmissiblePlantSet S_ab)
    (ref : RefModelParams n' d)
    {S : Set (EuclideanSpace ℝ (Fin (n + m + d)))}
    (hS : IsAdmissiblePredictorSet hd (predictorParamSet S_ab ref) S) :
    ∃ c₁ : ℝ, 1 ≤ c₁ ∧
      ∀ (t₀ : ℤ) (x₀ : EuclideanSpace ℝ (Fin ((n + d - 1) + (m + 2 * d - 1))))
        (θ₀ : EuclideanSpace ℝ (Fin (n + m + d))) (θ : PlantParams n m)
        (r w : ℤ → ℝ) (δ : WithTop ℝ)
        (y yStar u : ℤ → ℝ) (θHat : ℤ → EuclideanSpace ℝ (Fin (n + m + d))),
        θ₀ ∈ S → θ ∈ S_ab → IsBoundedSeq r → IsBoundedSeq w →
        IsValidDeadzone δ →
        initConditionVec n m d y u t₀ = x₀ →
        SatisfiesClosedLoop hd θ ref S δ t₀ θ₀ y yStar u r w θHat →
        ∀ t : ℤ, t₀ ≤ t →
          matOpNorm (crudeMatA1 hd θ (θHat (t + 1))) ≤ c₁ ∧
            matOpNorm (crudeMatA2 hd θ ref (θHat (t + 1)) (θHat (t + 2))) ≤ c₁ ∧
            ‖crudeMatB1 hd (θHat (t + 1))‖ ≤ c₁ ∧
            ‖crudeMatB2 hd θ (θHat (t + 1))‖ ≤ c₁ ∧
            ‖crudeMatB5 hd θ ref (θHat (t + 1)) (θHat (t + 2))‖ ≤ c₁ ∧
            ‖crudeMatB6 hd θ ref (θHat (t + 1)) (θHat (t + 2))‖ ≤ c₁ ∧
            ‖crudeMatB7 hd θ ref (θHat (t + 2))‖ ≤ c₁ ∧
            ‖crudeMatB8 hd θ ref (θHat (t + 2))‖ ≤ c₁ := by
  have hSab_comp : IsCompact S_ab := hSab.1
  rcases (isAdmissiblePredictorSet_iff hd (predictorParamSet S_ab ref) S).mp hS with
    ⟨hS_comp, hS_conv, _, hS_β0⟩
  let K : Set (PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d))) :=
    S_ab ×ˢ (S ×ˢ S)
  have hK_comp : IsCompact K := hSab_comp.prod (hS_comp.prod hS_comp)
  have hK_sub : K ⊆ {p | beta0Coord hd p.2.1 ≠ 0 ∧ beta0Coord hd p.2.2 ≠ 0} := by
    rintro ⟨θ, θ₁, θ₂⟩ ⟨_, h₁, h₂⟩
    exact ⟨hS_β0 θ₁ h₁, hS_β0 θ₂ h₂⟩
  have hK_sub1 : K ⊆ {p | beta0Coord hd p.2.1 ≠ 0} := fun p hp ↦ (hK_sub hp).1
  have hK_sub2 : K ⊆ {p | beta0Coord hd p.2.2 ≠ 0} := fun p hp ↦ (hK_sub hp).2
  have hproj1 : Continuous (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d)) ↦ (p.1, p.2.1)) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hproj2 : Continuous (fun p : PlantParams n m × EuclideanSpace ℝ (Fin (n + m + d)) ×
      EuclideanSpace ℝ (Fin (n + m + d)) ↦ (p.1, p.2.2)) :=
    continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  obtain ⟨C₁, hC₁⟩ := exists_upper_bound_on_isCompact hK_comp
    (continuous_matOpNorm.comp_continuousOn
      ((continuousOn_crudeMatA1 hd).comp hproj1.continuousOn hK_sub1))
  obtain ⟨C₂, hC₂⟩ := exists_upper_bound_on_isCompact hK_comp
    (continuous_matOpNorm.comp_continuousOn ((continuousOn_crudeMatA2 hd ref).mono hK_sub))
  obtain ⟨C₃, hC₃⟩ := exists_upper_bound_on_isCompact hK_comp (continuous_norm.comp_continuousOn
    ((continuousOn_crudeMatB1 hd).comp (continuous_fst.comp continuous_snd).continuousOn hK_sub1))
  obtain ⟨C₄, hC₄⟩ := exists_upper_bound_on_isCompact hK_comp (continuous_norm.comp_continuousOn
    ((continuousOn_crudeMatB2 hd).comp hproj1.continuousOn hK_sub1))
  obtain ⟨C₅, hC₅⟩ := exists_upper_bound_on_isCompact hK_comp
    (continuous_norm.comp_continuousOn ((continuousOn_crudeMatB5 hd ref).mono hK_sub))
  obtain ⟨C₆, hC₆⟩ := exists_upper_bound_on_isCompact hK_comp
    (continuous_norm.comp_continuousOn ((continuousOn_crudeMatB6 hd ref).mono hK_sub))
  obtain ⟨C₇, hC₇⟩ := exists_upper_bound_on_isCompact hK_comp (continuous_norm.comp_continuousOn
    ((continuousOn_crudeMatB7 hd ref).comp hproj2.continuousOn hK_sub2))
  obtain ⟨C₈, hC₈⟩ := exists_upper_bound_on_isCompact hK_comp (continuous_norm.comp_continuousOn
    ((continuousOn_crudeMatB8 hd ref).comp hproj2.continuousOn hK_sub2))
  obtain ⟨hc1, h1, h2, h3, h4, h5, h6, h7, h8⟩ := max8_bounds C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈
  refine ⟨_, hc1, fun t₀ x₀ θ₀ θ r w δ y yStar u θHat hθ₀ hθ _ _ _ _ hcl t ht ↦ ?_⟩
  have hmem : ∀ k : ℤ, t₀ ≤ k → θHat k ∈ S := fun k hk ↦
    thetaHat_mem_of_satisfiesEstimator ⟨θ₀, hθ₀⟩ hS_comp.isClosed hS_conv hθ₀ hcl.estimator hk
  have hp_mem : (θ, θHat (t + 1), θHat (t + 2)) ∈ K :=
    ⟨hθ, hmem (t + 1) (by omega), hmem (t + 2) (by omega)⟩
  exact ⟨(hC₁ _ hp_mem).trans h1, (hC₂ _ hp_mem).trans h2, (hC₃ _ hp_mem).trans h3,
    (hC₄ _ hp_mem).trans h4, (hC₅ _ hp_mem).trans h5, (hC₆ _ hp_mem).trans h6,
    (hC₇ _ hp_mem).trans h7, (hC₈ _ hp_mem).trans h8⟩

end Papers.arxiv_2109_10611
