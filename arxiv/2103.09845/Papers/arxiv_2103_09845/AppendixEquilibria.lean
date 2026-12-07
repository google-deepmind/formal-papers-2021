module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarper Aydın, Sina Arefizadeh, Ceyhun
   Eksin, "Decentralized Fictitious Play in Near-Potential Games with Time-Varying Communication
   Networks", arXiv:2103.09845v1, https://arxiv.org/abs/2103.09845v1. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09845.Defs

/-!
# Lipschitz Perturbation and Upper Semicontinuity of Approximate Equilibria

Formalizes the Lipschitz continuity of multilinear payoffs, potential extensions, and the
deviation functional $\psi$, together with Appendix Lemma 3, Definition 5, Lemma 4, and Lemma 5
from Sarper Aydın, Sina Arefizadeh, and Ceyhun Eksin, *Decentralized Fictitious Play in
Near-Potential Games with Time-Varying Communication Networks* (`arXiv:2103.09845v1`, Appendix).

## Main declarations

- `abs_mixedPayoff_sub_le`, `abs_mixedPotential_sub_le`, `abs_maxDeviationNeg_sub_le`: global
  Lipschitz bounds on expected utilities, mixed potentials, and $\psi(\sigma)$ in `profileDist`.
- `approxNash_perturb_of_le_div`, `approxNash_perturb`: Lemma 3, showing
  $\sigma' \in \Delta_\alpha$ and $\mathrm{profileDist}(\sigma', \sigma'') \le \xi$ imply
  $\sigma'' \in \Delta_{\alpha + \beta}$.
- `IsUpperSemicontinuousCorr`: Definition 5, upper semicontinuity of
  set-valued correspondences via open neighborhoods or compact range with closed graph.
- `isUpperSemicontinuousCorr_approxNashSet`, `upperHemicontinuous_approxNashSet`: Lemma 4,
  upper semicontinuity of $\alpha \mapsto \Delta_\alpha$.
- `exists_rat_potentialLevelSet_subset_openNeighborhood`: Lemma 5,
  inclusion $C_{N\delta + 1/q} \subseteq S_\xi$ for sufficiently large $q \in \mathbb{N}^+$.

## Source correspondence

- Lemma 3, eq. (27) (`appendix.tex:11-20`): `abs_maxDeviationNeg_sub_le`,
  `approxNash_perturb_of_le_div`, `approxNash_perturb`.
- Definition 5 (`appendix.tex:25-31`): `IsUpperSemicontinuousCorr`.
- Lemma 4, eq. (28) (`appendix.tex:33-48`):
  `isUpperSemicontinuousCorr_approxNashSet`, `upperHemicontinuous_approxNashSet`.
- Lemma 5, eq. (29), eq. (30) (`appendix.tex:50-65`):
  `exists_rat_potentialLevelSet_subset_openNeighborhood`.

## Formalization notes

- Lemma 3 (`appendix.tex:12`) states $\beta \ge 0$ together with
  $\xi > 0$, which is false at $\beta = 0$ (the proof at `appendix.tex:19` uses
  $\xi \le \beta / L_\psi$, requiring $\beta > 0$). Here `approxNash_perturb` takes
  `hβ : 0 < β` and `ErrataExamples.lean` formalizes the $\beta = 0$ counterexample.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_09845

section LipschitzBounds

private theorem simplex_weight_le_one {X : Type*} [Finite X]
    (s : Convexity.StdSimplex ℝ X) (x : X) :
    s.weights x ≤ 1 := by
  have := Fintype.ofFinite X
  calc
    s.weights x ≤ ∑ b : X, s.weights b :=
      Finset.single_le_sum (fun b _ ↦ s.nonneg b) (Finset.mem_univ x)
    _ = 1 := by simp

private theorem simplex_prod_le_one {ι : Type*} {A : ι → Type*} [∀ i, Finite (A i)]
    (s : Finset ι) (σ : MixedProfile ι A) (a : ∀ j, A j) :
    ∏ j ∈ s, (σ j).weights (a j) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (mul_le_mul_of_nonneg_right (simplex_weight_le_one (σ j) (a j))
      (Finset.prod_nonneg fun k _ ↦ (σ k).nonneg (a k))).trans (by simpa using ih)

private theorem abs_prod_weights_sub_le {ι : Type*} {A : ι → Type*} [∀ i, Finite (A i)]
    (s : Finset ι) (σ₁ σ₂ : MixedProfile ι A) (a : ∀ j, A j) :
    |∏ j ∈ s, (σ₁ j).weights (a j) - ∏ j ∈ s, (σ₂ j).weights (a j)| ≤
      ∑ j ∈ s, |(σ₁ j).weights (a j) - (σ₂ j).weights (a j)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hdecomp :
        (σ₁ j).weights (a j) * ∏ k ∈ s, (σ₁ k).weights (a k) -
          (σ₂ j).weights (a j) * ∏ k ∈ s, (σ₂ k).weights (a k) =
        ((σ₁ j).weights (a j) - (σ₂ j).weights (a j)) * ∏ k ∈ s, (σ₁ k).weights (a k) +
          (σ₂ j).weights (a j) *
            (∏ k ∈ s, (σ₁ k).weights (a k) - ∏ k ∈ s, (σ₂ k).weights (a k)) := by ring
    rw [hdecomp]
    have hp1 : 0 ≤ ∏ k ∈ s, (σ₁ k).weights (a k) :=
      Finset.prod_nonneg fun k _ ↦ (σ₁ k).nonneg (a k)
    calc
      |((σ₁ j).weights (a j) - (σ₂ j).weights (a j)) * ∏ k ∈ s, (σ₁ k).weights (a k) +
          (σ₂ j).weights (a j) *
            (∏ k ∈ s, (σ₁ k).weights (a k) - ∏ k ∈ s, (σ₂ k).weights (a k))|
        ≤ |((σ₁ j).weights (a j) - (σ₂ j).weights (a j)) * ∏ k ∈ s, (σ₁ k).weights (a k)| +
            |(σ₂ j).weights (a j) *
              (∏ k ∈ s, (σ₁ k).weights (a k) - ∏ k ∈ s, (σ₂ k).weights (a k))| :=
          abs_add_le _ _
      _ = |(σ₁ j).weights (a j) - (σ₂ j).weights (a j)| *
            (∏ k ∈ s, (σ₁ k).weights (a k)) +
          (σ₂ j).weights (a j) *
            |∏ k ∈ s, (σ₁ k).weights (a k) - ∏ k ∈ s, (σ₂ k).weights (a k)| := by
          rw [abs_mul, abs_of_nonneg hp1, abs_mul, abs_of_nonneg ((σ₂ j).nonneg (a j))]
      _ ≤ |(σ₁ j).weights (a j) - (σ₂ j).weights (a j)| * 1 +
            1 * ∑ k ∈ s, |(σ₁ k).weights (a k) - (σ₂ k).weights (a k)| := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_left (simplex_prod_le_one s σ₁ a) (abs_nonneg _)
          · exact (mul_le_mul_of_nonneg_left ih ((σ₂ j).nonneg (a j))).trans
              (mul_le_mul_of_nonneg_right (simplex_weight_le_one (σ₂ j) (a j))
                (Finset.sum_nonneg fun k _ ↦ abs_nonneg _))
      _ = |(σ₁ j).weights (a j) - (σ₂ j).weights (a j)| +
            ∑ k ∈ s, |(σ₁ k).weights (a k) - (σ₂ k).weights (a k)| := by ring

private theorem abs_prod_univ_sub_le_profileDist {ι : Type*} [Fintype ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (σ₁ σ₂ : MixedProfile ι A) (a : ∀ j, A j) :
    |∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)| ≤
      profileDist σ₁ σ₂ := by
  refine (abs_prod_weights_sub_le Finset.univ σ₁ σ₂ a).trans ?_
  rw [profileDist_def]
  exact Finset.sum_le_sum fun j _ ↦ abs_weights_sub_le_stratDist (σ₁ j) (σ₂ j) (a j)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Global Lipschitz bound on expected utility `GameTheory.mixedPayoff u i` with respect to
`profileDist`. -/
theorem abs_mixedPayoff_sub_le (u : ι → (∀ j, A j) → ℝ) (i : ι)
    (σ₁ σ₂ : MixedProfile ι A) :
    |GameTheory.mixedPayoff u i σ₁ - GameTheory.mixedPayoff u i σ₂| ≤
      (∑ a : ∀ j, A j, |u i a|) * profileDist σ₁ σ₂ := by
  classical
  have hdiff :
      GameTheory.mixedPayoff u i σ₁ - GameTheory.mixedPayoff u i σ₂ =
        ∑ a : ∀ j, A j,
          (∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)) * u i a := by
    simp only [GameTheory.mixedPayoff_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff]
  calc
    |∑ a : ∀ j, A j,
        (∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)) * u i a|
      ≤ ∑ a : ∀ j, A j,
          |(∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)) * u i a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : ∀ j, A j,
          |∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)| * |u i a| := by
        refine Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
    _ ≤ ∑ a : ∀ j, A j, profileDist σ₁ σ₂ * |u i a| :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right (abs_prod_univ_sub_le_profileDist σ₁ σ₂ a) (abs_nonneg _)
    _ = (∑ a : ∀ j, A j, |u i a|) * profileDist σ₁ σ₂ := by
        rw [← Finset.mul_sum, mul_comm]

/-- Global Lipschitz bound on `GameTheory.mixedPotential Φ` with respect to `profileDist`. -/
theorem abs_mixedPotential_sub_le (Φ : (∀ j, A j) → ℝ)
    (σ₁ σ₂ : MixedProfile ι A) :
    |GameTheory.mixedPotential Φ σ₁ - GameTheory.mixedPotential Φ σ₂| ≤
      (∑ a : ∀ j, A j, |Φ a|) * profileDist σ₁ σ₂ := by
  have hdiff :
      GameTheory.mixedPotential Φ σ₁ - GameTheory.mixedPotential Φ σ₂ =
        ∑ a : ∀ j, A j,
          (∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)) * Φ a := by
    simp only [GameTheory.mixedPotential_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff]
  calc
    |∑ a : ∀ j, A j,
        (∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)) * Φ a|
      ≤ ∑ a : ∀ j, A j,
          |(∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)) * Φ a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : ∀ j, A j,
          |∏ j : ι, (σ₁ j).weights (a j) - ∏ j : ι, (σ₂ j).weights (a j)| * |Φ a| := by
        refine Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
    _ ≤ ∑ a : ∀ j, A j, profileDist σ₁ σ₂ * |Φ a| :=
        Finset.sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_right (abs_prod_univ_sub_le_profileDist σ₁ σ₂ a) (abs_nonneg _)
    _ = (∑ a : ∀ j, A j, |Φ a|) * profileDist σ₁ σ₂ := by
        rw [← Finset.mul_sum, mul_comm]

private theorem profileDist_update_same_le
    (σ₁ σ₂ : MixedProfile ι A) (i : ι) (s : Convexity.StdSimplex ℝ (A i)) :
    profileDist (Function.update σ₁ i s) (Function.update σ₂ i s) ≤ profileDist σ₁ σ₂ := by
  simp only [profileDist_def]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp [stratDist_nonneg]
  · simp [Function.update_of_ne hji]

/-- Global Lipschitz bound on `maxDeviationNeg u` (eq. (27)) with respect to
`profileDist`. -/
theorem abs_maxDeviationNeg_sub_le (u : ι → (∀ j, A j) → ℝ)
    (σ₁ σ₂ : MixedProfile ι A) :
    |maxDeviationNeg u σ₁ - maxDeviationNeg u σ₂| ≤
      (2 * ∑ a : ∀ j, A j, ∑ i : ι, |u i a|) * profileDist σ₁ σ₂ := by
  classical
  by_cases hne : Nonempty (Σ i : ι, A i)
  · let M : ℝ := ∑ a : ∀ j, A j, ∑ i : ι, |u i a|
    have hM_player : ∀ i : ι, ∑ a : ∀ j, A j, |u i a| ≤ M := by
      intro i
      refine Finset.sum_le_sum fun a _ ↦ ?_
      exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k a)) (Finset.mem_univ i)
    let g : MixedProfile ι A → (Σ i : ι, A i) → ℝ := fun σ p ↦
      GameTheory.mixedPayoff u p.1 (Function.update σ p.1 (.single p.2)) -
        GameTheory.mixedPayoff u p.1 σ
    have hg_lip : ∀ p : Σ i : ι, A i, |g σ₁ p - g σ₂ p| ≤ (2 * M) * profileDist σ₁ σ₂ := by
      intro p
      have h1 :
          |GameTheory.mixedPayoff u p.1 (Function.update σ₁ p.1 (.single p.2)) -
              GameTheory.mixedPayoff u p.1 (Function.update σ₂ p.1 (.single p.2))| ≤
            M * profileDist σ₁ σ₂ := by
        calc
          |GameTheory.mixedPayoff u p.1 (Function.update σ₁ p.1 (.single p.2)) -
              GameTheory.mixedPayoff u p.1 (Function.update σ₂ p.1 (.single p.2))|
            ≤ (∑ a : ∀ j, A j, |u p.1 a|) *
                profileDist (Function.update σ₁ p.1 (.single p.2))
                  (Function.update σ₂ p.1 (.single p.2)) :=
              abs_mixedPayoff_sub_le u p.1 _ _
          _ ≤ M * profileDist σ₁ σ₂ :=
              mul_le_mul (hM_player p.1) (profileDist_update_same_le σ₁ σ₂ p.1 _)
                (profileDist_nonneg _ _) (Finset.sum_nonneg fun a _ ↦
                  Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i a))
      have h2 :
          |GameTheory.mixedPayoff u p.1 σ₁ - GameTheory.mixedPayoff u p.1 σ₂| ≤
            M * profileDist σ₁ σ₂ :=
        (abs_mixedPayoff_sub_le u p.1 σ₁ σ₂).trans
          (mul_le_mul_of_nonneg_right (hM_player p.1) (profileDist_nonneg σ₁ σ₂))
      have hrearr :
          g σ₁ p - g σ₂ p =
            (GameTheory.mixedPayoff u p.1 (Function.update σ₁ p.1 (.single p.2)) -
              GameTheory.mixedPayoff u p.1 (Function.update σ₂ p.1 (.single p.2))) -
            (GameTheory.mixedPayoff u p.1 σ₁ - GameTheory.mixedPayoff u p.1 σ₂) := by
        dsimp [g]; ring
      rw [hrearr]
      calc
        |(GameTheory.mixedPayoff u p.1 (Function.update σ₁ p.1 (.single p.2)) -
            GameTheory.mixedPayoff u p.1 (Function.update σ₂ p.1 (.single p.2))) -
          (GameTheory.mixedPayoff u p.1 σ₁ - GameTheory.mixedPayoff u p.1 σ₂)|
          ≤ |GameTheory.mixedPayoff u p.1 (Function.update σ₁ p.1 (.single p.2)) -
              GameTheory.mixedPayoff u p.1 (Function.update σ₂ p.1 (.single p.2))| +
            |GameTheory.mixedPayoff u p.1 σ₁ - GameTheory.mixedPayoff u p.1 σ₂| :=
          abs_sub _ _
        _ ≤ M * profileDist σ₁ σ₂ + M * profileDist σ₁ σ₂ := add_le_add h1 h2
        _ = (2 * M) * profileDist σ₁ σ₂ := by ring
    have hsup1 :
        Finset.univ.sup' Finset.univ_nonempty (g σ₁) ≤
          Finset.univ.sup' Finset.univ_nonempty (g σ₂) + (2 * M) * profileDist σ₁ σ₂ := by
      rw [Finset.sup'_le_iff]
      intro p _
      have hp : g σ₁ p ≤ g σ₂ p + (2 * M) * profileDist σ₁ σ₂ :=
        sub_le_iff_le_add'.mp ((le_abs_self _).trans (hg_lip p))
      exact hp.trans (add_le_add_left (Finset.le_sup' (g σ₂) (Finset.mem_univ p)) _)
    have hsup2 :
        Finset.univ.sup' Finset.univ_nonempty (g σ₂) ≤
          Finset.univ.sup' Finset.univ_nonempty (g σ₁) + (2 * M) * profileDist σ₁ σ₂ := by
      rw [Finset.sup'_le_iff]
      intro p _
      have hp : g σ₂ p ≤ g σ₁ p + (2 * M) * profileDist σ₁ σ₂ := by
        have hsym := hg_lip p
        rw [abs_sub_comm] at hsym
        exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hsym)
      exact hp.trans (add_le_add_left (Finset.le_sup' (g σ₁) (Finset.mem_univ p)) _)
    have hpsi1 : maxDeviationNeg u σ₁ = -Finset.univ.sup' Finset.univ_nonempty (g σ₁) := by
      simp [maxDeviationNeg_def, GameTheory.regretDeviationFunction_def, hne, g]
    have hpsi2 : maxDeviationNeg u σ₂ = -Finset.univ.sup' Finset.univ_nonempty (g σ₂) := by
      simp [maxDeviationNeg_def, GameTheory.regretDeviationFunction_def, hne, g]
    rw [hpsi1, hpsi2, abs_le]
    constructor <;> linarith
  · have hpsi1 : maxDeviationNeg u σ₁ = 0 := by
      simp [maxDeviationNeg_def, GameTheory.regretDeviationFunction_def, hne]
    have hpsi2 : maxDeviationNeg u σ₂ = 0 := by
      simp [maxDeviationNeg_def, GameTheory.regretDeviationFunction_def, hne]
    rw [hpsi1, hpsi2, sub_self, abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i a)))
      (profileDist_nonneg σ₁ σ₂)

end LipschitzBounds

section AppendixLemmas

private lemma compactSpace_mixedProfile {ι : Type*} [Finite ι]
    {A : ι → Type*} [∀ i, Finite (A i)] :
    CompactSpace (MixedProfile ι A) := by
  have := Fintype.ofFinite ι
  have := fun i ↦ Fintype.ofFinite (A i)
  classical
  refine isCompact_univ_iff.mp ?_
  have huniv :
      (Set.univ : Set (MixedProfile ι A)) =
        approxNashSet (fun (_ : ι) (_ : ∀ j, A j) ↦ (0 : ℝ)) 0 := by
    ext σ
    simp [mem_approxNashSet_iff, GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure,
      GameTheory.mixedPayoff_apply]
  rw [huniv]
  exact isCompact_approxNashSet _ 0

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Quantitative Lipschitz perturbation bound for approximate Nash equilibria
(`appendix.tex:11-20`): with $L_\psi = 2 \sum_{a, i} |u_i(a)| + 1 > 0$,
$\mathrm{profileDist}(\sigma', \sigma'') \le \beta / L_\psi$ and $\sigma' \in \Delta_\alpha$
imply $\sigma'' \in \Delta_{\alpha + \beta}$. -/
theorem approxNash_perturb_of_le_div (u : ι → (∀ j, A j) → ℝ)
    {α β : ℝ} {σ' σ'' : MixedProfile ι A}
    (hdist : profileDist σ' σ'' ≤
      β / (2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) + 1))
    (hσ' : σ' ∈ approxNashSet u α) :
    σ'' ∈ approxNashSet u (α + β) := by
  by_cases hne : Nonempty (Σ i : ι, A i)
  · have hLpos : 0 < 2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) + 1 := by
      have : 0 ≤ ∑ a : ∀ j, A j, ∑ i : ι, |u i a| :=
        Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i a)
      linarith
    have h2M : 2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) ≤
        2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) + 1 := le_add_of_nonneg_right zero_le_one
    have hdiff : |maxDeviationNeg u σ' - maxDeviationNeg u σ''| ≤ β := by
      calc
        |maxDeviationNeg u σ' - maxDeviationNeg u σ''|
          ≤ (2 * ∑ a : ∀ j, A j, ∑ i : ι, |u i a|) * profileDist σ' σ'' :=
            abs_maxDeviationNeg_sub_le u σ' σ''
        _ ≤ (2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) + 1) * profileDist σ' σ'' :=
            mul_le_mul_of_nonneg_right h2M (profileDist_nonneg σ' σ'')
        _ ≤ (2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) + 1) *
              (β / (2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) + 1)) :=
            mul_le_mul_of_nonneg_left hdist hLpos.le
        _ = β := mul_div_cancel₀ β hLpos.ne'
    rw [mem_approxNashSet_iff_maxDeviationNeg_ge_neg] at hσ' ⊢
    have hlow : maxDeviationNeg u σ' - β ≤ maxDeviationNeg u σ'' := by
      linarith [(abs_le.mp hdiff).2]
    linarith
  · rw [mem_approxNashSet_iff, GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure]
    intro i b
    exact (hne ⟨i, b⟩).elim

/-- Lemma 3 (`appendix.tex:11-20`): for any $\alpha \in \mathbb{R}$ and
$\beta > 0$, there exists $\xi > 0$ such that $\mathrm{profileDist}(\sigma', \sigma'') \le \xi$
and $\sigma' \in \Delta_\alpha$ imply $\sigma'' \in \Delta_{\alpha + \beta}$. -/
theorem approxNash_perturb (u : ι → (∀ j, A j) → ℝ)
    {α β : ℝ} (hβ : 0 < β) :
    ∃ ξ > 0, ∀ σ' σ'' : MixedProfile ι A,
      profileDist σ' σ'' ≤ ξ →
      σ' ∈ approxNashSet u α →
      σ'' ∈ approxNashSet u (α + β) := by
  let L : ℝ := 2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) + 1
  have hLpos : 0 < L := by
    have : 0 ≤ ∑ a : ∀ j, A j, ∑ i : ι, |u i a| :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i a)
    dsimp [L]
    linarith
  refine ⟨β / L, div_pos hβ hLpos, fun σ' σ'' hdist hσ' ↦ ?_⟩
  exact approxNash_perturb_of_le_div u hdist hσ'

/-- Upper semicontinuous correspondence (Definition 5, `appendix.tex:25-31`):
a correspondence $h : X \Rightarrow Y$ between topological spaces satisfies either
(i) for every $\bar{x} \in X$ and open neighborhood $V \supseteq h(\bar{x})$, there is a
neighborhood $U$ of $\bar{x}$ with $h(x) \subseteq V$ and $h(x)$ compact for all $x \in U$, or
(ii) $Y$ is compact and the graph $\{(x, y) \in X \times Y \mid y \in h(x)\}$ is closed. -/
def IsUpperSemicontinuousCorr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X → Set Y) : Prop :=
  (∀ (x : X) (V : Set Y), IsOpen V → h x ⊆ V →
    ∃ U ∈ nhds x, ∀ x' ∈ U, h x' ⊆ V ∧ IsCompact (h x')) ∨
  (CompactSpace Y ∧ IsClosed {p : X × Y | p.2 ∈ h p.1})

/-- Definitional equality for `IsUpperSemicontinuousCorr`. -/
theorem isUpperSemicontinuousCorr_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X → Set Y) :
    IsUpperSemicontinuousCorr h =
      ((∀ (x : X) (V : Set Y), IsOpen V → h x ⊆ V →
        ∃ U ∈ nhds x, ∀ x' ∈ U, h x' ⊆ V ∧ IsCompact (h x')) ∨
      (CompactSpace Y ∧ IsClosed {p : X × Y | p.2 ∈ h p.1})) := by
  rfl

/-- Lemma 4 (`appendix.tex:33-48`): the $\alpha$-Nash equilibrium
correspondence $\alpha \mapsto \Delta_\alpha$ has compact range and closed graph, hence is upper
semicontinuous in the sense of Definition 5. -/
theorem isUpperSemicontinuousCorr_approxNashSet (u : ι → (∀ j, A j) → ℝ) :
    IsUpperSemicontinuousCorr (approxNashSet u) := by
  right
  refine ⟨compactSpace_mixedProfile, ?_⟩
  have hgraph :
      {p : ℝ × MixedProfile ι A | p.2 ∈ approxNashSet u p.1} =
      ⋂ (q : Σ i : ι, A i),
        {p : ℝ × MixedProfile ι A |
          GameTheory.mixedPayoff u q.1 (Function.update p.2 q.1 (.single q.2)) ≤
            GameTheory.mixedPayoff u q.1 p.2 + p.1} := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_approxNashSet_iff,
      GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure, Set.mem_iInter]
    exact ⟨fun h ⟨i, b⟩ ↦ h i b, fun h i b ↦ h ⟨i, b⟩⟩
  rw [hgraph]
  refine isClosed_iInter fun q ↦ isClosed_le ?_ ?_
  · refine (GameTheory.continuous_mixedPayoff u q.1).comp (continuous_pi fun j ↦ ?_)
    by_cases hjq : j = q.1
    · subst hjq; simpa using continuous_const
    · simp only [Function.update_of_ne hjq]
      fun_prop
  · exact ((GameTheory.continuous_mixedPayoff u q.1).comp continuous_snd).add continuous_fst

/-- Upper hemicontinuity (`UpperHemicontinuous`) of $\alpha \mapsto \Delta_\alpha$
(Lemma 4, `appendix.tex:33-48`). -/
theorem upperHemicontinuous_approxNashSet (u : ι → (∀ j, A j) → ℝ) :
    UpperHemicontinuous (approxNashSet u) := by
  have heq : approxNashSet u = fun ε ↦ {σ | GameTheory.IsEpsMixedNashEquilibrium u ε σ} := by
    ext ε σ
    exact mem_approxNashSet_iff
  rw [heq]
  exact GameTheory.upperHemicontinuous_setOf_isEpsMixedNashEquilibrium u

/-- Lemma 5 (`appendix.tex:50-65`): for any $\delta \ge 0$ and $\xi > 0$,
there exists a positive integer $q \ge 1$ such that
$C_{N\delta + 1/q} \subseteq S_\xi$. -/
theorem exists_rat_potentialLevelSet_subset_openNeighborhood [∀ i, Nonempty (A i)]
    (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ)
    {δ ξ : ℝ} (hδ : 0 ≤ δ) (hξ : 0 < ξ) :
    ∃ q : ℕ, 0 < q ∧
      potentialLevelSet u Φ δ (1 / (q : ℝ)) ⊆ openNeighborhood u Φ δ ξ := by
  let _ : CompactSpace (MixedProfile ι A) := compactSpace_mixedProfile
  let m₀ : ℝ :=
    sInf (GameTheory.mixedPotential Φ '' approxNashSet u ((Fintype.card ι : ℝ) * δ))
  have hstep1 :
      ∃ ζ > 0, ∀ σ : MixedProfile ι A,
        m₀ - ζ ≤ GameTheory.mixedPotential Φ σ → σ ∈ openNeighborhood u Φ δ ξ := by
    by_contra hno
    push Not at hno
    choose σseq hσ_pot hσ_not using fun n : ℕ ↦ hno (1 / ((n : ℝ) + 1)) (by positivity)
    obtain ⟨σ_star, _, hcl⟩ :=
      isCompact_univ.exists_clusterPt (f := Filter.map σseq Filter.atTop) (by simp)
    have hstar_mem : σ_star ∈ potentialLevelSet u Φ δ 0 := by
      rw [mem_potentialLevelSet_iff, add_zero]
      by_contra hlt
      push Not at hlt
      change GameTheory.mixedPotential Φ σ_star < m₀ at hlt
      let δ₀ : ℝ := (m₀ - GameTheory.mixedPotential Φ σ_star) / 2
      have hδ₀_eq : δ₀ = (m₀ - GameTheory.mixedPotential Φ σ_star) / 2 := rfl
      have hδ₀ : 0 < δ₀ := by linarith
      have hopen_pot : IsOpen {σ : MixedProfile ι A | GameTheory.mixedPotential Φ σ < m₀ - δ₀} :=
        isOpen_lt (GameTheory.continuous_mixedPotential Φ) continuous_const
      have hmem_nhds : {σ : MixedProfile ι A | GameTheory.mixedPotential Φ σ < m₀ - δ₀} ∈
          nhds σ_star :=
        hopen_pot.mem_nhds (by change GameTheory.mixedPotential Φ σ_star < m₀ - δ₀; linarith)
      obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / δ₀)
      have hfreq : ∃ᶠ n in Filter.atTop, GameTheory.mixedPotential Φ (σseq n) < m₀ - δ₀ :=
        hcl.frequently (Filter.eventually_mem_set.mpr hmem_nhds)
      obtain ⟨n, hpot_n, hge_n⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop n₀)).exists
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv_lt : 1 / ((n : ℝ) + 1) < δ₀ := by
        rw [div_lt_iff₀ hn1_pos]
        have h1 : 1 / δ₀ < (n : ℝ) + 1 :=
          hn₀.trans (lt_add_of_le_of_pos (Nat.cast_le.mpr hge_n) zero_lt_one)
        have h2 : 1 < ((n : ℝ) + 1) * δ₀ := (div_lt_iff₀ hδ₀).mp h1
        linarith
      have hlow_n := hσ_pot n
      linarith
    have hdist_cont : Continuous (fun σ : MixedProfile ι A ↦ profileDist σ σ_star) := by
      have heq : (fun σ : MixedProfile ι A ↦ profileDist σ σ_star) =
          fun σ ↦ profileDist σ_star σ := funext fun σ ↦ profileDist_symm σ σ_star
      rw [heq]
      exact continuous_profileDist_right σ_star
    have hopen_ball : IsOpen {σ : MixedProfile ι A | profileDist σ σ_star < ξ} :=
      isOpen_lt hdist_cont continuous_const
    have hball_nhds : {σ : MixedProfile ι A | profileDist σ σ_star < ξ} ∈ nhds σ_star :=
      hopen_ball.mem_nhds (by simpa [profileDist_self] using hξ)
    have hfreq_ball : ∃ᶠ n in Filter.atTop, profileDist (σseq n) σ_star < ξ :=
      hcl.frequently (Filter.eventually_mem_set.mpr hball_nhds)
    obtain ⟨n, hn⟩ := hfreq_ball.exists
    exact hσ_not n (mem_openNeighborhood_iff.mpr ⟨σ_star, hstar_mem, hn⟩)
  obtain ⟨ζ, hζ, hζ_sub⟩ := hstep1
  let L : ℝ := (∑ a : ∀ j, A j, |Φ a|) + 1
  have hLpos : 0 < L := by
    have : 0 ≤ ∑ a : ∀ j, A j, |Φ a| := Finset.sum_nonneg fun a _ ↦ abs_nonneg (Φ a)
    dsimp [L]; linarith
  let ξ' : ℝ := ζ / L
  have hξ' : 0 < ξ' := div_pos hζ hLpos
  let V : Set (MixedProfile ι A) :=
    {z : MixedProfile ι A | ∃ y ∈ approxNashSet u ((Fintype.card ι : ℝ) * δ), profileDist z y < ξ'}
  have hV_open : IsOpen V := by
    have hV_eq : V = ⋃ y ∈ approxNashSet u ((Fintype.card ι : ℝ) * δ),
        {z : MixedProfile ι A | profileDist y z < ξ'} := by
      ext z
      simp [V, profileDist_symm]
    rw [hV_eq]
    refine isOpen_biUnion fun y _ ↦ ?_
    exact isOpen_lt (continuous_profileDist_right y) continuous_const
  have hV_sup : approxNashSet u ((Fintype.card ι : ℝ) * δ) ⊆ V :=
    fun y hy ↦ ⟨y, hy, by simpa using hξ'⟩
  have huhc := upperHemicontinuous_approxNashSet u ((Fintype.card ι : ℝ) * δ) V
    (hV_open.mem_nhdsSet.mpr hV_sup)
  rw [Filter.eventually_iff, Metric.mem_nhds_iff] at huhc
  obtain ⟨r, hr, hr_sub⟩ := huhc
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
  let q : ℕ := n + 1
  have hq_pos : 0 < q := Nat.succ_pos n
  have hq_cast_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq_lt_r : 1 / (q : ℝ) < r := by
    rw [div_lt_iff₀ hq_cast_pos]
    have h1 : 1 / r < (q : ℝ) := hn.trans (by exact_mod_cast Nat.lt_succ_self n)
    have h2 : 1 < (q : ℝ) * r := (div_lt_iff₀ hr).mp h1
    linarith
  have hsub_V : approxNashSet u ((Fintype.card ι : ℝ) * δ + 1 / (q : ℝ)) ⊆ V := by
    have hball : (Fintype.card ι : ℝ) * δ + 1 / (q : ℝ) ∈
        Metric.ball ((Fintype.card ι : ℝ) * δ) r := by
      rw [Metric.mem_ball, Real.dist_eq]
      have hpos1 : 0 < 1 / (q : ℝ) := one_div_pos.mpr hq_cast_pos
      simpa [abs_of_pos hpos1] using hq_lt_r
    exact subset_of_mem_nhdsSet (hr_sub hball)
  have hNδ_nonneg : 0 ≤ (Fintype.card ι : ℝ) * δ :=
    mul_nonneg (Nat.cast_nonneg _) hδ
  have hne_q : (approxNashSet u ((Fintype.card ι : ℝ) * δ + 1 / (q : ℝ))).Nonempty :=
    nonempty_approxNashSet u (add_nonneg hNδ_nonneg (one_div_nonneg.mpr hq_cast_pos.le))
  have hinf_ge :
      m₀ - ζ ≤
        sInf (GameTheory.mixedPotential Φ ''
          approxNashSet u ((Fintype.card ι : ℝ) * δ + 1 / (q : ℝ))) := by
    refine le_csInf (hne_q.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hzy⟩ := hsub_V hz
    have hcomp0 : IsCompact
        (GameTheory.mixedPotential Φ '' approxNashSet u ((Fintype.card ι : ℝ) * δ)) :=
      (isCompact_approxNashSet u _).image (GameTheory.continuous_mixedPotential Φ)
    have hm0_le : m₀ ≤ GameTheory.mixedPotential Φ y :=
      csInf_le hcomp0.bddBelow (Set.mem_image_of_mem _ hy)
    have hlip_yz : |GameTheory.mixedPotential Φ y - GameTheory.mixedPotential Φ z| ≤ ζ := by
      calc
        |GameTheory.mixedPotential Φ y - GameTheory.mixedPotential Φ z|
          ≤ (∑ a : ∀ j, A j, |Φ a|) * profileDist y z := abs_mixedPotential_sub_le Φ y z
        _ ≤ L * profileDist y z :=
            mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (profileDist_nonneg y z)
        _ ≤ L * ξ' := by
            rw [profileDist_symm]
            exact mul_le_mul_of_nonneg_left hzy.le hLpos.le
        _ = ζ := mul_div_cancel₀ ζ hLpos.ne'
    have hyz_low : GameTheory.mixedPotential Φ y - ζ ≤ GameTheory.mixedPotential Φ z := by
      linarith [(abs_le.mp hlip_yz).2]
    linarith
  refine ⟨q, hq_pos, fun σ hσ ↦ hζ_sub σ ?_⟩
  rw [mem_potentialLevelSet_iff] at hσ
  linarith

end AppendixLemmas

end Papers.arxiv_2103_09845
