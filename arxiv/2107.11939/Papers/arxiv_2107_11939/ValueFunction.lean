module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keqin Liu, "Relaxed Indexability and Index
   Policy for Partially Observable Restless Bandits", arXiv:2107.11939 (v4),
   https://arxiv.org/abs/2107.11939, DOI: https://doi.org/10.1287/mnsc.2022.02831. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.Lipschitz
public import «Papers».arxiv_2107_11939.Defs

import Mathlib.Analysis.Normed.Field.Basic

/-!
# Value Function Regularity, Convexity, and Boundary Regimes (Lemma 1)

Proves Lemma 1 (`lm:vf`) of Liu (2025): the single-arm discounted value function
$V_{\beta, m}(\omega)$ is convex and Lipschitz continuous in both the belief vector
$\omega \in \mathrm{StdSimplex}\ \mathbb{R}\ (\mathrm{Fin}\ K)$ (with explicit $\ell^1$
Lipschitz constant $\frac{M}{2(1-\beta)}$ for $|B_i - B_j| \le M$, refining
$\frac{1}{1-\beta} \max_i B_i$) and the subsidy $m \in \mathbb{R}$ (with Lipschitz constant
$\frac{1}{1-\beta}$). Also establishes uniform convergence of the finite-horizon value function,
monotonicity in $m$, the extreme subsidy regimes ($m < \min_i B_i \implies P(m) = \emptyset$,
$m \ge \max_i B_i \implies P(m) = \mathbb{X}$), and boundary attainment of the Whittle index.

## Main declarations
- `finiteHorizonValue_tendsto_valueFn`, `finiteHorizonValue_tendsto_valueFn_apply`: uniform and
  pointwise convergence of `finiteHorizonValue` to `valueFn`.
- `valueFn_convex_belief`, `valueFn_convexOn_weights`, `valueFn_lipschitz_l1_belief`,
  `valueFn_lipschitzWith_weights`: convexity and Lipschitz continuity of
  $\omega \mapsto V_{\beta, m}(\omega)$ (Lemma 1).
- `valueFn_convexOn_subsidy`, `valueFn_lipschitzWith_subsidy`, `valueFn_monotone_subsidy`:
  convexity, $\frac{1}{1-\beta}$-Lipschitz continuity, and monotonicity of
  $m \mapsto V_{\beta, m}(\omega)$ (Lemma 1).
- `passiveSet_eq_empty_of_lt_all_rewards`, `passiveSet_eq_univ_of_ge_all_rewards`: extreme
  subsidy regimes of $P(m)$ as $m \to \pm\infty$ (Remark after Lemma 1, Definition 1).
- `whittleIndex_mem_decisionBoundary`, `whittleIndex_mem_Icc`: attainment on $C(W(\omega))$ and
  bounds of $W(\omega)$ in $[\min_i B_i, \max_i B_i]$ (eq. `def:WI`).

## Source correspondence
- `Liu22ArXiv_v2.tex` (`arXiv:2107.11939v4`), Section 2.3
  (Lemma `lm:vf`, Remark, eqs. `def:WI`, `eq:bd1`–`eq:bd9`).

## Formalization Notes
None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2107_11939

open Convexity
open scoped Matrix NNReal

section ConvexHelpers

variable {K : ℕ}

lemma beliefUpdate_convexCombPair (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    beliefUpdate P hP (convexCombPair a b ha hb hab ω₁ ω₂) =
      convexCombPair a b ha hb hab (beliefUpdate P hP ω₁) (beliefUpdate P hP ω₂) := by
  ext j
  simp only [beliefUpdate_weights, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]

lemma immediateReward_convexCombPair (B : Fin K → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    immediateReward B (convexCombPair a b ha hb hab ω₁ ω₂) =
      a * immediateReward B ω₁ + b * immediateReward B ω₂ := by
  simp only [immediateReward_def, StdSimplex.weights_convexCombPair, Finsupp.coe_add,
    Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Zero-sum inner product bound: if $\sum_i u_i = 0$ and $|g_i - g_j| \le M$ for all $i, j$,
then $|\sum_i u_i g_i| \le \frac{M}{2} \sum_i |u_i|$. -/
lemma abs_sum_mul_le_half_osc_mul_l1 {u g : Fin K → ℝ} {M : ℝ}
    (hu : ∑ i : Fin K, u i = 0) (hg : ∀ i j : Fin K, |g i - g j| ≤ M) :
    |∑ i : Fin K, u i * g i| ≤ (M / 2) * ∑ i : Fin K, |u i| := by
  by_cases hK : Nonempty (Fin K)
  · obtain ⟨i₀⟩ := hK
    have hne : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨i₀⟩
    let lo := Finset.univ.inf' hne g
    let hi := Finset.univ.sup' hne g
    let c := (lo + hi) / 2
    have hhi_lo : hi - lo ≤ M := by
      obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup' hne g
      obtain ⟨j₂, _, hj₂⟩ := Finset.exists_mem_eq_inf' hne g
      have h1 : hi - lo = g j₁ - g j₂ := by
        dsimp only [hi, lo]
        rw [hj₁, hj₂]
      rw [h1]
      exact le_trans (le_abs_self _) (hg j₁ j₂)
    have hshift : ∑ i : Fin K, u i * g i = ∑ i : Fin K, u i * (g i - c) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hu, zero_mul, sub_zero]
    rw [hshift]
    calc
      |∑ i : Fin K, u i * (g i - c)|
        ≤ ∑ i : Fin K, |u i * (g i - c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin K, |u i| * (M / 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hle : lo ≤ g i := Finset.inf'_le g (Finset.mem_univ i)
            have hge : g i ≤ hi := Finset.le_sup' g (Finset.mem_univ i)
            dsimp only [c]
            rw [abs_le]
            constructor <;> linarith
      _ = (M / 2) * ∑ i : Fin K, |u i| := by rw [← Finset.sum_mul, mul_comm]
  · have : IsEmpty (Fin K) := not_nonempty_iff.mp hK
    simp

end ConvexHelpers

section Lemma1

variable {K : ℕ}

/-- Uniform convergence of the $n$-step finite-horizon value function `finiteHorizonValue`
to the infinite-horizon value function `valueFn`. -/
theorem finiteHorizonValue_tendsto_valueFn (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ (bellmanOp P hP B β m)^[n] 0) Filter.atTop
      (nhds (valueFnBCF P hP B hβ₀ hβ₁ m)) :=
  (contractingWith_bellmanOp P hP B hβ₀.le hβ₁ m).tendsto_iterate_fixedPoint 0

/-- Pointwise convergence of `finiteHorizonValue` to `valueFn` at every belief state $\omega$. -/
theorem finiteHorizonValue_tendsto_valueFn_apply (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) (ω : StdSimplex ℝ (Fin K)) :
    Filter.Tendsto (fun n : ℕ ↦ finiteHorizonValue P hP B β m n ω) Filter.atTop
      (nhds (valueFn P hP B hβ₀ hβ₁ m ω)) := by
  have h := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp
    (finiteHorizonValue_tendsto_valueFn P hP B hβ₀ hβ₁ m)).tendsto_at ω
  simpa [bellmanOp_iterate_zero_apply, valueFn] using h

/-- Finite-horizon value functions are convex in the belief vector $\omega$. -/
lemma finiteHorizonValue_convex_belief (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (m : ℝ) (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    finiteHorizonValue P hP B β m n (convexCombPair a b ha hb hab ω₁ ω₂) ≤
      a * finiteHorizonValue P hP B β m n ω₁ + b * finiteHorizonValue P hP B β m n ω₂ := by
  induction n generalizing ω₁ ω₂ with
  | zero => simp
  | succ n ih =>
      rw [finiteHorizonValue_succ, finiteHorizonValue_succ, finiteHorizonValue_succ]
      refine max_le ?_ ?_
      · have hact :
            immediateReward B (convexCombPair a b ha hb hab ω₁ ω₂) +
              β * ∑ i : Fin K, (convexCombPair a b ha hb hab ω₁ ω₂).weights i *
                finiteHorizonValue P hP B β m n (rowBelief P hP i) =
            a * (immediateReward B ω₁ + β * ∑ i : Fin K, ω₁.weights i *
                finiteHorizonValue P hP B β m n (rowBelief P hP i)) +
            b * (immediateReward B ω₂ + β * ∑ i : Fin K, ω₂.weights i *
                finiteHorizonValue P hP B β m n (rowBelief P hP i)) := by
          rw [immediateReward_convexCombPair]
          simp only [StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc, Finset.sum_add_distrib,
            ← Finset.mul_sum]
          ring
        rw [hact]
        exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
      · rw [beliefUpdate_convexCombPair]
        have hstep := ih (beliefUpdate P hP ω₁) (beliefUpdate P hP ω₂)
        have hpass :
            m + β * finiteHorizonValue P hP B β m n
              (convexCombPair a b ha hb hab (beliefUpdate P hP ω₁) (beliefUpdate P hP ω₂)) ≤
            a * (m + β * finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₁)) +
            b * (m + β * finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₂)) := by
          have h1 : β * finiteHorizonValue P hP B β m n
              (convexCombPair a b ha hb hab (beliefUpdate P hP ω₁) (beliefUpdate P hP ω₂)) ≤
            β * (a * finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₁) +
              b * finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₂)) :=
            mul_le_mul_of_nonneg_left hstep hβ₀
          have hm : m = a * m + b * m := by rw [← add_mul, hab, one_mul]
          linarith
        exact hpass.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

/-- **Lemma 1 (convexity in $\omega$):** For fixed subsidy $m$, the value function
$V_{\beta, m}(\omega)$ is convex in the belief vector
$\omega \in \mathrm{StdSimplex}\ \mathbb{R}\ (\mathrm{Fin}\ K)$. -/
theorem valueFn_convex_belief (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    valueFn P hP B hβ₀ hβ₁ m (convexCombPair a b ha hb hab ω₁ ω₂) ≤
      a * valueFn P hP B hβ₀ hβ₁ m ω₁ + b * valueFn P hP B hβ₀ hβ₁ m ω₂ := by
  have hL := finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m
    (convexCombPair a b ha hb hab ω₁ ω₂)
  have hR := ((finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m ω₁).const_mul a).add
    ((finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m ω₂).const_mul b)
  exact le_of_tendsto_of_tendsto' hL hR fun n ↦
    finiteHorizonValue_convex_belief P hP B hβ₀.le m n ha hb hab ω₁ ω₂

/-- **Lemma 1 (`ConvexOn` form in $\omega$):** Viewed on the embedded probability simplex
$\Delta_{K-1} \subset \mathbb{R}^K$, the value function $V_{\beta, m}$ satisfies
`ConvexOn ℝ`. -/
theorem valueFn_convexOn_weights (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) :
    ConvexOn ℝ (Set.range (fun ω : StdSimplex ℝ (Fin K) ↦ (ω.weights : Fin K → ℝ)))
      (fun x : Fin K → ℝ ↦
        if hx : (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 then
          valueFn P hP B hβ₀ hβ₁ m (mkBelief x hx.1 hx.2)
        else 0) := by
  have hconv : Convex ℝ (Set.range (fun ω : StdSimplex ℝ (Fin K) ↦ (ω.weights : Fin K → ℝ))) := by
    rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩ a b ha hb hab
    refine ⟨convexCombPair a b ha hb hab ω₁ ω₂, ?_⟩
    funext i
    simp [StdSimplex.weights_convexCombPair]
  refine ⟨hconv, ?_⟩
  rintro _ ⟨ω₁, rfl⟩ _ ⟨ω₂, rfl⟩ a b ha hb hab
  have h1 : (∀ i, 0 ≤ ω₁.weights i) ∧ ∑ i, ω₁.weights i = 1 :=
    ⟨ω₁.weights_nonneg, ω₁.total_of_fintype⟩
  have h2 : (∀ i, 0 ≤ ω₂.weights i) ∧ ∑ i, ω₂.weights i = 1 :=
    ⟨ω₂.weights_nonneg, ω₂.total_of_fintype⟩
  have h12 :
      (∀ i, 0 ≤ (a • (ω₁.weights : Fin K → ℝ) + b • (ω₂.weights : Fin K → ℝ)) i) ∧
      ∑ i, (a • (ω₁.weights : Fin K → ℝ) + b • (ω₂.weights : Fin K → ℝ)) i = 1 := by
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (ω₁.weights_nonneg i))
      (mul_nonneg hb (ω₂.weights_nonneg i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ω₁.total_of_fintype, ω₂.total_of_fintype, mul_one, hab]
  simp only [smul_eq_mul]
  rw [dite_eq_left h12, dite_eq_left h1, dite_eq_left h2]
  have hmk1 : mkBelief (ω₁.weights : Fin K → ℝ) h1.1 h1.2 = ω₁ := by ext i; rfl
  have hmk2 : mkBelief (ω₂.weights : Fin K → ℝ) h2.1 h2.2 = ω₂ := by ext i; rfl
  have hmk12 : mkBelief (a • (ω₁.weights : Fin K → ℝ) + b • (ω₂.weights : Fin K → ℝ)) h12.1 h12.2 =
      convexCombPair a b ha hb hab ω₁ ω₂ := by
    ext i
    simp [StdSimplex.weights_convexCombPair]
  rw [hmk1, hmk2, hmk12]
  exact valueFn_convex_belief P hP B hβ₀ hβ₁ m ha hb hab ω₁ ω₂

/-- Finite-horizon $\ell^1$ Lipschitz bound: if $|B_i - B_j| \le M$ for all $i, j$, then
$|V_{\beta, m}^{(n)}(\omega_1) - V_{\beta, m}^{(n)}(\omega_2)| \le
\frac{M}{2} \frac{1 - \beta^n}{1 - \beta} \|\omega_1 - \omega_2\|_1$. -/
lemma finiteHorizonValue_lipschitz_l1 (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (hβ₁ : β < 1) (m : ℝ) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j : Fin K, |B i - B j| ≤ M)
    (n : ℕ) (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    |finiteHorizonValue P hP B β m n ω₁ - finiteHorizonValue P hP B β m n ω₂| ≤
      (M / 2) * ((1 - β ^ n) / (1 - β)) * ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  induction n generalizing ω₁ ω₂ with
  | zero => simp
  | succ n ih =>
      let L : ℝ := (M / 2) * ((1 - β ^ n) / (1 - β))
      have hLnn : 0 ≤ L := by
        refine mul_nonneg (div_nonneg hM (by norm_num)) (div_nonneg ?_ h1β.le)
        linarith [pow_le_one₀ hβ₀ hβ₁.le (n := n)]
      have hLstep : M / 2 + β * L = (M / 2) * ((1 - β ^ (n + 1)) / (1 - β)) := by
        dsimp only [L]
        field_simp [h1β.ne']
        ring
      rw [finiteHorizonValue_succ, finiteHorizonValue_succ, ← hLstep]
      refine le_trans (abs_max_sub_max_le _ _ _ _) (max_le ?_ ?_)
      · have hdiff :
            (immediateReward B ω₁ + β * ∑ i : Fin K, ω₁.weights i *
                finiteHorizonValue P hP B β m n (rowBelief P hP i)) -
            (immediateReward B ω₂ + β * ∑ i : Fin K, ω₂.weights i *
                finiteHorizonValue P hP B β m n (rowBelief P hP i)) =
            ∑ i : Fin K, (ω₁.weights i - ω₂.weights i) *
              (B i + β * finiteHorizonValue P hP B β m n (rowBelief P hP i)) := by
          simp only [immediateReward_def, mul_add, Finset.sum_add_distrib, sub_mul,
            Finset.sum_sub_distrib, Finset.mul_sum]
          have hreorder :
              ∀ x : StdSimplex ℝ (Fin K),
                ∑ i : Fin K, x.weights i *
                  (β * finiteHorizonValue P hP B β m n (rowBelief P hP i)) =
                ∑ i : Fin K, β *
                  (x.weights i * finiteHorizonValue P hP B β m n (rowBelief P hP i)) := by
            intro x
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hreorder ω₁, hreorder ω₂]
          ring
        rw [hdiff]
        have hu : ∑ i : Fin K, (ω₁.weights i - ω₂.weights i) = 0 := by
          rw [Finset.sum_sub_distrib, ω₁.total_of_fintype, ω₂.total_of_fintype, sub_self]
        have hosc : ∀ i j : Fin K,
            |(B i + β * finiteHorizonValue P hP B β m n (rowBelief P hP i)) -
              (B j + β * finiteHorizonValue P hP B β m n (rowBelief P hP j))| ≤
            M + 2 * (β * L) := by
          intro i j
          have hVij : |finiteHorizonValue P hP B β m n (rowBelief P hP i) -
              finiteHorizonValue P hP B β m n (rowBelief P hP j)| ≤ 2 * L := by
            have hl1 : ∑ k : Fin K,
                |(rowBelief P hP i).weights k - (rowBelief P hP j).weights k| ≤ 2 := by
              calc
                ∑ k : Fin K, |(rowBelief P hP i).weights k - (rowBelief P hP j).weights k|
                  ≤ ∑ k : Fin K, ((rowBelief P hP i).weights k + (rowBelief P hP j).weights k) := by
                      refine Finset.sum_le_sum fun k _ ↦ ?_
                      have h1 := (rowBelief P hP i).weights_nonneg k
                      have h2 := (rowBelief P hP j).weights_nonneg k
                      rw [abs_le]
                      constructor <;> linarith
                _ = (∑ k : Fin K, (rowBelief P hP i).weights k) +
                    ∑ k : Fin K, (rowBelief P hP j).weights k := Finset.sum_add_distrib
                _ = 2 := by
                      rw [(rowBelief P hP i).total_of_fintype, (rowBelief P hP j).total_of_fintype]
                      norm_num
            calc
              |finiteHorizonValue P hP B β m n (rowBelief P hP i) -
                  finiteHorizonValue P hP B β m n (rowBelief P hP j)|
                ≤ L * ∑ k : Fin K,
                    |(rowBelief P hP i).weights k - (rowBelief P hP j).weights k| := ih _ _
              _ ≤ L * 2 := mul_le_mul_of_nonneg_left hl1 hLnn
              _ = 2 * L := mul_comm _ _
          have hsplit :
              (B i + β * finiteHorizonValue P hP B β m n (rowBelief P hP i)) -
              (B j + β * finiteHorizonValue P hP B β m n (rowBelief P hP j)) =
              (B i - B j) + β * (finiteHorizonValue P hP B β m n (rowBelief P hP i) -
                finiteHorizonValue P hP B β m n (rowBelief P hP j)) := by ring
          rw [hsplit]
          calc
            |(B i - B j) + β * (finiteHorizonValue P hP B β m n (rowBelief P hP i) -
                finiteHorizonValue P hP B β m n (rowBelief P hP j))|
              ≤ |B i - B j| + |β * (finiteHorizonValue P hP B β m n (rowBelief P hP i) -
                  finiteHorizonValue P hP B β m n (rowBelief P hP j))| := abs_add_le _ _
            _ ≤ M + β * (2 * L) := by
                rw [abs_mul, abs_of_nonneg hβ₀]
                exact add_le_add (hB i j) (mul_le_mul_of_nonneg_left hVij hβ₀)
            _ = M + 2 * (β * L) := by ring
        have hbound := abs_sum_mul_le_half_osc_mul_l1 hu hosc
        have hhalf : (M + 2 * (β * L)) / 2 = M / 2 + β * L := by ring
        rwa [hhalf] at hbound
      · have hdiff :
            (m + β * finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₁)) -
            (m + β * finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₂)) =
            β * (finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₁) -
              finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₂)) := by ring
        rw [hdiff, abs_mul, abs_of_nonneg hβ₀]
        calc
          β * |finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₁) -
              finiteHorizonValue P hP B β m n (beliefUpdate P hP ω₂)|
            ≤ β * (L * ∑ j : Fin K,
                |(beliefUpdate P hP ω₁).weights j - (beliefUpdate P hP ω₂).weights j|) :=
                mul_le_mul_of_nonneg_left (ih _ _) hβ₀
          _ ≤ β * (L * ∑ i : Fin K, |ω₁.weights i - ω₂.weights i|) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (l1_dist_beliefUpdate_le P hP ω₁ ω₂) hLnn) hβ₀
          _ = (β * L) * ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| := (mul_assoc _ _ _).symm
          _ ≤ (M / 2 + β * L) * ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| :=
                mul_le_mul_of_nonneg_right (by linarith [div_nonneg hM (by norm_num : (0 : ℝ) ≤ 2)])
                  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- **Lemma 1 ($\ell^1$-Lipschitz in $\omega$):** If $|B_i - B_j| \le M$ for all $i, j$ (in
particular $M = B_{K-1}$ when $0 = B_0 \le \cdots \le B_{K-1}$), then
$|V_{\beta, m}(\omega_1) - V_{\beta, m}(\omega_2)| \le
\frac{M}{2(1 - \beta)} \|\omega_1 - \omega_2\|_1$. -/
theorem valueFn_lipschitz_l1_belief (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) {M : ℝ} (hM : 0 ≤ M) (hB : ∀ i j : Fin K, |B i - B j| ≤ M)
    (ω₁ ω₂ : StdSimplex ℝ (Fin K)) :
    |valueFn P hP B hβ₀ hβ₁ m ω₁ - valueFn P hP B hβ₀ hβ₁ m ω₂| ≤
      (M / (2 * (1 - β))) * ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hL := ((finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m ω₁).sub
    (finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m ω₂)).abs
  refine le_of_tendsto hL (Filter.Eventually.of_forall fun n ↦ ?_)
  calc
    |finiteHorizonValue P hP B β m n ω₁ - finiteHorizonValue P hP B β m n ω₂|
      ≤ (M / 2) * ((1 - β ^ n) / (1 - β)) * ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| :=
          finiteHorizonValue_lipschitz_l1 P hP B hβ₀.le hβ₁ m hM hB n ω₁ ω₂
    _ ≤ (M / (2 * (1 - β))) * ∑ i : Fin K, |ω₁.weights i - ω₂.weights i| := by
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          have hpow : 0 ≤ β ^ n := pow_nonneg hβ₀.le n
          have h1 : (1 - β ^ n) / (1 - β) ≤ 1 / (1 - β) :=
            div_le_div_of_nonneg_right (by linarith) h1β.le
          have h2 : (M / 2) * ((1 - β ^ n) / (1 - β)) ≤ (M / 2) * (1 / (1 - β)) :=
            mul_le_mul_of_nonneg_left h1 (div_nonneg hM (by norm_num))
          calc
            (M / 2) * ((1 - β ^ n) / (1 - β)) ≤ (M / 2) * (1 / (1 - β)) := h2
            _ = M / (2 * (1 - β)) := by
              field_simp [h1β.ne']

/-- **Lemma 1 (`LipschitzWith` form in $\omega$):** On the embedded probability simplex in
`Fin K → ℝ` (with its product metric), $\omega \mapsto V_{\beta, m}(\omega)$ is globally
Lipschitz continuous. -/
theorem valueFn_lipschitzWith_weights (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (m : ℝ) :
    ∃ L : ℝ≥0, LipschitzWith L
      (fun x : Set.range (fun ω : StdSimplex ℝ (Fin K) ↦ (ω.weights : Fin K → ℝ)) ↦
        valueFn P hP B hβ₀ hβ₁ m (Classical.choose x.2)) := by
  let M : ℝ := 2 * ‖B‖
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (norm_nonneg B)
  have hB : ∀ i j : Fin K, |B i - B j| ≤ M := fun i j ↦ by
    calc
      |B i - B j| ≤ |B i| + |B j| := abs_sub _ _
      _ ≤ ‖B‖ + ‖B‖ := add_le_add (norm_le_pi_norm B i) (norm_le_pi_norm B j)
      _ = M := by ring
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let c : ℝ := (K : ℝ) * (M / (2 * (1 - β)))
  have hc : 0 ≤ c := mul_nonneg (Nat.cast_nonneg K)
    (div_nonneg hM (mul_nonneg (by norm_num) h1β.le))
  refine ⟨⟨c, hc⟩, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  rw [Real.dist_eq]
  have hx₁ : ((Classical.choose x₁.2).weights : Fin K → ℝ) = x₁.1 := Classical.choose_spec x₁.2
  have hx₂ : ((Classical.choose x₂.2).weights : Fin K → ℝ) = x₂.1 := Classical.choose_spec x₂.2
  calc
    |valueFn P hP B hβ₀ hβ₁ m (Classical.choose x₁.2) -
        valueFn P hP B hβ₀ hβ₁ m (Classical.choose x₂.2)|
      ≤ (M / (2 * (1 - β))) *
          ∑ i : Fin K, |(Classical.choose x₁.2).weights i - (Classical.choose x₂.2).weights i| :=
          valueFn_lipschitz_l1_belief P hP B hβ₀ hβ₁ m hM hB _ _
    _ = (M / (2 * (1 - β))) * ∑ i : Fin K, |x₁.1 i - x₂.1 i| := by
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [congrFun hx₁ i, congrFun hx₂ i]
    _ ≤ (M / (2 * (1 - β))) * ((K : ℝ) * dist x₁ x₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM (mul_nonneg (by norm_num) h1β.le))
          calc
            ∑ i : Fin K, |x₁.1 i - x₂.1 i|
              ≤ ∑ _i : Fin K, dist x₁ x₂ := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  rw [← Real.dist_eq]
                  exact dist_le_pi_dist x₁.1 x₂.1 i
            _ = (K : ℝ) * dist x₁ x₂ := by simp
    _ = (⟨c, hc⟩ : ℝ≥0) * dist x₁ x₂ := by
          change (M / (2 * (1 - β))) * ((K : ℝ) * dist x₁ x₂) = c * dist x₁ x₂
          dsimp only [c]
          ring

/-- Finite-horizon value functions are convex in the subsidy $m$. -/
lemma finiteHorizonValue_convex_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (m₁ m₂ : ℝ)
    (ω : StdSimplex ℝ (Fin K)) :
    finiteHorizonValue P hP B β (a * m₁ + b * m₂) n ω ≤
      a * finiteHorizonValue P hP B β m₁ n ω + b * finiteHorizonValue P hP B β m₂ n ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
      rw [finiteHorizonValue_succ, finiteHorizonValue_succ, finiteHorizonValue_succ]
      refine max_le ?_ ?_
      · have hsum :
            ∑ i : Fin K, ω.weights i *
              finiteHorizonValue P hP B β (a * m₁ + b * m₂) n (rowBelief P hP i) ≤
            a * (∑ i : Fin K, ω.weights i * finiteHorizonValue P hP B β m₁ n (rowBelief P hP i)) +
            b * (∑ i : Fin K, ω.weights i * finiteHorizonValue P hP B β m₂ n (rowBelief P hP i)) :=
          calc
            ∑ i : Fin K, ω.weights i *
                finiteHorizonValue P hP B β (a * m₁ + b * m₂) n (rowBelief P hP i)
              ≤ ∑ i : Fin K, ω.weights i *
                  (a * finiteHorizonValue P hP B β m₁ n (rowBelief P hP i) +
                    b * finiteHorizonValue P hP B β m₂ n (rowBelief P hP i)) :=
                  Finset.sum_le_sum fun i _ ↦
                    mul_le_mul_of_nonneg_left (ih (rowBelief P hP i)) (ω.weights_nonneg i)
            _ = a * (∑ i : Fin K, ω.weights i *
                  finiteHorizonValue P hP B β m₁ n (rowBelief P hP i)) +
                b * (∑ i : Fin K, ω.weights i *
                  finiteHorizonValue P hP B β m₂ n (rowBelief P hP i)) := by
                  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
                  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hact :
            immediateReward B ω + β * ∑ i : Fin K, ω.weights i *
                finiteHorizonValue P hP B β (a * m₁ + b * m₂) n (rowBelief P hP i) ≤
            a * (immediateReward B ω + β * ∑ i : Fin K, ω.weights i *
                finiteHorizonValue P hP B β m₁ n (rowBelief P hP i)) +
            b * (immediateReward B ω + β * ∑ i : Fin K, ω.weights i *
                finiteHorizonValue P hP B β m₂ n (rowBelief P hP i)) := by
          have h1 := mul_le_mul_of_nonneg_left hsum hβ₀
          have hr : immediateReward B ω = a * immediateReward B ω + b * immediateReward B ω := by
            rw [← add_mul, hab, one_mul]
          linarith
        exact hact.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      · have h1 := mul_le_mul_of_nonneg_left (ih (beliefUpdate P hP ω)) hβ₀
        have hpass :
            (a * m₁ + b * m₂) +
              β * finiteHorizonValue P hP B β (a * m₁ + b * m₂) n (beliefUpdate P hP ω) ≤
            a * (m₁ + β * finiteHorizonValue P hP B β m₁ n (beliefUpdate P hP ω)) +
            b * (m₂ + β * finiteHorizonValue P hP B β m₂ n (beliefUpdate P hP ω)) := by
          linarith
        exact hpass.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))

/-- **Lemma 1 (convexity in $m$):** For any fixed belief state $\omega$, the value function
$m \mapsto V_{\beta, m}(\omega)$ is convex on $\mathbb{R}$. -/
theorem valueFn_convexOn_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    ConvexOn ℝ Set.univ (fun m : ℝ ↦ valueFn P hP B hβ₀ hβ₁ m ω) := by
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hL := finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ (a * m₁ + b * m₂) ω
  have hR := ((finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m₁ ω).const_mul a).add
    ((finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m₂ ω).const_mul b)
  exact le_of_tendsto_of_tendsto' hL hR fun n ↦
    finiteHorizonValue_convex_subsidy P hP B hβ₀.le n ha hb hab m₁ m₂ ω

/-- **Lemma 1 (Lipschitz continuity in $m$):** For any fixed belief state $\omega$,
$m \mapsto V_{\beta, m}(\omega)$ is Lipschitz continuous with constant $\frac{1}{1 - \beta}$. -/
theorem valueFn_lipschitzWith_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    LipschitzWith ⟨(1 - β)⁻¹, inv_nonneg.mpr (sub_pos.mpr hβ₁).le⟩
      (fun m : ℝ ↦ valueFn P hP B hβ₀ hβ₁ m ω) := by
  refine LipschitzWith.of_dist_le_mul fun m₁ m₂ ↦ ?_
  have hmap : ∀ V : BoundedContinuousFunction (StdSimplex ℝ (Fin K)) ℝ,
      dist (bellmanOp P hP B β m₁ V) (bellmanOp P hP B β m₂ V) ≤ |m₁ - m₂| := by
    intro V
    rw [BoundedContinuousFunction.dist_le (abs_nonneg _)]
    intro x
    rw [Real.dist_eq, bellmanOp_apply, bellmanOp_apply]
    refine le_trans (abs_max_sub_max_le _ _ _ _) (max_le ?_ ?_)
    · simp [abs_nonneg]
    · have : (m₁ + β * V (beliefUpdate P hP x)) - (m₂ + β * V (beliefUpdate P hP x)) = m₁ - m₂ := by
        ring
      rw [this]
  have hfp := (contractingWith_bellmanOp P hP B hβ₀.le hβ₁ m₁).fixedPoint_lipschitz_in_map
    (contractingWith_bellmanOp P hP B hβ₀.le hβ₁ m₂) hmap
  calc
    dist (valueFn P hP B hβ₀ hβ₁ m₁ ω) (valueFn P hP B hβ₀ hβ₁ m₂ ω)
      ≤ dist (valueFnBCF P hP B hβ₀ hβ₁ m₁) (valueFnBCF P hP B hβ₀ hβ₁ m₂) :=
          BoundedContinuousFunction.dist_coe_le_dist ω
    _ ≤ |m₁ - m₂| / (1 - (⟨β, hβ₀.le⟩ : ℝ≥0)) := hfp
    _ = (1 - β)⁻¹ * dist m₁ m₂ := by
          rw [Real.dist_eq, div_eq_inv_mul]

/-- Finite-horizon value functions are nondecreasing in the subsidy $m$. -/
lemma finiteHorizonValue_monotone_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 ≤ β)
    (n : ℕ) {m₁ m₂ : ℝ} (hm : m₁ ≤ m₂) (ω : StdSimplex ℝ (Fin K)) :
    finiteHorizonValue P hP B β m₁ n ω ≤ finiteHorizonValue P hP B β m₂ n ω := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
      rw [finiteHorizonValue_succ, finiteHorizonValue_succ]
      refine max_le_max ?_ ?_
      · gcongr
        exact ih _
      · gcongr
        exact ih _

/-- Monotonicity of the value function $m \mapsto V_{\beta, m}(\omega)$ (Remark after Lemma 1). -/
theorem valueFn_monotone_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    Monotone (fun m : ℝ ↦ valueFn P hP B hβ₀ hβ₁ m ω) := by
  intro m₁ m₂ hm
  exact le_of_tendsto_of_tendsto'
    (finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m₁ ω)
    (finiteHorizonValue_tendsto_valueFn_apply P hP B hβ₀ hβ₁ m₂ ω)
    (fun n ↦ finiteHorizonValue_monotone_subsidy P hP B hβ₀.le n hm ω)

/-- Active-action value $m \mapsto V_{\beta, m}(\omega; u = 1)$ is convex in $m$. -/
lemma activeValue_convexOn_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    ConvexOn ℝ Set.univ (fun m : ℝ ↦ activeValue P hP B hβ₀ hβ₁ m ω) := by
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  simp only [activeValue_def, smul_eq_mul]
  have hsum :
      ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ (a * m₁ + b * m₂) (rowBelief P hP i) ≤
      a * (∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m₁ (rowBelief P hP i)) +
      b * (∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m₂ (rowBelief P hP i)) :=
    calc
      ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ (a * m₁ + b * m₂) (rowBelief P hP i)
        ≤ ∑ i : Fin K, ω.weights i *
            (a * valueFn P hP B hβ₀ hβ₁ m₁ (rowBelief P hP i) +
              b * valueFn P hP B hβ₀ hβ₁ m₂ (rowBelief P hP i)) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left
                ((valueFn_convexOn_subsidy P hP B hβ₀ hβ₁ (rowBelief P hP i)).2
                  (Set.mem_univ m₁) (Set.mem_univ m₂) ha hb hab)
                (ω.weights_nonneg i)
      _ = a * (∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m₁ (rowBelief P hP i)) +
          b * (∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m₂ (rowBelief P hP i)) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h1 := mul_le_mul_of_nonneg_left hsum hβ₀.le
  have hr : immediateReward B ω = a * immediateReward B ω + b * immediateReward B ω := by
    rw [← add_mul, hab, one_mul]
  linarith

/-- Passive-action value $m \mapsto V_{\beta, m}(\omega; u = 0)$ is convex in $m$. -/
lemma passiveValue_convexOn_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    ConvexOn ℝ Set.univ (fun m : ℝ ↦ passiveValue P hP B hβ₀ hβ₁ m ω) := by
  refine ⟨convex_univ, fun m₁ _ m₂ _ a b ha hb hab ↦ ?_⟩
  simp only [passiveValue_def, smul_eq_mul]
  have hV := (valueFn_convexOn_subsidy P hP B hβ₀ hβ₁ (beliefUpdate P hP ω)).2
    (Set.mem_univ m₁) (Set.mem_univ m₂) ha hb hab
  simp only [smul_eq_mul] at hV
  have h1 := mul_le_mul_of_nonneg_left hV hβ₀.le
  linarith

lemma activeValue_continuous_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    Continuous (fun m : ℝ ↦ activeValue P hP B hβ₀ hβ₁ m ω) := by
  have hi : ∀ i : Fin K, Continuous (fun m : ℝ ↦ valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i)) :=
    fun i ↦ (valueFn_lipschitzWith_subsidy P hP B hβ₀ hβ₁ (rowBelief P hP i)).continuous
  change Continuous fun m : ℝ ↦
    immediateReward B ω + β * ∑ i : Fin K, ω.weights i * valueFn P hP B hβ₀ hβ₁ m (rowBelief P hP i)
  fun_prop

lemma passiveValue_continuous_subsidy (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    Continuous (fun m : ℝ ↦ passiveValue P hP B hβ₀ hβ₁ m ω) :=
  continuous_id.add (continuous_const.mul
    (valueFn_lipschitzWith_subsidy P hP B hβ₀ hβ₁ (beliefUpdate P hP ω)).continuous)

end Lemma1

section BoundaryRegimes

variable {K : ℕ}

/-- When $m \ge B_i$ for every state $i$, the always-passive policy is optimal everywhere,
$V_{\beta, m}(\omega) = \frac{m}{1 - \beta}$, and $P(m) = \mathbb{X}$. -/
theorem valueFn_eq_of_ge_all_rewards (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) {m : ℝ} (hm : ∀ i : Fin K, B i ≤ m) (ω : StdSimplex ℝ (Fin K)) :
    valueFn P hP B hβ₀ hβ₁ m ω = m / (1 - β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  have hconst : (fun _ : StdSimplex ℝ (Fin K) ↦ m / (1 - β)) = valueFn P hP B hβ₀ hβ₁ m := by
    refine eq_valueFn_of_continuous_bellman P hP B hβ₀ hβ₁ m continuous_const fun x ↦ ?_
    rw [bellmanStep_def]
    have hpass : m + β * (m / (1 - β)) = m / (1 - β) := by
      field_simp [h1β.ne']
      ring
    have hsum : ∑ i : Fin K, x.weights i * (m / (1 - β)) = m / (1 - β) := by
      rw [← Finset.sum_mul, x.total_of_fintype, one_mul]
    have hrew : immediateReward B x ≤ m := by
      calc
        immediateReward B x = ∑ i : Fin K, x.weights i * B i := rfl
        _ ≤ ∑ i : Fin K, x.weights i * m :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i) (x.weights_nonneg i)
        _ = (∑ i : Fin K, x.weights i) * m := (Finset.sum_mul ..).symm
        _ = m := by rw [x.total_of_fintype, one_mul]
    rw [hsum, hpass, max_eq_right]
    linarith
  exact (congrFun hconst ω).symm

/-- When $m \ge B_i$ for all $i$, the passive set $P(m)$ is the entire belief simplex. -/
theorem passiveSet_eq_univ_of_ge_all_rewards (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) {m : ℝ} (hm : ∀ i : Fin K, B i ≤ m) :
    passiveSet P hP B hβ₀ hβ₁ m = Set.univ := by
  ext ω
  simp only [Set.mem_univ, iff_true, mem_passiveSet_iff, activeValue_def, passiveValue_def]
  simp_rw [valueFn_eq_of_ge_all_rewards P hP B hβ₀ hβ₁ hm]
  have hsum : ∑ i : Fin K, ω.weights i * (m / (1 - β)) = m / (1 - β) := by
    rw [← Finset.sum_mul, ω.total_of_fintype, one_mul]
  have hrew : immediateReward B ω ≤ m := by
    calc
      immediateReward B ω = ∑ i : Fin K, ω.weights i * B i := rfl
      _ ≤ ∑ i : Fin K, ω.weights i * m :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i) (ω.weights_nonneg i)
      _ = m := by rw [← Finset.sum_mul, ω.total_of_fintype, one_mul]
  rw [hsum]
  linarith

lemma contractingWith_alwaysActiveOp (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) :
    ContractingWith (⟨β, hβ₀.le⟩ : ℝ≥0) (fun v : Fin K → ℝ ↦ B + β • (P *ᵥ v)) := by
  refine ⟨by exact_mod_cast hβ₁, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  change dist (B + β • (P *ᵥ v)) (B + β • (P *ᵥ w)) ≤ β * dist v w
  rw [dist_pi_le_iff (mul_nonneg hβ₀.le dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  have hdiff : (B + β • (P *ᵥ v)) i - (B + β • (P *ᵥ w)) i =
      β * ∑ j : Fin K, P i j * (v j - w j) := by
    simp [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  rw [hdiff, abs_mul, abs_of_nonneg hβ₀.le]
  refine mul_le_mul_of_nonneg_left ?_ hβ₀.le
  calc
    |∑ j : Fin K, P i j * (v j - w j)|
      ≤ ∑ j : Fin K, |P i j * (v j - w j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin K, P i j * dist v w := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hP), ← Real.dist_eq]
          exact mul_le_mul_of_nonneg_left (dist_le_pi_dist v w j)
            (Matrix.nonneg_of_mem_rowStochastic hP)
    _ = dist v w := by
          rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hP i, one_mul]

/-- Always-active value vector $v^{\mathrm{act}} = \sum_{t=0}^\infty \beta^t \mathbf{P}^t B'$
defined as the unique fixed point of $v \mapsto B + \beta \mathbf{P} v$. -/
noncomputable def alwaysActiveVec (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) : Fin K → ℝ :=
  (contractingWith_alwaysActiveOp P hP B hβ₀ hβ₁).fixedPoint (fun v : Fin K → ℝ ↦ B + β • (P *ᵥ v))

lemma alwaysActiveVec_eq (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) :
    B + β • (P *ᵥ alwaysActiveVec P hP B hβ₀ hβ₁) = alwaysActiveVec P hP B hβ₀ hβ₁ :=
  (contractingWith_alwaysActiveOp P hP B hβ₀ hβ₁).fixedPoint_isFixedPt

/-- When $m \le B_i$ for every state $i$, the always-active policy is optimal everywhere and
$V_{\beta, m}(\omega) = \omega \cdot v^{\mathrm{act}}$ is independent of $m$. -/
theorem valueFn_eq_alwaysActive_of_le_all_rewards (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) {m : ℝ} (hm : ∀ i : Fin K, m ≤ B i) (ω : StdSimplex ℝ (Fin K)) :
    valueFn P hP B hβ₀ hβ₁ m ω =
      dotProduct (ω.weights : Fin K → ℝ) (alwaysActiveVec P hP B hβ₀ hβ₁) := by
  let v := alwaysActiveVec P hP B hβ₀ hβ₁
  have hv : B + β • (P *ᵥ v) = v := alwaysActiveVec_eq P hP B hβ₀ hβ₁
  have hcont :
      Continuous (fun x : StdSimplex ℝ (Fin K) ↦ dotProduct (x.weights : Fin K → ℝ) v) := by
    change Continuous fun x : StdSimplex ℝ (Fin K) ↦ ∑ i : Fin K, x.weights i * v i
    fun_prop
  have hlin : (fun x : StdSimplex ℝ (Fin K) ↦ dotProduct (x.weights : Fin K → ℝ) v) =
      valueFn P hP B hβ₀ hβ₁ m := by
    refine eq_valueFn_of_continuous_bellman P hP B hβ₀ hβ₁ m hcont fun x ↦ ?_
    rw [bellmanStep_def]
    have hact_eq :
        immediateReward B x + β * ∑ i : Fin K, x.weights i *
          dotProduct ((rowBelief P hP i).weights : Fin K → ℝ) v =
        dotProduct (x.weights : Fin K → ℝ) v := by
      have h1 : ∀ i : Fin K,
          dotProduct ((rowBelief P hP i).weights : Fin K → ℝ) v = (P *ᵥ v) i := fun _ ↦ rfl
      simp_rw [h1]
      calc
        immediateReward B x + β * ∑ i : Fin K, x.weights i * (P *ᵥ v) i
          = ∑ i : Fin K, x.weights i * (B i + β * (P *ᵥ v) i) := by
              simp only [immediateReward_def, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin K, x.weights i * v i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hvi := congrFun hv i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hvi
              rw [hvi]
        _ = dotProduct (x.weights : Fin K → ℝ) v := rfl
    have hpass_eq :
        m + β * dotProduct ((beliefUpdate P hP x).weights : Fin K → ℝ) v =
        m + β * ∑ i : Fin K, x.weights i *
          dotProduct ((rowBelief P hP i).weights : Fin K → ℝ) v := by
      congr 2
      change ((x.weights : Fin K → ℝ) ᵥ* P) ⬝ᵥ v = ∑ i : Fin K, x.weights i * (P i ⬝ᵥ v)
      rw [← Matrix.dotProduct_mulVec]
      rfl
    have hrew : m ≤ immediateReward B x := by
      calc
        m = (∑ i : Fin K, x.weights i) * m := by rw [x.total_of_fintype, one_mul]
        _ = ∑ i : Fin K, x.weights i * m := Finset.sum_mul ..
        _ ≤ ∑ i : Fin K, x.weights i * B i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hm i) (x.weights_nonneg i)
        _ = immediateReward B x := rfl
    rw [hpass_eq, max_eq_left (by linarith), hact_eq]
  exact (congrFun hlin ω).symm

/-- When $m < B_i$ for every state $i$, the passive set $P(m)$ is empty. -/
theorem passiveSet_eq_empty_of_lt_all_rewards (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) {m : ℝ} (hm : ∀ i : Fin K, m < B i) :
    passiveSet P hP B hβ₀ hβ₁ m = ∅ := by
  ext ω
  simp only [Set.mem_empty_iff_false, iff_false, mem_passiveSet_iff, not_le, activeValue_def,
    passiveValue_def]
  have hm_le : ∀ i : Fin K, m ≤ B i := fun i ↦ (hm i).le
  simp_rw [valueFn_eq_alwaysActive_of_le_all_rewards P hP B hβ₀ hβ₁ hm_le]
  have hpass_eq :
      dotProduct ((beliefUpdate P hP ω).weights : Fin K → ℝ) (alwaysActiveVec P hP B hβ₀ hβ₁) =
      ∑ i : Fin K, ω.weights i *
        dotProduct ((rowBelief P hP i).weights : Fin K → ℝ) (alwaysActiveVec P hP B hβ₀ hβ₁) := by
    change ((ω.weights : Fin K → ℝ) ᵥ* P) ⬝ᵥ alwaysActiveVec P hP B hβ₀ hβ₁ =
      ∑ i : Fin K, ω.weights i * (P i ⬝ᵥ alwaysActiveVec P hP B hβ₀ hβ₁)
    rw [← Matrix.dotProduct_mulVec]
    rfl
  rw [hpass_eq]
  have hrew : m < immediateReward B ω := by
    have hex : ∃ i : Fin K, 0 < ω.weights i := by
      by_contra h
      push Not at h
      have hsum : ∑ i : Fin K, ω.weights i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ le_antisymm (h i) (ω.weights_nonneg i)
      linarith [ω.total_of_fintype]
    obtain ⟨i₀, hi₀⟩ := hex
    calc
      m = ∑ i : Fin K, ω.weights i * m := by rw [← Finset.sum_mul, ω.total_of_fintype, one_mul]
      _ < ∑ i : Fin K, ω.weights i * B i :=
          Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hm i).le (ω.weights_nonneg i))
            ⟨i₀, Finset.mem_univ i₀, mul_lt_mul_of_pos_left (hm i₀) hi₀⟩
      _ = immediateReward B ω := rfl
  linarith

/-- For any bandit with nonempty state space, the Whittle index
$W(\omega) = \inf\{m : \omega \in P(m)\}$ lies in $[\min_i B_i, \max_i B_i]$. -/
theorem whittleIndex_mem_Icc [NeZero K] (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    whittleIndex P hP B hβ₀ hβ₁ ω ∈
      Set.Icc (Finset.univ.inf' Finset.univ_nonempty B)
        (Finset.univ.sup' Finset.univ_nonempty B) := by
  let S : Set ℝ := {m : ℝ | ω ∈ passiveSet P hP B hβ₀ hβ₁ m}
  let mHi : ℝ := Finset.univ.sup' Finset.univ_nonempty B
  let mLo : ℝ := Finset.univ.inf' Finset.univ_nonempty B
  have hne : S.Nonempty := by
    refine ⟨mHi, ?_⟩
    rw [Set.mem_ofPred_eq, passiveSet_eq_univ_of_ge_all_rewards P hP B hβ₀ hβ₁
      (fun i ↦ Finset.le_sup' B (Finset.mem_univ i))]
    trivial
  have hbdd : BddBelow S := by
    refine ⟨mLo, fun m hm ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hlt' : ∀ i : Fin K, m < B i := fun i ↦
      lt_of_lt_of_le hlt (Finset.inf'_le B (Finset.mem_univ i))
    have hemp := passiveSet_eq_empty_of_lt_all_rewards P hP B hβ₀ hβ₁ hlt'
    rw [Set.mem_ofPred_eq, hemp] at hm
    exact hm
  refine ⟨le_csInf hne fun m hm ↦ ?_, csInf_le hbdd ?_⟩
  · by_contra hlt
    push Not at hlt
    have hlt' : ∀ i : Fin K, m < B i := fun i ↦
      lt_of_lt_of_le hlt (Finset.inf'_le B (Finset.mem_univ i))
    have hemp := passiveSet_eq_empty_of_lt_all_rewards P hP B hβ₀ hβ₁ hlt'
    rw [Set.mem_ofPred_eq, hemp] at hm
    exact hm
  · rw [Set.mem_ofPred_eq, passiveSet_eq_univ_of_ge_all_rewards P hP B hβ₀ hβ₁
      (fun i ↦ Finset.le_sup' B (Finset.mem_univ i))]
    trivial

/-- For any bandit with nonempty state space, the Whittle index
$W(\omega) = \inf\{m : \omega \in P(m)\}$ is attained on the decision boundary $C(W(\omega))$
(eq. `def:WI`). -/
theorem whittleIndex_mem_decisionBoundary [NeZero K] (P : Matrix (Fin K) (Fin K) ℝ)
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin K)) (B : Fin K → ℝ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < 1) (ω : StdSimplex ℝ (Fin K)) :
    ω ∈ decisionBoundary P hP B hβ₀ hβ₁ (whittleIndex P hP B hβ₀ hβ₁ ω) := by
  let S : Set ℝ := {m : ℝ | ω ∈ passiveSet P hP B hβ₀ hβ₁ m}
  let mHi : ℝ := Finset.univ.sup' Finset.univ_nonempty B
  let mLo : ℝ := Finset.univ.inf' Finset.univ_nonempty B
  have hne : S.Nonempty := by
    refine ⟨mHi, ?_⟩
    rw [Set.mem_ofPred_eq, passiveSet_eq_univ_of_ge_all_rewards P hP B hβ₀ hβ₁
      (fun i ↦ Finset.le_sup' B (Finset.mem_univ i))]
    trivial
  have hbdd : BddBelow S := by
    refine ⟨mLo, fun m hm ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hlt' : ∀ i : Fin K, m < B i := fun i ↦
      lt_of_lt_of_le hlt (Finset.inf'_le B (Finset.mem_univ i))
    have hemp := passiveSet_eq_empty_of_lt_all_rewards P hP B hβ₀ hβ₁ hlt'
    rw [Set.mem_ofPred_eq, hemp] at hm
    exact hm
  have hclosed : IsClosed S :=
    isClosed_le (activeValue_continuous_subsidy P hP B hβ₀ hβ₁ ω)
      (passiveValue_continuous_subsidy P hP B hβ₀ hβ₁ ω)
  have hmem_inf : whittleIndex P hP B hβ₀ hβ₁ ω ∈ S :=
    hclosed.csInf_mem hne hbdd
  rw [mem_decisionBoundary_iff]
  refine le_antisymm hmem_inf ?_
  by_contra hlt
  push Not at hlt
  have hopen : IsOpen {m : ℝ | activeValue P hP B hβ₀ hβ₁ m ω < passiveValue P hP B hβ₀ hβ₁ m ω} :=
    isOpen_lt (activeValue_continuous_subsidy P hP B hβ₀ hβ₁ ω)
      (passiveValue_continuous_subsidy P hP B hβ₀ hβ₁ ω)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (whittleIndex P hP B hβ₀ hβ₁ ω) hlt
  have hlt_mem : whittleIndex P hP B hβ₀ hβ₁ ω - ε / 2 ∈ S := by
    have hd : dist (whittleIndex P hP B hβ₀ hβ₁ ω - ε / 2) (whittleIndex P hP B hβ₀ hβ₁ ω) < ε := by
      rw [Real.dist_eq]
      have : whittleIndex P hP B hβ₀ hβ₁ ω - ε / 2 - whittleIndex P hP B hβ₀ hβ₁ ω = -(ε / 2) := by
        ring
      rw [this, abs_neg, abs_of_pos (half_pos hε)]
      linarith
    have hlt' : activeValue P hP B hβ₀ hβ₁ (whittleIndex P hP B hβ₀ hβ₁ ω - ε / 2) ω <
        passiveValue P hP B hβ₀ hβ₁ (whittleIndex P hP B hβ₀ hβ₁ ω - ε / 2) ω := hball hd
    exact le_of_lt hlt'
  have hle : whittleIndex P hP B hβ₀ hβ₁ ω ≤ whittleIndex P hP B hβ₀ hβ₁ ω - ε / 2 :=
    csInf_le hbdd hlt_mem
  linarith

end BoundaryRegimes

end Papers.arxiv_2107_11939
