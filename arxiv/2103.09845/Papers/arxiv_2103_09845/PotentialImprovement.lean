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

public import Papers.arxiv_2103_09845.NetworkConsensus
public import Papers.arxiv_2103_09845.AppendixEquilibria

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# One-Step Potential Improvement Outside Approximate Equilibria

Formalizes Lemma 2 (`main.tex:323-387`) and the strict improvement inequality
(eq. (19)–(20), `main.tex:400-403`) from Sarper Aydın, Sina Arefizadeh, and Ceyhun Eksin,
*Decentralized Fictitious Play in Near-Potential Games with Time-Varying Communication Networks*
(`arXiv:2103.09845v1`, Section 4.2): whenever the empirical frequency profile $f_t$ lies outside the
$\varepsilon$-Nash equilibrium set $\Delta_\varepsilon$, the mixed potential $\Phi_{\mathrm{mix}}$
of a closest potential game satisfies
$$\Phi_{\mathrm{mix}}(f_{t+1}) - \Phi_{\mathrm{mix}}(f_t)
  \ge \frac{\varepsilon - N\delta}{t + 1} - O\!\left(\frac{\log t}{t^2}\right).$$

## Main declarations

- `IsClosestPotentialGame`: predicate expressing that $\Phi$ is the potential function of an
  exact potential game $\hat{u}$ within maximum pairwise difference $\delta$ of $u$.
- `abs_mixedPotential_succ_sub_firstOrder_le`: multilinear Taylor remainder bound
  $O(1 / (t + 1)^2)$ for $\Phi_{\mathrm{mix}}(f_{t+1}) - \Phi_{\mathrm{mix}}(f_t)$
  (eqs. (10)–(12)).
- `potential_step_lower_bound_quantitative`, `potential_step_lower_bound`: Lemma 2 (eq. (9)).
- `potential_step_strict_increase_of_not_mem_approxNashSet`: strict potential step increase
  $\Phi_{\mathrm{mix}}(f_{t+1}) - \Phi_{\mathrm{mix}}(f_t) > \frac{\varepsilon'}{2(t + 1)}$
  outside $\Delta_{N\delta + \varepsilon'}$ (eqs. (19)–(20)).

## Source correspondence

- Lemma 2, eqs. (9)–(17) (`main.tex:323-387`): `abs_mixedPotential_succ_sub_firstOrder_le`,
  `potential_step_lower_bound_quantitative`, `potential_step_lower_bound`.
- Eqs. (19)–(20) (`main.tex:400-403`):
  `potential_step_strict_increase_of_not_mem_approxNashSet`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09845

section ClosestPotential

/-- $\Phi$ is the potential function of an exact potential game $\hat{u}$ within maximum pairwise
difference $\delta$ of $u$ (`main.tex:166, 314, 325`). -/
def IsClosestPotentialGame {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ) (δ : ℝ) : Prop :=
  ∃ u_hat : ι → (∀ j, A j) → ℝ,
    GameTheory.IsExactPotential u_hat Φ ∧ GameTheory.maxPairwiseDiff u u_hat ≤ δ

/-- Definitional equality for `IsClosestPotentialGame`. -/
theorem isClosestPotentialGame_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ) (δ : ℝ) :
    IsClosestPotentialGame u Φ δ =
      (∃ u_hat : ι → (∀ j, A j) → ℝ,
        GameTheory.IsExactPotential u_hat Φ ∧ GameTheory.maxPairwiseDiff u u_hat ≤ δ) := by
  rfl

/-- Logical characterization of `IsClosestPotentialGame`. -/
@[simp, grind =]
theorem isClosestPotentialGame_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ : ℝ} :
    IsClosestPotentialGame u Φ δ ↔
      ∃ u_hat : ι → (∀ j, A j) → ℝ,
        GameTheory.IsExactPotential u_hat Φ ∧ GameTheory.maxPairwiseDiff u u_hat ≤ δ :=
  Iff.rfl

/-- Every closest-potential tolerance $\delta$ satisfies $0 \le \delta$. -/
theorem IsClosestPotentialGame.nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ : ℝ}
    (hclose : IsClosestPotentialGame u Φ δ) :
    0 ≤ δ := by
  obtain ⟨u_hat, _, hmpd⟩ := isClosestPotentialGame_iff.mp hclose
  exact (GameTheory.maxPairwiseDiff_nonneg u u_hat).trans hmpd

/-- A game satisfies `IsNearPotentialGame u δ` if and only if there exists a potential function
$\Phi$ with `IsClosestPotentialGame u Φ δ`. -/
theorem isNearPotentialGame_iff_exists_isClosestPotentialGame
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {u : ι → (∀ j, A j) → ℝ} {δ : ℝ} :
    IsNearPotentialGame u δ ↔ ∃ Φ : (∀ j, A j) → ℝ, IsClosestPotentialGame u Φ δ := by
  rw [isNearPotentialGame_iff, GameTheory.isNearPotential_iff]
  constructor
  · rintro ⟨u_hat, Φ, hex, hmpd⟩
    exact ⟨Φ, u_hat, hex, hmpd⟩
  · rintro ⟨Φ, u_hat, hex, hmpd⟩
    exact ⟨u_hat, Φ, hex, hmpd⟩

end ClosestPotential

section MultilinearTaylor

private lemma simplex_weight_le_one' {X : Type*} [Finite X]
    (s : Convexity.StdSimplex ℝ X) (x : X) :
    s.weights x ≤ 1 := by
  have := Fintype.ofFinite X
  calc
    s.weights x ≤ ∑ b : X, s.weights b :=
      Finset.single_le_sum (fun b _ ↦ s.nonneg b) (Finset.mem_univ x)
    _ = 1 := by simp

private lemma prod_weights_le_one {ι : Type*}
    {A : ι → Type*} [∀ i, Finite (A i)]
    (s : Finset ι) (σ : MixedProfile ι A) (a : ∀ j, A j) :
    ∏ k ∈ s, (σ k).weights (a k) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert v s' hv ih =>
    rw [Finset.prod_insert hv]
    exact (mul_le_mul_of_nonneg_right (simplex_weight_le_one' (σ v) (a v))
      (Finset.prod_nonneg fun k _ ↦ (σ k).nonneg (a k))).trans (by simpa using ih)

private lemma abs_prod_weights_sub_le {ι : Type*}
    {A : ι → Type*} [∀ i, Finite (A i)]
    (s : Finset ι) (σ₁ σ₂ : MixedProfile ι A) (a : ∀ j, A j) :
    |∏ k ∈ s, (σ₁ k).weights (a k) - ∏ k ∈ s, (σ₂ k).weights (a k)| ≤
      ∑ k ∈ s, |(σ₁ k).weights (a k) - (σ₂ k).weights (a k)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert u s' hu ihs =>
    rw [Finset.prod_insert hu, Finset.prod_insert hu, Finset.sum_insert hu]
    have hd :
        (σ₁ u).weights (a u) * ∏ k ∈ s', (σ₁ k).weights (a k) -
          (σ₂ u).weights (a u) * ∏ k ∈ s', (σ₂ k).weights (a k) =
        ((σ₁ u).weights (a u) - (σ₂ u).weights (a u)) *
            ∏ k ∈ s', (σ₁ k).weights (a k) +
          (σ₂ u).weights (a u) *
            (∏ k ∈ s', (σ₁ k).weights (a k) - ∏ k ∈ s', (σ₂ k).weights (a k)) := by ring
    rw [hd]
    have hp1 : 0 ≤ ∏ k ∈ s', (σ₁ k).weights (a k) :=
      Finset.prod_nonneg fun k _ ↦ (σ₁ k).nonneg (a k)
    calc
      |((σ₁ u).weights (a u) - (σ₂ u).weights (a u)) *
          ∏ k ∈ s', (σ₁ k).weights (a k) +
        (σ₂ u).weights (a u) *
          (∏ k ∈ s', (σ₁ k).weights (a k) - ∏ k ∈ s', (σ₂ k).weights (a k))|
        ≤ |((σ₁ u).weights (a u) - (σ₂ u).weights (a u)) *
            ∏ k ∈ s', (σ₁ k).weights (a k)| +
          |(σ₂ u).weights (a u) *
            (∏ k ∈ s', (σ₁ k).weights (a k) - ∏ k ∈ s', (σ₂ k).weights (a k))| :=
          abs_add_le _ _
      _ ≤ |(σ₁ u).weights (a u) - (σ₂ u).weights (a u)| * 1 +
            1 * ∑ k ∈ s', |(σ₁ k).weights (a k) - (σ₂ k).weights (a k)| := by
          rw [abs_mul, abs_of_nonneg hp1, abs_mul, abs_of_nonneg ((σ₂ u).nonneg (a u))]
          refine add_le_add
            (mul_le_mul_of_nonneg_left (prod_weights_le_one s' σ₁ a) (abs_nonneg _))
            ((mul_le_mul_of_nonneg_left ihs ((σ₂ u).nonneg (a u))).trans
              (mul_le_mul_of_nonneg_right (simplex_weight_le_one' (σ₂ u) (a u))
                (Finset.sum_nonneg fun k _ ↦ abs_nonneg _)))
      _ = |(σ₁ u).weights (a u) - (σ₂ u).weights (a u)| +
            ∑ k ∈ s', |(σ₁ k).weights (a k) - (σ₂ k).weights (a k)| := by ring

private lemma prod_sub_linear_remainder_le {ι : Type*} [DecidableEq ι]
    {A : ι → Type*} [∀ i, Finite (A i)]
    (s : Finset ι) (σ₁ σ₂ : MixedProfile ι A) (a : ∀ j, A j) :
    |(∏ j ∈ s, (σ₁ j).weights (a j) - ∏ j ∈ s, (σ₂ j).weights (a j)) -
        ∑ i ∈ s, ((σ₁ i).weights (a i) - (σ₂ i).weights (a i)) *
          ∏ k ∈ s.erase i, (σ₂ k).weights (a k)| ≤
      (∑ j ∈ s, |(σ₁ j).weights (a j) - (σ₂ j).weights (a j)|) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    let xj : ℝ := (σ₁ j).weights (a j)
    let yj : ℝ := (σ₂ j).weights (a j)
    let dj : ℝ := xj - yj
    let Px : ℝ := ∏ k ∈ s, (σ₁ k).weights (a k)
    let Py : ℝ := ∏ k ∈ s, (σ₂ k).weights (a k)
    let L : ℝ := ∑ i ∈ s, ((σ₁ i).weights (a i) - (σ₂ i).weights (a i)) *
      ∏ k ∈ s.erase i, (σ₂ k).weights (a k)
    let S : ℝ := ∑ k ∈ s, |(σ₁ k).weights (a k) - (σ₂ k).weights (a k)|
    have hsum_ins :
        ∑ i ∈ insert j s, ((σ₁ i).weights (a i) - (σ₂ i).weights (a i)) *
          ∏ k ∈ (insert j s).erase i, (σ₂ k).weights (a k) =
        dj * Py + yj * L := by
      rw [Finset.sum_insert hj]
      have herase_j : (insert j s).erase j = s := Finset.erase_insert hj
      have hrest :
          ∑ i ∈ s, ((σ₁ i).weights (a i) - (σ₂ i).weights (a i)) *
            ∏ k ∈ (insert j s).erase i, (σ₂ k).weights (a k) = yj * L := by
        dsimp [L]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
        have herase_i : (insert j s).erase i = insert j (s.erase i) :=
          Finset.erase_insert_of_ne hij.symm
        have hj_not : j ∉ s.erase i := fun h ↦ hj (Finset.mem_of_mem_erase h)
        rw [herase_i, Finset.prod_insert hj_not]
        dsimp [yj]
        ring
      rw [herase_j, hrest]
    have hprod_diff :
        (∏ k ∈ insert j s, (σ₁ k).weights (a k)) -
          (∏ k ∈ insert j s, (σ₂ k).weights (a k)) =
        xj * Px - yj * Py := by
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hident : (xj * Px - yj * Py) - (dj * Py + yj * L) =
        dj * (Px - Py) + yj * ((Px - Py) - L) := by
      dsimp [dj]
      ring
    have hPdiff : |Px - Py| ≤ S := abs_prod_weights_sub_le s σ₁ σ₂ a
    rw [hprod_diff, hsum_ins, hident, Finset.sum_insert hj]
    have hdj_nonneg : 0 ≤ |dj| := abs_nonneg dj
    have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    have hyj0 : 0 ≤ yj := (σ₂ j).nonneg (a j)
    have hyj1 : yj ≤ 1 := simplex_weight_le_one' (σ₂ j) (a j)
    calc
      |dj * (Px - Py) + yj * ((Px - Py) - L)|
        ≤ |dj * (Px - Py)| + |yj * ((Px - Py) - L)| := abs_add_le _ _
      _ = |dj| * |Px - Py| + yj * |(Px - Py) - L| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hyj0]
      _ ≤ |dj| * S + 1 * S ^ 2 := by
          refine add_le_add (mul_le_mul_of_nonneg_left hPdiff hdj_nonneg) ?_
          exact (mul_le_mul_of_nonneg_left ih hyj0).trans
            (mul_le_mul_of_nonneg_right hyj1 (sq_nonneg S))
      _ ≤ (|dj| + S) ^ 2 := by nlinarith

private lemma sum_linear_term_eq_mixedPotential_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ι → Type*} [∀ i, Fintype (A i)]
    (Φ : (∀ j, A j) → ℝ) (ρ : MixedProfile ι A)
    (i : ι) (τ : Convexity.StdSimplex ℝ (A i)) :
    (∑ a : ∀ j, A j,
        ((τ.weights (a i) - (ρ i).weights (a i)) *
          ∏ k ∈ Finset.univ.erase i, (ρ k).weights (a k)) * Φ a) =
      GameTheory.mixedPotential Φ (Function.update ρ i τ) -
        GameTheory.mixedPotential Φ ρ := by
  have hterm : ∀ a : ∀ j, A j,
      ((τ.weights (a i) - (ρ i).weights (a i)) *
        ∏ k ∈ Finset.univ.erase i, (ρ k).weights (a k)) * Φ a =
      (∏ k : ι, (Function.update ρ i τ k).weights (a k)) * Φ a -
        (∏ k : ι, (ρ k).weights (a k)) * Φ a := by
    intro a
    have hp_upd : ∏ k : ι, (Function.update ρ i τ k).weights (a k) =
        τ.weights (a i) * ∏ k ∈ Finset.univ.erase i, (ρ k).weights (a k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hp_orig : ∏ k : ι, (ρ k).weights (a k) =
        (ρ i).weights (a i) * ∏ k ∈ Finset.univ.erase i, (ρ k).weights (a k) :=
      (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)).symm
    rw [hp_upd, hp_orig]
    ring
  simp only [GameTheory.mixedPotential_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ ↦ hterm a

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Multilinear Taylor remainder bound (eqs. (10)–(12), `main.tex:335-352`):
$$\left|(\Phi_{\mathrm{mix}}(f_{t+1}) - \Phi_{\mathrm{mix}}(f_t)) -
  \frac{1}{t+1}\sum_{i \in \iota} (\Phi_{\mathrm{mix}}(\sigma_{i,t+1}, f_{-i,t}) -
  \Phi_{\mathrm{mix}}(f_t))\right| \le \frac{4 N^2 \sum_a |\Phi(a)|}{(t + 1)^2}.$$ -/
theorem abs_mixedPotential_succ_sub_firstOrder_le
    {f σ : ℕ → MixedProfile ι A} (hf : IsEmpiricalFrequencySeq f σ)
    (Φ : (∀ j, A j) → ℝ) (t : ℕ) :
    |(GameTheory.mixedPotential Φ (f (t + 1)) - GameTheory.mixedPotential Φ (f t)) -
        (1 / ((t : ℝ) + 1)) * ∑ i : ι,
          (GameTheory.mixedPotential Φ (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPotential Φ (f t))| ≤
      (4 * ((Fintype.card ι : ℝ) ^ 2) * ∑ a : ∀ j, A j, |Φ a|) / (((t : ℝ) + 1) ^ 2) := by
  have hfirst :
      (1 / ((t : ℝ) + 1)) * ∑ i : ι,
          (GameTheory.mixedPotential Φ (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPotential Φ (f t)) =
        ∑ a : ∀ j, A j,
          (∑ i : ι, ((f (t + 1) i).weights (a i) - (f t i).weights (a i)) *
            ∏ k ∈ Finset.univ.erase i, (f t k).weights (a k)) * Φ a := by
    simp only [← sum_linear_term_eq_mixedPotential_sub Φ (f t), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hf.sub_weights t i (a i)]
    ring
  have hdiff :
      GameTheory.mixedPotential Φ (f (t + 1)) - GameTheory.mixedPotential Φ (f t) =
        ∑ a : ∀ j, A j,
          (∏ j : ι, (f (t + 1) j).weights (a j) - ∏ j : ι, (f t j).weights (a j)) * Φ a := by
    simp only [GameTheory.mixedPotential_apply, ← Finset.sum_sub_distrib, sub_mul]
  rw [hdiff, hfirst, ← Finset.sum_sub_distrib]
  have hrem_a : ∀ a : ∀ j, A j,
      |(∏ j : ι, (f (t + 1) j).weights (a j) - ∏ j : ι, (f t j).weights (a j)) * Φ a -
        (∑ i : ι, ((f (t + 1) i).weights (a i) - (f t i).weights (a i)) *
          ∏ k ∈ Finset.univ.erase i, (f t k).weights (a k)) * Φ a| ≤
      (4 * ((Fintype.card ι : ℝ) ^ 2) / (((t : ℝ) + 1) ^ 2)) * |Φ a| := by
    intro a
    rw [← sub_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (Φ a))
    have hrem1 := prod_sub_linear_remainder_le Finset.univ (f (t + 1)) (f t) a
    have hsum_le :
        ∑ j : ι, |(f (t + 1) j).weights (a j) - (f t j).weights (a j)| ≤
          (2 * (Fintype.card ι : ℝ)) / ((t : ℝ) + 1) := by
      calc
        ∑ j : ι, |(f (t + 1) j).weights (a j) - (f t j).weights (a j)|
          ≤ profileDist (f (t + 1)) (f t) := by
              rw [profileDist_def]
              exact Finset.sum_le_sum fun j _ ↦
                abs_weights_sub_le_stratDist (f (t + 1) j) (f t j) (a j)
        _ ≤ (2 * (Fintype.card ι : ℝ)) / ((t : ℝ) + 1) := hf.profileDist_succ_le t
    calc
      |(∏ j : ι, (f (t + 1) j).weights (a j) - ∏ j : ι, (f t j).weights (a j)) -
          ∑ i : ι, ((f (t + 1) i).weights (a i) - (f t i).weights (a i)) *
            ∏ k ∈ Finset.univ.erase i, (f t k).weights (a k)|
        ≤ (∑ j : ι, |(f (t + 1) j).weights (a j) - (f t j).weights (a j)|) ^ 2 := hrem1
      _ ≤ ((2 * (Fintype.card ι : ℝ)) / ((t : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) hsum_le 2
      _ = 4 * ((Fintype.card ι : ℝ) ^ 2) / (((t : ℝ) + 1) ^ 2) := by
          field_simp
          ring
  calc
    |∑ a : ∀ j, A j,
        ((∏ j : ι, (f (t + 1) j).weights (a j) - ∏ j : ι, (f t j).weights (a j)) * Φ a -
          (∑ i : ι, ((f (t + 1) i).weights (a i) - (f t i).weights (a i)) *
            ∏ k ∈ Finset.univ.erase i, (f t k).weights (a k)) * Φ a)|
      ≤ ∑ a : ∀ j, A j,
          |(∏ j : ι, (f (t + 1) j).weights (a j) - ∏ j : ι, (f t j).weights (a j)) * Φ a -
            (∑ i : ι, ((f (t + 1) i).weights (a i) - (f t i).weights (a i)) *
              ∏ k ∈ Finset.univ.erase i, (f t k).weights (a k)) * Φ a| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : ∀ j, A j,
          (4 * ((Fintype.card ι : ℝ) ^ 2) / (((t : ℝ) + 1) ^ 2)) * |Φ a| :=
        Finset.sum_le_sum fun a _ ↦ hrem_a a
    _ = (4 * ((Fintype.card ι : ℝ) ^ 2) * ∑ a : ∀ j, A j, |Φ a|) / (((t : ℝ) + 1) ^ 2) := by
        rw [← Finset.mul_sum]
        ring

end MultilinearTaylor

section PotentialStepLowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

private lemma one_le_log_natCast' {t : ℕ} (ht : 3 ≤ t) :
    1 ≤ Real.log (t : ℝ) := by
  have hexp3 : Real.exp 1 ≤ (3 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have h3t : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (t : ℝ) := Real.log_le_log (Real.exp_pos 1) (hexp3.trans h3t)

/-- Quantitative version of Lemma 2 (`main.tex:323-387`): there exist
$K_{\mathrm{err}} > 0$ and $T_0 \ge 3$ (independent of $\varepsilon \in \mathbb{R}$) such that for
every $t \ge T_0$ and every $\varepsilon \in \mathbb{R}$ (in particular $\varepsilon \ge 0$), if
$f_t \notin \Delta_\varepsilon$, then
$$\Phi_{\mathrm{mix}}(f_{t+1}) - \Phi_{\mathrm{mix}}(f_t) \ge
  \frac{\varepsilon - N\delta}{t + 1} - K_{\mathrm{err}} \frac{\log t}{t^2}.$$ -/
theorem potential_step_lower_bound_quantitative [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ : ℝ}
    (hclose : IsClosestPotentialGame u Φ δ)
    {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) :
    ∃ K_err > 0, ∃ T₀ : ℕ, 3 ≤ T₀ ∧
      ∀ (ε : ℝ) (t : ℕ), T₀ ≤ t → f t ∉ approxNashSet u ε →
        (ε - (Fintype.card ι : ℝ) * δ) / ((t : ℝ) + 1) -
            K_err * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) ≤
          GameTheory.mixedPotential Φ (f (t + 1)) - GameTheory.mixedPotential Φ (f t) := by
  obtain ⟨u_hat, hex, hmpd⟩ := isClosestPotentialGame_iff.mp hclose
  obtain ⟨C, hC, T₀, hT₀3, hcons⟩ :=
    exists_profileDist_localEstimate_le_mul_log_div hconn hTB hw hdfp
  let Mu : ℝ := ∑ a : ∀ j, A j, ∑ i : ι, |u i a|
  let MΦ : ℝ := ∑ a : ∀ j, A j, |Φ a|
  let K_err : ℝ := 4 * (Fintype.card ι : ℝ) * Mu * C + 4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ + 1
  have hMu_nonneg : 0 ≤ Mu :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i a)
  have hMΦ_nonneg : 0 ≤ MΦ := Finset.sum_nonneg fun a _ ↦ abs_nonneg (Φ a)
  have hK_pos : 0 < K_err := by
    have h1 : 0 ≤ 4 * (Fintype.card ι : ℝ) * Mu * C := by positivity
    have h2 : 0 ≤ 4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ := by positivity
    dsimp [K_err]; linarith
  refine ⟨K_err, hK_pos, T₀, hT₀3, fun ε t ht hnot ↦ ?_⟩
  have ht3 : 3 ≤ t := hT₀3.trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hMu_i : ∀ i : ι, ∑ a : ∀ j, A j, |u i a| ≤ Mu := by
    intro i
    refine Finset.sum_le_sum fun a _ ↦ ?_
    exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (u k a)) (Finset.mem_univ i)
  have hbr_nonneg : ∀ i : ι,
      0 ≤ GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) -
        GameTheory.mixedPayoff u i (υ t i) := by
    intro i
    have hbr := hdfp.bestResponse t i (υ t i i)
    rw [Function.update_eq_self] at hbr
    linarith
  have hlip_i : ∀ i : ι,
      (GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) -
          GameTheory.mixedPayoff u i (υ t i)) -
        2 * Mu * profileDist (υ t i) (f t) ≤
      GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
        GameTheory.mixedPayoff u i (f t) := by
    intro i
    have hdist_upd :
        profileDist (Function.update (f t) i (σ (t + 1) i))
          (Function.update (υ t i) i (σ (t + 1) i)) ≤ profileDist (υ t i) (f t) := by
      simp only [profileDist_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simp [stratDist_nonneg]
      · simp [Function.update_of_ne hji, stratDist_symm]
    have h1 :
        |GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i))| ≤
          Mu * profileDist (υ t i) (f t) := by
      calc
        |GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i))|
          ≤ (∑ a : ∀ j, A j, |u i a|) *
              profileDist (Function.update (f t) i (σ (t + 1) i))
                (Function.update (υ t i) i (σ (t + 1) i)) :=
            abs_mixedPayoff_sub_le u i _ _
        _ ≤ Mu * profileDist (υ t i) (f t) :=
            mul_le_mul (hMu_i i) hdist_upd (profileDist_nonneg _ _) hMu_nonneg
    have h2 :
        |GameTheory.mixedPayoff u i (υ t i) - GameTheory.mixedPayoff u i (f t)| ≤
          Mu * profileDist (υ t i) (f t) :=
      (abs_mixedPayoff_sub_le u i (υ t i) (f t)).trans
        (mul_le_mul_of_nonneg_right (hMu_i i) (profileDist_nonneg _ _))
    have h1_low :
        GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) -
          Mu * profileDist (υ t i) (f t) ≤
        GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) := by
      linarith [(abs_le.mp h1).1]
    have h2_low :
        GameTheory.mixedPayoff u i (f t) - Mu * profileDist (υ t i) (f t) ≤
          GameTheory.mixedPayoff u i (υ t i) := by
      linarith [(abs_le.mp h2).1]
    linarith
  rw [mem_approxNashSet_iff, GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure] at hnot
  push Not at hnot
  obtain ⟨i₀, b₀, hb₀⟩ := hnot
  have hdev_i0 :
      ε - 2 * Mu * profileDist (υ t i₀) (f t) ≤
        GameTheory.mixedPayoff u i₀ (Function.update (υ t i₀) i₀ (σ (t + 1) i₀)) -
          GameTheory.mixedPayoff u i₀ (υ t i₀) := by
    have hbr_b0 :
        GameTheory.mixedPayoff u i₀ (Function.update (υ t i₀) i₀ (.single b₀)) ≤
          GameTheory.mixedPayoff u i₀ (Function.update (υ t i₀) i₀ (σ (t + 1) i₀)) :=
      hdfp.bestResponse t i₀ (.single b₀)
    have hdist_b0 :
        profileDist (Function.update (υ t i₀) i₀ (.single b₀))
          (Function.update (f t) i₀ (.single b₀)) ≤ profileDist (υ t i₀) (f t) := by
      simp only [profileDist_def]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hji : j = i₀
      · subst hji; simp [stratDist_nonneg]
      · simp [Function.update_of_ne hji]
    have h1 :
        |GameTheory.mixedPayoff u i₀ (Function.update (υ t i₀) i₀ (.single b₀)) -
            GameTheory.mixedPayoff u i₀ (Function.update (f t) i₀ (.single b₀))| ≤
          Mu * profileDist (υ t i₀) (f t) :=
      (abs_mixedPayoff_sub_le u i₀ _ _).trans
        (mul_le_mul (hMu_i i₀) hdist_b0 (profileDist_nonneg _ _) hMu_nonneg)
    have h2 :
        |GameTheory.mixedPayoff u i₀ (υ t i₀) - GameTheory.mixedPayoff u i₀ (f t)| ≤
          Mu * profileDist (υ t i₀) (f t) :=
      (abs_mixedPayoff_sub_le u i₀ (υ t i₀) (f t)).trans
        (mul_le_mul_of_nonneg_right (hMu_i i₀) (profileDist_nonneg _ _))
    have h1_low :
        GameTheory.mixedPayoff u i₀ (Function.update (f t) i₀ (.single b₀)) -
          Mu * profileDist (υ t i₀) (f t) ≤
        GameTheory.mixedPayoff u i₀ (Function.update (υ t i₀) i₀ (.single b₀)) := by
      linarith [(abs_le.mp h1).1]
    have h2_high :
        GameTheory.mixedPayoff u i₀ (υ t i₀) ≤
          GameTheory.mixedPayoff u i₀ (f t) + Mu * profileDist (υ t i₀) (f t) := by
      linarith [(abs_le.mp h2).2]
    linarith
  have hsum_local :
      ε ≤ ∑ i : ι,
        (GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) -
          GameTheory.mixedPayoff u i (υ t i)) +
        ∑ i : ι, 2 * Mu * profileDist (υ t i) (f t) := by
    have hterm_ge : ∀ i : ι,
        (if i = i₀ then ε else 0) ≤
          (GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) -
            GameTheory.mixedPayoff u i (υ t i)) +
          2 * Mu * profileDist (υ t i) (f t) := by
      intro i
      by_cases hii0 : i = i₀
      · subst hii0
        simp only [↓reduceIte]
        linarith
      · simp only [hii0, ↓reduceIte]
        have hpos_dist : 0 ≤ 2 * Mu * profileDist (υ t i) (f t) :=
          mul_nonneg (mul_nonneg zero_le_two hMu_nonneg) (profileDist_nonneg _ _)
        linarith [hbr_nonneg i]
    calc
      ε = ∑ i : ι, if i = i₀ then ε else 0 := by simp
      _ ≤ ∑ i : ι,
            ((GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) -
              GameTheory.mixedPayoff u i (υ t i)) +
            2 * Mu * profileDist (υ t i) (f t)) :=
          Finset.sum_le_sum fun i _ ↦ hterm_ge i
      _ = ∑ i : ι,
            (GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) -
              GameTheory.mixedPayoff u i (υ t i)) +
          ∑ i : ι, 2 * Mu * profileDist (υ t i) (f t) :=
          Finset.sum_add_distrib
  have hsum_f :
      ε - 4 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ)) ≤
        ∑ i : ι,
          (GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPayoff u i (f t)) := by
    have hdist_sum :
        ∑ i : ι, 2 * Mu * profileDist (υ t i) (f t) ≤
          2 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ)) := by
      calc
        ∑ i : ι, 2 * Mu * profileDist (υ t i) (f t)
          ≤ ∑ _i : ι, 2 * Mu * (C * (Real.log (t : ℝ) / (t : ℝ))) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hcons t ht i) (mul_nonneg zero_le_two hMu_nonneg)
        _ = 2 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
            ring
    have hsum_lip :
        ∑ i : ι,
            (GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) -
              GameTheory.mixedPayoff u i (υ t i)) -
          ∑ i : ι, 2 * Mu * profileDist (υ t i) (f t) ≤
        ∑ i : ι,
          (GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPayoff u i (f t)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun i _ ↦ hlip_i i
    linarith
  have hmpd_i : ∀ i : ι,
      GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
        GameTheory.mixedPayoff u i (f t) - δ ≤
      GameTheory.mixedPotential Φ (Function.update (f t) i (σ (t + 1) i)) -
        GameTheory.mixedPotential Φ (f t) := by
    intro i
    have h := GameTheory.abs_mixed_unilateral_sub_potential_le hex hmpd (f t) i (σ (t + 1) i)
    linarith [(abs_le.mp h).2]
  have hsum_pot :
      (ε - (Fintype.card ι : ℝ) * δ) -
          4 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ)) ≤
        ∑ i : ι,
          (GameTheory.mixedPotential Φ (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPotential Φ (f t)) := by
    have hsum_mpd :
        ∑ i : ι,
            (GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
              GameTheory.mixedPayoff u i (f t)) -
          (Fintype.card ι : ℝ) * δ ≤
        ∑ i : ι,
          (GameTheory.mixedPotential Φ (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPotential Φ (f t)) := by
      calc
        ∑ i : ι,
            (GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
              GameTheory.mixedPayoff u i (f t)) -
          (Fintype.card ι : ℝ) * δ
          = ∑ i : ι,
              (GameTheory.mixedPayoff u i (Function.update (f t) i (σ (t + 1) i)) -
                GameTheory.mixedPayoff u i (f t) - δ) := by
              simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : ι,
              (GameTheory.mixedPotential Φ (Function.update (f t) i (σ (t + 1) i)) -
                GameTheory.mixedPotential Φ (f t)) :=
            Finset.sum_le_sum fun i _ ↦ hmpd_i i
    linarith
  have htay := abs_mixedPotential_succ_sub_firstOrder_le hdfp.empirical Φ t
  have htay_low :
      (1 / ((t : ℝ) + 1)) * ∑ i : ι,
          (GameTheory.mixedPotential Φ (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPotential Φ (f t)) -
        (4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ) / (((t : ℝ) + 1) ^ 2) ≤
      GameTheory.mixedPotential Φ (f (t + 1)) - GameTheory.mixedPotential Φ (f t) := by
    linarith [(abs_le.mp htay).1]
  have herr_comp :
      (1 / ((t : ℝ) + 1)) *
          (4 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ))) +
        (4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ) / (((t : ℝ) + 1) ^ 2) ≤
      K_err * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) := by
    have hlog1 : 1 ≤ Real.log (t : ℝ) := one_le_log_natCast' ht3
    have hlog_nonneg : 0 ≤ Real.log (t : ℝ) := zero_le_one.trans hlog1
    have h1 :
        (1 / ((t : ℝ) + 1)) *
            (4 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ))) ≤
          (4 * (Fintype.card ι : ℝ) * Mu * C) * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) := by
      have hdiv_le : 1 / (((t : ℝ) + 1) * (t : ℝ)) ≤ 1 / ((t : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc
        (1 / ((t : ℝ) + 1)) *
            (4 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ)))
          = (4 * (Fintype.card ι : ℝ) * Mu * C * Real.log (t : ℝ)) *
              (1 / (((t : ℝ) + 1) * (t : ℝ))) := by
              field_simp
        _ ≤ (4 * (Fintype.card ι : ℝ) * Mu * C * Real.log (t : ℝ)) *
              (1 / ((t : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
        _ = (4 * (Fintype.card ι : ℝ) * Mu * C) * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) := by ring
    have h2 :
        (4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ) / (((t : ℝ) + 1) ^ 2) ≤
          (4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ) * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) := by
      have hdiv_le : 1 / (((t : ℝ) + 1) ^ 2) ≤ Real.log (t : ℝ) / ((t : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc
        (4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ) / (((t : ℝ) + 1) ^ 2)
          = (4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ) * (1 / (((t : ℝ) + 1) ^ 2)) := by ring
        _ ≤ (4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ) * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    have h3 :
        (4 * (Fintype.card ι : ℝ) * Mu * C + 4 * ((Fintype.card ι : ℝ) ^ 2) * MΦ) *
            (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) ≤
          K_err * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hlog_nonneg (sq_nonneg _))
      dsimp [K_err]; linarith
    linarith
  have hmul_step :
      (1 / ((t : ℝ) + 1)) *
          ((ε - (Fintype.card ι : ℝ) * δ) -
            4 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ))) ≤
        (1 / ((t : ℝ) + 1)) * ∑ i : ι,
          (GameTheory.mixedPotential Φ (Function.update (f t) i (σ (t + 1) i)) -
            GameTheory.mixedPotential Φ (f t)) :=
    mul_le_mul_of_nonneg_left hsum_pot (one_div_nonneg.mpr ht1_pos.le)
  have hlin_alg :
      (1 / ((t : ℝ) + 1)) *
          ((ε - (Fintype.card ι : ℝ) * δ) -
            4 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ))) =
        (ε - (Fintype.card ι : ℝ) * δ) / ((t : ℝ) + 1) -
          (1 / ((t : ℝ) + 1)) *
            (4 * (Fintype.card ι : ℝ) * Mu * C * (Real.log (t : ℝ) / (t : ℝ))) := by
    ring
  linarith

/-- Lemma 2 (eq. (9), `main.tex:323-332`): for any
$\varepsilon \in \mathbb{R}$ (in particular $\varepsilon \ge 0$), there exist a sequence
$\mathrm{err}(t) = O(\log t / t^2)$ and a time $T \ge 3$ such that whenever
$f_t \notin \Delta_\varepsilon$ ($t \ge T$),
$$\Phi_{\mathrm{mix}}(f_{t+1}) - \Phi_{\mathrm{mix}}(f_t) \ge
  \frac{\varepsilon - N\delta}{t + 1} - \mathrm{err}(t).$$ -/
theorem potential_step_lower_bound [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ : ℝ}
    (hclose : IsClosestPotentialGame u Φ δ)
    {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ)
    (ε : ℝ) :
    ∃ (err : ℕ → ℝ) (T : ℕ),
      Asymptotics.IsBigO Filter.atTop err
        (fun t : ℕ ↦ Real.log (t : ℝ) / ((t : ℝ) ^ 2)) ∧
      ∀ t ≥ T, f t ∉ approxNashSet u ε →
        (ε - (Fintype.card ι : ℝ) * δ) / ((t : ℝ) + 1) - err t ≤
          GameTheory.mixedPotential Φ (f (t + 1)) - GameTheory.mixedPotential Φ (f t) := by
  obtain ⟨K_err, hK_pos, T₀, hT₀3, hquant⟩ :=
    potential_step_lower_bound_quantitative hconn hTB hw hclose hdfp
  refine ⟨fun t : ℕ ↦ K_err * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)), T₀, ?_, ?_⟩
  · rw [Asymptotics.isBigO_iff]
    refine ⟨K_err, Filter.eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩⟩
    have ht3 : 3 ≤ t := hT₀3.trans ht
    have hlog_nonneg : 0 ≤ Real.log (t : ℝ) / ((t : ℝ) ^ 2) :=
      div_nonneg (zero_le_one.trans (one_le_log_natCast' ht3)) (sq_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hK_pos,
      abs_of_nonneg hlog_nonneg]
  · exact fun t ht hnot ↦ hquant ε t ht hnot

/-- Strict one-step potential improvement (eqs. (19)–(20), `main.tex:400-403`):
for any $\delta \in \mathbb{R}$ (in particular $\delta \ge 0$) and $\varepsilon' > 0$, there exists
$T_{\mathrm{inc}} \ge 3$ such that for all $t \ge T_{\mathrm{inc}}$, if
$f_t \notin \Delta_{N\delta + \varepsilon'}$, then
$$\Phi_{\mathrm{mix}}(f_{t+1}) - \Phi_{\mathrm{mix}}(f_t) > \frac{\varepsilon'}{2(t + 1)} > 0.$$ -/
theorem potential_step_strict_increase_of_not_mem_approxNashSet
    [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ : ℝ}
    (hclose : IsClosestPotentialGame u Φ δ)
    {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ)
    {ε' : ℝ} (hε' : 0 < ε') :
    ∃ T_inc : ℕ, 3 ≤ T_inc ∧
      ∀ t ≥ T_inc,
        f t ∉ approxNashSet u ((Fintype.card ι : ℝ) * δ + ε') →
        ε' / (2 * ((t : ℝ) + 1)) <
          GameTheory.mixedPotential Φ (f (t + 1)) - GameTheory.mixedPotential Φ (f t) := by
  obtain ⟨K_err, hK_pos, T₀, hT₀3, hquant⟩ :=
    potential_step_lower_bound_quantitative hconn hTB hw hclose hdfp
  let ε : ℝ := (Fintype.card ι : ℝ) * δ + ε'
  have htendsto :
      Filter.Tendsto (fun t : ℕ ↦ K_err * (Real.log (t : ℝ) / (t : ℝ)))
        Filter.atTop (nhds 0) := by
    have hlog_div :
        Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hcomp :
        Filter.Tendsto (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) Filter.atTop (nhds 0) :=
      hlog_div.comp tendsto_natCast_atTop_atTop
    simpa using hcomp.const_mul K_err
  have hev : ∀ᶠ t : ℕ in Filter.atTop,
      K_err * (Real.log (t : ℝ) / (t : ℝ)) < ε' / 4 :=
    (tendsto_order.mp htendsto).2 (ε' / 4) (by linarith)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₁, hT₁⟩ := hev
  refine ⟨max T₀ T₁, hT₀3.trans (Nat.le_max_left T₀ T₁), fun t ht hnot ↦ ?_⟩
  have htT₀ : T₀ ≤ t := (Nat.le_max_left T₀ T₁).trans ht
  have htT₁ : T₁ ≤ t := (Nat.le_max_right T₀ T₁).trans ht
  have ht3 : 3 ≤ t := hT₀3.trans htT₀
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hq := hquant ε t htT₀ hnot
  have hnum : ε - (Fintype.card ι : ℝ) * δ = ε' := by dsimp [ε]; ring
  rw [hnum] at hq
  have ht1_le_2t : (t : ℝ) + 1 ≤ 2 * (t : ℝ) := by
    have : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
    linarith
  have herr_lt : K_err * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) < ε' / (2 * ((t : ℝ) + 1)) := by
    have h1 :
        K_err * (Real.log (t : ℝ) / ((t : ℝ) ^ 2)) =
          (K_err * (Real.log (t : ℝ) / (t : ℝ))) * (1 / (t : ℝ)) := by ring
    have h2 :
        (K_err * (Real.log (t : ℝ) / (t : ℝ))) * (1 / (t : ℝ)) <
          (ε' / 4) * (1 / (t : ℝ)) :=
      mul_lt_mul_of_pos_right (hT₁ t htT₁) (one_div_pos.mpr ht_pos)
    have h3 : (ε' / 4) * (1 / (t : ℝ)) ≤ ε' / (2 * ((t : ℝ) + 1)) := by
      rw [show (ε' / 4) * (1 / (t : ℝ)) = ε' / (4 * (t : ℝ)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hhalf :
      ε' / ((t : ℝ) + 1) - ε' / (2 * ((t : ℝ) + 1)) = ε' / (2 * ((t : ℝ) + 1)) := by
    field_simp
    ring
  linarith

end PotentialStepLowerBound

end Papers.arxiv_2103_09845
