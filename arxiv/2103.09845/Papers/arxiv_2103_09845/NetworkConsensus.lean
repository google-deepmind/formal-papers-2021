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
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Consensus Tracking Rate of Local Empirical Frequency Estimates

Formalizes Lemma 1 (Proposition 1 of Arefizadeh and Eksin 2019) from
Sarper Aydın, Sina Arefizadeh, and Ceyhun Eksin, *Decentralized Fictitious Play in Near-Potential
Games with Time-Varying Communication Networks* (`arXiv:2103.09845v1`, Section 4.2): under
persistent strong connectivity, bounded communication interval $T_B$, and uniform positive
row-stochastic weight lower bound $\eta$, every agent's local empirical frequency estimate
$\upsilon_{j,t}^i$ tracks the true empirical frequency $f_{j,t}$ at rate $O(\log t / t)$.

## Main declarations

- `exists_profileDist_localEstimate_le_mul_log_div`: quantitative bound
  $\mathrm{profileDist}(\upsilon_t^i, f_t) \le C \log t / t$ for all sufficiently large $t$.
- `localEstimate_weights_sub_empiricalFreq_isBigO`: coordinatewise asymptotic rate
  $|\upsilon_{j,t}^i(a) - f_{j,t}(a)| = O(\log t / t)$ (Lemma 1).
- `stratDist_localEstimate_empiricalFreq_isBigO`,
  `profileDist_localEstimate_empiricalFreq_isBigO`: $\ell^1$ strategy and profile tracking rates
  $O(\log t / t)$.

## Source correspondence

- Lemma 1 (`main.tex:303-305`):
  `localEstimate_weights_sub_empiricalFreq_isBigO`, `stratDist_localEstimate_empiricalFreq_isBigO`,
  `profileDist_localEstimate_empiricalFreq_isBigO`,
  `exists_profileDist_localEstimate_le_mul_log_div`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09845

section TransitionProducts

private noncomputable def stepMat {ι : Type*} (w : ℕ → ι → ι → ι → ℝ)
    (j : ι) (s : ℕ) (i l : ι) : ℝ :=
  w (s + 1) j i l

private noncomputable def backProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℕ → ι → ι → ι → ℝ) (j : ι) : ℕ → ℕ → ι → ι → ℝ
  | 0, _, i, k => if i = k then 1 else 0
  | t + 1, r, i, k =>
    if r ≤ t then
      ∑ l : ι, stepMat w j t i l * backProd w j t r l k
    else
      if i = k then 1 else 0

private lemma backProd_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℕ → ι → ι → ι → ℝ) (j : ι) (r : ℕ) (i k : ι) :
    backProd w j r r i k = if i = k then 1 else 0 := by
  cases r with
  | zero => simp [backProd]
  | succ r => simp [backProd]

private lemma backProd_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℕ → ι → ι → ι → ℝ) (j : ι) {t r : ℕ} (hrt : r ≤ t) (i k : ι) :
    backProd w j (t + 1) r i k = ∑ l : ι, stepMat w j t i l * backProd w j t r l k := by
  simp [backProd, hrt]

private lemma stepMat_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) (s : ℕ) (i l : ι) :
    0 ≤ stepMat w j s i l := by
  obtain ⟨hη0, _, hrow⟩ := hasValidCommWeights_iff.mp hw
  obtain ⟨hpos, hzero, hdiag, _⟩ := hrow (s + 1) j i
  dsimp [stepMat]
  by_cases hji : j = i
  · rw [hdiag l hji]
    split_ifs <;> norm_num
  · by_cases hmem : l ∈ neighbors E i (s + 1) ∨ l = i
    · exact hη0.le.trans (hpos l hji hmem)
    · rw [hzero l hji hmem]

private lemma stepMat_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) (s : ℕ) (i : ι) :
    ∑ l : ι, stepMat w j s i l = 1 :=
  ((hasValidCommWeights_iff.mp hw).2.2 (s + 1) j i).2.2.2

private lemma stepMat_diag_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) (s : ℕ) (i : ι) :
    η ≤ stepMat w j s i i := by
  obtain ⟨_, hη1, hrow⟩ := hasValidCommWeights_iff.mp hw
  obtain ⟨hpos, _, hdiag, _⟩ := hrow (s + 1) j i
  dsimp [stepMat]
  by_cases hji : j = i
  · rw [hdiag i hji]
    simp [hη1.le]
  · exact hpos i hji (Or.inr rfl)

private lemma stepMat_target_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) (s : ℕ) (l : ι) :
    stepMat w j s j l = if l = j then 1 else 0 :=
  ((hasValidCommWeights_iff.mp hw).2.2 (s + 1) j j).2.2.1 l rfl

private lemma backProd_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) {t r : ℕ} (hrt : r ≤ t) (i k : ι) :
    0 ≤ backProd w j t r i k := by
  induction t, hrt using Nat.le_induction generalizing i k with
  | base =>
    rw [backProd_self]
    split_ifs <;> norm_num
  | succ t hrt ih =>
    rw [backProd_succ w j hrt]
    exact Finset.sum_nonneg fun l _ ↦ mul_nonneg (stepMat_nonneg hw j t i l) (ih l k)

private lemma backProd_row_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) {t r : ℕ} (hrt : r ≤ t) (i : ι) :
    ∑ k : ι, backProd w j t r i k = 1 := by
  induction t, hrt using Nat.le_induction generalizing i with
  | base =>
    simp [backProd_self]
  | succ t hrt ih =>
    simp only [backProd_succ w j hrt]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih, mul_one]
    exact stepMat_row_sum hw j t i

private lemma backProd_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) {t r : ℕ} (hrt : r ≤ t) (i k : ι) :
    backProd w j t r i k ≤ 1 := by
  calc
    backProd w j t r i k ≤ ∑ m : ι, backProd w j t r i m :=
      Finset.single_le_sum (fun m _ ↦ backProd_nonneg hw j hrt i m) (Finset.mem_univ k)
    _ = 1 := backProd_row_sum hw j hrt i

private lemma backProd_row_target {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) {t r : ℕ} (hrt : r ≤ t) (k : ι) :
    backProd w j t r j k = if k = j then 1 else 0 := by
  induction t, hrt using Nat.le_induction with
  | base =>
    rw [backProd_self]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  | succ t hrt ih =>
    rw [backProd_succ w j hrt]
    simp [stepMat_target_row hw j t, ih]

private lemma backProd_chapman {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ℕ → ι → ι → ι → ℝ) (j : ι) {t m r : ℕ} (hrm : r ≤ m) (hmt : m ≤ t) (i k : ι) :
    backProd w j t r i k = ∑ l : ι, backProd w j t m i l * backProd w j m r l k := by
  induction t, hmt using Nat.le_induction generalizing i k with
  | base =>
    simp [backProd_self]
  | succ t hmt ih =>
    have hrt : r ≤ t := hrm.trans hmt
    rw [backProd_succ w j hrt]
    simp only [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [backProd_succ w j hmt, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring

private lemma backProd_col_mono_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) {t r : ℕ} (hrt : r ≤ t) (i k : ι) :
    η * backProd w j t r i k ≤ backProd w j (t + 1) r i k := by
  rw [backProd_succ w j hrt]
  calc
    η * backProd w j t r i k ≤ stepMat w j t i i * backProd w j t r i k :=
      mul_le_mul_of_nonneg_right (stepMat_diag_ge hw j t i) (backProd_nonneg hw j hrt i k)
    _ ≤ ∑ l : ι, stepMat w j t i l * backProd w j t r l k :=
      Finset.single_le_sum
        (fun l _ ↦ mul_nonneg (stepMat_nonneg hw j t i l) (backProd_nonneg hw j hrt l k))
        (Finset.mem_univ i)

private lemma backProd_col_ge_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) {t r : ℕ} (hrt : r ≤ t) (m : ℕ) (i k : ι) :
    η ^ m * backProd w j t r i k ≤ backProd w j (t + m) r i k := by
  have hη0 : 0 < η := (hasValidCommWeights_iff.mp hw).1
  induction m with
  | zero => simp
  | succ m ih =>
    have hrtm : r ≤ t + m := hrt.trans (Nat.le_add_right t m)
    calc
      η ^ (m + 1) * backProd w j t r i k
        = η * (η ^ m * backProd w j t r i k) := by ring
      _ ≤ η * backProd w j (t + m) r i k :=
          mul_le_mul_of_nonneg_left ih hη0.le
      _ ≤ backProd w j (t + m + 1) r i k :=
          backProd_col_mono_step hw j hrtm i k

private lemma backProd_edge_window_ge_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) {i l : ι} (hij : i ≠ j) {s τ TB : ℕ}
    (hτ : τ < TB) (hedge : (i, l) ∈ E ((s + 1) + τ)) :
    η ^ TB ≤ backProd w j (s + TB) s i l := by
  obtain ⟨hη0, _, hrow⟩ := hasValidCommWeights_iff.mp hw
  have hji : j ≠ i := Ne.symm hij
  have heq_t : (s + 1) + τ = (s + τ) + 1 := by omega
  rw [heq_t] at hedge
  have hstep_ge : η ≤ stepMat w j (s + τ) i l :=
    (hrow ((s + τ) + 1) j i).1 l hji (Or.inl (mem_neighbors_iff.mpr hedge))
  have hssτ : s ≤ s + τ := Nat.le_add_right s τ
  have hdiag_l : η ^ τ ≤ backProd w j (s + τ) s l l := by
    simpa [backProd_self] using backProd_col_ge_pow hw j le_rfl τ l l
  have h1 : η ^ (τ + 1) ≤ backProd w j (s + τ + 1) s i l := by
    calc
      η ^ (τ + 1) = η * η ^ τ := by ring
      _ ≤ stepMat w j (s + τ) i l * backProd w j (s + τ) s l l :=
          mul_le_mul hstep_ge hdiag_l (pow_nonneg hη0.le τ)
            (stepMat_nonneg hw j (s + τ) i l)
      _ ≤ backProd w j (s + τ + 1) s i l := by
          rw [backProd_succ w j hssτ]
          exact Finset.single_le_sum
            (fun u _ ↦ mul_nonneg (stepMat_nonneg hw j (s + τ) i u)
              (backProd_nonneg hw j hssτ u l))
            (Finset.mem_univ l)
  have hrem : (s + τ + 1) + (TB - (τ + 1)) = s + TB := by omega
  have hssτ1 : s ≤ s + τ + 1 := by omega
  calc
    η ^ TB = η ^ (TB - (τ + 1)) * η ^ (τ + 1) := by
        rw [← pow_add, Nat.sub_add_cancel hτ]
    _ ≤ η ^ (TB - (τ + 1)) * backProd w j (s + τ + 1) s i l :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hη0.le _)
    _ ≤ backProd w j ((s + τ + 1) + (TB - (τ + 1))) s i l :=
        backProd_col_ge_pow hw j hssτ1 (TB - (τ + 1)) i l
    _ = backProd w j (s + TB) s i l := by rw [hrem]

private lemma backProd_col_path_window {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hTB : HasBoundedCommInterval E TB) (hw : HasValidCommWeights E w η)
    (i j : ι) (hpath : Relation.ReflTransGen (fun a b ↦ (a, b) ∈ persistentEdges E) i j) :
    ∃ m : ℕ, ∀ r : ℕ, 1 ≤ r → η ^ (m * TB) ≤ backProd w j (r + m * TB) r i j := by
  have hη0 : 0 < η := (hasValidCommWeights_iff.mp hw).1
  induction hpath using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨0, fun r _ ↦ ?_⟩
    simp [backProd_self]
  | @head a b h_ab _ ih =>
    by_cases haj : a = j
    · subst haj
      refine ⟨0, fun r _ ↦ ?_⟩
      simp [backProd_self]
    · obtain ⟨m₁, hm₁⟩ := ih
      refine ⟨m₁ + 1, fun r hr ↦ ?_⟩
      let s : ℕ := r + m₁ * TB
      have hrs : r ≤ s := Nat.le_add_right r (m₁ * TB)
      have hs_eq : r + (m₁ + 1) * TB = s + TB := by
        dsimp [s]; ring
      have hs1 : 1 ≤ s + 1 := by omega
      obtain ⟨τ, hτ, hedge⟩ := (hasBoundedCommInterval_iff.mp hTB).2 (a, b) h_ab (s + 1) hs1
      rw [hs_eq, backProd_chapman w j hrs (Nat.le_add_right s TB)]
      have hstep_b : η ^ TB ≤ backProd w j (s + TB) s a b :=
        backProd_edge_window_ge_pow hw j haj hτ hedge
      calc
        η ^ ((m₁ + 1) * TB)
          = η ^ TB * η ^ (m₁ * TB) := by
              rw [← pow_add]; congr 1; ring
        _ ≤ backProd w j (s + TB) s a b * backProd w j s r b j :=
              mul_le_mul hstep_b (hm₁ r hr) (pow_nonneg hη0.le _)
                (backProd_nonneg hw j (Nat.le_add_right s TB) a b)
        _ ≤ ∑ l : ι, backProd w j (s + TB) s a l * backProd w j s r l j :=
              Finset.single_le_sum
                (fun l _ ↦ mul_nonneg (backProd_nonneg hw j (Nat.le_add_right s TB) a l)
                  (backProd_nonneg hw j hrs l j))
                (Finset.mem_univ b)

private lemma exists_uniform_block_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η) (j : ι) :
    ∃ B : ℕ, 0 < B ∧ ∀ (r : ℕ), 1 ≤ r → ∀ (i : ι), η ^ B ≤ backProd w j (r + B) r i j := by
  have hη0 : 0 < η := (hasValidCommWeights_iff.mp hw).1
  choose m_of hm_of using fun i : ι ↦
    backProd_col_path_window hTB hw i j (hasConnectedPersistentGraph_iff.mp hconn i j)
  let B : ℕ := max 1 (Finset.univ.sup m_of * TB)
  refine ⟨B, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _), fun r hr i ↦ ?_⟩
  have hmi_le : m_of i * TB ≤ B :=
    (Nat.mul_le_mul_right TB (Finset.le_sup (f := m_of) (Finset.mem_univ i))).trans
      (Nat.le_max_right 1 _)
  have hrem : (r + m_of i * TB) + (B - m_of i * TB) = r + B := by omega
  have hr_mid : r ≤ r + m_of i * TB := Nat.le_add_right r _
  calc
    η ^ B
      = η ^ (B - m_of i * TB) * η ^ (m_of i * TB) := by
          rw [← pow_add, Nat.sub_add_cancel hmi_le]
    _ ≤ η ^ (B - m_of i * TB) * backProd w j (r + m_of i * TB) r i j :=
          mul_le_mul_of_nonneg_left (hm_of i r hr) (pow_nonneg hη0.le _)
    _ ≤ backProd w j ((r + m_of i * TB) + (B - m_of i * TB)) r i j :=
          backProd_col_ge_pow hw j hr_mid (B - m_of i * TB) i j
    _ = backProd w j (r + B) r i j := by rw [hrem]

private lemma one_sub_backProd_block_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) (B : ℕ)
    (hblock : ∀ (r : ℕ), 1 ≤ r → ∀ (i : ι), η ^ B ≤ backProd w j (r + B) r i j)
    (q r : ℕ) (hr : 1 ≤ r) (i : ι) :
    1 - backProd w j (r + q * B) r i j ≤ (1 - η ^ B) ^ q := by
  obtain ⟨hη0, hη1, _⟩ := hasValidCommWeights_iff.mp hw
  induction q generalizing i with
  | zero =>
    simp only [Nat.zero_mul, Nat.add_zero, pow_zero, backProd_self, sub_le_self_iff]
    split_ifs <;> norm_num
  | succ q ih =>
    let r' : ℕ := r + q * B
    have hrr' : r ≤ r' := Nat.le_add_right r (q * B)
    have hr'B : r' ≤ r' + B := Nat.le_add_right r' B
    have heq : r + (q + 1) * B = r' + B := by dsimp [r']; ring
    rw [heq, backProd_chapman w j hrr' hr'B]
    have hsum1 : ∑ l : ι, backProd w j (r' + B) r' i l = 1 :=
      backProd_row_sum hw j hr'B i
    have hdiff_eq :
        1 - ∑ l : ι, backProd w j (r' + B) r' i l * backProd w j r' r l j =
          ∑ l : ι, backProd w j (r' + B) r' i l * (1 - backProd w j r' r l j) := by
      calc
        1 - ∑ l : ι, backProd w j (r' + B) r' i l * backProd w j r' r l j
          = (∑ l : ι, backProd w j (r' + B) r' i l) -
              ∑ l : ι, backProd w j (r' + B) r' i l * backProd w j r' r l j := by rw [hsum1]
        _ = ∑ l : ι, (backProd w j (r' + B) r' i l -
              backProd w j (r' + B) r' i l * backProd w j r' r l j) :=
            (Finset.sum_sub_distrib _ _).symm
        _ = ∑ l : ι, backProd w j (r' + B) r' i l * (1 - backProd w j r' r l j) := by
            refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hdiff_eq]
    have hterm_le : ∀ l : ι,
        backProd w j (r' + B) r' i l * (1 - backProd w j r' r l j) ≤
          (if l = j then 0 else backProd w j (r' + B) r' i l) * (1 - η ^ B) ^ q := by
      intro l
      by_cases hlj : l = j
      · subst hlj
        rw [backProd_row_target hw l hrr' l]
        simp
      · simp only [hlj, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left (ih l) (backProd_nonneg hw j hr'B i l)
    have hsum_nonj :
        ∑ l : ι, (if l = j then 0 else backProd w j (r' + B) r' i l) =
          1 - backProd w j (r' + B) r' i j := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun l : ι ↦ backProd w j (r' + B) r' i l) (Finset.mem_univ j)
      have herase :
          ∑ l : ι, (if l = j then 0 else backProd w j (r' + B) r' i l) =
            ∑ l ∈ Finset.univ.erase j, backProd w j (r' + B) r' i l := by
        rw [← Finset.sum_erase_add Finset.univ
          (fun l : ι ↦ if l = j then 0 else backProd w j (r' + B) r' i l) (Finset.mem_univ j)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun l hl ↦ ?_
        have hlj : l ≠ j := Finset.ne_of_mem_erase hl
        simp [hlj]
      rw [herase]
      linarith [hsplit]
    calc
      ∑ l : ι, backProd w j (r' + B) r' i l * (1 - backProd w j r' r l j)
        ≤ ∑ l : ι, (if l = j then 0 else backProd w j (r' + B) r' i l) * (1 - η ^ B) ^ q :=
          Finset.sum_le_sum fun l _ ↦ hterm_le l
      _ = (∑ l : ι, (if l = j then 0 else backProd w j (r' + B) r' i l)) * (1 - η ^ B) ^ q :=
          (Finset.sum_mul _ _ _).symm
      _ = (1 - backProd w j (r' + B) r' i j) * (1 - η ^ B) ^ q := by rw [hsum_nonj]
      _ ≤ (1 - η ^ B) * (1 - η ^ B) ^ q := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ?_ q)
          · linarith [hblock r' (by omega) i]
          · linarith [pow_le_one₀ hη0.le hη1.le (n := B)]
      _ = (1 - η ^ B) ^ (q + 1) := by ring

private lemma one_sub_backProd_le_pow_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η) (j : ι) (B : ℕ)
    (hblock : ∀ (r : ℕ), 1 ≤ r → ∀ (i : ι), η ^ B ≤ backProd w j (r + B) r i j)
    {t r : ℕ} (hr : 1 ≤ r) (hrt : r ≤ t) (i : ι) :
    1 - backProd w j t r i j ≤ (1 - η ^ B) ^ ((t - r) / B) := by
  obtain ⟨hη0, hη1, _⟩ := hasValidCommWeights_iff.mp hw
  let q : ℕ := (t - r) / B
  let r' : ℕ := r + q * B
  have hrr' : r ≤ r' := Nat.le_add_right r (q * B)
  have hmul : q * B ≤ t - r := Nat.div_mul_le_self (t - r) B
  have hr't : r' ≤ t := by
    calc
      r' = r + q * B := rfl
      _ ≤ r + (t - r) := Nat.add_le_add_left hmul r
      _ = t := Nat.add_sub_of_le hrt
  have hγ_nonneg : 0 ≤ 1 - η ^ B := by
    linarith [pow_le_one₀ hη0.le hη1.le (n := B)]
  rw [backProd_chapman w j hrr' hr't]
  have hsum1 : ∑ l : ι, backProd w j t r' i l = 1 := backProd_row_sum hw j hr't i
  have hlow : ∑ l : ι, backProd w j t r' i l * (1 - (1 - η ^ B) ^ q) ≤
      ∑ l : ι, backProd w j t r' i l * backProd w j r' r l j := by
    refine Finset.sum_le_sum fun l _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (backProd_nonneg hw j hr't i l)
    linarith [one_sub_backProd_block_le hw j B hblock q r hr l]
  have hlhs : ∑ l : ι, backProd w j t r' i l * (1 - (1 - η ^ B) ^ q) =
      1 - (1 - η ^ B) ^ q := by
    rw [← Finset.sum_mul, hsum1, one_mul]
  linarith

end TransitionProducts

section DuhamelAndDecay

private lemma abs_simplex_weights_sub_le_one {X : Type*} [Finite X]
    (s₁ s₂ : Convexity.StdSimplex ℝ X) (a : X) :
    |s₁.weights a - s₂.weights a| ≤ 1 := by
  let _ := Fintype.ofFinite X
  rw [abs_le]
  have h0a : 0 ≤ s₁.weights a := s₁.nonneg a
  have h0b : 0 ≤ s₂.weights a := s₂.nonneg a
  have h1 : s₁.weights a ≤ 1 := by
    calc
      s₁.weights a ≤ ∑ b : X, s₁.weights b :=
        Finset.single_le_sum (fun b _ ↦ s₁.nonneg b) (Finset.mem_univ a)
      _ = 1 := by simp
  have h2 : s₂.weights a ≤ 1 := by
    calc
      s₂.weights a ≤ ∑ b : X, s₂.weights b :=
        Finset.single_le_sum (fun b _ ↦ s₂.nonneg b) (Finset.mem_univ a)
      _ = 1 := by simp
  constructor <;> linarith

private lemma duhamel_expansion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η)
    {A : ι → Type*} [∀ i, Fintype (A i)]
    {u : ι → (∀ j, A j) → ℝ} {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) (j : ι) (a : A j) (t : ℕ) (i : ι) :
    (υ t i j).weights a =
      (∑ k : ι, backProd w j t 0 i k * (υ 0 k j).weights a) +
        ∑ s ∈ Finset.range t,
          backProd w j t (s + 1) i j * ((f (s + 1) j).weights a - (f s j).weights a) := by
  induction t generalizing i with
  | zero =>
    simp [backProd_self]
  | succ t ih =>
    have hstep :
        (υ (t + 1) i j).weights a =
          (∑ l : ι, stepMat w j t i l * (υ t l j).weights a) +
            (if i = j then 1 else 0) * ((f (t + 1) j).weights a - (f t j).weights a) := by
      by_cases hij : i = j
      · subst hij
        have hself_t : (υ t i i).weights a = (f t i).weights a := by
          cases t with
          | zero => rw [hdfp.self_zero]
          | succ t' => rw [hdfp.self_succ]
        rw [hdfp.self_succ t i]
        simp [stepMat_target_row hw i t, hself_t]
      · have hji : j ≠ i := Ne.symm hij
        rw [hdfp.neighbor_succ t i j a hji]
        simp [stepMat, hij]
    rw [hstep]
    simp only [ih, mul_add]
    rw [Finset.sum_add_distrib]
    have h1 :
        ∑ l : ι, stepMat w j t i l * ∑ k : ι, backProd w j t 0 l k * (υ 0 k j).weights a =
          ∑ k : ι, backProd w j (t + 1) 0 i k * (υ 0 k j).weights a := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [backProd_succ w j (Nat.zero_le t), Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have h2 :
        ∑ l : ι, stepMat w j t i l *
            ∑ s ∈ Finset.range t,
              backProd w j t (s + 1) l j * ((f (s + 1) j).weights a - (f s j).weights a) =
          ∑ s ∈ Finset.range t,
            backProd w j (t + 1) (s + 1) i j * ((f (s + 1) j).weights a - (f s j).weights a) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hst : s + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
      rw [backProd_succ w j hst, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [h1, h2, add_assoc]
    congr 1
    rw [Finset.sum_range_succ, backProd_self]

private lemma localEstimate_sub_empiricalFreq_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : TimeVaryingGraph ι} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hw : HasValidCommWeights E w η)
    {A : ι → Type*} [∀ i, Fintype (A i)]
    {u : ι → (∀ j, A j) → ℝ} {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) (j : ι) (a : A j) (t : ℕ) (i : ι) :
    (υ t i j).weights a - (f t j).weights a =
      (∑ k : ι, backProd w j t 0 i k * ((υ 0 k j).weights a - (f 0 j).weights a)) +
        ∑ s ∈ Finset.range t,
          (backProd w j t (s + 1) i j - 1) * ((f (s + 1) j).weights a - (f s j).weights a) := by
  have hf0 : ∑ k : ι, backProd w j t 0 i k * (f 0 j).weights a = (f 0 j).weights a := by
    rw [← Finset.sum_mul, backProd_row_sum hw j (Nat.zero_le t) i, one_mul]
  have htele :
      (f t j).weights a =
        (f 0 j).weights a +
          ∑ s ∈ Finset.range t, ((f (s + 1) j).weights a - (f s j).weights a) := by
    have h := Finset.sum_range_sub (fun s ↦ (f s j).weights a) t
    linarith
  have h1 :
      (∑ k : ι, backProd w j t 0 i k * (υ 0 k j).weights a) -
        ∑ k : ι, backProd w j t 0 i k * (f 0 j).weights a =
        ∑ k : ι, backProd w j t 0 i k * ((υ 0 k j).weights a - (f 0 j).weights a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 :
      (∑ s ∈ Finset.range t,
          backProd w j t (s + 1) i j * ((f (s + 1) j).weights a - (f s j).weights a)) -
        ∑ s ∈ Finset.range t, ((f (s + 1) j).weights a - (f s j).weights a) =
        ∑ s ∈ Finset.range t,
          (backProd w j t (s + 1) i j - 1) * ((f (s + 1) j).weights a - (f s j).weights a) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  have htele' :
      (f t j).weights a =
        (∑ k : ι, backProd w j t 0 i k * (f 0 j).weights a) +
          ∑ s ∈ Finset.range t, ((f (s + 1) j).weights a - (f s j).weights a) := by
    rw [htele, hf0]
  calc
    (υ t i j).weights a - (f t j).weights a
      = ((∑ k : ι, backProd w j t 0 i k * (υ 0 k j).weights a) -
          ∑ k : ι, backProd w j t 0 i k * (f 0 j).weights a) +
          ((∑ s ∈ Finset.range t,
              backProd w j t (s + 1) i j * ((f (s + 1) j).weights a - (f s j).weights a)) -
            ∑ s ∈ Finset.range t, ((f (s + 1) j).weights a - (f s j).weights a)) := by
          rw [duhamel_expansion hw hdfp j a t i, htele']
          ring
    _ = (∑ k : ι, backProd w j t 0 i k * ((υ 0 k j).weights a - (f 0 j).weights a)) +
          ∑ s ∈ Finset.range t,
            (backProd w j t (s + 1) i j - 1) * ((f (s + 1) j).weights a - (f s j).weights a) := by
          rw [h1, h2]

private lemma geom_block_sum_le {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (B q_max : ℕ) :
    ∑ k ∈ Finset.range (q_max * B), γ ^ (k / B) ≤ (B : ℝ) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hgeom : ∀ q : ℕ, ∑ m ∈ Finset.range q, γ ^ m ≤ 1 / (1 - γ) := by
    intro q
    rw [le_div_iff₀ h1γ]
    have hmul : (∑ m ∈ Finset.range q, γ ^ m) * (1 - γ) = 1 - γ ^ q := by
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Finset.sum_range_succ, add_mul, ih]
        ring
    linarith [pow_nonneg hγ0 q]
  have hgroup : ∑ k ∈ Finset.range (q_max * B), γ ^ (k / B) =
      (B : ℝ) * ∑ m ∈ Finset.range q_max, γ ^ m := by
    induction q_max with
    | zero => simp
    | succ q ih =>
      have hsuccB : (q + 1) * B = q * B + B := by ring
      have hsplit : Finset.range ((q + 1) * B) =
          Finset.range (q * B) ∪ Finset.Ico (q * B) ((q + 1) * B) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range (q * B)) (Finset.Ico (q * B) ((q + 1) * B)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range] at hk1
        simp only [Finset.mem_Ico] at hk2
        omega
      rw [hsplit, Finset.sum_union hdisj, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ k ∈ Finset.Ico (q * B) ((q + 1) * B), γ ^ (k / B) = γ ^ q := by
        intro k hk
        simp only [Finset.mem_Ico] at hk
        have hdiv : k / B = q := by
          apply Nat.div_eq_of_lt_le
          · exact hk.1
          · exact hk.2
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico]
      have hlen : (q + 1) * B - q * B = B := by omega
      rw [hlen, nsmul_eq_mul]
  rw [hgroup]
  calc
    (B : ℝ) * ∑ m ∈ Finset.range q_max, γ ^ m
      ≤ (B : ℝ) * (1 / (1 - γ)) := mul_le_mul_of_nonneg_left (hgeom q_max) (Nat.cast_nonneg B)
    _ = (B : ℝ) / (1 - γ) := by ring

private lemma exists_quad_mul_pow_le_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {B : ℕ} (hB : 0 < B) :
    ∃ T₁ : ℕ, ∀ t ≥ T₁, ((t : ℝ) ^ 2) * γ ^ ((t - t / 2) / B) ≤ 1 := by
  let r : ℝ := (1 - γ) / (2 * γ)
  have hr : 0 < r := div_pos (sub_pos.mpr hγ1) (mul_pos zero_lt_two hγ0)
  let c : ℝ := 1 / γ
  have hc_ge : 1 + r ≤ c := by
    have h1 : (1 + r) * γ = (1 + γ) / 2 := by
      dsimp [r]
      field_simp [hγ0.ne']
      ring
    rw [le_div_iff₀ hγ0]
    linarith
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 * (6 * ((B : ℝ) + 1)) ^ 2 / r ^ 3 + 1)
  refine ⟨max 6 (6 * B * M₀), fun t ht ↦ ?_⟩
  let q : ℕ := (t - t / 2) / B
  let k : ℕ := q / 3
  have ht_le_q : (t : ℝ) ≤ 6 * ((B : ℝ) + 1) * ((k : ℝ) + 1) := by
    have h1 : t ≤ 2 * (t - t / 2) := by omega
    have h2 : t - t / 2 < (q + 1) * B := Nat.lt_mul_of_div_lt (Nat.lt_succ_self q) hB
    have h3 : q < 3 * (k + 1) := by dsimp [k]; omega
    have h4 : t ≤ 6 * B * (k + 1) := by
      calc
        t ≤ 2 * (t - t / 2) := h1
        _ ≤ 2 * ((q + 1) * B) := Nat.mul_le_mul_left 2 h2.le
        _ ≤ 2 * ((3 * (k + 1)) * B) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right B h3)
        _ = 6 * B * (k + 1) := by ring
    have h4r : (t : ℝ) ≤ 6 * (B : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h4
    have hB1 : (B : ℝ) ≤ (B : ℝ) + 1 := le_add_of_nonneg_right zero_le_one
    have hk1 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    calc
      (t : ℝ) ≤ 6 * (B : ℝ) * ((k : ℝ) + 1) := h4r
      _ ≤ 6 * ((B : ℝ) + 1) * ((k : ℝ) + 1) := by nlinarith
  have hk_ge : M₀ ≤ k := by
    have ht_ge : 6 * B * M₀ ≤ t := (Nat.le_max_right 6 _).trans ht
    have h2half : t ≤ 2 * (t - t / 2) := by omega
    have h6eq : 6 * B * M₀ = 2 * ((3 * M₀) * B) := by ring
    have hmul_le : (3 * M₀) * B ≤ t - t / 2 := by omega
    have h1 : 3 * M₀ ≤ q := (Nat.le_div_iff_mul_le hB).mpr hmul_le
    dsimp [k]
    omega
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by
    have hM0_pos : (1 : ℝ) ≤ (M₀ : ℝ) := by
      have : (0 : ℝ) ≤ 4 * (6 * ((B : ℝ) + 1)) ^ 2 / r ^ 3 := by positivity
      linarith
    exact hM0_pos.trans (Nat.cast_le.mpr hk_ge)
  have hbern : ((k : ℝ) * r) ^ 3 ≤ c ^ q := by
    have h1 : 1 + (k : ℝ) * r ≤ c ^ k :=
      (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ r) k).trans
        (pow_le_pow_left₀ (by linarith) hc_ge k)
    have h2 : ((k : ℝ) * r) ^ 3 ≤ (c ^ k) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      linarith
    have h3 : (c ^ k) ^ 3 ≤ c ^ q := by
      rw [← pow_mul]
      refine pow_le_pow_right₀ ?_ (by dsimp [k]; omega)
      linarith
    exact h2.trans h3
  have ht2_le : (t : ℝ) ^ 2 ≤ ((k : ℝ) * r) ^ 3 := by
    have hkr_gt : 4 * (6 * ((B : ℝ) + 1)) ^ 2 / r ^ 3 + 1 < (k : ℝ) :=
      hM₀.trans_le (Nat.cast_le.mpr hk_ge)
    have hk1_le : ((k : ℝ) + 1) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by nlinarith
    have ht2_a : (t : ℝ) ^ 2 ≤ (6 * ((B : ℝ) + 1)) ^ 2 * (4 * (k : ℝ) ^ 2) := by
      calc
        (t : ℝ) ^ 2 ≤ (6 * ((B : ℝ) + 1) * ((k : ℝ) + 1)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_q 2
        _ = (6 * ((B : ℝ) + 1)) ^ 2 * ((k : ℝ) + 1) ^ 2 := by ring
        _ ≤ (6 * ((B : ℝ) + 1)) ^ 2 * (4 * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hk1_le (sq_nonneg _)
    have hcube : 4 * (6 * ((B : ℝ) + 1)) ^ 2 ≤ (k : ℝ) * r ^ 3 := by
      have hdiv : 4 * (6 * ((B : ℝ) + 1)) ^ 2 < (k : ℝ) * r ^ 3 :=
        (div_lt_iff₀ (pow_pos hr 3)).mp (by linarith)
      linarith
    calc
      (t : ℝ) ^ 2 ≤ (6 * ((B : ℝ) + 1)) ^ 2 * (4 * (k : ℝ) ^ 2) := ht2_a
      _ = (4 * (6 * ((B : ℝ) + 1)) ^ 2) * (k : ℝ) ^ 2 := by ring
      _ ≤ ((k : ℝ) * r ^ 3) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcube (sq_nonneg _)
      _ = ((k : ℝ) * r) ^ 3 := by ring
  have hcq_pos : 0 < c ^ q := pow_pos (one_div_pos.mpr hγ0) q
  have hγq_eq : γ ^ q = (c ^ q)⁻¹ := by
    dsimp [c]
    rw [one_div, inv_pow, inv_inv]
  change ((t : ℝ) ^ 2) * γ ^ q ≤ 1
  rw [hγq_eq, ← div_eq_mul_inv, div_le_one hcq_pos]
  exact ht2_le.trans hbern

private lemma one_le_log_natCast {t : ℕ} (ht : 3 ≤ t) :
    1 ≤ Real.log (t : ℝ) := by
  have hexp3 : Real.exp 1 ≤ (3 : ℝ) := by
    have := Real.exp_one_lt_d9
    linarith
  have h3t : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  calc
    (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (t : ℝ) := Real.log_le_log (Real.exp_pos 1) (hexp3.trans h3t)

end DuhamelAndDecay

section ConvergenceRate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Quantitative version of Lemma 1 (`main.tex:303-305`): there exist $C > 0$ and $T_0 \ge 3$
such that $\mathrm{profileDist}(\upsilon_t^i, f_t) \le C \log t / t$ for all $t \ge T_0$ and
every agent $i \in \iota$. -/
theorem exists_profileDist_localEstimate_le_mul_log_div
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) :
    ∃ C > 0, ∃ T₀ : ℕ, 3 ≤ T₀ ∧
      ∀ t ≥ T₀, ∀ i : ι, profileDist (υ t i) (f t) ≤ C * (Real.log (t : ℝ) / (t : ℝ)) := by
  by_cases hne : Nonempty ι
  · obtain ⟨hη0, hη1, _⟩ := hasValidCommWeights_iff.mp hw
    choose B_of hB_pos hB_bound using fun j : ι ↦ exists_uniform_block_lower_bound hconn hTB hw j
    let B : ℕ := Finset.univ.sup B_of
    have hB : 0 < B := by
      obtain ⟨j₀⟩ := hne
      exact lt_of_lt_of_le (hB_pos j₀) (Finset.le_sup (f := B_of) (Finset.mem_univ j₀))
    have hB_unif : ∀ (j : ι) (r : ℕ), 1 ≤ r → ∀ (i : ι), η ^ B ≤ backProd w j (r + B) r i j := by
      intro j r hr i
      have hBj : B_of j ≤ B := Finset.le_sup (f := B_of) (Finset.mem_univ j)
      have hrem : (r + B_of j) + (B - B_of j) = r + B := by omega
      calc
        η ^ B = η ^ (B - B_of j) * η ^ B_of j := by rw [← pow_add, Nat.sub_add_cancel hBj]
        _ ≤ η ^ (B - B_of j) * backProd w j (r + B_of j) r i j :=
            mul_le_mul_of_nonneg_left (hB_bound j r hr i) (pow_nonneg hη0.le _)
        _ ≤ backProd w j ((r + B_of j) + (B - B_of j)) r i j :=
            backProd_col_ge_pow hw j (Nat.le_add_right r _) (B - B_of j) i j
        _ = backProd w j (r + B) r i j := by rw [hrem]
    let γ : ℝ := 1 - η ^ B
    have hγ0 : 0 < γ := by
      dsimp [γ]
      linarith [pow_lt_one₀ hη0.le hη1 hB.ne']
    have hγ1 : γ < 1 := by
      dsimp [γ]
      linarith [pow_pos hη0 B]
    obtain ⟨T₁, hT₁⟩ := exists_quad_mul_pow_le_one hγ0 hγ1 hB
    let K_act : ℝ := ∑ j : ι, (Fintype.card (A j) : ℝ)
    let C₀ : ℝ := 2 + (2 * (B : ℝ)) / (1 - γ)
    have hC₀_nonneg : 0 ≤ C₀ :=
      add_nonneg (by norm_num) (div_nonneg (by positivity) (sub_pos.mpr hγ1).le)
    let C : ℝ := K_act * C₀ + 1
    have hC_pos : 0 < C := by
      have : 0 ≤ K_act * C₀ :=
        mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hC₀_nonneg
      dsimp [C]; linarith
    refine ⟨C, hC_pos, max 3 T₁, Nat.le_max_left 3 T₁, fun t ht i ↦ ?_⟩
    have ht3 : 3 ≤ t := (Nat.le_max_left 3 T₁).trans ht
    have ht1 : 1 ≤ t := by omega
    have htT₁ : T₁ ≤ t := (Nat.le_max_right 3 T₁).trans ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hlog1 : 1 ≤ Real.log (t : ℝ) := one_le_log_natCast ht3
    have hcoord : ∀ (j : ι) (a : A j),
        |(υ t i j).weights a - (f t j).weights a| ≤ C₀ * (Real.log (t : ℝ) / (t : ℝ)) := by
      intro j a
      rw [localEstimate_sub_empiricalFreq_eq_sum hw hdfp j a t i]
      have hinit_term :
          |∑ k : ι, backProd w j t 0 i k * ((υ 0 k j).weights a - (f 0 j).weights a)| ≤
            1 / (t : ℝ) := by
        have hsum_le :
            |∑ k : ι, backProd w j t 0 i k * ((υ 0 k j).weights a - (f 0 j).weights a)| ≤
              ∑ k : ι, backProd w j t 0 i k * (if k = j then (0 : ℝ) else 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (backProd_nonneg hw j (Nat.zero_le t) i k)]
          refine mul_le_mul_of_nonneg_left ?_ (backProd_nonneg hw j (Nat.zero_le t) i k)
          by_cases hkj : k = j
          · subst hkj
            simp [hdfp.self_zero k]
          · simp only [hkj, ↓reduceIte]
            exact abs_simplex_weights_sub_le_one (υ 0 k j) (f 0 j) a
        have hsum_eq :
            ∑ k : ι, backProd w j t 0 i k * (if k = j then (0 : ℝ) else 1) =
              1 - backProd w j t 0 i j := by
          have hpt : ∀ k : ι,
              backProd w j t 0 i k * (if k = j then (0 : ℝ) else 1) =
                backProd w j t 0 i k - (if k = j then backProd w j t 0 i j else 0) := by
            intro k
            by_cases hkj : k = j <;> simp [hkj]
          simp_rw [hpt, Finset.sum_sub_distrib, backProd_row_sum hw j (Nat.zero_le t) i]
          rw [Finset.sum_ite_eq' Finset.univ j (fun _ ↦ backProd w j t 0 i j)]
          simp
        have hbp_ge : backProd w j t 1 i j ≤ backProd w j t 0 i j := by
          rw [backProd_chapman w j (Nat.zero_le 1) ht1 i j]
          calc
            backProd w j t 1 i j
              = backProd w j t 1 i j * backProd w j 1 0 j j := by
                  rw [backProd_row_target hw j (Nat.zero_le 1) j]
                  simp
            _ ≤ ∑ l : ι, backProd w j t 1 i l * backProd w j 1 0 l j :=
                Finset.single_le_sum
                  (fun l _ ↦ mul_nonneg (backProd_nonneg hw j ht1 i l)
                    (backProd_nonneg hw j (Nat.zero_le 1) l j))
                  (Finset.mem_univ j)
        have hpow_le : γ ^ ((t - 1) / B) ≤ γ ^ ((t - t / 2) / B) :=
          pow_le_pow_of_le_one hγ0.le hγ1.le (Nat.div_le_div_right (by omega))
        have h1t : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht1
        calc
          |∑ k : ι, backProd w j t 0 i k * ((υ 0 k j).weights a - (f 0 j).weights a)|
            ≤ ∑ k : ι, backProd w j t 0 i k * (if k = j then (0 : ℝ) else 1) := hsum_le
          _ = 1 - backProd w j t 0 i j := hsum_eq
          _ ≤ 1 - backProd w j t 1 i j := sub_le_sub_left hbp_ge 1
          _ ≤ γ ^ ((t - 1) / B) :=
              one_sub_backProd_le_pow_div hw j B (hB_unif j) le_rfl ht1 i
          _ ≤ γ ^ ((t - t / 2) / B) := hpow_le
          _ = 1 * γ ^ ((t - t / 2) / B) := (one_mul _).symm
          _ ≤ (t : ℝ) * γ ^ ((t - t / 2) / B) :=
              mul_le_mul_of_nonneg_right h1t (pow_nonneg hγ0.le _)
          _ = (((t : ℝ) ^ 2) * γ ^ ((t - t / 2) / B)) / (t : ℝ) := by
              field_simp [ht_pos.ne']
          _ ≤ 1 / (t : ℝ) := div_le_div_of_nonneg_right (hT₁ t htT₁) ht_pos.le
      have hterm_le : ∀ s ∈ Finset.range t,
          |(backProd w j t (s + 1) i j - 1) * ((f (s + 1) j).weights a - (f s j).weights a)| ≤
            γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1)) := by
        intro s hs
        have hst : s + 1 ≤ t := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
        have hbp1 : backProd w j t (s + 1) i j ≤ 1 := backProd_le_one hw j hst i j
        have hdiff_bp : |backProd w j t (s + 1) i j - 1| ≤ γ ^ ((t - (s + 1)) / B) := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hbp1)]
          exact one_sub_backProd_le_pow_div hw j B (hB_unif j) (Nat.succ_pos s) hst i
        have hdiff_f : |(f (s + 1) j).weights a - (f s j).weights a| ≤ 1 / ((s : ℝ) + 1) := by
          rw [hdfp.empirical.sub_weights s j a, abs_mul, abs_of_pos (by positivity)]
          calc
            1 / ((s : ℝ) + 1) * |(σ (s + 1) j).weights a - (f s j).weights a|
              ≤ 1 / ((s : ℝ) + 1) * 1 :=
                mul_le_mul_of_nonneg_left
                  (abs_simplex_weights_sub_le_one (σ (s + 1) j) (f s j) a) (by positivity)
            _ = 1 / ((s : ℝ) + 1) := mul_one _
        rw [abs_mul]
        exact mul_le_mul hdiff_bp hdiff_f (abs_nonneg _) (pow_nonneg hγ0.le _)
      let m : ℕ := t / 2
      have hsplit : Finset.range t = Finset.range m ∪ Finset.Ico m t := by
        ext s
        simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m t) := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        simp only [Finset.mem_range] at hs1
        simp only [Finset.mem_Ico] at hs2
        omega
      have hsum1 :
          ∑ s ∈ Finset.range m, γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1)) ≤ 1 / (t : ℝ) := by
        have hterm1 : ∀ s ∈ Finset.range m,
            γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1)) ≤ γ ^ ((t - m) / B) := by
          intro s hs
          have hsm : s + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hs)
          have hexp_le : (t - m) / B ≤ (t - (s + 1)) / B := Nat.div_le_div_right (by omega)
          have hpow_le : γ ^ ((t - (s + 1)) / B) ≤ γ ^ ((t - m) / B) :=
            pow_le_pow_of_le_one hγ0.le hγ1.le hexp_le
          have hs1_le : 1 / ((s : ℝ) + 1) ≤ 1 := by
            rw [div_le_one (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) s]
          calc
            γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1))
              ≤ γ ^ ((t - m) / B) * 1 :=
                mul_le_mul hpow_le hs1_le (by positivity) (pow_nonneg hγ0.le _)
            _ = γ ^ ((t - m) / B) := mul_one _
        calc
          ∑ s ∈ Finset.range m, γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1))
            ≤ ∑ _s ∈ Finset.range m, γ ^ ((t - m) / B) := Finset.sum_le_sum hterm1
          _ = (m : ℝ) * γ ^ ((t - m) / B) := by simp
          _ ≤ (t : ℝ) * γ ^ ((t - m) / B) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.div_le_self t 2))
                (pow_nonneg hγ0.le _)
          _ = (((t : ℝ) ^ 2) * γ ^ ((t - m) / B)) / (t : ℝ) := by
              field_simp [ht_pos.ne']
          _ ≤ 1 / (t : ℝ) :=
              div_le_div_of_nonneg_right (hT₁ t htT₁) ht_pos.le
      have hsum2 :
          ∑ s ∈ Finset.Ico m t, γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1)) ≤
            ((2 * (B : ℝ)) / (1 - γ)) / (t : ℝ) := by
        have hinv_s : ∀ s ∈ Finset.Ico m t, 1 / ((s : ℝ) + 1) ≤ 2 / (t : ℝ) := by
          intro s hs
          simp only [Finset.mem_Ico] at hs
          rw [div_le_div_iff₀ (by positivity) ht_pos]
          have h2m : t ≤ 2 * (s + 1) := by dsimp [m] at hs; omega
          have h2mr : (t : ℝ) ≤ 2 * ((s : ℝ) + 1) := by exact_mod_cast h2m
          linarith
        have hgeom_tail :
            ∑ s ∈ Finset.Ico m t, γ ^ ((t - (s + 1)) / B) ≤ (B : ℝ) / (1 - γ) := by
          have hsub_range :
              ∑ s ∈ Finset.Ico m t, γ ^ ((t - (s + 1)) / B) ≤
                ∑ s ∈ Finset.range t, γ ^ ((t - (s + 1)) / B) :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun s hs ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2)
              fun _ _ _ ↦ pow_nonneg hγ0.le _
          have hrev :
              ∑ s ∈ Finset.range t, γ ^ ((t - (s + 1)) / B) =
                ∑ k ∈ Finset.range t, γ ^ (k / B) := by
            rw [← Finset.sum_range_reflect (fun k ↦ γ ^ (k / B)) t]
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hst : s < t := Finset.mem_range.mp hs
            have heq_sub : t - 1 - s = t - (s + 1) := by omega
            rw [heq_sub]
          let q_max : ℕ := t / B + 1
          have ht_le_block : t ≤ q_max * B :=
            (Nat.lt_mul_of_div_lt (Nat.lt_succ_self (t / B)) hB).le
          have hblock_le :
              ∑ k ∈ Finset.range t, γ ^ (k / B) ≤
                ∑ k ∈ Finset.range (q_max * B), γ ^ (k / B) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht_le_block)
              fun _ _ _ ↦ pow_nonneg hγ0.le _
          exact hsub_range.trans
            (hrev.symm ▸ hblock_le.trans (geom_block_sum_le hγ0.le hγ1 B q_max))
        calc
          ∑ s ∈ Finset.Ico m t, γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1))
            ≤ ∑ s ∈ Finset.Ico m t, γ ^ ((t - (s + 1)) / B) * (2 / (t : ℝ)) :=
              Finset.sum_le_sum fun s hs ↦
                mul_le_mul_of_nonneg_left (hinv_s s hs) (pow_nonneg hγ0.le _)
          _ = (∑ s ∈ Finset.Ico m t, γ ^ ((t - (s + 1)) / B)) * (2 / (t : ℝ)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ((B : ℝ) / (1 - γ)) * (2 / (t : ℝ)) :=
              mul_le_mul_of_nonneg_right hgeom_tail (by positivity)
          _ = ((2 * (B : ℝ)) / (1 - γ)) / (t : ℝ) := by ring
      have hduhamel_sum :
          |∑ s ∈ Finset.range t,
              (backProd w j t (s + 1) i j - 1) * ((f (s + 1) j).weights a - (f s j).weights a)| ≤
            1 / (t : ℝ) + ((2 * (B : ℝ)) / (1 - γ)) / (t : ℝ) := by
        calc
          |∑ s ∈ Finset.range t,
              (backProd w j t (s + 1) i j - 1) * ((f (s + 1) j).weights a - (f s j).weights a)|
            ≤ ∑ s ∈ Finset.range t,
                |(backProd w j t (s + 1) i j - 1) *
                  ((f (s + 1) j).weights a - (f s j).weights a)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ Finset.range t, γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1)) :=
              Finset.sum_le_sum hterm_le
          _ = (∑ s ∈ Finset.range m, γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1))) +
                ∑ s ∈ Finset.Ico m t, γ ^ ((t - (s + 1)) / B) * (1 / ((s : ℝ) + 1)) := by
              rw [hsplit, Finset.sum_union hdisj]
          _ ≤ 1 / (t : ℝ) + ((2 * (B : ℝ)) / (1 - γ)) / (t : ℝ) := add_le_add hsum1 hsum2
      calc
        |(∑ k : ι, backProd w j t 0 i k * ((υ 0 k j).weights a - (f 0 j).weights a)) +
            ∑ s ∈ Finset.range t,
              (backProd w j t (s + 1) i j - 1) * ((f (s + 1) j).weights a - (f s j).weights a)|
          ≤ |∑ k : ι, backProd w j t 0 i k * ((υ 0 k j).weights a - (f 0 j).weights a)| +
              |∑ s ∈ Finset.range t,
                (backProd w j t (s + 1) i j - 1) *
                  ((f (s + 1) j).weights a - (f s j).weights a)| :=
              abs_add_le _ _
        _ ≤ 1 / (t : ℝ) + (1 / (t : ℝ) + ((2 * (B : ℝ)) / (1 - γ)) / (t : ℝ)) :=
              add_le_add hinit_term hduhamel_sum
        _ = C₀ * (1 / (t : ℝ)) := by dsimp [C₀]; ring
        _ ≤ C₀ * (Real.log (t : ℝ) / (t : ℝ)) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog1 ht_pos.le) hC₀_nonneg
    calc
      profileDist (υ t i) (f t)
        = ∑ j : ι, ∑ a : A j, |(υ t i j).weights a - (f t j).weights a| := by
            simp only [profileDist_def, stratDist_def]
      _ ≤ ∑ j : ι, ∑ _a : A j, C₀ * (Real.log (t : ℝ) / (t : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun a _ ↦ hcoord j a
      _ = (K_act * C₀) * (Real.log (t : ℝ) / (t : ℝ)) := by
          simp [K_act, Finset.sum_mul, mul_assoc]
      _ ≤ C * (Real.log (t : ℝ) / (t : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) ?_
          exact div_nonneg (zero_le_one.trans hlog1) ht_pos.le
  · refine ⟨1, zero_lt_one, 3, le_rfl, fun t _ i ↦ (hne ⟨i⟩).elim⟩

/-- Joint profile $\ell^1$ consensus tracking rate (Lemma 1):
$\mathrm{profileDist}(\upsilon_t^i, f_t) = O(\log t / t)$. -/
theorem profileDist_localEstimate_empiricalFreq_isBigO
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) (i : ι) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦ profileDist (υ t i) (f t))
      (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) := by
  obtain ⟨C, _hC, T₀, hT₀3, hbound⟩ :=
    exists_profileDist_localEstimate_le_mul_log_div hconn hTB hw hdfp
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, Filter.eventually_atTop.mpr ⟨T₀, fun t ht ↦ ?_⟩⟩
  have ht3 : 3 ≤ t := hT₀3.trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hlog_nonneg : 0 ≤ Real.log (t : ℝ) / (t : ℝ) :=
    div_nonneg (zero_le_one.trans (one_le_log_natCast ht3)) ht_pos.le
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (profileDist_nonneg _ _),
    abs_of_nonneg hlog_nonneg]
  exact hbound t ht i

/-- Per-agent $\ell^1$ consensus tracking rate (Lemma 1):
$\mathrm{stratDist}(\upsilon_{j,t}^i, f_{j,t}) = O(\log t / t)$. -/
theorem stratDist_localEstimate_empiricalFreq_isBigO
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) (i j : ι) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦ stratDist (υ t i j) (f t j))
      (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) := by
  refine (Asymptotics.IsBigO.of_norm_le fun t ↦ ?_).trans
    (profileDist_localEstimate_empiricalFreq_isBigO hconn hTB hw hdfp i)
  rw [Real.norm_eq_abs, abs_of_nonneg (stratDist_nonneg _ _), profileDist_def]
  exact Finset.single_le_sum (fun k _ ↦ stratDist_nonneg (υ t i k) (f t k)) (Finset.mem_univ j)

/-- Lemma 1 (`main.tex:303-305`): for all agents $i, j \in \iota$
and action $a \in \mathcal{A}_j$, $|\upsilon_{j,t}^i(a) - f_{j,t}(a)| = O(\log t / t)$. -/
theorem localEstimate_weights_sub_empiricalFreq_isBigO
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) (i j : ι) (a : A j) :
    Asymptotics.IsBigO Filter.atTop
      (fun t : ℕ ↦ (υ t i j).weights a - (f t j).weights a)
      (fun t : ℕ ↦ Real.log (t : ℝ) / (t : ℝ)) := by
  refine (Asymptotics.IsBigO.of_norm_le fun t ↦ ?_).trans
    (profileDist_localEstimate_empiricalFreq_isBigO hconn hTB hw hdfp i)
  rw [Real.norm_eq_abs]
  exact abs_weights_sub_le_profileDist (υ t i) (f t) j a

end ConvergenceRate

end Papers.arxiv_2103_09845
