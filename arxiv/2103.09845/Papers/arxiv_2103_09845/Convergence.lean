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

public import Papers.arxiv_2103_09845.PotentialImprovement

/-!
# Convergence of Decentralized Fictitious Play in Near-Potential Games

Formalizes the main convergence results of Sarper Aydın, Sina Arefizadeh, and Ceyhun Eksin,
*Decentralized Fictitious Play in Near-Potential Games with Time-Varying Communication Networks*
(`arXiv:2103.09845v1`, Section 4.2, Theorem 1 and Corollary 1):

1. **Finite-time entry into approximate potential level sets (`eventually_mem_potentialLevelSet`,
   Theorem 1)**: Under Assumptions 1–4 (`HasConnectedPersistentGraph`,
   `HasBoundedCommInterval`, `HasValidCommWeights`, `HasBoundedPotential`) and
   `IsClosestPotentialGame u Φ δ` ($\delta \ge 0$), for every $\varepsilon > 0$ there exists
   $T_\varepsilon \in \mathbb{N}$ such that $f_t \in C_{N\delta + \varepsilon}$ for all
   $t > T_\varepsilon$.
2. **Asymptotic convergence to $C_{N\delta}$ (`eventually_mem_openNeighborhood`,
   `tendsto_infDist_potentialLevelSet`, Corollary 1)**: Every open
   $\xi$-neighborhood $S_\xi$ ($\xi > 0$) of $C_{N\delta}$ contains $f_t$ for all sufficiently
   large $t$, so $\lim_{t \to \infty} \inf_{z \in C_{N\delta}} \|z - f_t\|_1 = 0$.
3. **Exact potential specialization (`tendsto_infDist_exactPotentialLevelSet`, `main.tex:464`)**:
   When $\delta = 0$ (`IsPotentialGame u Φ`), DFP empirical frequencies converge to $C_0$,
   the potential level set above the minimum Nash equilibrium potential.

## Main declarations

- `eventually_mem_potentialLevelSet`: Theorem 1 (eq. (18)).
- `distToTarget`: $\ell^1$ distance $\inf_{z \in C_{N\delta}} \mathrm{profileDist}(z, \sigma)$
  from a mixed profile $\sigma$ to the target set $C_{N\delta}$.
- `eventually_mem_openNeighborhood`: finite-time entry into every $\xi$-neighborhood $S_\xi$ of
  $C_{N\delta}$ (`main.tex:455`).
- `tendsto_infDist_potentialLevelSet`: Corollary 1 (`main.tex:448-462`).
- `tendsto_infDist_exactPotentialLevelSet`: exact-potential game ($\delta = 0$) specialization
  (`main.tex:464`).
- `exists_nontrivial_closest_potential_dfp_instance`: joint satisfiability witness on a strict
  ($\delta = 1/4 > 0$) near-potential game for Theorem 1 and Corollary 1.

## Source correspondence

- Theorem 1, eqs. (18)–(23) (`main.tex:391-441`): `eventually_mem_potentialLevelSet`.
- Corollary 1 (`main.tex:448-462`): `distToTarget`, `eventually_mem_openNeighborhood`,
  `tendsto_infDist_potentialLevelSet`.
- Exact potential case $\delta = 0$ (`main.tex:464`): `tendsto_infDist_exactPotentialLevelSet`.

## Formalization notes

- In Theorem 1 (`main.tex:392`), the source states *"there exists a time $T_\epsilon$ and
  $\delta > 0$"* where $\delta \ge 0$ is the fixed near-potential parameter of $\Gamma$
  (if $\delta$ were existentially quantified in the conclusion, every finite game would
  satisfy the conclusion trivially by choosing $\delta$ larger than the payoff span). Here
  $\delta \ge 0$ is fixed as the near-potential parameter in `IsClosestPotentialGame u Φ δ`.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_09845

section MainConvergence

private def doublingBlockEnd (T₁ : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 2 * doublingBlockEnd T₁ m + T₁ + 1

private lemma doublingBlockEnd_lt_succ (T₁ m : ℕ) :
    doublingBlockEnd T₁ m < doublingBlockEnd T₁ (m + 1) := by
  simp only [doublingBlockEnd]
  omega

private lemma half_mul_le_sum_shifted_harmonic (T₁ m : ℕ) :
    (m : ℝ) * (1 / 2) ≤
      ∑ k ∈ Finset.range (doublingBlockEnd T₁ m), (1 / (((T₁ + k : ℕ) : ℝ) + 1)) := by
  induction m with
  | zero => simp [doublingBlockEnd]
  | succ m ih =>
    have hlt : doublingBlockEnd T₁ m < doublingBlockEnd T₁ (m + 1) :=
      doublingBlockEnd_lt_succ T₁ m
    have hsplit :
        Finset.range (doublingBlockEnd T₁ (m + 1)) =
          Finset.range (doublingBlockEnd T₁ m) ∪
            Finset.Ico (doublingBlockEnd T₁ m) (doublingBlockEnd T₁ (m + 1)) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj :
        Disjoint (Finset.range (doublingBlockEnd T₁ m))
          (Finset.Ico (doublingBlockEnd T₁ m) (doublingBlockEnd T₁ (m + 1))) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range] at hk1
      simp only [Finset.mem_Ico] at hk2
      omega
    let len : ℕ := doublingBlockEnd T₁ m + T₁ + 1
    have hlen_pos : (0 : ℝ) < (len : ℝ) := by
      have : 0 < len := by dsimp [len]; omega
      exact Nat.cast_pos.mpr this
    have hcard :
        (Finset.Ico (doublingBlockEnd T₁ m) (doublingBlockEnd T₁ (m + 1))).card = len := by
      rw [Nat.card_Ico]
      dsimp [len, doublingBlockEnd]
      omega
    have hterm :
        ∀ k ∈ Finset.Ico (doublingBlockEnd T₁ m) (doublingBlockEnd T₁ (m + 1)),
          1 / (2 * (len : ℝ)) ≤ 1 / (((T₁ + k : ℕ) : ℝ) + 1) := by
      intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hle_nat : T₁ + k + 1 ≤ 2 * len := by
        dsimp [len, doublingBlockEnd] at hk ⊢
        omega
      have hle_real : (((T₁ + k : ℕ) : ℝ) + 1) ≤ 2 * (len : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have hblock :
        (1 / 2 : ℝ) ≤
          ∑ k ∈ Finset.Ico (doublingBlockEnd T₁ m) (doublingBlockEnd T₁ (m + 1)),
            (1 / (((T₁ + k : ℕ) : ℝ) + 1)) := by
      calc
        (1 / 2 : ℝ) = (len : ℝ) * (1 / (2 * (len : ℝ))) := by
            field_simp [hlen_pos.ne']
        _ = ∑ _k ∈ Finset.Ico (doublingBlockEnd T₁ m) (doublingBlockEnd T₁ (m + 1)),
              (1 / (2 * (len : ℝ))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.Ico (doublingBlockEnd T₁ m) (doublingBlockEnd T₁ (m + 1)),
              (1 / (((T₁ + k : ℕ) : ℝ) + 1)) :=
            Finset.sum_le_sum hterm
    rw [hsplit, Finset.sum_union hdisj, Nat.cast_succ, add_mul, one_mul]
    linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ι → Type*} [∀ i, Fintype (A i)]

/-- Theorem 1 (eq. (18), `main.tex:391-441`): under Assumptions 1–4
(`HasConnectedPersistentGraph`, `HasBoundedCommInterval`, `HasValidCommWeights`,
`HasBoundedPotential`) and `IsClosestPotentialGame u Φ δ` ($\delta \ge 0$), for any
$\varepsilon > 0$ there exists $T_\varepsilon \in \mathbb{N}$ such that for all
$t > T_\varepsilon$,
$$f_t \in C_{N\delta + \varepsilon} = \left\{\sigma \in \Delta\mathcal{A}^N \,\middle|\,
  \Phi_{\mathrm{mix}}(\sigma) \ge \inf_{y \in \Delta_{N\delta + \varepsilon}}
  \Phi_{\mathrm{mix}}(y)\right\}.$$ -/
theorem eventually_mem_potentialLevelSet [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ : ℝ}
    (hclose : IsClosestPotentialGame u Φ δ)
    (hbdd : HasBoundedPotential Φ)
    {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T_ε : ℕ, ∀ t > T_ε, f t ∈ potentialLevelSet u Φ δ ε := by
  let ε' : ℝ := ε / 2
  have hε' : 0 < ε' := half_pos hε
  obtain ⟨T_inc, _hT_inc3, hinc⟩ :=
    potential_step_strict_increase_of_not_mem_approxNashSet
      hconn hTB hw hclose hdfp hε'
  have hinf : ∀ T : ℕ, ∃ t ≥ T,
      f t ∈ approxNashSet u ((Fintype.card ι : ℝ) * δ + ε') := by
    intro T
    by_contra hno
    push Not at hno
    let T₁ : ℕ := max T T_inc
    obtain ⟨U_max, hU⟩ := (hasBoundedPotential_iff.mp hbdd).2
    have htele : ∀ M : ℕ,
        (ε' / 4) * ∑ k ∈ Finset.range M, (1 / (((T₁ + k : ℕ) : ℝ) + 1)) ≤
          GameTheory.mixedPotential Φ (f (T₁ + M)) - GameTheory.mixedPotential Φ (f T₁) := by
      intro M
      have hstep : ∀ k ∈ Finset.range M,
          (ε' / 4) * (1 / (((T₁ + k : ℕ) : ℝ) + 1)) ≤
            GameTheory.mixedPotential Φ (f (T₁ + k + 1)) -
              GameTheory.mixedPotential Φ (f (T₁ + k)) := by
        intro k _
        have htk_T : T ≤ T₁ + k := (Nat.le_max_left T T_inc).trans (Nat.le_add_right T₁ k)
        have htk_inc : T_inc ≤ T₁ + k := (Nat.le_max_right T T_inc).trans (Nat.le_add_right T₁ k)
        have hlt := hinc (T₁ + k) htk_inc (hno (T₁ + k) htk_T)
        have hle_div :
            (ε' / 4) * (1 / (((T₁ + k : ℕ) : ℝ) + 1)) ≤
              ε' / (2 * (((T₁ + k : ℕ) : ℝ) + 1)) := by
          rw [show ε' / (2 * (((T₁ + k : ℕ) : ℝ) + 1)) =
              (ε' / 2) * (1 / (((T₁ + k : ℕ) : ℝ) + 1)) by field_simp]
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        exact hle_div.trans hlt.le
      calc
        (ε' / 4) * ∑ k ∈ Finset.range M, (1 / (((T₁ + k : ℕ) : ℝ) + 1))
          = ∑ k ∈ Finset.range M, (ε' / 4) * (1 / (((T₁ + k : ℕ) : ℝ) + 1)) :=
              Finset.mul_sum _ _ _
        _ ≤ ∑ k ∈ Finset.range M,
              (GameTheory.mixedPotential Φ (f (T₁ + k + 1)) -
                GameTheory.mixedPotential Φ (f (T₁ + k))) :=
              Finset.sum_le_sum hstep
        _ = GameTheory.mixedPotential Φ (f (T₁ + M)) - GameTheory.mixedPotential Φ (f T₁) := by
              have hsum :=
                Finset.sum_range_sub (fun k : ℕ ↦ GameTheory.mixedPotential Φ (f (T₁ + k))) M
              simpa [Nat.add_assoc] using hsum
    have hdiv_rate : (0 : ℝ) < ε' / 8 := by linarith
    obtain ⟨m, hm⟩ :=
      exists_nat_gt ((U_max - GameTheory.mixedPotential Φ (f T₁)) / (ε' / 8))
    have hM := htele (doublingBlockEnd T₁ m)
    have hharm := half_mul_le_sum_shifted_harmonic T₁ m
    have hU_M : GameTheory.mixedPotential Φ (f (T₁ + doublingBlockEnd T₁ m)) ≤ U_max :=
      hU (Set.mem_range_self _)
    have hmul_harm :
        (m : ℝ) * (ε' / 8) ≤
          (ε' / 4) * ∑ k ∈ Finset.range (doublingBlockEnd T₁ m),
            (1 / (((T₁ + k : ℕ) : ℝ) + 1)) := by
      calc
        (m : ℝ) * (ε' / 8) = (ε' / 4) * ((m : ℝ) * (1 / 2)) := by ring
        _ ≤ (ε' / 4) * ∑ k ∈ Finset.range (doublingBlockEnd T₁ m),
              (1 / (((T₁ + k : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hharm (by positivity)
    have hgt : U_max - GameTheory.mixedPotential Φ (f T₁) < (m : ℝ) * (ε' / 8) :=
      (div_lt_iff₀ hdiv_rate).mp hm
    linarith
  set Lψ : ℝ := 2 * (∑ a : ∀ j, A j, ∑ i : ι, |u i a|) + 1 with hLψ_def
  have hLψ_pos : 0 < Lψ := by
    have : 0 ≤ ∑ a : ∀ j, A j, ∑ i : ι, |u i a| :=
      Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (u i a)
    dsimp [Lψ]; linarith
  clear_value Lψ
  have hξ_pos : 0 < ε' / Lψ := div_pos hε' hLψ_pos
  obtain ⟨n_step, hn_step⟩ := exists_nat_gt ((2 * (Fintype.card ι : ℝ)) / (ε' / Lψ))
  let T_inv : ℕ := max T_inc n_step
  have hinv : ∀ t ≥ T_inv,
      f t ∈ potentialLevelSet u Φ δ ε → f (t + 1) ∈ potentialLevelSet u Φ δ ε := by
    intro t ht hft
    by_cases hmem' : f t ∈ approxNashSet u ((Fintype.card ι : ℝ) * δ + ε')
    · have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hdist_le : profileDist (f (t + 1)) (f t) ≤ ε' / Lψ := by
        calc
          profileDist (f (t + 1)) (f t)
            ≤ (2 * (Fintype.card ι : ℝ)) / ((t : ℝ) + 1) := hdfp.empirical.profileDist_succ_le t
          _ ≤ ε' / Lψ := by
              rw [div_le_iff₀ ht1_pos]
              have h1 : (2 * (Fintype.card ι : ℝ)) / (ε' / Lψ) < (t : ℝ) + 1 :=
                hn_step.trans
                  (lt_add_of_le_of_pos
                    (Nat.cast_le.mpr ((Nat.le_max_right T_inc n_step).trans ht)) zero_lt_one)
              have h2 : 2 * (Fintype.card ι : ℝ) < ((t : ℝ) + 1) * (ε' / Lψ) :=
                (div_lt_iff₀ hξ_pos).mp h1
              linarith
      have hsucc_nash : f (t + 1) ∈ approxNashSet u ((Fintype.card ι : ℝ) * δ + ε) := by
        have hsum_ε : (Fintype.card ι : ℝ) * δ + ε' + ε' = (Fintype.card ι : ℝ) * δ + ε := by
          dsimp [ε']; ring
        rw [hLψ_def, profileDist_symm] at hdist_le
        rw [← hsum_ε]
        exact approxNash_perturb_of_le_div u
          (α := (Fintype.card ι : ℝ) * δ + ε') (β := ε') hdist_le hmem'
      exact approxNashSet_subset_potentialLevelSet u Φ δ ε hsucc_nash
    · have ht_inc : T_inc ≤ t := (Nat.le_max_left T_inc n_step).trans ht
      have hstep_pos :
          0 < GameTheory.mixedPotential Φ (f (t + 1)) - GameTheory.mixedPotential Φ (f t) := by
        have h1 := hinc t ht_inc hmem'
        have h2 : 0 < ε' / (2 * ((t : ℝ) + 1)) := by positivity
        linarith
      rw [mem_potentialLevelSet_iff] at hft ⊢
      generalize sInf (GameTheory.mixedPotential Φ ''
        approxNashSet u ((Fintype.card ι : ℝ) * δ + ε)) = m_lvl at hft ⊢
      linarith
  obtain ⟨t₀, ht₀_ge, ht₀_mem'⟩ := hinf T_inv
  have ht₀_pot : f t₀ ∈ potentialLevelSet u Φ δ ε := by
    have hε_le : (Fintype.card ι : ℝ) * δ + ε' ≤ (Fintype.card ι : ℝ) * δ + ε := by
      dsimp [ε']; linarith
    exact approxNashSet_subset_potentialLevelSet u Φ δ ε (approxNashSet_mono hε_le ht₀_mem')
  have hstay : ∀ k : ℕ, f (t₀ + k) ∈ potentialLevelSet u Φ δ ε := by
    intro k
    induction k with
    | zero => simpa using ht₀_pot
    | succ k ih =>
      rw [← Nat.add_assoc]
      exact hinv (t₀ + k) (ht₀_ge.trans (Nat.le_add_right t₀ k)) ih
  refine ⟨t₀, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt ht
  exact hstay (k + 1)

/-- $\ell^1$ distance $\inf_{z \in C_{N\delta}} \mathrm{profileDist}(z, \sigma)$ from a mixed
strategy profile $\sigma$ to the target set $C_{N\delta}$ (`main.tex:459-461`). -/
@[expose] noncomputable def distToTarget (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ)
    (δ : ℝ) (σ : MixedProfile ι A) : ℝ :=
  sInf {d : ℝ | ∃ z ∈ potentialLevelSet u Φ δ 0, d = profileDist z σ}

/-- Definitional equality for `distToTarget`. -/
theorem distToTarget_def (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ)
    (δ : ℝ) (σ : MixedProfile ι A) :
    distToTarget u Φ δ σ =
      sInf {d : ℝ | ∃ z ∈ potentialLevelSet u Φ δ 0, d = profileDist z σ} :=
  rfl

/-- `distToTarget u Φ δ σ` is always non-negative. -/
theorem distToTarget_nonneg (u : ι → (∀ j, A j) → ℝ) (Φ : (∀ j, A j) → ℝ)
    (δ : ℝ) (σ : MixedProfile ι A) :
    0 ≤ distToTarget u Φ δ σ := by
  refine Real.sInf_nonneg ?_
  rintro d ⟨z, _, rfl⟩
  exact profileDist_nonneg z σ

/-- If $\sigma \in S_\xi$ (`openNeighborhood u Φ δ ξ`), then `distToTarget u Φ δ σ < ξ`. -/
theorem distToTarget_lt_of_mem_openNeighborhood
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ ξ : ℝ}
    {σ : MixedProfile ι A} (hσ : σ ∈ openNeighborhood u Φ δ ξ) :
    distToTarget u Φ δ σ < ξ := by
  rw [mem_openNeighborhood_iff] at hσ
  obtain ⟨z, hz, hdist⟩ := hσ
  have hbdd :
      BddBelow {d : ℝ | ∃ z' ∈ potentialLevelSet u Φ δ 0, d = profileDist z' σ} := by
    refine ⟨0, ?_⟩
    rintro d ⟨z', _, rfl⟩
    exact profileDist_nonneg z' σ
  have hle :
      distToTarget u Φ δ σ ≤ profileDist z σ :=
    csInf_le hbdd ⟨z, hz, rfl⟩
  rw [profileDist_symm] at hdist
  linarith

/-- Finite-time entry into every $\xi$-neighborhood $S_\xi$ of $C_{N\delta}$
(`main.tex:455`). -/
theorem eventually_mem_openNeighborhood [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ : ℝ}
    (hclose : IsClosestPotentialGame u Φ δ)
    (hbdd : HasBoundedPotential Φ)
    {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ T_ξ : ℕ, ∀ t > T_ξ, f t ∈ openNeighborhood u Φ δ ξ := by
  have hA_ne : ∀ i : ι, Nonempty (A i) := fun i ↦ by
    obtain ⟨_, a, _⟩ := ‹Nonempty (Σ i : ι, (∀ j, A j) × A i)›
    exact ⟨a i⟩
  obtain ⟨q, hq_pos, hsub⟩ :=
    exists_rat_potentialLevelSet_subset_openNeighborhood u Φ hclose.nonneg hξ
  have hq_inv_pos : 0 < 1 / (q : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hq_pos)
  obtain ⟨T_ξ, hT⟩ :=
    eventually_mem_potentialLevelSet hconn hTB hw hclose hbdd hdfp hq_inv_pos
  exact ⟨T_ξ, fun t ht ↦ hsub (hT t ht)⟩

/-- Corollary 1 (`main.tex:448-462`): under Assumptions 1–4 and
`IsClosestPotentialGame u Φ δ`, the DFP empirical frequency trajectory
$\{f_t\}_{t \ge 0}$ converges in $\ell^1$ distance to $C_{N\delta}$:
$$\lim_{t \to \infty} \inf_{z \in C_{N\delta}} \mathrm{profileDist}(z, f_t) = 0.$$ -/
theorem tendsto_infDist_potentialLevelSet [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ} {δ : ℝ}
    (hclose : IsClosestPotentialGame u Φ δ)
    (hbdd : HasBoundedPotential Φ)
    {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) :
    Filter.Tendsto (fun t : ℕ ↦ distToTarget u Φ δ (f t)) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ξ hξ
  obtain ⟨T_ξ, hT⟩ :=
    eventually_mem_openNeighborhood hconn hTB hw hclose hbdd hdfp (half_pos hξ)
  refine ⟨T_ξ + 1, fun t ht ↦ ?_⟩
  have ht_gt : T_ξ < t := Nat.lt_of_succ_le ht
  have hnonneg : 0 ≤ distToTarget u Φ δ (f t) := distToTarget_nonneg u Φ δ (f t)
  have hlt : distToTarget u Φ δ (f t) < ξ / 2 :=
    distToTarget_lt_of_mem_openNeighborhood (hT t ht_gt)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  linarith

/-- Exact-potential specialization ($\delta = 0$, `main.tex:464`): in an exact potential game
`IsPotentialGame u Φ`, DFP empirical frequencies converge to $C_0$, the set of strategy profiles
whose potential is at least the minimum potential over Nash equilibria $\Delta_0$. -/
theorem tendsto_infDist_exactPotentialLevelSet [Nonempty (Σ i : ι, (∀ j, A j) × A i)]
    {E : TimeVaryingGraph ι} {TB : ℕ} {w : ℕ → ι → ι → ι → ℝ} {η : ℝ}
    (hconn : HasConnectedPersistentGraph E) (hTB : HasBoundedCommInterval E TB)
    (hw : HasValidCommWeights E w η)
    {u : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ}
    (hpot : IsPotentialGame u Φ)
    (hbdd : HasBoundedPotential Φ)
    {f σ : ℕ → MixedProfile ι A} {υ : ℕ → ι → MixedProfile ι A}
    (hdfp : IsDFPTrajectory u w f υ σ) :
    Filter.Tendsto (fun t : ℕ ↦ distToTarget u Φ 0 (f t)) Filter.atTop (nhds 0) := by
  have hclose : IsClosestPotentialGame u Φ 0 :=
    isClosestPotentialGame_iff.mpr
      ⟨u, isPotentialGame_iff.mp hpot, by simp [GameTheory.maxPairwiseDiff_self]⟩
  exact tendsto_infDist_potentialLevelSet hconn hTB hw hclose hbdd hdfp

/-- Joint satisfiability witness for Theorem 1 (`eventually_mem_potentialLevelSet`) and
Corollary 1 (`tendsto_infDist_potentialLevelSet`) on a genuine strict near-potential game
($\delta = 1/4 > 0$, admitting no exact potential function) with two players, two actions each,
and a bidirectional two-node communication network. -/
theorem exists_nontrivial_closest_potential_dfp_instance :
    ∃ (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (Φ : (Fin 2 → Fin 2) → ℝ) (δ : ℝ)
      (E : TimeVaryingGraph (Fin 2)) (w : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (f : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2))
      (υ : ℕ → Fin 2 → MixedProfile (Fin 2) (fun _ ↦ Fin 2))
      (σ : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2)),
      0 < δ ∧
      (¬ ∃ Ψ : (Fin 2 → Fin 2) → ℝ, IsPotentialGame u Ψ) ∧
      IsClosestPotentialGame u Φ δ ∧
      HasConnectedPersistentGraph E ∧
      HasBoundedCommInterval E 1 ∧
      HasValidCommWeights E w (1 / 2) ∧
      HasBoundedPotential Φ ∧
      IsDFPTrajectory u w f υ σ := by
  let Φ : (Fin 2 → Fin 2) → ℝ := fun a ↦ if a 0 = a 1 then 1 else 0
  let u : Fin 2 → (Fin 2 → Fin 2) → ℝ :=
    fun i a ↦ Φ a + if i = 0 ∧ a 0 = 0 ∧ a 1 = 1 then (1 / 4 : ℝ) else 0
  let E : TimeVaryingGraph (Fin 2) := fun _ ↦ {(0, 1), (1, 0)}
  let w : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun _ j i l ↦ if j = i then (if l = i then 1 else 0) else 1 / 2
  let s₀ : MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ ↦ Convexity.StdSimplex.single 0
  let f : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ ↦ s₀
  let υ : ℕ → Fin 2 → MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ _ ↦ s₀
  let σ : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ ↦ s₀
  refine ⟨u, Φ, 1 / 4, E, w, f, υ, σ, by norm_num, ?_, ?_, ?_, ?_, ?_,
    hasBoundedPotential_of_finite Φ, ?_⟩
  · rintro ⟨Ψ, hΨ⟩
    rw [isPotentialGame_iff] at hΨ
    let a00 : Fin 2 → Fin 2 := fun _ ↦ 0
    let a10 : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 1 else 0
    let a11 : Fin 2 → Fin 2 := fun _ ↦ 1
    let a01 : Fin 2 → Fin 2 := fun j ↦ if j = 0 then 0 else 1
    have h1 := hΨ (i := 0) a00 1
    have h2 := hΨ (i := 1) a10 1
    have h3 := hΨ (i := 0) a11 0
    have h4 := hΨ (i := 1) a01 0
    have hu1 : Function.update a00 0 1 = a10 := by ext j; fin_cases j <;> rfl
    have hu2 : Function.update a10 1 1 = a11 := by ext j; fin_cases j <;> rfl
    have hu3 : Function.update a11 0 0 = a01 := by ext j; fin_cases j <;> rfl
    have hu4 : Function.update a01 1 0 = a00 := by ext j; fin_cases j <;> rfl
    rw [hu1] at h1; rw [hu2] at h2; rw [hu3] at h3; rw [hu4] at h4
    simp only [u, Φ, a00, a10, a11, a01] at h1 h2 h3 h4
    norm_num at h1 h2 h3 h4
    linarith
  · rw [isClosestPotentialGame_iff]
    refine ⟨fun _ ↦ Φ, fun _ _ _ ↦ rfl, ?_⟩
    rw [GameTheory.maxPairwiseDiff_le_iff]
    intro i a a'
    fin_cases i <;> fin_cases a'
    all_goals
      have h0 : a 0 = 0 ∨ a 0 = 1 := by omega
      have h1 : a 1 = 0 ∨ a 1 = 1 := by omega
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;>
        simp [u, Φ, h0, h1, Function.update]
  · rw [hasConnectedPersistentGraph_iff]
    have hpers : ∀ e ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)), e ∈ persistentEdges E := by
      intro e he
      rw [mem_persistentEdges_iff]
      have heq : {t : ℕ | e ∈ E t} = Set.univ := by
        ext t; simp [E, he]
      rw [heq]
      exact Set.infinite_univ
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (hpers (0, 1) (by simp))
    · exact Relation.ReflTransGen.single (hpers (1, 0) (by simp))
    · exact Relation.ReflTransGen.refl
  · rw [hasBoundedCommInterval_iff]
    refine ⟨Nat.zero_lt_one, fun e he t _ ↦ ⟨0, Nat.zero_lt_one, ?_⟩⟩
    rw [mem_persistentEdges_iff] at he
    obtain ⟨t₀, ht₀⟩ := he.nonempty
    simpa [E] using ht₀
  · rw [hasValidCommWeights_iff]
    refine ⟨by norm_num, by norm_num, fun t j i ↦ ?_⟩
    fin_cases j <;> fin_cases i
    · refine ⟨fun l hne _ ↦ (hne rfl).elim, fun l hne _ ↦ (hne rfl).elim,
        fun l _ ↦ by fin_cases l <;> simp [w], by simp [w]⟩
    · refine ⟨fun l _ _ ↦ by fin_cases l <;> simp [w],
        fun l _ hl ↦ by fin_cases l <;> simp [E, mem_neighbors_iff] at hl,
        fun _ hji ↦ by simp at hji, by simp [w]⟩
    · refine ⟨fun l _ _ ↦ by fin_cases l <;> simp [w],
        fun l _ hl ↦ by fin_cases l <;> simp [E, mem_neighbors_iff] at hl,
        fun _ hji ↦ by simp at hji, by simp [w]⟩
    · refine ⟨fun l hne _ ↦ (hne rfl).elim, fun l hne _ ↦ (hne rfl).elim,
        fun l _ ↦ by fin_cases l <;> simp [w], by simp [w]⟩
  · refine
      { empirical := isEmpiricalFrequencySeq_iff.mpr fun t i a ↦ ?_
        self_zero := fun _ ↦ rfl
        self_succ := fun _ _ ↦ rfl
        neighbor_succ := fun t i j a hji ↦ ?_
        bestResponse := fun t i z ↦ ?_ }
    · have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
      simp only [f, σ]
      field_simp [ht1]
    · fin_cases i <;> fin_cases j <;> simp at hji
      · simp [υ, w, s₀]
      · simp [υ, w, s₀]
    · have hbase : Function.update (υ t i) i (σ (t + 1) i) =
          fun j ↦ Convexity.StdSimplex.single (0 : Fin 2) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [σ, s₀]
        · simp [υ, s₀, Function.update_of_ne hji]
      have hpure : ∀ b : Fin 2,
          Function.update (υ t i) i (.single b) =
            fun j ↦ Convexity.StdSimplex.single
              (Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) i b j) := by
        intro b
        ext j
        by_cases hjk : j = i
        · subst hjk; simp
        · simp [υ, s₀, Function.update_of_ne hjk]
      rw [GameTheory.mixedPayoff_update_eq_sum]
      have hle_b : ∀ b : Fin 2,
          GameTheory.mixedPayoff u i (Function.update (υ t i) i (.single b)) ≤
            GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) := by
        intro b
        rw [hpure b, hbase, GameTheory.mixedPayoff_single, GameTheory.mixedPayoff_single]
        fin_cases i <;> fin_cases b <;> simp [u, Φ]
      calc
        ∑ b : Fin 2, z.weights b *
            GameTheory.mixedPayoff u i (Function.update (υ t i) i (.single b))
          ≤ ∑ b : Fin 2, z.weights b *
              GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) :=
            Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hle_b b) (z.nonneg b)
        _ = (∑ b : Fin 2, z.weights b) *
              GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) :=
            (Finset.sum_mul _ _ _).symm
        _ = GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) := by
            simp

end MainConvergence

end Papers.arxiv_2103_09845
