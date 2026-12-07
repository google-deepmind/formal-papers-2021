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
# Counterexamples for Source Discrepancies

Formalizes compiling counterexamples on genuine carriers satisfying all standing paper
assumptions for the four typographical/index issues documented in `README.md#formalization-notes`:

1. **`exists_assumption3_self_weight_inconsistency`** (Assumption 3(i), `main.tex:292`):
   If the uniform lower bound $w_{jl,t}^i \ge \eta > 0$ for all $l \in \mathcal{N}_{i,t} \cup \{i\}$
   is applied without the restriction $j \neq i$, it is incompatible with $w_{ii,t}^i = 1$
   (Assumption 3(ii)) and $\sum_{l \in \mathcal{N}_{i,t} \cup \{i\}} w_{jl,t}^i = 1$
   (Assumption 3(iii)) whenever $\mathcal{N}_{i,t} \neq \emptyset$.
2. **`exists_simultaneous_eq6_counterexample`** (eq. (6), `main.tex:221`):
   If the local estimate update
   $\upsilon_{j,t}^i = \sum_{l \in \mathcal{N}} w_{jl,t}^i \upsilon_{j,t}^l$ is imposed
   simultaneously at time $t$ rather than with the lagged right-hand side $\upsilon_{j,t-1}^l$,
   then on a two-player game satisfying Assumptions 1–4 and $\upsilon_{j,0}^i = f_{j,0}$,
   $\mathcal{E}_t = \emptyset$ at odd steps turns eq. (6) into
   $\upsilon_{j,t}^i = \upsilon_{j,t}^i$, violating Lemma 1 (`main.tex:303-305`).
3. **`exists_existential_delta_trivial_satisfaction`** (Theorem 1, `main.tex:392`):
   If $\delta > 0$ were existentially quantified in the conclusion of Theorem 1 rather than
   fixed as the near-potential parameter of the game $\Gamma$, any finite game would satisfy
   $f_t \in C_{N\delta + \varepsilon}$ trivially for every strategy profile (even non-equilibrium
   profiles outside $C_0$) by choosing $\delta$ larger than the payoff span.
4. **`exists_lemma3_beta_zero_counterexample`** (Lemma 3, `appendix.tex:12`):
   Appendix Lemma 3 (`appendix.tex:11-13`) states that for $\alpha \ge 0$ and $\beta \ge 0$,
   $\|\sigma' - \sigma''\| \le \xi$ for small enough $\xi > 0$ and $\sigma' \in \Delta_\alpha$
   imply $\sigma'' \in \Delta_{\alpha + \beta}$. At $\beta = 0$ (with $\alpha = 0$), for every
   $\xi > 0$ there exist profiles $\sigma' \in \Delta_0$ and $\sigma'' \notin \Delta_{0 + 0}$
   with $\mathrm{profileDist}(\sigma', \sigma'') \le \xi$.

## Main declarations

- `exists_assumption3_self_weight_inconsistency`: counterexample to omitting $j \neq i$ in
  Assumption 3(i).
- `exists_simultaneous_eq6_counterexample`: counterexample to the literal simultaneous time index
  in eq. (6).
- `exists_existential_delta_trivial_satisfaction`: counterexample to existential quantification
  of $\delta > 0$ in Theorem 1.
- `exists_lemma3_beta_zero_counterexample`: counterexample to allowing $\beta = 0$ with
  $\xi > 0$ in Appendix Lemma 3.

## Source correspondence

- Assumption 3(i) (`main.tex:292`): `exists_assumption3_self_weight_inconsistency`.
- Eq. (6) (`main.tex:221`): `exists_simultaneous_eq6_counterexample`.
- Theorem 1 (`main.tex:392`): `exists_existential_delta_trivial_satisfaction`.
- Lemma 3 (`appendix.tex:12`): `exists_lemma3_beta_zero_counterexample`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_09845

section ErrataCounterexamples

/-- Counterexample to omitting $j \neq i$ in Assumption 3(i) (`main.tex:292`): on the
two-agent strongly connected bidirectional graph $\mathcal{E}_t = \{(0, 1), (1, 0)\}$
(satisfying Assumptions 1 and 2 with $T_B = 1$), for every $\eta > 0$ there is no weight family
$w$ satisfying $w_{jl,t}^i \ge \eta$ for all $(j, i, l)$ with $l \in \mathcal{N}_{i,t} \cup \{i\}$
together with $w_{ii,t}^i = 1$ and $\sum_{l \in \iota} w_{jl,t}^i = 1$. -/
theorem exists_assumption3_self_weight_inconsistency :
    ∃ (E : TimeVaryingGraph (Fin 2)),
      HasConnectedPersistentGraph E ∧
      HasBoundedCommInterval E 1 ∧
      ∀ (η : ℝ), 0 < η →
        ¬ ∃ (w : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ),
          (∀ (t : ℕ) (j i l : Fin 2), (l ∈ neighbors E i t ∨ l = i) → η ≤ w t j i l) ∧
          (∀ (t : ℕ) (i : Fin 2), w t i i i = 1) ∧
          (∀ (t : ℕ) (j i : Fin 2), ∑ l : Fin 2, w t j i l = 1) := by
  let E : TimeVaryingGraph (Fin 2) := fun _ ↦ {(0, 1), (1, 0)}
  have hpers : ∀ e ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)), e ∈ persistentEdges E := by
    intro e he
    rw [mem_persistentEdges_iff]
    have heq : {t : ℕ | e ∈ E t} = Set.univ := by
      ext t; simp [E, he]
    rw [heq]
    exact Set.infinite_univ
  refine ⟨E, ?_, ?_, ?_⟩
  · rw [hasConnectedPersistentGraph_iff]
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
  · rintro η hη ⟨w, hlow, hself, hsum⟩
    have h01_nb : (1 : Fin 2) ∈ neighbors E 0 0 := by
      rw [mem_neighbors_iff]
      simp [E]
    have hw01 : η ≤ w 0 0 0 1 := hlow 0 0 0 1 (Or.inl h01_nb)
    have hw00 : w 0 0 0 0 = 1 := hself 0 0
    have htot : w 0 0 0 0 + w 0 0 0 1 = 1 := by
      have := hsum 0 0 0
      simpa [Fin.sum_univ_two] using this
    linarith

/-- Counterexample to the literal simultaneous time index in eq. (6) (`main.tex:221`):
if $\upsilon_{j,t+1}^i = \sum_{l \in \iota} w_{jl,t+1}^i \upsilon_{j,t+1}^l$ is imposed
simultaneously at time $t+1$ instead of with the lagged right-hand side $\upsilon_{j,t}^l$,
then even on a genuine two-player exact potential game satisfying Assumptions 1–4 ($T_B = 2$,
$\eta = 1/2$), best-response actions, and initial agreement $\upsilon_{j,0}^i = f_{j,0}$ for all
$i, j$, the local estimates $\upsilon_{j,t}^i$ fail to converge to $f_{j,t}$ (refuting Lemma 1 at
`main.tex:303-305`): at every odd step $t$, $\mathcal{E}_t = \emptyset$ makes eq. (6) an
identity $\upsilon_{j,t}^i = \upsilon_{j,t}^i$, allowing persistent unit error
$|\upsilon_{1,t}^0(0) - f_{1,t}(0)| = 1$. -/
theorem exists_simultaneous_eq6_counterexample :
    ∃ (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (Φ : (Fin 2 → Fin 2) → ℝ)
      (E : TimeVaryingGraph (Fin 2)) (w : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ)
      (f : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2))
      (υ : ℕ → Fin 2 → MixedProfile (Fin 2) (fun _ ↦ Fin 2))
      (σ : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2)),
      IsPotentialGame u Φ ∧
      HasBoundedPotential Φ ∧
      HasConnectedPersistentGraph E ∧
      HasBoundedCommInterval E 2 ∧
      HasValidCommWeights E w (1 / 2) ∧
      IsEmpiricalFrequencySeq f σ ∧
      (∀ i j : Fin 2, υ 0 i j = f 0 j) ∧
      (∀ (t : ℕ) (i : Fin 2), υ t i i = f t i) ∧
      (∀ (t : ℕ) (i j a : Fin 2),
        (υ (t + 1) i j).weights a =
          ∑ l : Fin 2, w (t + 1) j i l * (υ (t + 1) l j).weights a) ∧
      (∀ (t : ℕ) (i : Fin 2),
        GameTheory.IsBestResponse (GameTheory.mixedPayoff u) i (υ t i) (σ (t + 1) i)) ∧
      (∀ T : ℕ, ∃ t ≥ T, |(υ t 0 1).weights 0 - (f t 1).weights 0| = 1) := by
  let Φ : (Fin 2 → Fin 2) → ℝ :=
    fun a ↦ (if a 0 = 0 then (1 : ℝ) else 0) + (if a 1 = 0 then 1 else 0)
  let u : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun _ ↦ Φ
  let E : TimeVaryingGraph (Fin 2) := fun t ↦ if t % 2 = 0 then {(0, 1), (1, 0)} else ∅
  let w : ℕ → Fin 2 → Fin 2 → Fin 2 → ℝ :=
    fun t j i l ↦
      if j = i then (if l = i then 1 else 0)
      else if t % 2 = 0 then 1 / 2
      else if l = i then 1 else 0
  let s₀ : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.single 0
  let s₁ : Convexity.StdSimplex ℝ (Fin 2) := Convexity.StdSimplex.single 1
  let f : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ _ ↦ s₀
  let σ : ℕ → MixedProfile (Fin 2) (fun _ ↦ Fin 2) := fun _ _ ↦ s₀
  let υ : ℕ → Fin 2 → MixedProfile (Fin 2) (fun _ ↦ Fin 2) :=
    fun t i j ↦ if j = i ∨ t % 2 = 0 then s₀ else s₁
  have hpot : IsPotentialGame u Φ := isPotentialGame_iff.mpr fun _ _ _ ↦ rfl
  have hpers : ∀ e ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)), e ∈ persistentEdges E := by
    intro e he
    rw [mem_persistentEdges_iff, Set.infinite_iff_exists_gt]
    intro n
    refine ⟨2 * (n + 1), ?_, by omega⟩
    have hmod : (2 * (n + 1)) % 2 = 0 := by omega
    simp [E, hmod, he]
  refine ⟨u, Φ, E, w, f, υ, σ, hpot, hasBoundedPotential_of_finite Φ,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hasConnectedPersistentGraph_iff]
    intro i j
    fin_cases i <;> fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (hpers (0, 1) (by simp))
    · exact Relation.ReflTransGen.single (hpers (1, 0) (by simp))
    · exact Relation.ReflTransGen.refl
  · rw [hasBoundedCommInterval_iff]
    refine ⟨by norm_num, fun e he t _ ↦ ?_⟩
    rw [mem_persistentEdges_iff] at he
    obtain ⟨t₀, ht₀⟩ := he.nonempty
    have he_pair : e ∈ ({(0, 1), (1, 0)} : Set (Fin 2 × Fin 2)) := by
      by_cases hmod : t₀ % 2 = 0
      · simpa [E, hmod] using ht₀
      · simp [E, hmod] at ht₀
    by_cases ht_even : t % 2 = 0
    · exact ⟨0, by norm_num, by simp [E, ht_even, he_pair]⟩
    · have ht1_even : (t + 1) % 2 = 0 := by omega
      exact ⟨1, by norm_num, by simp [E, ht1_even, he_pair]⟩
  · rw [hasValidCommWeights_iff]
    refine ⟨by norm_num, by norm_num, fun t j i ↦ ?_⟩
    by_cases ht_even : t % 2 = 0
    · fin_cases j <;> fin_cases i
      · refine ⟨fun _ hne _ ↦ (hne rfl).elim, fun _ hne _ ↦ (hne rfl).elim,
          fun l _ ↦ by fin_cases l <;> simp [w], by simp [w]⟩
      · refine ⟨fun l _ _ ↦ by fin_cases l <;> simp [w, ht_even],
          fun l _ hl ↦ by fin_cases l <;> simp [E, ht_even, mem_neighbors_iff] at hl,
          fun _ hji ↦ by simp at hji, by simp [w, ht_even]⟩
      · refine ⟨fun l _ _ ↦ by fin_cases l <;> simp [w, ht_even],
          fun l _ hl ↦ by fin_cases l <;> simp [E, ht_even, mem_neighbors_iff] at hl,
          fun _ hji ↦ by simp at hji, by simp [w, ht_even]⟩
      · refine ⟨fun _ hne _ ↦ (hne rfl).elim, fun _ hne _ ↦ (hne rfl).elim,
          fun l _ ↦ by fin_cases l <;> simp [w], by simp [w]⟩
    · fin_cases j <;> fin_cases i
      · refine ⟨fun _ hne _ ↦ (hne rfl).elim, fun _ hne _ ↦ (hne rfl).elim,
          fun l _ ↦ by fin_cases l <;> simp [w], by simp [w]⟩
      · refine ⟨fun l _ hl ↦ ?_, fun l _ hl ↦ ?_, fun _ hji ↦ by simp at hji,
          by simp [w, ht_even]⟩
        · have hl1 : l = 1 := by simpa [E, ht_even, mem_neighbors_iff] using hl
          subst hl1; norm_num [w, ht_even]
        · have hl1 : l ≠ 1 := by simpa [E, ht_even, mem_neighbors_iff] using hl
          simp [w, ht_even, hl1]
      · refine ⟨fun l _ hl ↦ ?_, fun l _ hl ↦ ?_, fun _ hji ↦ by simp at hji,
          by simp [w, ht_even]⟩
        · have hl0 : l = 0 := by simpa [E, ht_even, mem_neighbors_iff] using hl
          subst hl0; norm_num [w, ht_even]
        · have hl0 : l ≠ 0 := by simpa [E, ht_even, mem_neighbors_iff] using hl
          simp [w, ht_even, hl0]
      · refine ⟨fun _ hne _ ↦ (hne rfl).elim, fun _ hne _ ↦ (hne rfl).elim,
          fun l _ ↦ by fin_cases l <;> simp [w], by simp [w]⟩
  · rw [isEmpiricalFrequencySeq_iff]
    intro t i a
    have ht1 : ((t : ℝ) + 1) ≠ 0 := by positivity
    simp only [f, σ]
    field_simp [ht1]
  · intro i j
    simp [υ, f]
  · intro t i
    simp [υ, f]
  · intro t i j a
    by_cases ht_even : (t + 1) % 2 = 0
    · fin_cases i <;> fin_cases j <;> simp [υ, w, ht_even]
    · fin_cases i <;> fin_cases j <;> simp [υ, w, ht_even]
  · intro t i z
    let c : Fin 2 := if t % 2 = 0 then 0 else 1
    have hbase : Function.update (υ t i) i (σ (t + 1) i) =
        fun j ↦ Convexity.StdSimplex.single (if j = i then 0 else c) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [σ, s₀]
      · by_cases ht_even : t % 2 = 0
        · simp [υ, c, s₀, ht_even, hji]
        · simp [υ, c, s₁, ht_even, hji]
    have hpure : ∀ b : Fin 2,
        Function.update (υ t i) i (.single b) =
          fun j ↦ Convexity.StdSimplex.single (if j = i then b else c) := by
      intro b
      ext j
      by_cases hjk : j = i
      · subst hjk; simp
      · by_cases ht_even : t % 2 = 0
        · simp [υ, c, s₀, ht_even, hjk]
        · simp [υ, c, s₁, ht_even, hjk]
    rw [GameTheory.mixedPayoff_update_eq_sum]
    have hle_b : ∀ b : Fin 2,
        GameTheory.mixedPayoff u i (Function.update (υ t i) i (.single b)) ≤
          GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) := by
      intro b
      rw [hpure b, hbase, GameTheory.mixedPayoff_single, GameTheory.mixedPayoff_single]
      fin_cases i <;> fin_cases b <;> by_cases ht_even : t % 2 = 0 <;> simp [u, Φ, c, ht_even]
    calc
      ∑ b : Fin 2, z.weights b *
          GameTheory.mixedPayoff u i (Function.update (υ t i) i (.single b))
        ≤ ∑ b : Fin 2, z.weights b *
            GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hle_b b) (z.nonneg b)
      _ = (∑ b : Fin 2, z.weights b) *
            GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) :=
          (Finset.sum_mul _ _ _).symm
      _ = GameTheory.mixedPayoff u i (Function.update (υ t i) i (σ (t + 1) i)) := by simp
  · intro T
    refine ⟨2 * T + 1, by omega, ?_⟩
    have h01 : (1 : Fin 2) ≠ 0 := by decide
    simp [υ, f, s₀, s₁, h01]

/-- Counterexample to existential quantification of $\delta > 0$ in the conclusion of Theorem 1
(`main.tex:392`): on a two-player exact potential coordination game ($N = 2$, true $\delta = 0$)
satisfying all standing Assumptions 1–4, the pure miscoordinated profile $\sigma_{\mathrm{mis}} =
(0, 1)$ does not belong to $C_0$ (for the true parameter $\delta = 0$), yet
$\exists \delta > 0,\, \sigma_{\mathrm{mis}} \in C_{N\delta + \varepsilon}$ holds trivially by
taking $\delta = 1$. -/
theorem exists_existential_delta_trivial_satisfaction :
    ∃ (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (Φ : (Fin 2 → Fin 2) → ℝ)
      (σ_mis : MixedProfile (Fin 2) (fun _ ↦ Fin 2)),
      IsPotentialGame u Φ ∧
      HasBoundedPotential Φ ∧
      σ_mis ∉ potentialLevelSet u Φ 0 0 ∧
      ∀ (ε : ℝ), 0 < ε → ∃ (δ : ℝ), 0 < δ ∧ σ_mis ∈ potentialLevelSet u Φ δ ε := by
  let Φ : (Fin 2 → Fin 2) → ℝ := fun a ↦ if a 0 = a 1 then 1 else 0
  let u : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun _ ↦ Φ
  let a_mis : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 0 else 1
  let σ_mis : MixedProfile (Fin 2) (fun _ ↦ Fin 2) :=
    fun i ↦ Convexity.StdSimplex.single (a_mis i)
  have hpot : IsPotentialGame u Φ := isPotentialGame_iff.mpr fun _ _ _ ↦ rfl
  refine ⟨u, Φ, σ_mis, hpot, hasBoundedPotential_of_finite Φ, ?_, ?_⟩
  · rw [mem_potentialLevelSet_iff]
    have hpot_mis : GameTheory.mixedPotential Φ σ_mis = 0 := by
      rw [show σ_mis = fun j ↦ Convexity.StdSimplex.single (a_mis j) from rfl,
        GameTheory.mixedPotential_single]
      simp [a_mis, Φ]
    have hne0 : (approxNashSet u ((Fintype.card (Fin 2) : ℝ) * 0 + 0)).Nonempty :=
      nonempty_approxNashSet u (by norm_num)
    have hinf_ge :
        (1 / 2 : ℝ) ≤
          sInf (GameTheory.mixedPotential Φ ''
            approxNashSet u ((Fintype.card (Fin 2) : ℝ) * 0 + 0)) := by
      refine le_csInf (hne0.image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_approxNashSet_iff, GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure] at hy
      have hdev0 := hy 0 0
      have hdev1 := hy 0 1
      have hpay_y : GameTheory.mixedPayoff u 0 y = GameTheory.mixedPotential Φ y := by
        simp [GameTheory.mixedPayoff_apply, GameTheory.mixedPotential_apply, u]
      let e2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
        { toFun := fun p i ↦ if i = 0 then p.1 else p.2
          invFun := fun f ↦ (f 0, f 1)
          left_inv := fun p ↦ by ext <;> rfl
          right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
      have hpay_0 :
          GameTheory.mixedPayoff u 0 (Function.update y 0 (.single 0)) =
            (y 1).weights 0 := by
        rw [GameTheory.mixedPayoff_apply, ← e2.sum_comp, Fintype.sum_prod_type]
        simp [e2, Fin.sum_univ_two, u, Φ]
      have hpay_1 :
          GameTheory.mixedPayoff u 0 (Function.update y 0 (.single 1)) =
            (y 1).weights 1 := by
        rw [GameTheory.mixedPayoff_apply, ← e2.sum_comp, Fintype.sum_prod_type]
        simp [e2, Fin.sum_univ_two, u, Φ]
      have htot1 : (y 1).weights 0 + (y 1).weights 1 = 1 := by
        rw [← Fin.sum_univ_two]
        simp
      rw [hpay_y, hpay_0] at hdev0
      rw [hpay_y, hpay_1] at hdev1
      linarith
    linarith
  · intro ε hε
    refine ⟨1, zero_lt_one, ?_⟩
    have huniv :
        approxNashSet u ((Fintype.card (Fin 2) : ℝ) * 1 + ε) = Set.univ := by
      ext σ
      simp only [Set.mem_univ, iff_true]
      rw [mem_approxNashSet_iff, GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure]
      intro i b
      have h1 : GameTheory.mixedPayoff u i (Function.update σ i (.single b)) ≤ 1 := by
        rw [GameTheory.mixedPayoff_apply]
        calc
          ∑ a : Fin 2 → Fin 2, (∏ j, (Function.update σ i (.single b) j).weights (a j)) * u i a
            ≤ ∑ a : Fin 2 → Fin 2,
                (∏ j, (Function.update σ i (.single b) j).weights (a j)) * 1 := by
                refine Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left ?_ ?_
                · simp only [u, Φ]; split_ifs <;> norm_num
                · exact Finset.prod_nonneg fun j _ ↦ (Function.update σ i (.single b) j).nonneg _
          _ = 1 := by
                simp only [mul_one, ← Fintype.prod_sum]
                simp
      have h0 : 0 ≤ GameTheory.mixedPayoff u i σ := by
        rw [GameTheory.mixedPayoff_apply]
        refine Finset.sum_nonneg fun a _ ↦ mul_nonneg ?_ ?_
        · exact Finset.prod_nonneg fun j _ ↦ (σ j).nonneg (a j)
        · simp only [u, Φ]; split_ifs <;> norm_num
      have hcard : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
      linarith
    have hsub := approxNashSet_subset_potentialLevelSet u Φ 1 ε
    rw [huniv] at hsub
    exact hsub (Set.mem_univ σ_mis)

/-- Counterexample to allowing $\beta = 0$ with $\xi > 0$ in Appendix Lemma 3 (`appendix.tex:12`):
on the two-player exact potential coordination game,
for every $\xi > 0$ the pure equilibrium $\sigma' = (0, 0) \in \Delta_0$ and the perturbed profile
$\sigma'' = ((1 - p)\delta_0 + p\delta_1, \delta_0)$ with $p = \min(\xi / 4, 1 / 2) > 0$ satisfy
$\mathrm{profileDist}(\sigma', \sigma'') = 2p \le \xi$, while player $0$ gains $p > 0$ by
deviating to pure action $0$, so $\sigma'' \notin \Delta_{0 + 0}$. -/
theorem exists_lemma3_beta_zero_counterexample :
    ∃ (u : Fin 2 → (Fin 2 → Fin 2) → ℝ) (Φ : (Fin 2 → Fin 2) → ℝ),
      IsPotentialGame u Φ ∧
      HasBoundedPotential Φ ∧
      ∀ (ξ : ℝ), 0 < ξ →
        ∃ (σ' σ'' : MixedProfile (Fin 2) (fun _ ↦ Fin 2)),
          profileDist σ' σ'' ≤ ξ ∧
          σ' ∈ approxNashSet u 0 ∧
          σ'' ∉ approxNashSet u (0 + 0) := by
  let Φ : (Fin 2 → Fin 2) → ℝ := fun a ↦ if a 0 = a 1 then 1 else 0
  let u : Fin 2 → (Fin 2 → Fin 2) → ℝ := fun _ ↦ Φ
  have hpot : IsPotentialGame u Φ := isPotentialGame_iff.mpr fun _ _ _ ↦ rfl
  refine ⟨u, Φ, hpot, hasBoundedPotential_of_finite Φ, ?_⟩
  intro ξ hξ
  let p : ℝ := min (ξ / 4) (1 / 2)
  have hp_pos : 0 < p := lt_min (by positivity) (by norm_num)
  have hp_le_half : p ≤ 1 / 2 := min_le_right _ _
  have hp_le_xi : p ≤ ξ / 4 := min_le_left _ _
  let w'' : Fin 2 →₀ ℝ :=
    Finsupp.equivFunOnFinite.symm (fun k : Fin 2 ↦ if k = 0 then 1 - p else p)
  let s'' : Convexity.StdSimplex ℝ (Fin 2) :=
    { weights := w''
      nonneg := fun k ↦ by
        rcases k with ⟨_ | _ | _, hk⟩
        · have hw0 : w'' 0 = 1 - p := by simp [w'']
          change 0 ≤ w'' 0
          linarith
        · have hw1 : w'' 1 = p := by simp [w'']
          change 0 ≤ w'' 1
          linarith
        · omega
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        simp [w'', Fin.sum_univ_two] }
  let σ' : MixedProfile (Fin 2) (fun _ ↦ Fin 2) :=
    fun _ ↦ Convexity.StdSimplex.single 0
  let σ'' : MixedProfile (Fin 2) (fun _ ↦ Fin 2) :=
    fun i ↦ if i = 0 then s'' else Convexity.StdSimplex.single 0
  refine ⟨σ', σ'', ?_, ?_, ?_⟩
  · rw [profileDist_def, Fin.sum_univ_two]
    have h0 : stratDist (σ' 0) (σ'' 0) = 2 * p := by
      rw [stratDist_def, Fin.sum_univ_two]
      simp only [σ', σ'', ↓reduceIte]
      have hs''0 : s''.weights 0 = 1 - p := by simp [s'', w'']
      have hs''1 : s''.weights 1 = p := by simp [s'', w'']
      simp only [hs''0, hs''1, Convexity.StdSimplex.weights_single, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), sub_sub_cancel, zero_sub,
        abs_neg, abs_of_pos hp_pos]
      ring
    have h1 : stratDist (σ' 1) (σ'' 1) = 0 := by
      simp [σ', σ'']
    linarith
  · rw [mem_approxNashSet_iff, GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure]
    intro i b
    have hupd :
        Function.update σ' i (.single b) =
          fun j ↦ Convexity.StdSimplex.single
            (Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) i b j) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [σ']
      · simp [σ', Function.update_of_ne hji]
    rw [hupd]
    change GameTheory.mixedPayoff u i
        (fun j ↦ Convexity.StdSimplex.single
          (Function.update (fun _ : Fin 2 ↦ (0 : Fin 2)) i b j)) ≤
      GameTheory.mixedPayoff u i (fun j ↦ Convexity.StdSimplex.single (0 : Fin 2)) + 0
    rw [GameTheory.mixedPayoff_single, GameTheory.mixedPayoff_single]
    fin_cases i <;> fin_cases b <;> simp [u, Φ]
  · rw [mem_approxNashSet_iff, GameTheory.isEpsMixedNashEquilibrium_iff_forall_pure]
    intro hmem
    have hdev := hmem 0 0
    have hupd0 :
        Function.update σ'' 0 (.single 0) =
          fun _ : Fin 2 ↦ Convexity.StdSimplex.single (0 : Fin 2) := by
      ext j
      fin_cases j
      · simp
      · simp [σ'']
    have hpay_dev : GameTheory.mixedPayoff u 0 (Function.update σ'' 0 (.single 0)) = 1 := by
      rw [hupd0, GameTheory.mixedPayoff_single]
      simp [u, Φ]
    let e2 : Fin 2 × Fin 2 ≃ (Fin 2 → Fin 2) :=
      { toFun := fun p i ↦ if i = 0 then p.1 else p.2
        invFun := fun f ↦ (f 0, f 1)
        left_inv := fun p ↦ by ext <;> rfl
        right_inv := fun f ↦ by ext i; fin_cases i <;> rfl }
    have hpay_cur : GameTheory.mixedPayoff u 0 σ'' = 1 - p := by
      rw [GameTheory.mixedPayoff_apply, ← e2.sum_comp, Fintype.sum_prod_type]
      simp [e2, Fin.sum_univ_two, u, Φ, σ'', s'', w'']
    rw [hpay_dev, hpay_cur] at hdev
    linarith

end ErrataCounterexamples

end Papers.arxiv_2103_09845
