module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajad Khodadadian, Mohamed Nafea, AmirEmad
   Ghassami, Negar Kiyavash, "Information Theoretic Measures for Fairness-aware Feature
   Selection", arXiv:2106.00772 (v2), https://arxiv.org/abs/2106.00772. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.ShapleyUniqueness
import Mathlib.Tactic

/-!
# Cooperative Game Theory, Shapley Value, and Young's Uniqueness Theorem

This module formalizes the cooperative game theory and Shapley value aggregation framework from
Section 3 and Appendices E–G of Khodadadian, Nafea, Ghassami, and Kiyavash, *"Information
Theoretic Measures for Fairness-aware Feature Selection"* (`arXiv:2106.00772v2`), built directly on
the canonical cooperative game carriers in `PaperLib.Optimization.GameTheory.ShapleyUniqueness`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2106_00772.shapleyWeight`, `Papers.arxiv_2106_00772.shapleyValue`,
  `Papers.arxiv_2106_00772.IsGrounded`, `Papers.arxiv_2106_00772.IsEfficient`,
  `Papers.arxiv_2106_00772.unanimityGame`, `Papers.arxiv_2106_00772.harsanyiDividend`:
  transparent abbreviations for the canonical `CooperativeGame` carriers.
- `Papers.arxiv_2106_00772.shapleyValue_sub_apply`,
  `Papers.arxiv_2106_00772.shapleyValue_mul_const`,
  `Papers.arxiv_2106_00772.shapleyValue_nonneg_of_monotone`,
  `Papers.arxiv_2106_00772.shapleyValue_compl_sub`,
  `Papers.arxiv_2106_00772.shapleyValue_le_of_dominant_player`: paper-specific algebraic,
  monotonicity, complement-game change-of-variables, and dominant-player comparison theorems.
- `Papers.arxiv_2106_00772.GroundedGame`,
  `Papers.arxiv_2106_00772.groundedShapleyValue`,
  `Papers.arxiv_2106_00772.IsSymmetricAggregation`,
  `Papers.arxiv_2106_00772.IsEfficientAggregation`,
  `Papers.arxiv_2106_00772.IsMonotoneAggregation`: grounded cooperative games, the Shapley
  aggregation operator on grounded games, and Young's three axioms (symmetry, efficiency, and
  strong monotonicity).
- `Papers.arxiv_2106_00772.eq_groundedShapleyValue_of_symmetric_efficient_monotone`,
  `Papers.arxiv_2106_00772.isSymmetric_isEfficient_isMonotone_iff`,
  `Papers.arxiv_2106_00772.existsUnique_shapleyValue_young`: Young's (1985) axiomatic
  uniqueness theorem characterizing the Shapley value as the unique aggregation operator on
  grounded cooperative games satisfying symmetry, efficiency, and strong monotonicity.

## Source correspondence

- Section 3, Definition 5: `shapleyWeight`, `shapleyValue`.
- Section 3, Lemma 3: `GroundedGame`, `groundedShapleyValue`,
  `IsSymmetricAggregation`, `IsEfficientAggregation`, `IsMonotoneAggregation`,
  `isSymmetricAggregation_groundedShapleyValue`, `isEfficientAggregation_groundedShapleyValue`,
  `isMonotoneAggregation_groundedShapleyValue`,
  `eq_groundedShapleyValue_of_symmetric_efficient_monotone`,
  `isSymmetric_isEfficient_isMonotone_iff`, `existsUnique_shapleyValue_young`.
- Appendix E: `shapleyValue_nonneg_of_monotone`.
- Appendix F and Appendix G: `shapleyValue_compl_sub`, `shapleyValue_le_of_dominant_player`.

## Formalization Notes

In Lemma 3, the standard cooperative game theory standing condition $v(\emptyset) = 0$
(`CooperativeGame.IsGrounded`) is implicit for the efficiency identity
$\sum_{i \in [n]} \phi_i(v) = v([n])$, and Young's characterization is formalized directly on the
subtype `GroundedGame ι` of grounded cooperative games.
-/

public section

namespace Papers.arxiv_2106_00772

variable {ι : Type*}

/-! ### Canonical cooperative game abbreviations -/

/-- The combinatorial Shapley weight $\frac{s!(n - s - 1)!}{n!}$ for a coalition of size $s$ in a
game with $n$ players. -/
noncomputable abbrev shapleyWeight := CooperativeGame.shapleyWeight

/-- The Shapley value $\phi_i(v)$ of player $i \in \iota$ for a characteristic function
$v : \mathcal{P}(\iota) \to \mathbb{R}$. -/
noncomputable abbrev shapleyValue [Fintype ι] [DecidableEq ι] (v : Finset ι → ℝ) (i : ι) : ℝ :=
  CooperativeGame.shapleyValue v i

/-- Definitional unfolding of `shapleyValue` to `CooperativeGame.shapleyValue`. -/
lemma shapleyValue_def [Fintype ι] [DecidableEq ι] (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i = CooperativeGame.shapleyValue v i := rfl

/-- Explicit coalition-sum expansion of `shapleyValue`. -/
theorem shapleyValue_apply [Fintype ι] [DecidableEq ι] (v : Finset ι → ℝ) (i : ι) :
    shapleyValue v i =
      ∑ T ∈ (Finset.univ.erase i).powerset,
        shapleyWeight (Fintype.card ι) T.card * (v (insert i T) - v T) :=
  CooperativeGame.shapleyValue_def v i

/-- Groundedness of a cooperative game: $v(\emptyset) = 0$. -/
abbrev IsGrounded (v : Finset ι → ℝ) : Prop :=
  CooperativeGame.IsGrounded v

/-- Efficiency of a payoff allocation $x$ for a game $v$: $\sum_{i \in \iota} x_i = v(\iota)$. -/
abbrev IsEfficient [Fintype ι] (v : Finset ι → ℝ) (x : ι → ℝ) : Prop :=
  CooperativeGame.IsEfficient v x

/-- The unanimity game $u_R : \mathcal{P}(\iota) \to \mathbb{R}$ on coalition $R$, assigning value
$1$ to coalitions $S \supseteq R$ and $0$ otherwise. -/
noncomputable abbrev unanimityGame (R S : Finset ι) : ℝ :=
  CooperativeGame.unanimityGame R S

/-- The Harsanyi dividend (subset Möbius transform) of a characteristic function $v$ at coalition
$R$. -/
abbrev harsanyiDividend (v : Finset ι → ℝ) (R : Finset ι) : ℝ :=
  CooperativeGame.harsanyiDividend v R

/-! ### Paper-specific Shapley value helper theorems -/

/-- Pointwise subtraction expansion of `shapleyValue`. -/
theorem shapleyValue_sub_apply [Fintype ι] [DecidableEq ι] (v₁ v₂ : Finset ι → ℝ) (i : ι) :
    shapleyValue (fun S ↦ v₁ S - v₂ S) i = shapleyValue v₁ i - shapleyValue v₂ i := by
  have hfun : (fun S ↦ v₁ S - v₂ S) = v₁ + (-1 : ℝ) • v₂ := by
    funext S
    simp [sub_eq_add_neg]
  have h := congr_fun (by
    rw [hfun, CooperativeGame.shapleyValue_add, CooperativeGame.shapleyValue_smul] :
    CooperativeGame.shapleyValue (fun S ↦ v₁ S - v₂ S) =
      CooperativeGame.shapleyValue v₁ + (-1 : ℝ) • CooperativeGame.shapleyValue v₂) i
  simpa [sub_eq_add_neg] using h

/-- Pointwise scalar multiplication expansion of `shapleyValue`. -/
theorem shapleyValue_mul_const [Fintype ι] [DecidableEq ι] (c : ℝ) (v : Finset ι → ℝ) (i : ι) :
    shapleyValue (fun S ↦ c * v S) i = c * shapleyValue v i :=
  congr_fun (CooperativeGame.shapleyValue_smul c v) i

/-- If a characteristic function $v$ is monotone with respect to coalition inclusion, then the
Shapley value of every player is non-negative. -/
theorem shapleyValue_nonneg_of_monotone [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} (hv : Monotone v) (i : ι) :
    0 ≤ CooperativeGame.shapleyValue v i := by
  rw [CooperativeGame.shapleyValue_def]
  exact Finset.sum_nonneg fun T _ ↦
    mul_nonneg (CooperativeGame.shapleyWeight_nonneg _ _)
      (sub_nonneg.mpr (hv (Finset.subset_insert i T)))

/-- Invariance of the Shapley weight under complement coalition size $n - 1 - s$. -/
private theorem shapleyWeight_compl {n s : ℕ} (hs : s < n) :
    CooperativeGame.shapleyWeight n (n - 1 - s) = CooperativeGame.shapleyWeight n s := by
  have h1 : n - (n - 1 - s) - 1 = s := by omega
  have h2 : n - s - 1 = n - 1 - s := by omega
  simp only [CooperativeGame.shapleyWeight_def, h1, h2, mul_comm]

/-- The complement-game identity: for any characteristic function $u : \mathcal{P}(\iota) \to
\mathbb{R}$, the game $S \mapsto u(\iota) - u(S^c)$ has the exact same Shapley value as $u$, via
the involution $T \mapsto (\iota \setminus \{i\}) \setminus T$ on the power set of
$\iota \setminus \{i\}$. -/
theorem shapleyValue_compl_sub [Fintype ι] [DecidableEq ι] (u : Finset ι → ℝ) (i : ι) :
    CooperativeGame.shapleyValue (fun S ↦ u Finset.univ - u Sᶜ) i =
      CooperativeGame.shapleyValue u i := by
  simp only [CooperativeGame.shapleyValue_def]
  let U : Finset ι := Finset.univ.erase i
  have hU_card : U.card = Fintype.card ι - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  refine Finset.sum_nbij' (fun T ↦ U \ T) (fun T ↦ U \ T)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ _ ↦ Finset.mem_powerset.mpr Finset.sdiff_subset)
    (fun _ hT ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT))
    (fun _ hT ↦ Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)) ?_
  intro T hT
  have hTU : T ⊆ U := Finset.mem_powerset.mp hT
  have hiT : i ∉ T := fun hi ↦ (Finset.notMem_erase i Finset.univ) (hTU hi)
  have hcard_lt : T.card < Fintype.card ι := by
    have hle : T.card ≤ U.card := Finset.card_le_card hTU
    omega
  have hweight : CooperativeGame.shapleyWeight (Fintype.card ι) (U \ T).card =
      CooperativeGame.shapleyWeight (Fintype.card ι) T.card := by
    rw [Finset.card_sdiff_of_subset hTU, hU_card, shapleyWeight_compl hcard_lt]
  have h_sdiff_eq : U \ T = (insert i T)ᶜ := by
    ext x
    simp [U]
  have h_insert_sdiff_eq : insert i (U \ T) = Tᶜ := by
    ext x
    simp only [U, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
      and_true, Finset.mem_compl]
    by_cases hxi : x = i
    · subst hxi; simp [hiT]
    · simp [hxi]
  rw [hweight, h_insert_sdiff_eq, h_sdiff_eq]
  ring

/-- Pairwise Shapley value domination: if $v$ is monotone, player $j$ has zero marginal
contribution to any coalition already containing player $a$, and adding player $a$ to any coalition
not containing $a$ yields at least as much value as adding player $j$, then
$\phi_j(v) \le \phi_a(v)$. -/
theorem shapleyValue_le_of_dominant_player [Fintype ι] [DecidableEq ι]
    {v : Finset ι → ℝ} {a j : ι}
    (hv : Monotone v)
    (h_null : ∀ T : Finset ι, j ∉ T → a ∈ T → v (insert j T) = v T)
    (h_dom : ∀ T : Finset ι, a ∉ T → v (insert j T) ≤ v (insert a T)) :
    CooperativeGame.shapleyValue v j ≤ CooperativeGame.shapleyValue v a := by
  simp only [CooperativeGame.shapleyValue_def]
  let W : Finset ι := (Finset.univ.erase j).erase a
  have hWj : W.powerset ⊆ (Finset.univ.erase j).powerset :=
    Finset.powerset_mono.mpr (Finset.erase_subset a (Finset.univ.erase j))
  have hWa : W.powerset ⊆ (Finset.univ.erase a).powerset := by
    rw [Finset.powerset_mono]
    exact fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  have h1 : ∑ T ∈ (Finset.univ.erase j).powerset,
      CooperativeGame.shapleyWeight (Fintype.card ι) T.card * (v (insert j T) - v T) =
      ∑ T ∈ W.powerset,
        CooperativeGame.shapleyWeight (Fintype.card ι) T.card * (v (insert j T) - v T) := by
    refine (Finset.sum_subset hWj fun T hTj hTW ↦ ?_).symm
    rw [Finset.mem_powerset] at hTj hTW
    have hjT : j ∉ T := (Finset.subset_erase.mp hTj).2
    have haT : a ∈ T := by
      by_contra ha
      exact hTW (Finset.subset_erase.mpr ⟨hTj, ha⟩)
    rw [h_null T hjT haT, sub_self, mul_zero]
  have h2 : ∑ T ∈ W.powerset,
        CooperativeGame.shapleyWeight (Fintype.card ι) T.card * (v (insert j T) - v T) ≤
      ∑ T ∈ W.powerset,
        CooperativeGame.shapleyWeight (Fintype.card ι) T.card * (v (insert a T) - v T) := by
    refine Finset.sum_le_sum fun T hTW ↦ ?_
    have haT : a ∉ T := (Finset.subset_erase.mp (Finset.mem_powerset.mp hTW)).2
    refine mul_le_mul_of_nonneg_left ?_ (CooperativeGame.shapleyWeight_nonneg _ _)
    linarith [h_dom T haT]
  have h3 : ∑ T ∈ W.powerset,
        CooperativeGame.shapleyWeight (Fintype.card ι) T.card * (v (insert a T) - v T) ≤
      ∑ T ∈ (Finset.univ.erase a).powerset,
        CooperativeGame.shapleyWeight (Fintype.card ι) T.card * (v (insert a T) - v T) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hWa fun T _ _ ↦ ?_
    exact mul_nonneg (CooperativeGame.shapleyWeight_nonneg _ _)
      (sub_nonneg.mpr (hv (Finset.subset_insert a T)))
  exact h1.trans_le (h2.trans h3)

/-! ### Grounded cooperative games and Young's axiomatic characterization -/

/-- The subtype of grounded cooperative games $v : \mathcal{P}(\iota) \to \mathbb{R}$ satisfying
$v(\emptyset) = 0$. -/
abbrev GroundedGame (ι : Type*) := {v : Finset ι → ℝ // CooperativeGame.IsGrounded v}

/-- The Shapley value aggregation operator restricted to grounded cooperative games. -/
noncomputable def groundedShapleyValue [Fintype ι] [DecidableEq ι]
    (v : GroundedGame ι) (i : ι) : ℝ :=
  CooperativeGame.shapleyValue v.1 i

/-- Definitional unfolding of `groundedShapleyValue`. -/
lemma groundedShapleyValue_def [Fintype ι] [DecidableEq ι] (v : GroundedGame ι) :
    groundedShapleyValue v = CooperativeGame.shapleyValue v.1 := by
  rfl

/-- Evaluation of `groundedShapleyValue` at a player $i \in \iota$. -/
@[simp, grind =]
theorem groundedShapleyValue_apply [Fintype ι] [DecidableEq ι]
    (v : GroundedGame ι) (i : ι) :
    groundedShapleyValue v i = CooperativeGame.shapleyValue v.1 i := by
  rfl

/-- An aggregation operator $\Phi$ on grounded cooperative games satisfies **symmetry** if any two
players $i, j$ that are interchangeable on all coalitions $T \subseteq \iota \setminus \{i, j\}$
receive equal values $\Phi(v)_i = \Phi(v)_j$. -/
def IsSymmetricAggregation [DecidableEq ι] (Φ : GroundedGame ι → ι → ℝ) : Prop :=
  ∀ (v : GroundedGame ι) (i j : ι),
    (∀ T : Finset ι, i ∉ T → j ∉ T → v.1 (insert i T) = v.1 (insert j T)) →
    Φ v i = Φ v j

/-- Definitional unfolding of `IsSymmetricAggregation`. -/
theorem isSymmetricAggregation_def [DecidableEq ι] (Φ : GroundedGame ι → ι → ℝ) :
    IsSymmetricAggregation Φ =
      ∀ (v : GroundedGame ι) (i j : ι),
        (∀ T : Finset ι, i ∉ T → j ∉ T → v.1 (insert i T) = v.1 (insert j T)) →
        Φ v i = Φ v j := by
  rfl

/-- Characterization of `IsSymmetricAggregation`. -/
@[simp, grind =]
theorem isSymmetricAggregation_iff [DecidableEq ι] {Φ : GroundedGame ι → ι → ℝ} :
    IsSymmetricAggregation Φ ↔
      ∀ (v : GroundedGame ι) (i j : ι),
        (∀ T : Finset ι, i ∉ T → j ∉ T → v.1 (insert i T) = v.1 (insert j T)) →
        Φ v i = Φ v j := by
  rfl

/-- An aggregation operator $\Phi$ on grounded cooperative games satisfies **efficiency** if for
every grounded game $v$, the sum of the players' values equals the grand coalition value
$v(\iota)$. -/
def IsEfficientAggregation [Fintype ι] (Φ : GroundedGame ι → ι → ℝ) : Prop :=
  ∀ v : GroundedGame ι, CooperativeGame.IsEfficient v.1 (Φ v)

/-- Definitional unfolding of `IsEfficientAggregation`. -/
theorem isEfficientAggregation_def [Fintype ι] (Φ : GroundedGame ι → ι → ℝ) :
    IsEfficientAggregation Φ = ∀ v : GroundedGame ι, CooperativeGame.IsEfficient v.1 (Φ v) := by
  rfl

/-- Characterization of `IsEfficientAggregation` in terms of grand-coalition sums. -/
@[simp, grind =]
theorem isEfficientAggregation_iff [Fintype ι] {Φ : GroundedGame ι → ι → ℝ} :
    IsEfficientAggregation Φ ↔ ∀ v : GroundedGame ι, ∑ i : ι, Φ v i = v.1 Finset.univ := by
  rw [isEfficientAggregation_def]
  simp only [CooperativeGame.isEfficient_iff]

/-- An aggregation operator $\Phi$ on grounded cooperative games satisfies **strong monotonicity**
(marginality) if pointwise dominance of player $i$'s marginal contributions under $v_1$ over $v_2$
implies $\Phi(v_2)_i \le \Phi(v_1)_i$. -/
def IsMonotoneAggregation [DecidableEq ι] (Φ : GroundedGame ι → ι → ℝ) : Prop :=
  ∀ (v₁ v₂ : GroundedGame ι) (i : ι),
    (∀ T : Finset ι, v₂.1 (insert i T) - v₂.1 T ≤ v₁.1 (insert i T) - v₁.1 T) →
    Φ v₂ i ≤ Φ v₁ i

/-- Definitional unfolding of `IsMonotoneAggregation`. -/
theorem isMonotoneAggregation_def [DecidableEq ι] (Φ : GroundedGame ι → ι → ℝ) :
    IsMonotoneAggregation Φ =
      ∀ (v₁ v₂ : GroundedGame ι) (i : ι),
        (∀ T : Finset ι, v₂.1 (insert i T) - v₂.1 T ≤ v₁.1 (insert i T) - v₁.1 T) →
        Φ v₂ i ≤ Φ v₁ i := by
  rfl

/-- Characterization of `IsMonotoneAggregation`. -/
@[simp, grind =]
theorem isMonotoneAggregation_iff [DecidableEq ι] {Φ : GroundedGame ι → ι → ℝ} :
    IsMonotoneAggregation Φ ↔
      ∀ (v₁ v₂ : GroundedGame ι) (i : ι),
        (∀ T : Finset ι, v₂.1 (insert i T) - v₂.1 T ≤ v₁.1 (insert i T) - v₁.1 T) →
        Φ v₂ i ≤ Φ v₁ i := by
  rfl

/-- The Shapley value on grounded games satisfies symmetry. -/
theorem isSymmetricAggregation_groundedShapleyValue [Fintype ι] [DecidableEq ι] :
    IsSymmetricAggregation (groundedShapleyValue (ι := ι)) :=
  fun _ _ _ h ↦ CooperativeGame.shapleyValue_eq_of_symmetric h

/-- The Shapley value on grounded games satisfies efficiency. -/
theorem isEfficientAggregation_groundedShapleyValue [Fintype ι] [DecidableEq ι] :
    IsEfficientAggregation (groundedShapleyValue (ι := ι)) :=
  fun v ↦ CooperativeGame.isEfficient_shapleyValue v.2

/-- The Shapley value on grounded games satisfies strong monotonicity. -/
theorem isMonotoneAggregation_groundedShapleyValue [Fintype ι] [DecidableEq ι] :
    IsMonotoneAggregation (groundedShapleyValue (ι := ι)) := by
  intro v₁ v₂ i h
  simp only [groundedShapleyValue_apply, CooperativeGame.shapleyValue_def]
  exact Finset.sum_le_sum fun T _ ↦
    mul_le_mul_of_nonneg_left (h T) (CooperativeGame.shapleyWeight_nonneg _ _)

/-! ### Young's (1985) axiomatic uniqueness theorem -/

/-- Any strongly monotone aggregation operator satisfies marginality: player $i$'s value depends
only on player $i$'s marginal contributions. -/
private theorem eq_of_isMonotoneAggregation [DecidableEq ι]
    {Φ : GroundedGame ι → ι → ℝ} (hMono : IsMonotoneAggregation Φ)
    {v₁ v₂ : GroundedGame ι} {i : ι}
    (h : ∀ T : Finset ι, v₁.1 (insert i T) - v₁.1 T = v₂.1 (insert i T) - v₂.1 T) :
    Φ v₁ i = Φ v₂ i :=
  le_antisymm (hMono v₂ v₁ i fun T ↦ (h T).le) (hMono v₁ v₂ i fun T ↦ (h T).ge)

/-- Adding a player $i \notin R$ to a coalition $T$ does not change the unanimity game $u_R$. -/
private theorem unanimityGame_insert_of_notMem [DecidableEq ι]
    {R T : Finset ι} {i : ι} (hi : i ∉ R) :
    CooperativeGame.unanimityGame R (insert i T) = CooperativeGame.unanimityGame R T := by
  by_cases hRT : R ⊆ T
  · rw [CooperativeGame.unanimityGame_of_subset (hRT.trans (Finset.subset_insert i T)),
      CooperativeGame.unanimityGame_of_subset hRT]
  · have hnot : ¬ R ⊆ insert i T := fun hsub ↦ hRT fun x hx ↦ by
      rcases Finset.mem_insert.mp (hsub hx) with rfl | hxT
      · exact False.elim (hi hx)
      · exact hxT
    rw [CooperativeGame.unanimityGame_of_not_subset hnot,
      CooperativeGame.unanimityGame_of_not_subset hRT]

/-- Inductive step of Young's (1985) proof on the cardinality of the coalition support $A$ in a
unanimity-game expansion $v = \sum_{R \in A} c(R) \cdot u_R$. -/
private theorem eq_groundedShapleyValue_of_unanimity_sum [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Φ : GroundedGame ι → ι → ℝ}
    (hSym : IsSymmetricAggregation Φ)
    (hEff : IsEfficientAggregation Φ)
    (hMono : IsMonotoneAggregation Φ)
    (c : Finset ι → ℝ) :
    ∀ (n : ℕ) (A : Finset (Finset ι)) (v : GroundedGame ι),
      A.card = n →
      (∀ R ∈ A, R.Nonempty) →
      v.1 = ∑ R ∈ A, c R • CooperativeGame.unanimityGame R →
      ∀ i : ι, Φ v i = groundedShapleyValue v i
  | 0, A, v, hcard, _, hv, i => by
    have hA : A = ∅ := Finset.card_eq_zero.mp hcard
    have hv0 : v.1 = 0 := by simpa [hA] using hv
    have hsym_all : ∀ j : ι,
        Φ v j = Φ v i ∧ groundedShapleyValue v j = groundedShapleyValue v i := by
      intro j
      have h_eq : ∀ T : Finset ι, j ∉ T → i ∉ T → v.1 (insert j T) = v.1 (insert i T) :=
        fun _ _ _ ↦ by simp [hv0]
      exact ⟨hSym v j i h_eq, isSymmetricAggregation_groundedShapleyValue v j i h_eq⟩
    have hsum : ∑ j : ι, Φ v j = ∑ j : ι, groundedShapleyValue v j := by
      rw [isEfficientAggregation_iff.mp hEff v,
        isEfficientAggregation_iff.mp isEfficientAggregation_groundedShapleyValue v]
    have hsum1 : ∑ j : ι, Φ v j = (Fintype.card ι : ℝ) * Φ v i := by
      rw [Finset.sum_congr rfl fun j _ ↦ (hsym_all j).1, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have hsum2 : ∑ j : ι, groundedShapleyValue v j =
        (Fintype.card ι : ℝ) * groundedShapleyValue v i := by
      rw [Finset.sum_congr rfl fun j _ ↦ (hsym_all j).2, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    rw [hsum1, hsum2] at hsum
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum
  | n + 1, A, v, hcard, hAne, hv, i => by
    have h_not_in_all : ∀ j : ι, (∃ Q ∈ A, j ∉ Q) → Φ v j = groundedShapleyValue v j := by
      rintro j ⟨Q, hQA, hjQ⟩
      let wFn : Finset ι → ℝ := ∑ R ∈ A.erase Q, c R • CooperativeGame.unanimityGame R
      have hw_ground : CooperativeGame.IsGrounded wFn :=
        CooperativeGame.IsGrounded.sum fun R hR ↦
          (CooperativeGame.isGrounded_unanimityGame (hAne R (Finset.mem_of_mem_erase hR))).smul _
      let w : GroundedGame ι := ⟨wFn, hw_ground⟩
      have hw_card : (A.erase Q).card = n := by
        rw [Finset.card_erase_of_mem hQA, hcard, Nat.add_sub_cancel]
      have hw_ne : ∀ R ∈ A.erase Q, R.Nonempty :=
        fun R hR ↦ hAne R (Finset.mem_of_mem_erase hR)
      have h_ih : Φ w j = groundedShapleyValue w j :=
        eq_groundedShapleyValue_of_unanimity_sum hSym hEff hMono c n (A.erase Q) w
          hw_card hw_ne rfl j
      have h_decomp : v.1 = w.1 + c Q • CooperativeGame.unanimityGame Q := by
        rw [hv, ← Finset.sum_erase_add _ _ hQA]
      have h_marg : ∀ T : Finset ι, v.1 (insert j T) - v.1 T = w.1 (insert j T) - w.1 T := by
        intro T
        have h1 : v.1 (insert j T) = w.1 (insert j T) +
            c Q * CooperativeGame.unanimityGame Q (insert j T) := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun h_decomp (insert j T)
        have h2 : v.1 T = w.1 T + c Q * CooperativeGame.unanimityGame Q T := by
          simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun h_decomp T
        rw [h1, h2, unanimityGame_insert_of_notMem hjQ]
        ring
      rw [eq_of_isMonotoneAggregation hMono h_marg,
        eq_of_isMonotoneAggregation isMonotoneAggregation_groundedShapleyValue h_marg, h_ih]
    let K : Finset ι := Finset.univ.filter (fun j : ι ↦ ∀ Q ∈ A, j ∈ Q)
    have h_compl : ∀ j ∈ Kᶜ, Φ v j = groundedShapleyValue v j := by
      intro j hjK
      simp only [K, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
        not_forall] at hjK
      rcases hjK with ⟨Q, hQA, hjQ⟩
      exact h_not_in_all j ⟨Q, hQA, hjQ⟩
    by_cases hiK : i ∈ K
    · have h_sym_K : ∀ j ∈ K,
          Φ v j = Φ v i ∧ groundedShapleyValue v j = groundedShapleyValue v i := by
        intro j hjK
        have h_eq : ∀ T : Finset ι, j ∉ T → i ∉ T → v.1 (insert j T) = v.1 (insert i T) := by
          intro T hjT hiT
          by_cases hij : j = i
          · subst hij; rfl
          · have hj_all : ∀ R ∈ A, j ∈ R := (Finset.mem_filter.mp hjK).2
            have hi_all : ∀ R ∈ A, i ∈ R := (Finset.mem_filter.mp hiK).2
            have hvj : v.1 (insert j T) = 0 := by
              rw [hv, Finset.sum_apply]
              refine Finset.sum_eq_zero fun R hR ↦ ?_
              have hnot : ¬ R ⊆ insert j T := fun hsub ↦
                hiT (Finset.mem_of_mem_insert_of_ne (hsub (hi_all R hR)) (Ne.symm hij))
              simp [CooperativeGame.unanimityGame_of_not_subset hnot]
            have hvi : v.1 (insert i T) = 0 := by
              rw [hv, Finset.sum_apply]
              refine Finset.sum_eq_zero fun R hR ↦ ?_
              have hnot : ¬ R ⊆ insert i T := fun hsub ↦
                hjT (Finset.mem_of_mem_insert_of_ne (hsub (hj_all R hR)) hij)
              simp [CooperativeGame.unanimityGame_of_not_subset hnot]
            rw [hvj, hvi]
        exact ⟨hSym v j i h_eq, isSymmetricAggregation_groundedShapleyValue v j i h_eq⟩
      have hsum : ∑ j : ι, Φ v j = ∑ j : ι, groundedShapleyValue v j := by
        rw [isEfficientAggregation_iff.mp hEff v,
          isEfficientAggregation_iff.mp isEfficientAggregation_groundedShapleyValue v]
      rw [← Finset.sum_add_sum_compl K, ← Finset.sum_add_sum_compl K,
        Finset.sum_congr rfl fun j hj ↦ h_compl j hj] at hsum
      have hsum_K : ∑ j ∈ K, Φ v j = ∑ j ∈ K, groundedShapleyValue v j := add_right_cancel hsum
      rw [Finset.sum_congr rfl fun j hj ↦ (h_sym_K j hj).1, Finset.sum_const, nsmul_eq_mul,
        Finset.sum_congr rfl fun j hj ↦ (h_sym_K j hj).2, Finset.sum_const, nsmul_eq_mul] at hsum_K
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨i, hiK⟩)) hsum_K
    · exact h_compl i (Finset.mem_compl.mpr hiK)

/-- **Young's (1985) Uniqueness Theorem**: any aggregation operator $\Phi$ on grounded cooperative
games satisfying symmetry, efficiency, and strong monotonicity coincides with the Shapley value. -/
theorem eq_groundedShapleyValue_of_symmetric_efficient_monotone [Fintype ι] [DecidableEq ι]
    {Φ : GroundedGame ι → ι → ℝ}
    (hSym : IsSymmetricAggregation Φ)
    (hEff : IsEfficientAggregation Φ)
    (hMono : IsMonotoneAggregation Φ) :
    Φ = groundedShapleyValue := by
  by_cases hne : Nonempty ι
  · funext v i
    let A : Finset (Finset ι) := Finset.univ.filter (fun T : Finset ι ↦ T.Nonempty)
    have hAne : ∀ R ∈ A, R.Nonempty := fun R hR ↦ (Finset.mem_filter.mp hR).2
    exact eq_groundedShapleyValue_of_unanimity_sum hSym hEff hMono
      (CooperativeGame.harsanyiDividend v.1) A.card A v rfl hAne
      (CooperativeGame.eq_sum_nonempty_harsanyiDividend_unanimityGame v.2) i
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    funext v i
    exact isEmptyElim i

/-- **Young's (1985) Axiomatic Characterization**: an aggregation operator $\Phi$ on grounded
cooperative games satisfies symmetry, efficiency, and strong monotonicity if and only if $\Phi$ is
the Shapley value. -/
theorem isSymmetric_isEfficient_isMonotone_iff [Fintype ι] [DecidableEq ι]
    (Φ : GroundedGame ι → ι → ℝ) :
    (IsSymmetricAggregation Φ ∧ IsEfficientAggregation Φ ∧ IsMonotoneAggregation Φ) ↔
      Φ = groundedShapleyValue := by
  refine ⟨fun ⟨hSym, hEff, hMono⟩ ↦
      eq_groundedShapleyValue_of_symmetric_efficient_monotone hSym hEff hMono, ?_⟩
  rintro rfl
  exact ⟨isSymmetricAggregation_groundedShapleyValue,
    isEfficientAggregation_groundedShapleyValue,
    isMonotoneAggregation_groundedShapleyValue⟩

/-- **Existence and Uniqueness (Young 1985)**: there exists a unique aggregation operator on
grounded cooperative games satisfying symmetry, efficiency, and strong monotonicity. -/
theorem existsUnique_shapleyValue_young [Fintype ι] [DecidableEq ι] :
    ∃! Φ : GroundedGame ι → ι → ℝ,
      IsSymmetricAggregation Φ ∧ IsEfficientAggregation Φ ∧ IsMonotoneAggregation Φ := by
  refine ⟨groundedShapleyValue,
    ⟨isSymmetricAggregation_groundedShapleyValue,
      isEfficientAggregation_groundedShapleyValue,
      isMonotoneAggregation_groundedShapleyValue⟩, ?_⟩
  rintro Φ ⟨hSym, hEff, hMono⟩
  exact eq_groundedShapleyValue_of_symmetric_efficient_monotone hSym hEff hMono

end Papers.arxiv_2106_00772
