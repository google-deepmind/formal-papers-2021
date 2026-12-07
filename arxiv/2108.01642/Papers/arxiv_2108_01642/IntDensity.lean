module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John T. Griesmer, "Separating topological recurrence from measurable recurrence: exposition and
extension of Kriz's example", arXiv:2108.01642 (v4), https://arxiv.org/abs/2108.01642.
Original paper copyright (c) 2021 John T. Griesmer, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Upper and Asymptotic Density on the Integers

Upper asymptotic density $\overline{d}(A) = \limsup_{N \to \infty} |A \cap \{1, \dots, N\}| / N$
and asymptotic density $d(A)$ for subsets $A \subseteq \mathbb{Z}$, built directly on
`Dynamics.prefixCardIcc` and `Dynamics.upperNaturalDensity` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2108_01642.intPrefixCard`: prefix count $|A \cap \{1, \dots, N\}|$.
- `Papers.arxiv_2108_01642.intUpperDensity`: upper asymptotic density $\overline{d}(A)$ on
  $\mathbb{Z}$.
- `Papers.arxiv_2108_01642.intUpperDensity_nonneg`,
  `Papers.arxiv_2108_01642.intUpperDensity_le_one`,
  `Papers.arxiv_2108_01642.intUpperDensity_mono`,
  `Papers.arxiv_2108_01642.intUpperDensity_union_le`,
  `Papers.arxiv_2108_01642.intUpperDensity_biUnion_le`,
  `Papers.arxiv_2108_01642.infinite_of_intUpperDensity_pos`.
- `Papers.arxiv_2108_01642.HasIntDensity`,
  `Papers.arxiv_2108_01642.HasIntDensity.intUpperDensity_eq`.

## Source correspondence

Corresponds to John T. Griesmer, *Separating topological recurrence from measurable recurrence:
exposition and extension of Kriz's example*, `arXiv:2108.01642v4`:

- Section 1 (L65, L71): $\overline{d}(A)$, $d(A)$, and finite subadditivity of $\overline{d}$.

## Formalization Notes

None.
-/

public section

open Filter

namespace Papers.arxiv_2108_01642

section IntDensity

/-- The number of elements of $A \subseteq \mathbb{Z}$ lying in $\{1, \dots, N\}$, computed via
`Dynamics.prefixCardIcc` on the positive integer slice `{n : ℕ | (n : ℤ) ∈ A}`. -/
noncomputable def intPrefixCard (A : Set ℤ) (N : ℕ) : ℕ :=
  Dynamics.prefixCardIcc {n : ℕ | (n : ℤ) ∈ A} N

/-- Unfolding equation for `intPrefixCard`. -/
lemma intPrefixCard_def (A : Set ℤ) (N : ℕ) :
    intPrefixCard A N = Dynamics.prefixCardIcc {n : ℕ | (n : ℤ) ∈ A} N := by
  rfl

/-- Filter-cardinality formula for `intPrefixCard`. -/
lemma intPrefixCard_eq_card_filter (A : Set ℤ) [DecidablePred (· ∈ A)] (N : ℕ) :
    intPrefixCard A N = ((Finset.Icc 1 N).filter fun n : ℕ ↦ (n : ℤ) ∈ A).card := by
  rw [intPrefixCard_def, Dynamics.prefixCardIcc_eq_card_filter]
  rfl

/-- The one-based prefix count `intPrefixCard A 0` vanishes for every $A \subseteq \mathbb{Z}$. -/
@[simp, grind =]
lemma intPrefixCard_zero (A : Set ℤ) : intPrefixCard A 0 = 0 :=
  Dynamics.prefixCardIcc_zero _

/-- The empty subset of $\mathbb{Z}$ has prefix count $0$ for every $N$. -/
@[simp]
lemma intPrefixCard_empty (N : ℕ) : intPrefixCard ∅ N = 0 := by
  simp [intPrefixCard_def]

/-- The full set $\mathbb{Z}$ has prefix count $N$ on $\{1, \dots, N\}$. -/
@[simp]
lemma intPrefixCard_univ (N : ℕ) : intPrefixCard Set.univ N = N := by
  simp [intPrefixCard_def]

/-- The prefix count `intPrefixCard A N` never exceeds $N$. -/
lemma intPrefixCard_le (A : Set ℤ) (N : ℕ) : intPrefixCard A N ≤ N :=
  Dynamics.prefixCardIcc_le _ N

/-- Monotonicity of `intPrefixCard` under set inclusion. -/
lemma intPrefixCard_mono {A B : Set ℤ} (h : A ⊆ B) (N : ℕ) :
    intPrefixCard A N ≤ intPrefixCard B N :=
  Dynamics.prefixCardIcc_mono (fun _ hn ↦ h hn) N

/-- Binary subadditivity of `intPrefixCard`. -/
lemma intPrefixCard_union_le (A B : Set ℤ) (N : ℕ) :
    intPrefixCard (A ∪ B) N ≤ intPrefixCard A N + intPrefixCard B N := by
  rw [intPrefixCard_def, intPrefixCard_def, intPrefixCard_def,
    Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
  have heq : {n : ℕ | (n : ℤ) ∈ A ∪ B} ∩ Set.Icc 1 N =
      ({n : ℕ | (n : ℤ) ∈ A} ∩ Set.Icc 1 N) ∪ ({n : ℕ | (n : ℤ) ∈ B} ∩ Set.Icc 1 N) := by
    ext k
    simp [or_and_right]
  rw [heq]
  exact Set.ncard_union_le _ _

/-- Finite-union subadditivity of `intPrefixCard`. -/
lemma intPrefixCard_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℤ) (N : ℕ) :
    intPrefixCard (⋃ i ∈ s, f i) N ≤ ∑ i ∈ s, intPrefixCard (f i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (intPrefixCard_union_le _ _ N).trans (Nat.add_le_add_left ih _)

/-- The upper asymptotic density
$\overline{d}(A) = \limsup_{N \to \infty} |A \cap \{1, \dots, N\}| / N$ of a subset
$A \subseteq \mathbb{Z}$. -/
noncomputable def intUpperDensity (A : Set ℤ) : ℝ :=
  Dynamics.upperNaturalDensity {n : ℕ | (n : ℤ) ∈ A}

/-- Unfolding equation for `intUpperDensity`. -/
lemma intUpperDensity_def (A : Set ℤ) :
    intUpperDensity A = Dynamics.upperNaturalDensity {n : ℕ | (n : ℤ) ∈ A} := by
  rfl

/-- Upper asymptotic density on $\mathbb{Z}$ is nonnegative. -/
theorem intUpperDensity_nonneg (A : Set ℤ) : 0 ≤ intUpperDensity A :=
  Dynamics.upperNaturalDensity_nonneg _

/-- Upper asymptotic density on $\mathbb{Z}$ is at most $1$. -/
theorem intUpperDensity_le_one (A : Set ℤ) : intUpperDensity A ≤ 1 :=
  Dynamics.upperNaturalDensity_le_one _

/-- The empty subset of $\mathbb{Z}$ has upper asymptotic density $0$. -/
@[simp]
theorem intUpperDensity_empty : intUpperDensity ∅ = 0 := by
  simp [intUpperDensity_def]

/-- The full set $\mathbb{Z}$ has upper asymptotic density $1$. -/
@[simp]
theorem intUpperDensity_univ : intUpperDensity Set.univ = 1 := by
  simp [intUpperDensity_def]

/-- Monotonicity of upper asymptotic density on $\mathbb{Z}$. -/
theorem intUpperDensity_mono {A B : Set ℤ} (h : A ⊆ B) :
    intUpperDensity A ≤ intUpperDensity B :=
  Dynamics.upperNaturalDensity_mono fun _ hn ↦ h hn

/-- Any subset of $\mathbb{Z}$ with positive upper asymptotic density is infinite. -/
theorem infinite_of_intUpperDensity_pos {A : Set ℤ} (hA : 0 < intUpperDensity A) :
    A.Infinite := by
  have hnat : ({n : ℕ | (n : ℤ) ∈ A}).Infinite :=
    Dynamics.infinite_of_upperNaturalDensity_pos hA
  refine (hnat.image (f := Nat.cast) fun _ _ _ _ h ↦ Int.ofNat.inj h).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  exact hn

/-- Binary subadditivity of upper asymptotic density on $\mathbb{Z}$. -/
theorem intUpperDensity_union_le (A B : Set ℤ) :
    intUpperDensity (A ∪ B) ≤ intUpperDensity A + intUpperDensity B := by
  let SA : Set ℕ := {n : ℕ | (n : ℤ) ∈ A}
  let SB : Set ℕ := {n : ℕ | (n : ℤ) ∈ B}
  let SAB : Set ℕ := {n : ℕ | (n : ℤ) ∈ A ∪ B}
  change Dynamics.upperNaturalDensity SAB ≤
    Dynamics.upperNaturalDensity SA + Dynamics.upperNaturalDensity SB
  rw [Dynamics.upperNaturalDensity_def, Dynamics.upperNaturalDensity_def,
    Dynamics.upperNaturalDensity_def]
  have hle : ∀ N : ℕ, (Dynamics.prefixCardIcc SAB N : ℝ) / (N : ℝ) ≤
      (Dynamics.prefixCardIcc SA N : ℝ) / (N : ℝ) +
        (Dynamics.prefixCardIcc SB N : ℝ) / (N : ℝ) := fun N ↦ by
    rw [← add_div]
    exact div_le_div_of_nonneg_right
      (by exact_mod_cast intPrefixCard_union_le A B N) (Nat.cast_nonneg N)
  calc Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc SAB N : ℝ) / (N : ℝ)) Filter.atTop
      ≤ Filter.limsup
          ((fun N : ℕ ↦ (Dynamics.prefixCardIcc SA N : ℝ) / (N : ℝ)) +
            (fun N : ℕ ↦ (Dynamics.prefixCardIcc SB N : ℝ) / (N : ℝ)))
          Filter.atTop :=
        Filter.limsup_le_limsup (Eventually.of_forall hle)
          (Dynamics.isCoboundedUnder_prefixCardIcc_div SAB)
          (Filter.isBoundedUnder_le_add
            (Dynamics.isBoundedUnder_prefixCardIcc_div SA)
            (Dynamics.isBoundedUnder_prefixCardIcc_div SB))
    _ ≤ Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc SA N : ℝ) / (N : ℝ)) Filter.atTop +
          Filter.limsup (fun N : ℕ ↦ (Dynamics.prefixCardIcc SB N : ℝ) / (N : ℝ)) Filter.atTop :=
        limsup_add_le
          (Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg SA⟩)
          (Dynamics.isBoundedUnder_prefixCardIcc_div SA)
          (Dynamics.isCoboundedUnder_prefixCardIcc_div SB)
          (Dynamics.isBoundedUnder_prefixCardIcc_div SB)

/-- Finite subadditivity of upper asymptotic density on $\mathbb{Z}$. -/
theorem intUpperDensity_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Set ℤ) :
    intUpperDensity (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, intUpperDensity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (intUpperDensity_union_le _ _).trans (add_le_add_right ih _)

/-- A subset $A \subseteq \mathbb{Z}$ has asymptotic density $r \in \mathbb{R}$ if
$|A \cap \{1, \dots, N\}| / N \to r$ as $N \to \infty$. -/
def HasIntDensity (A : Set ℤ) (r : ℝ) : Prop :=
  Filter.Tendsto (fun N : ℕ ↦ (intPrefixCard A N : ℝ) / (N : ℝ)) Filter.atTop (nhds r)

/-- Unfolding equation for `HasIntDensity`. -/
lemma hasIntDensity_def (A : Set ℤ) (r : ℝ) :
    HasIntDensity A r =
      Filter.Tendsto (fun N : ℕ ↦ (intPrefixCard A N : ℝ) / (N : ℝ)) Filter.atTop (nhds r) := by
  rfl

/-- Characterization of `HasIntDensity A r` as convergence of the prefix ratios to $r$. -/
@[simp, grind =]
lemma hasIntDensity_iff {A : Set ℤ} {r : ℝ} :
    HasIntDensity A r ↔
      Filter.Tendsto (fun N : ℕ ↦ (intPrefixCard A N : ℝ) / (N : ℝ)) Filter.atTop (nhds r) := by
  exact Iff.rfl

/-- If $A \subseteq \mathbb{Z}$ has asymptotic density $r$, then its upper asymptotic density
equals $r$. -/
theorem HasIntDensity.intUpperDensity_eq {A : Set ℤ} {r : ℝ} (h : HasIntDensity A r) :
    intUpperDensity A = r := by
  rw [intUpperDensity_def, Dynamics.upperNaturalDensity_def]
  exact h.limsup_eq

end IntDensity

end Papers.arxiv_2108_01642
