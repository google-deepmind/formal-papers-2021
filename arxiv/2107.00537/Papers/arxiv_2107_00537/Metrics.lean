module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Renaudin, Matthieu Martin,
   "About evaluation metrics for contextual uplift modeling", arXiv:2107.00537 (v3),
   https://arxiv.org/abs/2107.00537v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_00537.Setting

/-!
# Separated and Joint Qini/Uplift Curve Variants and Perfect-RCT Proportionality

This module formalizes the joint and separated discrete responder counts, the separated and joint
Qini and Uplift curve variants, the local inverse-propensity-scored joint uplift curve, and
perfect-RCT proportionality from Christophe Renaudin and Matthieu Martin, *About evaluation metrics
for contextual uplift modeling* (`arXiv:2107.00537v3`), under standard Lean axioms.

## Main declarations

- **Joint top-$k$ arm counts and responder counts**: `jointTreatedCount`, `jointControlCount`,
  `jointTreatedNat`, `jointControlNat`, `cast_jointTreatedNat`, `cast_jointControlNat`,
  `jointTreatedNat_perm_eq`, `jointControlNat_perm_eq`,
  `jointTreatedCount_add_jointControlCount`, `jointTreatedResponders`, `jointControlResponders`.
- **Separated group prefixes, responder counts, and prefix bridge identities**:
  `sepTreatedPrefix`, `sepControlPrefix`, `card_sepTreatedPrefix`, `card_sepControlPrefix`,
  `sepTreatedResponders`, `sepControlResponders`,
  `jointTreatedResponders_eq_sepTreatedResponders`,
  `jointControlResponders_eq_sepControlResponders`.
- **Algebraic and sample-level Qini, Uplift, and local-IPS curve evaluators**: `qiniSepAbs`,
  `upliftSepAbs`, `upliftSepRel`, `qiniJointAbs`, `upliftJointAbs`, `qiniUpliftJointRel`,
  `upliftCurveLocalIPS`, `sampleQiniSepAbs`, `sampleUpliftSepAbs`, `sampleUpliftSepRel`,
  `sampleQiniJointAbs`, `sampleUpliftJointAbs`, `sampleQiniUpliftJointRel`,
  `sampleUpliftCurveLocalIPS`.
- **Perfect-RCT proportionality and errata counterexamples**: `perfectRCT_proportionality`,
  `sample_perfectRCT_proportionality`, `exists_perfectRCT_controlResponders_typo_counterexample`,
  `exists_perfectRCT_upliftSepAbs_not_proportional`.

## Source correspondence

Source: `main.tex` (`arXiv:2107.00537v3`, Section 4.2, lines
527–605).

- `\label{sec:defvariants}`, `\label{eq:perm}` (lines 527–556): joint top-$k$ counts
  $N_{\Upsilon}^T(D_N, k)$, $N_{\Upsilon}^C(D_N, k)$ and responder counts
  $R_{\Upsilon}^T(D_N, k)$, $R_{\Upsilon}^C(D_N, k)$, together with separated group prefixes
  $\Upsilon(T, k_T)$, $\Upsilon(C, k_C)$ and responder counts $R_{\Upsilon}(T, k_T)$,
  $R_{\Upsilon}(C, k_C)$ (`jointTreatedNat`, `jointControlNat`, `jointTreatedCount`,
  `jointControlCount`, `jointTreatedResponders`, `jointControlResponders`, `sepTreatedPrefix`,
  `sepControlPrefix`, `sepTreatedResponders`, `sepControlResponders`).
- `\label{table:curvedefs}`, `\label{eq:local_avg}` (lines 558–591): separated and joint Qini and
  Uplift curve variants (Table 1) and the local-IPS joint uplift curve $V_{\mathrm{IPS}}(k)$, both
  as algebraic evaluators and evaluated directly on `LoggedBanditSample` (`qiniSepAbs` through
  `upliftCurveLocalIPS` and `sampleQiniSepAbs` through `sampleUpliftCurveLocalIPS`).
- Perfect-RCT prefix decomposition and 5-curve proportionality (lines 597–605):
  `jointTreatedResponders_eq_sepTreatedResponders`,
  `jointControlResponders_eq_sepControlResponders`, `perfectRCT_proportionality`, and
  `sample_perfectRCT_proportionality`.

## Formalization notes

Two minor statement discrepancies in Section 4.2 of `arXiv:2107.00537v3` are documented here with
explicit sample-level counterexamples alongside the repaired theorems (see
`README.md#formalization-notes`, Items 2 and 3):
1. In Section 4.2.2 (line 602), the fourth perfect-RCT split identity is printed as
   $R_{\Upsilon}^C(D_N, k) = R_{\Upsilon}(T, p|C|)$ instead of $R_{\Upsilon}(C, p|C|)$;
   `exists_perfectRCT_controlResponders_typo_counterexample` exhibits a 2-unit sorted sample where
   $R_{\Upsilon}^C(D_2, 2) = R_{\Upsilon}(C, 1) \neq R_{\Upsilon}(T, 1)$, while
   `jointControlResponders_eq_sepControlResponders` proves
   $R_{\Upsilon}^C(D_N, k) = R_{\Upsilon}(C, N_{\Upsilon}^C(D_N, k))$ for all samples and
   permutations.
2. In Section 4.2.2 (lines 597 and 604), the single un-rebalanced variant in Table 1 is referred to
   as `Uplift/Sep./Rel.` rather than `Uplift/Sep./Abs.`;
   `exists_perfectRCT_upliftSepAbs_not_proportional` constructs an explicit $N = 8$ unbalanced
   perfect-RCT sample ($|T| = 6 \neq 2 = |C|$) where `sampleUpliftSepRel` and the other four
   rebalanced curves are constant multiples of `sampleQiniSepAbs` across prefixes, whereas
   `sampleUpliftSepAbs` is not.
-/

namespace Papers.arxiv_2107_00537

@[expose] public section

/-! ### 1. Joint Top-k Counts and Responder Counts -/

section JointCounts

/-- Real-valued top-$k$ treated count
$N_{\Upsilon}^T(D_N, k) := \sum_{i < k} \mathbf{1}_{\{t_{\phi(i)} = 1\}}$ along a sorting
permutation $\phi$. -/
def jointTreatedCount {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N))
    (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), if D.t (ϕ i) then (1 : ℝ) else 0

/-- Definitional equality for `jointTreatedCount`. -/
theorem jointTreatedCount_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointTreatedCount D ϕ k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), if D.t (ϕ i) then (1 : ℝ) else 0 :=
  rfl

/-- Real-valued top-$k$ control count
$N_{\Upsilon}^C(D_N, k) := \sum_{i < k} \mathbf{1}_{\{t_{\phi(i)} = 0\}}$ along a sorting
permutation $\phi$. -/
def jointControlCount {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N))
    (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), if D.t (ϕ i) then (0 : ℝ) else 1

/-- Definitional equality for `jointControlCount`. -/
theorem jointControlCount_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointControlCount D ϕ k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k), if D.t (ϕ i) then (0 : ℝ) else 1 :=
  rfl

/-- Natural-number top-$k$ treated count $|\{i < k : t_{\phi(i)} = 1\}|$ along a sorting
permutation $\phi$. -/
def jointTreatedNat {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N))
    (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ D.t (ϕ i) = true)).card

/-- Definitional equality for `jointTreatedNat`. -/
theorem jointTreatedNat_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointTreatedNat D ϕ k =
      (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ D.t (ϕ i) = true)).card := rfl

/-- Natural-number top-$k$ control count $|\{i < k : t_{\phi(i)} = 0\}|$ along a sorting
permutation $\phi$. -/
def jointControlNat {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N))
    (k : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ D.t (ϕ i) = false)).card

/-- Definitional equality for `jointControlNat`. -/
theorem jointControlNat_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointControlNat D ϕ k =
      (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ D.t (ϕ i) = false)).card := rfl

/-- Casting `jointTreatedNat` to `ℝ` recovers `jointTreatedCount`. -/
@[simp, grind =] theorem cast_jointTreatedNat {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    (jointTreatedNat D ϕ k : ℝ) = jointTreatedCount D ϕ k := by
  rw [jointTreatedCount_def, jointTreatedNat_def, ← Finset.filter_filter, Finset.sum_boole]

/-- Casting `jointControlNat` to `ℝ` recovers `jointControlCount`. -/
@[simp, grind =] theorem cast_jointControlNat {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    (jointControlNat D ϕ k : ℝ) = jointControlCount D ϕ k := by
  rw [jointControlCount_def, jointControlNat_def, ← Finset.filter_filter]
  have hrew : ∀ i : Fin N,
      (if D.t (ϕ i) then (0 : ℝ) else 1) = if D.t (ϕ i) = false then (1 : ℝ) else 0 := fun i ↦ by
    cases D.t (ϕ i) <;> simp
  simp_rw [hrew, Finset.sum_boole]

private lemma card_arm_total_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (b : Bool) :
    (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < N ∧ D.t (ϕ i) = b)).card =
      (Finset.univ.filter (fun j : Fin N ↦ D.t j = b)).card := by
  refine Finset.card_bij (fun i _ ↦ ϕ i) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ϕ.injective h)
    (fun j hj ↦ ⟨ϕ.symm j, ?_, ϕ.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨(ϕ.symm j).isLt, by simpa using hj⟩

/-- At $k = N$, `jointTreatedNat D ϕ N` equals the total treated cardinality $|T|$ in `D`,
independent of the sorting permutation $\phi$. -/
theorem jointTreatedNat_total_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) :
    jointTreatedNat D ϕ N = (Finset.univ.filter (fun i : Fin N ↦ D.t i = true)).card :=
  card_arm_total_eq D ϕ true

/-- Permutation invariance of the total treated count `jointTreatedNat D ϕ N` at $k = N$. -/
theorem jointTreatedNat_perm_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ₁ ϕ₂ : Equiv.Perm (Fin N)) :
    jointTreatedNat D ϕ₁ N = jointTreatedNat D ϕ₂ N := by
  rw [jointTreatedNat_total_eq, jointTreatedNat_total_eq]

/-- At $k = N$, `jointControlNat D ϕ N` equals the total control cardinality $|C|$ in `D`,
independent of the sorting permutation $\phi$. -/
theorem jointControlNat_total_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) :
    jointControlNat D ϕ N = (Finset.univ.filter (fun i : Fin N ↦ D.t i = false)).card :=
  card_arm_total_eq D ϕ false

/-- Permutation invariance of the total control count `jointControlNat D ϕ N` at $k = N$. -/
theorem jointControlNat_perm_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ₁ ϕ₂ : Equiv.Perm (Fin N)) :
    jointControlNat D ϕ₁ N = jointControlNat D ϕ₂ N := by
  rw [jointControlNat_total_eq, jointControlNat_total_eq]

/-- Permutation invariance of the real-valued total treated count `jointTreatedCount D ϕ N`. -/
theorem jointTreatedCount_perm_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ₁ ϕ₂ : Equiv.Perm (Fin N)) :
    jointTreatedCount D ϕ₁ N = jointTreatedCount D ϕ₂ N := by
  rw [← cast_jointTreatedNat, ← cast_jointTreatedNat, jointTreatedNat_perm_eq]

/-- Permutation invariance of the real-valued total control count `jointControlCount D ϕ N`. -/
theorem jointControlCount_perm_eq {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ₁ ϕ₂ : Equiv.Perm (Fin N)) :
    jointControlCount D ϕ₁ N = jointControlCount D ϕ₂ N := by
  rw [← cast_jointControlNat, ← cast_jointControlNat, jointControlNat_perm_eq]

private lemma card_filter_val_lt (N k : ℕ) :
    (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k)).card = min k N := by
  let f : Fin (min k N) ↪ Fin N :=
    ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (Nat.min_le_right k N)⟩, fun a b h ↦ by
      ext; exact Fin.mk.inj h⟩
  have hEq : Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k) = Finset.univ.map f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hik ↦ ⟨⟨i.1, lt_min hik i.2⟩, rfl⟩, ?_⟩
    rintro ⟨j, rfl⟩
    exact lt_of_lt_of_le j.2 (Nat.min_le_left k N)
  rw [hEq, Finset.card_map, Finset.card_fin]

/-- **Partition of top-$k$ joint counts**: $N_{\Upsilon}^T(D_N, k) + N_{\Upsilon}^C(D_N, k) =
\min(k, N)$ for all $k, N \in \mathbb{N}$. -/
theorem jointTreatedCount_add_jointControlCount {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointTreatedCount D ϕ k + jointControlCount D ϕ k = (min k N : ℕ) := by
  rw [jointTreatedCount, jointControlCount, ← Finset.sum_add_distrib]
  have h1 : ∀ i : Fin N, (if D.t (ϕ i) then (1 : ℝ) else 0) +
      (if D.t (ϕ i) then (0 : ℝ) else 1) = 1 := fun i ↦ by cases D.t (ϕ i) <;> simp
  simp_rw [h1, Finset.sum_const, card_filter_val_lt, nsmul_eq_mul, mul_one]

/-- When $k \le N$, the treated and control counts among the top-$k$ ranked units sum to $k$. -/
theorem jointTreatedCount_add_jointControlCount_of_le {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N)) {k : ℕ} (hk : k ≤ N) :
    jointTreatedCount D ϕ k + jointControlCount D ϕ k = (k : ℝ) := by
  rw [jointTreatedCount_add_jointControlCount, Nat.min_eq_left hk]

/-- Top-$k$ treated responder count
$R_{\Upsilon}^T(D_N, k) := \sum_{i < k} \mathbf{1}_{\{y_{\phi(i)} = 1 \wedge t_{\phi(i)} = 1\}}$
along a sorting permutation $\phi$. -/
noncomputable def jointTreatedResponders {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
    if D.t (ϕ i) ∧ D.y (ϕ i) = 1 then (1 : ℝ) else 0

/-- Definitional equality for `jointTreatedResponders`. -/
theorem jointTreatedResponders_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointTreatedResponders D ϕ k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        if D.t (ϕ i) ∧ D.y (ϕ i) = 1 then (1 : ℝ) else 0 := rfl

/-- Top-$k$ control responder count
$R_{\Upsilon}^C(D_N, k) := \sum_{i < k} \mathbf{1}_{\{y_{\phi(i)} = 1 \wedge t_{\phi(i)} = 0\}}$
along a sorting permutation $\phi$. -/
noncomputable def jointControlResponders {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
    if ¬ D.t (ϕ i) ∧ D.y (ϕ i) = 1 then (1 : ℝ) else 0

/-- Definitional equality for `jointControlResponders`. -/
theorem jointControlResponders_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointControlResponders D ϕ k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k),
        if ¬ D.t (ϕ i) ∧ D.y (ϕ i) = 1 then (1 : ℝ) else 0 := rfl

end JointCounts

/-! ### 2. Separated Group Prefixes, Responder Counts, and Joint-vs-Separated Bridge -/

section SeparatedCounts

/-- Prefix of the first $k_T$ treated positions in $\phi$-sorted order, formalizing the separated
top-$k_T$ treated ranking $\Upsilon(T, k_T)$. -/
def sepTreatedPrefix {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N))
    (kT : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦
    D.t (ϕ i) = true ∧
      (Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = true)).card < kT)

/-- Definitional equality for `sepTreatedPrefix`. -/
theorem sepTreatedPrefix_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT : ℕ) :
    sepTreatedPrefix D ϕ kT =
      Finset.univ.filter (fun i : Fin N ↦
        D.t (ϕ i) = true ∧
          (Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = true)).card < kT) := rfl

/-- Prefix of the first $k_C$ control positions in $\phi$-sorted order, formalizing the separated
top-$k_C$ control ranking $\Upsilon(C, k_C)$. -/
def sepControlPrefix {X : Type*} {N : ℕ} (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N))
    (kC : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦
    D.t (ϕ i) = false ∧
      (Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = false)).card < kC)

/-- Definitional equality for `sepControlPrefix`. -/
theorem sepControlPrefix_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kC : ℕ) :
    sepControlPrefix D ϕ kC =
      Finset.univ.filter (fun i : Fin N ↦
        D.t (ϕ i) = false ∧
          (Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = false)).card < kC) := rfl

private lemma card_filter_rank_lt {N : ℕ} (S : Finset (Fin N)) (k : ℕ) :
    (S.filter (fun i ↦ (S.filter (fun j ↦ j < i)).card < k)).card = min k S.card := by
  let rk : Fin N → ℕ := fun i ↦ (S.filter (fun j ↦ j < i)).card
  have hstrict : ∀ ⦃i₁ i₂ : Fin N⦄, i₁ ∈ S → i₂ ∈ S → i₁ < i₂ → rk i₁ < rk i₂ := by
    intro i₁ i₂ hi₁ _ hlt
    refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter] at hj ⊢
      exact ⟨hj.1, hj.2.trans hlt⟩
    · have hi₁_mem : i₁ ∈ S.filter (fun j ↦ j < i₂) := Finset.mem_filter.mpr ⟨hi₁, hlt⟩
      exact (Finset.mem_filter.mp (hsub hi₁_mem)).2.false
  have hinj : Set.InjOn rk S := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (hstrict hi₁ hi₂ hlt).ne
    · rfl
    · exact absurd heq (hstrict hi₂ hi₁ hgt).ne'
  have himg_sub : S.image rk ⊆ Finset.range S.card := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    rw [Finset.mem_range]
    refine Finset.card_lt_card ⟨Finset.filter_subset _ S, fun hsub ↦ ?_⟩
    exact (Finset.mem_filter.mp (hsub hi)).2.false
  have himg_eq : S.image rk = Finset.range S.card :=
    Finset.eq_of_subset_of_card_le himg_sub
      (by rw [Finset.card_range, Finset.card_image_of_injOn hinj])
  have hinj_sub : Set.InjOn rk (S.filter (fun i ↦ rk i < k)) :=
    hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ S))
  rw [← Finset.card_image_of_injOn hinj_sub]
  have hfilter_img : (S.filter (fun i ↦ rk i < k)).image rk = Finset.range (min k S.card) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Nat.lt_min]
    constructor
    · rintro ⟨i, ⟨hi, hlt⟩, rfl⟩
      exact ⟨hlt, Finset.mem_range.mp (himg_sub (Finset.mem_image_of_mem rk hi))⟩
    · rintro ⟨hmk, hmc⟩
      have hm_img : m ∈ S.image rk := by rw [himg_eq, Finset.mem_range]; exact hmc
      rcases Finset.mem_image.mp hm_img with ⟨i, hi, rfl⟩
      exact ⟨i, ⟨hi, hmk⟩, rfl⟩
  rw [hfilter_img, Finset.card_range]

private lemma card_sepArmPrefix {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (b : Bool) (m : ℕ) :
    (Finset.univ.filter (fun i : Fin N ↦
        D.t (ϕ i) = b ∧
          (Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = b)).card < m)).card =
      min m (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < N ∧ D.t (ϕ i) = b)).card := by
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ D.t (ϕ i) = b)
  have hS_card : S.card =
      (Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < N ∧ D.t (ϕ i) = b)).card := by
    congr 1; ext i; simp [S]
  have hpre : ∀ i : Fin N,
      Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = b) = S.filter (fun j ↦ j < i) := by
    intro i; ext j; simp [S, and_comm]
  have hset : Finset.univ.filter (fun i : Fin N ↦
        D.t (ϕ i) = b ∧
          (Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = b)).card < m) =
      S.filter (fun i ↦ (S.filter (fun j ↦ j < i)).card < m) := by
    ext i; simp [S, hpre i]
  rw [hset, card_filter_rank_lt, hS_card]

/-- `sepTreatedPrefix D ϕ kT` selects exactly $\min(k_T, |T|)$ treated positions. -/
theorem card_sepTreatedPrefix {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT : ℕ) :
    (sepTreatedPrefix D ϕ kT).card = min kT (jointTreatedNat D ϕ N) :=
  card_sepArmPrefix D ϕ true kT

/-- `sepControlPrefix D ϕ kC` selects exactly $\min(k_C, |C|)$ control positions. -/
theorem card_sepControlPrefix {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kC : ℕ) :
    (sepControlPrefix D ϕ kC).card = min kC (jointControlNat D ϕ N) :=
  card_sepArmPrefix D ϕ false kC

/-- Separated treated responder count $R_{\Upsilon}(T, k_T)$ summing
$\mathbf{1}_{\{y_{\phi(i)} = 1\}}$ over the top-$k_T$ treated units in $\phi$-sorted order. -/
noncomputable def sepTreatedResponders {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT : ℕ) : ℝ :=
  ∑ i ∈ sepTreatedPrefix D ϕ kT, if D.y (ϕ i) = 1 then (1 : ℝ) else 0

/-- Definitional equality for `sepTreatedResponders`. -/
theorem sepTreatedResponders_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT : ℕ) :
    sepTreatedResponders D ϕ kT =
      ∑ i ∈ sepTreatedPrefix D ϕ kT, if D.y (ϕ i) = 1 then (1 : ℝ) else 0 := rfl

/-- Separated control responder count $R_{\Upsilon}(C, k_C)$ summing
$\mathbf{1}_{\{y_{\phi(i)} = 1\}}$ over the top-$k_C$ control units in $\phi$-sorted order. -/
noncomputable def sepControlResponders {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kC : ℕ) : ℝ :=
  ∑ i ∈ sepControlPrefix D ϕ kC, if D.y (ϕ i) = 1 then (1 : ℝ) else 0

/-- Definitional equality for `sepControlResponders`. -/
theorem sepControlResponders_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kC : ℕ) :
    sepControlResponders D ϕ kC =
      ∑ i ∈ sepControlPrefix D ϕ kC, if D.y (ϕ i) = 1 then (1 : ℝ) else 0 := rfl

private lemma sepArmPrefix_eq_jointPrefix {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (b : Bool) (k : ℕ) :
    Finset.univ.filter (fun i : Fin N ↦
        D.t (ϕ i) = b ∧
          (Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = b)).card <
            (Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k ∧ D.t (ϕ j) = b)).card) =
      Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ D.t (ϕ i) = b) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hb, hlt⟩
    refine ⟨?_, hb⟩
    by_contra hnot
    have hki : k ≤ (i : ℕ) := Nat.le_of_not_lt hnot
    have hsub : Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k ∧ D.t (ϕ j) = b) ⊆
        Finset.univ.filter (fun j : Fin N ↦ j < i ∧ D.t (ϕ j) = b) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨Fin.lt_def.mpr (lt_of_lt_of_le hj.1 hki), hj.2⟩
    exact (Finset.card_le_card hsub).not_gt hlt
  · rintro ⟨hik, hb⟩
    refine ⟨hb, Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨lt_trans (Fin.lt_def.mp hj.1) hik, hj.2⟩
    · have hi_mem : i ∈ Finset.univ.filter (fun j : Fin N ↦ (j : ℕ) < k ∧ D.t (ϕ j) = b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik, hb⟩
      exact (Finset.mem_filter.mp (hsub hi_mem)).2.1.false

/-- The treated positions among the top-$k$ jointly ranked units coincide with the top
`jointTreatedNat D ϕ k` separated treated positions. -/
theorem sepTreatedPrefix_jointTreatedNat {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    sepTreatedPrefix D ϕ (jointTreatedNat D ϕ k) =
      Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ D.t (ϕ i) = true) :=
  sepArmPrefix_eq_jointPrefix D ϕ true k

/-- The control positions among the top-$k$ jointly ranked units coincide with the top
`jointControlNat D ϕ k` separated control positions. -/
theorem sepControlPrefix_jointControlNat {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    sepControlPrefix D ϕ (jointControlNat D ϕ k) =
      Finset.univ.filter (fun i : Fin N ↦ (i : ℕ) < k ∧ D.t (ϕ i) = false) :=
  sepArmPrefix_eq_jointPrefix D ϕ false k

/-- **Joint-vs-separated treated responder identity**: for every logged-bandit sample $D_N$,
permutation $\phi$, and cutoff $k$, $R_{\Upsilon}^T(D_N, k) = R_{\Upsilon}(T, N_{\Upsilon}^T(D_N,
k))$. -/
theorem jointTreatedResponders_eq_sepTreatedResponders {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointTreatedResponders D ϕ k = sepTreatedResponders D ϕ (jointTreatedNat D ϕ k) := by
  rw [sepTreatedResponders_def, sepTreatedPrefix_jointTreatedNat, ← Finset.filter_filter,
    Finset.sum_filter, jointTreatedResponders_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases D.t (ϕ i) <;> simp

/-- **Joint-vs-separated control responder identity**: for every logged-bandit sample $D_N$,
permutation $\phi$, and cutoff $k$, $R_{\Upsilon}^C(D_N, k) = R_{\Upsilon}(C, N_{\Upsilon}^C(D_N,
k))$. -/
theorem jointControlResponders_eq_sepControlResponders {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    jointControlResponders D ϕ k = sepControlResponders D ϕ (jointControlNat D ϕ k) := by
  rw [sepControlResponders_def, sepControlPrefix_jointControlNat, ← Finset.filter_filter,
    Finset.sum_filter, jointControlResponders_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases D.t (ϕ i) <;> simp

end SeparatedCounts

/-! ### 3. Algebraic and Sample-Level Separated and Joint Qini/Uplift Curves -/

section CurveVariants

/-- **Separated / Absolute Qini curve**:
$V(p) = R_{\Upsilon}(T, p|T|) - R_{\Upsilon}(C, p|C|) \frac{|T|}{|C|}$. -/
noncomputable def qiniSepAbs (rSepT rSepC tCard cCard : ℝ) : ℝ :=
  rSepT - rSepC * (tCard / cCard)

/-- Definitional equality for `qiniSepAbs`. -/
@[simp, grind =] theorem qiniSepAbs_def (rSepT rSepC tCard cCard : ℝ) :
    qiniSepAbs rSepT rSepC tCard cCard = rSepT - rSepC * (tCard / cCard) := rfl

/-- **Separated / Absolute Uplift curve** (un-rebalanced):
$V(p) = R_{\Upsilon}(T, p|T|) - R_{\Upsilon}(C, p|C|)$. -/
def upliftSepAbs (rSepT rSepC : ℝ) : ℝ :=
  rSepT - rSepC

/-- Definitional equality for `upliftSepAbs`. -/
@[simp, grind =] theorem upliftSepAbs_def (rSepT rSepC : ℝ) :
    upliftSepAbs rSepT rSepC = rSepT - rSepC := rfl

/-- **Separated / Relative Uplift curve**:
$V(p) = \frac{R_{\Upsilon}(T, p|T|)}{|T|} - \frac{R_{\Upsilon}(C, p|C|)}{|C|}$. -/
noncomputable def upliftSepRel (rSepT rSepC tCard cCard : ℝ) : ℝ :=
  rSepT / tCard - rSepC / cCard

/-- Definitional equality for `upliftSepRel`. -/
@[simp, grind =] theorem upliftSepRel_def (rSepT rSepC tCard cCard : ℝ) :
    upliftSepRel rSepT rSepC tCard cCard = rSepT / tCard - rSepC / cCard := rfl

/-- **Joint / Absolute Qini curve**:
$V(k) = R_{\Upsilon}^T(D_N, k) - R_{\Upsilon}^C(D_N, k)
\frac{N_{\Upsilon}^T(D_N, k)}{N_{\Upsilon}^C(D_N, k)}$. -/
noncomputable def qiniJointAbs (rJointT rJointC nJointT nJointC : ℝ) : ℝ :=
  rJointT - rJointC * (nJointT / nJointC)

/-- Definitional equality for `qiniJointAbs`. -/
@[simp, grind =] theorem qiniJointAbs_def (rJointT rJointC nJointT nJointC : ℝ) :
    qiniJointAbs rJointT rJointC nJointT nJointC = rJointT - rJointC * (nJointT / nJointC) := rfl

/-- **Joint / Absolute Uplift curve**:
$V(k) = \left(\frac{R_{\Upsilon}^T(D_N, k)}{N_{\Upsilon}^T(D_N, k)} -
\frac{R_{\Upsilon}^C(D_N, k)}{N_{\Upsilon}^C(D_N, k)}\right)
\left(N_{\Upsilon}^T(D_N, k) + N_{\Upsilon}^C(D_N, k)\right)$. -/
noncomputable def upliftJointAbs (rJointT rJointC nJointT nJointC : ℝ) : ℝ :=
  (rJointT / nJointT - rJointC / nJointC) * (nJointT + nJointC)

/-- Definitional equality for `upliftJointAbs`. -/
@[simp, grind =] theorem upliftJointAbs_def (rJointT rJointC nJointT nJointC : ℝ) :
    upliftJointAbs rJointT rJointC nJointT nJointC =
      (rJointT / nJointT - rJointC / nJointC) * (nJointT + nJointC) := rfl

/-- **Joint / Relative Qini & Uplift curve**:
$V(k) = \frac{R_{\Upsilon}^T(D_N, k)}{|T|} - \frac{R_{\Upsilon}^C(D_N, k)}{|C|}$. -/
noncomputable def qiniUpliftJointRel (rJointT rJointC tCard cCard : ℝ) : ℝ :=
  rJointT / tCard - rJointC / cCard

/-- Definitional equality for `qiniUpliftJointRel`. -/
@[simp, grind =] theorem qiniUpliftJointRel_def (rJointT rJointC tCard cCard : ℝ) :
    qiniUpliftJointRel rJointT rJointC tCard cCard = rJointT / tCard - rJointC / cCard := rfl

/-- **Local-IPS corrected joint Uplift curve**:
$V_{\mathrm{IPS}}(k) = \frac{R_{\Upsilon}^T(D_N, k)}{e_T(k)} -
\frac{R_{\Upsilon}^C(D_N, k)}{1 - e_T(k)}$. -/
noncomputable def upliftCurveLocalIPS (rJointT rJointC eTk : ℝ) : ℝ :=
  rJointT / eTk - rJointC / (1 - eTk)

/-- Definitional equality for `upliftCurveLocalIPS`. -/
@[simp, grind =] theorem upliftCurveLocalIPS_def (rJointT rJointC eTk : ℝ) :
    upliftCurveLocalIPS rJointT rJointC eTk = rJointT / eTk - rJointC / (1 - eTk) := rfl

/-- Sample-level Separated / Absolute Qini curve evaluated at separated cutoffs $(k_T, k_C)$ on a
logged-bandit sample $D_N$. -/
noncomputable def sampleQiniSepAbs {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT kC : ℕ) : ℝ :=
  qiniSepAbs (sepTreatedResponders D ϕ kT) (sepControlResponders D ϕ kC)
    (jointTreatedCount D ϕ N) (jointControlCount D ϕ N)

/-- Definitional equality for `sampleQiniSepAbs`. -/
@[simp, grind =] theorem sampleQiniSepAbs_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT kC : ℕ) :
    sampleQiniSepAbs D ϕ kT kC =
      qiniSepAbs (sepTreatedResponders D ϕ kT) (sepControlResponders D ϕ kC)
        (jointTreatedCount D ϕ N) (jointControlCount D ϕ N) := rfl

/-- Sample-level Separated / Absolute Uplift curve (un-rebalanced) evaluated at separated cutoffs
$(k_T, k_C)$ on a logged-bandit sample $D_N$. -/
noncomputable def sampleUpliftSepAbs {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT kC : ℕ) : ℝ :=
  upliftSepAbs (sepTreatedResponders D ϕ kT) (sepControlResponders D ϕ kC)

/-- Definitional equality for `sampleUpliftSepAbs`. -/
@[simp, grind =] theorem sampleUpliftSepAbs_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT kC : ℕ) :
    sampleUpliftSepAbs D ϕ kT kC =
      upliftSepAbs (sepTreatedResponders D ϕ kT) (sepControlResponders D ϕ kC) := rfl

/-- Sample-level Separated / Relative Uplift curve evaluated at separated cutoffs $(k_T, k_C)$ on a
logged-bandit sample $D_N$. -/
noncomputable def sampleUpliftSepRel {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT kC : ℕ) : ℝ :=
  upliftSepRel (sepTreatedResponders D ϕ kT) (sepControlResponders D ϕ kC)
    (jointTreatedCount D ϕ N) (jointControlCount D ϕ N)

/-- Definitional equality for `sampleUpliftSepRel`. -/
@[simp, grind =] theorem sampleUpliftSepRel_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (kT kC : ℕ) :
    sampleUpliftSepRel D ϕ kT kC =
      upliftSepRel (sepTreatedResponders D ϕ kT) (sepControlResponders D ϕ kC)
        (jointTreatedCount D ϕ N) (jointControlCount D ϕ N) := rfl

/-- Sample-level Joint / Absolute Qini curve evaluated at joint cutoff $k$ on a logged-bandit sample
$D_N$. -/
noncomputable def sampleQiniJointAbs {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) : ℝ :=
  qiniJointAbs (jointTreatedResponders D ϕ k) (jointControlResponders D ϕ k)
    (jointTreatedCount D ϕ k) (jointControlCount D ϕ k)

/-- Definitional equality for `sampleQiniJointAbs`. -/
@[simp, grind =] theorem sampleQiniJointAbs_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    sampleQiniJointAbs D ϕ k =
      qiniJointAbs (jointTreatedResponders D ϕ k) (jointControlResponders D ϕ k)
        (jointTreatedCount D ϕ k) (jointControlCount D ϕ k) := rfl

/-- Sample-level Joint / Absolute Uplift curve evaluated at joint cutoff $k$ on a logged-bandit
sample $D_N$. -/
noncomputable def sampleUpliftJointAbs {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) : ℝ :=
  upliftJointAbs (jointTreatedResponders D ϕ k) (jointControlResponders D ϕ k)
    (jointTreatedCount D ϕ k) (jointControlCount D ϕ k)

/-- Definitional equality for `sampleUpliftJointAbs`. -/
@[simp, grind =] theorem sampleUpliftJointAbs_def {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    sampleUpliftJointAbs D ϕ k =
      upliftJointAbs (jointTreatedResponders D ϕ k) (jointControlResponders D ϕ k)
        (jointTreatedCount D ϕ k) (jointControlCount D ϕ k) := rfl

/-- Sample-level Joint / Relative Qini & Uplift curve evaluated at joint cutoff $k$ on a
logged-bandit sample $D_N$. -/
noncomputable def sampleQiniUpliftJointRel {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) : ℝ :=
  qiniUpliftJointRel (jointTreatedResponders D ϕ k) (jointControlResponders D ϕ k)
    (jointTreatedCount D ϕ N) (jointControlCount D ϕ N)

/-- Definitional equality for `sampleQiniUpliftJointRel`. -/
@[simp, grind =] theorem sampleQiniUpliftJointRel_def {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N)) (k : ℕ) :
    sampleQiniUpliftJointRel D ϕ k =
      qiniUpliftJointRel (jointTreatedResponders D ϕ k) (jointControlResponders D ϕ k)
        (jointTreatedCount D ϕ N) (jointControlCount D ϕ N) := rfl

/-- Sample-level Local-IPS corrected joint Uplift curve evaluated at joint cutoff $k$ and local
treatment-probability estimate $e_T(k)$ on a logged-bandit sample $D_N$. -/
noncomputable def sampleUpliftCurveLocalIPS {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) (k : ℕ) (eTk : ℝ) : ℝ :=
  upliftCurveLocalIPS (jointTreatedResponders D ϕ k) (jointControlResponders D ϕ k) eTk

/-- Definitional equality for `sampleUpliftCurveLocalIPS`. -/
@[simp, grind =] theorem sampleUpliftCurveLocalIPS_def {X : Type*} {N : ℕ}
    (D : LoggedBanditSample X N) (ϕ : Equiv.Perm (Fin N)) (k : ℕ) (eTk : ℝ) :
    sampleUpliftCurveLocalIPS D ϕ k eTk =
      upliftCurveLocalIPS (jointTreatedResponders D ϕ k) (jointControlResponders D ϕ k) eTk := rfl

end CurveVariants

/-! ### 4. Perfect-RCT Proportionality and Errata Counterexamples -/

section PerfectRCTProportionality

/-- **Algebraic perfect-RCT proportionality across the 5 rebalanced Qini and Uplift curves**: under
the perfect-RCT split relations $N_{\Upsilon}^T = p|T|$, $N_{\Upsilon}^C = p|C|$, $R_{\Upsilon}^T =
R_{\Upsilon}(T, p|T|)$, and $R_{\Upsilon}^C = R_{\Upsilon}(C, p|C|)$ with $|T| > 0$, $|C| > 0$, and
$p > 0$, all five rebalanced formulas (`qiniSepAbs`, `upliftSepRel`, `qiniJointAbs`,
`upliftJointAbs`, `qiniUpliftJointRel`) are exact constant multiples of `qiniSepAbs` with factors
$1$, $1 / |T|$, $1$, $(|T| + |C|) / |T|$, and $1 / |T|$. -/
theorem perfectRCT_proportionality {p tCard cCard rSepT rSepC nJointT nJointC rJointT rJointC : ℝ}
    (hp : 0 < p) (ht : 0 < tCard) (hc : 0 < cCard)
    (hnT : nJointT = p * tCard) (hnC : nJointC = p * cCard)
    (hrT : rJointT = rSepT) (hrC : rJointC = rSepC) :
    upliftSepRel rSepT rSepC tCard cCard = (1 / tCard) * qiniSepAbs rSepT rSepC tCard cCard ∧
      qiniJointAbs rJointT rJointC nJointT nJointC =
        1 * qiniSepAbs rSepT rSepC tCard cCard ∧
      upliftJointAbs rJointT rJointC nJointT nJointC =
        ((tCard + cCard) / tCard) * qiniSepAbs rSepT rSepC tCard cCard ∧
      qiniUpliftJointRel rJointT rJointC tCard cCard =
        (1 / tCard) * qiniSepAbs rSepT rSepC tCard cCard := by
  have hp_ne : p ≠ 0 := hp.ne'
  have ht_ne : tCard ≠ 0 := ht.ne'
  have hc_ne : cCard ≠ 0 := hc.ne'
  rw [hnT, hnC, hrT, hrC]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [upliftSepRel, qiniSepAbs]; field_simp [ht_ne, hc_ne]
  · simp only [qiniJointAbs, qiniSepAbs]; field_simp [hp_ne, hc_ne]
  · simp only [upliftJointAbs, qiniSepAbs]; field_simp [hp_ne, ht_ne, hc_ne]
  · simp only [qiniUpliftJointRel, qiniSepAbs]; field_simp [ht_ne, hc_ne]

/-- **Sample-level perfect-RCT proportionality**: on any logged-bandit sample $D_N$ and sorting
permutation $\phi$ with nonempty treatment and control groups, whenever a joint prefix $k$ splits
into $k_T = p |T|$ treated and $k_C = p |C|$ control positions ($p > 0$), the responder identities
$R_{\Upsilon}^T(D_N, k) = R_{\Upsilon}(T, k_T)$ and $R_{\Upsilon}^C(D_N, k) = R_{\Upsilon}(C, k_C)$
hold automatically and all five rebalanced sample curves (`sampleQiniSepAbs`, `sampleUpliftSepRel`,
`sampleQiniJointAbs`, `sampleUpliftJointAbs`, `sampleQiniUpliftJointRel`) are exact sample-constant
multiples of `sampleQiniSepAbs D ϕ kT kC`. -/
theorem sample_perfectRCT_proportionality {X : Type*} {N : ℕ} (D : LoggedBanditSample X N)
    (ϕ : Equiv.Perm (Fin N)) {k kT kC : ℕ} {p : ℝ}
    (hp : 0 < p) (ht : 0 < jointTreatedNat D ϕ N) (hc : 0 < jointControlNat D ϕ N)
    (hkT : jointTreatedNat D ϕ k = kT) (hkC : jointControlNat D ϕ k = kC)
    (hpT : (kT : ℝ) = p * jointTreatedCount D ϕ N)
    (hpC : (kC : ℝ) = p * jointControlCount D ϕ N) :
    sampleUpliftSepRel D ϕ kT kC =
        (1 / jointTreatedCount D ϕ N) * sampleQiniSepAbs D ϕ kT kC ∧
      sampleQiniJointAbs D ϕ k =
        1 * sampleQiniSepAbs D ϕ kT kC ∧
      sampleUpliftJointAbs D ϕ k =
        ((jointTreatedCount D ϕ N + jointControlCount D ϕ N) / jointTreatedCount D ϕ N) *
          sampleQiniSepAbs D ϕ kT kC ∧
      sampleQiniUpliftJointRel D ϕ k =
        (1 / jointTreatedCount D ϕ N) * sampleQiniSepAbs D ϕ kT kC := by
  have ht_real : 0 < jointTreatedCount D ϕ N := by
    rw [← cast_jointTreatedNat]; exact Nat.cast_pos.mpr ht
  have hc_real : 0 < jointControlCount D ϕ N := by
    rw [← cast_jointControlNat]; exact Nat.cast_pos.mpr hc
  have hnT : jointTreatedCount D ϕ k = p * jointTreatedCount D ϕ N := by
    rw [← cast_jointTreatedNat D ϕ k, hkT, hpT]
  have hnC : jointControlCount D ϕ k = p * jointControlCount D ϕ N := by
    rw [← cast_jointControlNat D ϕ k, hkC, hpC]
  have hrT : jointTreatedResponders D ϕ k = sepTreatedResponders D ϕ kT := by
    rw [jointTreatedResponders_eq_sepTreatedResponders, hkT]
  have hrC : jointControlResponders D ϕ k = sepControlResponders D ϕ kC := by
    rw [jointControlResponders_eq_sepControlResponders, hkC]
  exact perfectRCT_proportionality hp ht_real hc_real hnT hnC hrT hrC

/-- **Sample-level counterexample for the control-responder split typo**: there exist a 2-unit
perfect-RCT dataset $D_2$ (1 treated responder and 1 control non-responder, e.g. convincible units
with $Y(1) = 1, Y(0) = 0$), an uplift score model $\widehat{u}$, and a decreasing-score permutation
$\phi$ with $|T| = |C| = 1$ such that at $p = 1$ ($k = 2$, $k_T = k_C = 1$), the separated
responder counts satisfy $R_{\Upsilon}^T(D_2, 2) = R_{\Upsilon}(T, 1)$ and
$R_{\Upsilon}^C(D_2, 2) = R_{\Upsilon}(C, 1)$, whereas $R_{\Upsilon}^C(D_2, 2) \neq
R_{\Upsilon}(T, 1)$. -/
theorem exists_perfectRCT_controlResponders_typo_counterexample :
    ∃ (D : LoggedBanditSample Unit 2) (uHat : Unit → ℝ) (ϕ : Equiv.Perm (Fin 2)),
      IsDecreasingScorePerm uHat D.x ϕ ∧
      jointTreatedNat D ϕ 2 = 1 ∧
      jointControlNat D ϕ 2 = 1 ∧
      jointTreatedResponders D ϕ 2 = sepTreatedResponders D ϕ 1 ∧
      jointControlResponders D ϕ 2 = sepControlResponders D ϕ 1 ∧
      jointControlResponders D ϕ 2 ≠ sepTreatedResponders D ϕ 1 := by
  let D : LoggedBanditSample Unit 2 :=
    { x := fun _ ↦ ()
      t := ![true, false]
      y := ![1, 0]
      q := ![1 / 2, 1 / 2] }
  let uHat : Unit → ℝ := fun _ ↦ 1
  let ϕ : Equiv.Perm (Fin 2) := Equiv.refl (Fin 2)
  have hkT : jointTreatedNat D ϕ 2 = 1 := by decide
  have hkC : jointControlNat D ϕ 2 = 1 := by decide
  have hrT : jointTreatedResponders D ϕ 2 = sepTreatedResponders D ϕ 1 := by
    rw [jointTreatedResponders_eq_sepTreatedResponders, hkT]
  have hrC : jointControlResponders D ϕ 2 = sepControlResponders D ϕ 1 := by
    rw [jointControlResponders_eq_sepControlResponders, hkC]
  have hRT_val : jointTreatedResponders D ϕ 2 = 1 := by
    rw [jointTreatedResponders_def, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [D, ϕ]
  have hRC_val : jointControlResponders D ϕ 2 = 0 := by
    rw [jointControlResponders_def, Finset.sum_filter, Fin.sum_univ_two]
    norm_num [D, ϕ]
  refine ⟨D, uHat, ϕ, fun _ _ _ ↦ le_rfl, hkT, hkC, hrT, hrC, ?_⟩
  rw [hRC_val, ← hrT, hRT_val]
  norm_num

private def unbalancedRCTFullSample : FullFeedbackSample Bool 8 where
  x := fun i ↦ decide ((i : ℕ) < 4)
  Y := fun b i ↦ if b then 1 else if (i : ℕ) < 4 then 0 else 1

private def unbalancedRCTTreatment : Fin 8 → Bool :=
  fun i ↦ decide ((i : ℕ) ≠ 3 ∧ (i : ℕ) ≠ 7)

private noncomputable def unbalancedRCTPolicy : ProbabilityTheory.Kernel Bool Bool :=
  ProbabilityTheory.Kernel.const Bool
    (ENNReal.ofReal (3 / 4) • MeasureTheory.Measure.dirac true +
      ENNReal.ofReal (1 / 4) • MeasureTheory.Measure.dirac false)

/-- **Sample-level counterexample identifying `sampleUpliftSepAbs` as the unique un-rebalanced
curve variant**: on an explicit $N = 8$ unbalanced perfect-RCT sample ($|T| = 6 \neq 2 = |C|$,
projected from 4 convincible `true`-feature units with $Y(1) = 1, Y(0) = 0$ and 4 sure-thing
`false`-feature units with $Y(1) = 1, Y(0) = 1$, each block having 3 treated and 1 control unit)
sorted by ground-truth uplift $\widehat{u}(\mathrm{true}) = 1 > 0 = \widehat{u}(\mathrm{false})$,
both $p = 1 / 2$ ($k = 4, k_T = 3, k_C = 1$) and $p = 1$ ($k = 8, k_T = 6, k_C = 2$) satisfy exact
perfect-RCT group splits and all five rebalanced sample curves are proportional to
`sampleQiniSepAbs` with the same sample constants (`1/6`, `1`, `4/3`, `1/6`), whereas no constant
$c \in \mathbb{R}$ makes `sampleUpliftSepAbs` proportional to `sampleQiniSepAbs` across the two
prefixes (`sampleUpliftSepAbs = 3, 5` vs. `sampleQiniSepAbs = 3, 3`). -/
theorem exists_perfectRCT_upliftSepAbs_not_proportional :
    ∃ (D : LoggedBanditSample Bool 8) (uHat : Bool → ℝ) (ϕ : Equiv.Perm (Fin 8)),
      IsDecreasingScorePerm uHat D.x ϕ ∧
      jointTreatedCount D ϕ 8 = 6 ∧
      jointControlCount D ϕ 8 = 2 ∧
      jointTreatedNat D ϕ 4 = 3 ∧
      jointControlNat D ϕ 4 = 1 ∧
      jointTreatedNat D ϕ 8 = 6 ∧
      jointControlNat D ϕ 8 = 2 ∧
      (sampleUpliftSepRel D ϕ 3 1 = (1 / 6 : ℝ) * sampleQiniSepAbs D ϕ 3 1 ∧
        sampleQiniJointAbs D ϕ 4 = 1 * sampleQiniSepAbs D ϕ 3 1 ∧
        sampleUpliftJointAbs D ϕ 4 = ((6 + 2 : ℝ) / 6) * sampleQiniSepAbs D ϕ 3 1 ∧
        sampleQiniUpliftJointRel D ϕ 4 = (1 / 6 : ℝ) * sampleQiniSepAbs D ϕ 3 1) ∧
      (sampleUpliftSepRel D ϕ 6 2 = (1 / 6 : ℝ) * sampleQiniSepAbs D ϕ 6 2 ∧
        sampleQiniJointAbs D ϕ 8 = 1 * sampleQiniSepAbs D ϕ 6 2 ∧
        sampleUpliftJointAbs D ϕ 8 = ((6 + 2 : ℝ) / 6) * sampleQiniSepAbs D ϕ 6 2 ∧
        sampleQiniUpliftJointRel D ϕ 8 = (1 / 6 : ℝ) * sampleQiniSepAbs D ϕ 6 2) ∧
      ¬ ∃ c : ℝ,
        sampleUpliftSepAbs D ϕ 3 1 = c * sampleQiniSepAbs D ϕ 3 1 ∧
        sampleUpliftSepAbs D ϕ 6 2 = c * sampleQiniSepAbs D ϕ 6 2 := by
  let D : LoggedBanditSample Bool 8 :=
    unbalancedRCTFullSample.toLoggedBandit unbalancedRCTTreatment unbalancedRCTPolicy
  let uHat : Bool → ℝ := fun b ↦ if b then 1 else 0
  let ϕ : Equiv.Perm (Fin 8) := Equiv.refl (Fin 8)
  have hperm : IsDecreasingScorePerm uHat D.x ϕ := by
    intro i j hij
    simp only [D, ϕ, Equiv.refl_apply, FullFeedbackSample.toLoggedBandit_x,
      unbalancedRCTFullSample, uHat]
    by_cases hj : (j : ℕ) < 4
    · have hi : (i : ℕ) < 4 := lt_trans (Fin.lt_def.mp hij) hj
      simp [hi, hj]
    · by_cases hi : (i : ℕ) < 4 <;> simp [hi, hj]
  have hkT4 : jointTreatedNat D ϕ 4 = 3 := by
    simp only [jointTreatedNat_def, D, FullFeedbackSample.toLoggedBandit_t]
    decide
  have hkC4 : jointControlNat D ϕ 4 = 1 := by
    simp only [jointControlNat_def, D, FullFeedbackSample.toLoggedBandit_t]
    decide
  have hkT8 : jointTreatedNat D ϕ 8 = 6 := by
    simp only [jointTreatedNat_def, D, FullFeedbackSample.toLoggedBandit_t]
    decide
  have hkC8 : jointControlNat D ϕ 8 = 2 := by
    simp only [jointControlNat_def, D, FullFeedbackSample.toLoggedBandit_t]
    decide
  have hTC8 : jointTreatedCount D ϕ 8 = 6 := by
    rw [← cast_jointTreatedNat, hkT8]; norm_num
  have hCC8 : jointControlCount D ϕ 8 = 2 := by
    rw [← cast_jointControlNat, hkC8]; norm_num
  have hprop4 := sample_perfectRCT_proportionality D ϕ (p := 1 / 2)
    (by norm_num) (by omega) (by omega) hkT4 hkC4
    (by rw [hTC8]; norm_num) (by rw [hCC8]; norm_num)
  have hprop8 := sample_perfectRCT_proportionality D ϕ (p := 1)
    (by norm_num) (by omega) (by omega) hkT8 hkC8
    (by rw [hTC8]; norm_num) (by rw [hCC8]; norm_num)
  rw [hTC8, hCC8] at hprop4 hprop8
  have hRT4 : sepTreatedResponders D ϕ 3 = 3 := by
    rw [← hkT4, ← jointTreatedResponders_eq_sepTreatedResponders, jointTreatedResponders_def,
      Finset.sum_filter, Fin.sum_univ_eight]
    simp [D, ϕ, unbalancedRCTFullSample, unbalancedRCTTreatment]
    norm_num
  have hRC4 : sepControlResponders D ϕ 1 = 0 := by
    rw [← hkC4, ← jointControlResponders_eq_sepControlResponders, jointControlResponders_def,
      Finset.sum_filter, Fin.sum_univ_eight]
    simp [D, ϕ, unbalancedRCTFullSample, unbalancedRCTTreatment]
  have hRT8 : sepTreatedResponders D ϕ 6 = 6 := by
    rw [← hkT8, ← jointTreatedResponders_eq_sepTreatedResponders, jointTreatedResponders_def,
      Finset.sum_filter, Fin.sum_univ_eight]
    simp [D, ϕ, unbalancedRCTFullSample, unbalancedRCTTreatment]
    norm_num
  have hRC8 : sepControlResponders D ϕ 2 = 1 := by
    rw [← hkC8, ← jointControlResponders_eq_sepControlResponders, jointControlResponders_def,
      Finset.sum_filter, Fin.sum_univ_eight]
    simp [D, ϕ, unbalancedRCTFullSample, unbalancedRCTTreatment]
  refine ⟨D, uHat, ϕ, hperm, hTC8, hCC8, hkT4, hkC4, hkT8, hkC8, hprop4, hprop8, ?_⟩
  rintro ⟨c, hc4, hc8⟩
  simp only [sampleUpliftSepAbs_def, sampleQiniSepAbs_def, upliftSepAbs_def, qiniSepAbs_def,
    hRT4, hRC4, hRT8, hRC8, hTC8, hCC8] at hc4 hc8
  linarith

end PerfectRCTProportionality

end

end Papers.arxiv_2107_00537
