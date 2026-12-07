module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyu Wang, "First-Order Modal
   $\xi$-Calculus: On the Aspects of Application and Bisimulation", arXiv:2110.07689 (v4),
   https://arxiv.org/abs/2110.07689. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07689.Semantics

/-!
# Bisimulation and Bisimulation Invariance for $\mathrm{FOMC}$

This module formalizes pointed genealogical Kripke models, vertical-horizontal bisimulation,
and the bisimulation invariance theorem from Section 4 of Xinyu Wang, *First-Order Modal
$\xi$-Calculus: On the Aspects of Application and Bisimulation* (`arXiv:2110.07689v4`):

- **Pointed genealogical Kripke models (`PointedKripkeModel`)**: pairs $(\mathcal{M}, s)$
  consisting of a genealogical Kripke model $\mathcal{M}$ and a designated world
  $s \in S_{\mathcal{M}}$.
- **Bisimulation (`Bisimilar`, `Bisimulation`)**: well-founded recursive relation between
  pointed genealogical Kripke models combining a horizontal world relation
  $Z \subseteq S_{\mathcal{M}} \times S_{\mathcal{N}}$ and a world-indexed child correspondence
  $f(u, v) \subseteq N_{\mathcal{M}} \times N_{\mathcal{N}}$ satisfying propositional agreement,
  child back-and-forth with recursive child bisimilarity, constant-assignment matching, and
  horizontal back-and-forth with monotonicity of $f$, together with reflexivity (`Bisimilar.refl`)
  and symmetry (`Bisimilar.symm`).
- **Bisimulation invariance (`bisimulation_invariance`)**: bisimilar pointed genealogical Kripke
  models satisfy the exact same $\mathrm{FOMC}$-sentences.

## Main declarations

- `Papers.arxiv_2110_07689.PointedKripkeModel`: pointed genealogical Kripke models.
- `Papers.arxiv_2110_07689.Bisimilar`: well-founded bisimilarity relation between pointed models.
- `Papers.arxiv_2110_07689.Bisimulation`: bundled bisimulation relation and child
  correspondence.
- `Papers.arxiv_2110_07689.bisimilar_def`, `Papers.arxiv_2110_07689.bisimilar_iff`:
  unfolding and bundled-bisimulation characterization of `Bisimilar`.
- `Papers.arxiv_2110_07689.Bisimilar.refl`, `Papers.arxiv_2110_07689.Bisimilar.symm`:
  reflexivity and symmetry of bisimilarity.
- `Papers.arxiv_2110_07689.eval_iff_of_bisimulation`,
  `Papers.arxiv_2110_07689.bisimulation_invariance`,
  `Papers.arxiv_2110_07689.PointedKripkeModel.bisimulation_invariance`: bisimulation invariance
  of $\mathrm{FOMC}$-sentence satisfaction.

## Source correspondence

- `main.tex` (Section 4, Pointed Genealogical Kripke Model):
  `PointedKripkeModel`.
- `main.tex` (Section 4, Bisimilar Pointed Models):
  `Bisimilar`, `Bisimulation`, `bisimilar_def`, `bisimilar_iff`, `Bisimilar.refl`,
  `Bisimilar.symm`.
- `main.tex` (Section 4, Bisimulation Invariance):
  `eval_iff_of_bisimulation`, `bisimulation_invariance`,
  `PointedKripkeModel.bisimulation_invariance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_07689

universe u v w w₁ w₂

section PointedModels

/-- A pointed genealogical Kripke model $(\mathcal{M}, s)$ pairing a genealogical Kripke model
$\mathcal{M}$ with a designated world $s \in S_{\mathcal{M}}$. -/
structure PointedKripkeModel (P : Type u) (C : Type v) : Type (max u v (w + 1)) where
  /-- Underlying genealogical Kripke model $\mathcal{M}$. -/
  model : KripkeModel.{u, v, w} P C
  /-- Designated world $s \in S_{\mathcal{M}}$. -/
  world : model.World

namespace PointedKripkeModel

variable {P : Type u} {C : Type v}

/-- Default pointed genealogical Kripke model with a single world. -/
instance instInhabited : Inhabited (PointedKripkeModel.{u, v, w} P C) :=
  ⟨⟨default, PUnit.unit⟩⟩

/-- Nontriviality of pointed genealogical Kripke models: a two-world model yields two distinct
pointed models. -/
instance instNontrivial : Nontrivial (PointedKripkeModel.{u, v, w} P C) := by
  let M : KripkeModel.{u, v, w} P C :=
    KripkeModel.mk' ⟨ULift.up false⟩ (fun _ _ ↦ False) (fun _ _ ↦ False)
      PEmpty.{w + 1} PEmpty.elim (fun i ↦ PEmpty.elim i)
      (fun _ _ ↦ none) (fun _ i ↦ PEmpty.elim i)
  refine ⟨⟨⟨M, ULift.up false⟩, ⟨M, ULift.up true⟩, fun h ↦ ?_⟩⟩
  injection h with _ hw
  exact Bool.false_ne_true (ULift.up.inj hw)

end PointedKripkeModel

end PointedModels

section Bisimulation

variable {P : Type u} {C : Type v}

/-- Well-founded recursion worker for `Bisimilar` on the vertical child hierarchy of `M`. -/
def bisimilarFix {P : Type u} {C : Type v} :
    ∀ (M : KripkeModel.{u, v, w₁} P C),
      M.World → ∀ (N : KripkeModel.{u, v, w₂} P C), N.World → Prop :=
  @WellFounded.fix (KripkeModel.{u, v, w₁} P C)
    (fun M ↦ M.World → ∀ (N : KripkeModel.{u, v, w₂} P C), N.World → Prop)
    ChildRel wellFounded_childRel fun M rec s N t ↦
    ∃ (Z : M.World → N.World → Prop)
      (f : M.World → N.World → M.Child → N.Child → Prop),
      Z s t ∧
      (∀ u v, Z u v → ∀ p : P, M.val p u ↔ N.val p v) ∧
      (∀ u v, Z u v → ∀ idx₁ : M.Child, ∃ idx₂ : N.Child, f u v idx₁ idx₂) ∧
      (∀ u v, Z u v → ∀ idx₂ : N.Child, ∃ idx₁ : M.Child, f u v idx₁ idx₂) ∧
      (∀ u v, Z u v → ∀ idx₁ idx₂, f u v idx₁ idx₂ →
        rec (M.childModel idx₁) (childRel_childModel M idx₁)
          (M.trans u idx₁) (N.childModel idx₂) (N.trans v idx₂)) ∧
      (∀ u v, Z u v → ∀ c : C,
        (M.assign u c = none ∧ N.assign v c = none) ∨
        (∃ idx₁ idx₂, M.assign u c = some idx₁ ∧ N.assign v c = some idx₂ ∧
          rec (M.childModel idx₁) (childRel_childModel M idx₁)
            (M.trans u idx₁) (N.childModel idx₂) (N.trans v idx₂))) ∧
      (∀ u v, Z u v → ∀ u', M.rel u u' →
        ∃ v', N.rel v v' ∧ Z u' v' ∧ ∀ idx₁ idx₂, f u v idx₁ idx₂ → f u' v' idx₁ idx₂) ∧
      (∀ u v, Z u v → ∀ v', N.rel v v' →
        ∃ u', M.rel u u' ∧ Z u' v' ∧ ∀ idx₁ idx₂, f u v idx₁ idx₂ → f u' v' idx₁ idx₂)

/-- Bisimilarity relation `Bisimilar M s N t` between pointed genealogical Kripke models
$(\mathcal{M}, s)$ and $(\mathcal{N}, t)$, defined by well-founded recursion on the vertical
child hierarchy of $\mathcal{M}$. -/
def Bisimilar (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World) : Prop :=
  bisimilarFix M s N t

/-- Unfolding equation for `Bisimilar` via well-founded recursion on `M`. -/
theorem bisimilar_def (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World) :
    Bisimilar M s N t =
      (∃ (Z : M.World → N.World → Prop)
         (f : M.World → N.World → M.Child → N.Child → Prop),
        Z s t ∧
        (∀ u v, Z u v → ∀ p : P, M.val p u ↔ N.val p v) ∧
        (∀ u v, Z u v → ∀ idx₁ : M.Child, ∃ idx₂ : N.Child, f u v idx₁ idx₂) ∧
        (∀ u v, Z u v → ∀ idx₂ : N.Child, ∃ idx₁ : M.Child, f u v idx₁ idx₂) ∧
        (∀ u v, Z u v → ∀ idx₁ idx₂, f u v idx₁ idx₂ →
          Bisimilar (M.childModel idx₁) (M.trans u idx₁)
            (N.childModel idx₂) (N.trans v idx₂)) ∧
        (∀ u v, Z u v → ∀ c : C,
          (M.assign u c = none ∧ N.assign v c = none) ∨
          (∃ idx₁ idx₂, M.assign u c = some idx₁ ∧ N.assign v c = some idx₂ ∧
            Bisimilar (M.childModel idx₁) (M.trans u idx₁)
              (N.childModel idx₂) (N.trans v idx₂))) ∧
        (∀ u v, Z u v → ∀ u', M.rel u u' →
          ∃ v', N.rel v v' ∧ Z u' v' ∧ ∀ idx₁ idx₂, f u v idx₁ idx₂ → f u' v' idx₁ idx₂) ∧
        (∀ u v, Z u v → ∀ v', N.rel v v' →
          ∃ u', M.rel u u' ∧ Z u' v' ∧ ∀ idx₁ idx₂, f u v idx₁ idx₂ → f u' v' idx₁ idx₂)) := by
  dsimp only [Bisimilar, bisimilarFix]
  rw [WellFounded.fix_eq]

/-- A bisimulation `(Z, f)` between pointed genealogical Kripke models $(\mathcal{M}, s)$ and
$(\mathcal{N}, t)$. -/
structure Bisimulation (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World) : Type (max w₁ w₂) where
  /-- Horizontal bisimulation relation $Z \subseteq S_{\mathcal{M}} \times S_{\mathcal{N}}$. -/
  Z : M.World → N.World → Prop
  /-- World-indexed child correspondence
  $f(u, v) \subseteq N_{\mathcal{M}} \times N_{\mathcal{N}}$. -/
  f : M.World → N.World → M.Child → N.Child → Prop
  /-- The designated pair $(s, t)$ belongs to $Z$. -/
  root : Z s t
  /-- Propositional valuations agree on every $Z$-related pair $(u, v)$. -/
  val_iff : ∀ u v, Z u v → ∀ p : P, M.val p u ↔ N.val p v
  /-- Every child of $\mathcal{M}$ has an $f(u, v)$-related counterpart in $\mathcal{N}$. -/
  child_forth : ∀ u v, Z u v → ∀ idx₁ : M.Child, ∃ idx₂ : N.Child, f u v idx₁ idx₂
  /-- Every child of $\mathcal{N}$ has an $f(u, v)$-related counterpart in $\mathcal{M}$. -/
  child_back : ∀ u v, Z u v → ∀ idx₂ : N.Child, ∃ idx₁ : M.Child, f u v idx₁ idx₂
  /-- Any $f(u, v)$-related pair of children is bisimilar at $(T_{\mathcal{M}}(u, \mathcal{M}'),
  T_{\mathcal{N}}(v, \mathcal{N}'))$. -/
  child_bisim : ∀ u v, Z u v → ∀ idx₁ idx₂, f u v idx₁ idx₂ →
    Bisimilar (M.childModel idx₁) (M.trans u idx₁) (N.childModel idx₂) (N.trans v idx₂)
  /-- Local constant assignments match at every $Z$-related pair $(u, v)$: either both are
  undefined or both point to bisimilar children at their tracked states. -/
  assign_rel : ∀ u v, Z u v → ∀ c : C,
    (M.assign u c = none ∧ N.assign v c = none) ∨
    (∃ idx₁ idx₂, M.assign u c = some idx₁ ∧ N.assign v c = some idx₂ ∧
      Bisimilar (M.childModel idx₁) (M.trans u idx₁) (N.childModel idx₂) (N.trans v idx₂))
  /-- Horizontal zig condition: every $R_{\mathcal{M}}$-step from $u$ is matched by an
  $R_{\mathcal{N}}$-step from $v$ preserving $Z$ and extending $f(u, v)$. -/
  rel_forth : ∀ u v, Z u v → ∀ u', M.rel u u' →
    ∃ v', N.rel v v' ∧ Z u' v' ∧ ∀ idx₁ idx₂, f u v idx₁ idx₂ → f u' v' idx₁ idx₂
  /-- Horizontal zag condition: every $R_{\mathcal{N}}$-step from $v$ is matched by an
  $R_{\mathcal{M}}$-step from $u$ preserving $Z$ and extending $f(u, v)$. -/
  rel_back : ∀ u v, Z u v → ∀ v', N.rel v v' →
    ∃ u', M.rel u u' ∧ Z u' v' ∧ ∀ idx₁ idx₂, f u v idx₁ idx₂ → f u' v' idx₁ idx₂

/-- Characterization of `Bisimilar M s N t` as nonemptiness of `Bisimulation M s N t`. -/
theorem bisimilar_iff (M : KripkeModel.{u, v, w₁} P C) (s : M.World)
    (N : KripkeModel.{u, v, w₂} P C) (t : N.World) :
    Bisimilar M s N t ↔ Nonempty (Bisimulation M s N t) := by
  rw [bisimilar_def]
  constructor
  · rintro ⟨Z, f, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨⟨Z, f, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  · rintro ⟨⟨Z, f, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    exact ⟨Z, f, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- Reflexivity of bisimilarity: every pointed genealogical Kripke model $(\mathcal{M}, s)$ is
bisimilar to itself. -/
theorem Bisimilar.refl (M : KripkeModel.{u, v, w} P C) (s : M.World) :
    Bisimilar M s M s := by
  induction M using wellFounded_childRel.induction with
  | h M ih =>
    rw [bisimilar_def]
    refine ⟨(· = ·), fun _ _ idx₁ idx₂ ↦ idx₁ = idx₂, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro u _ rfl p
      rfl
    · intro _ _ _ idx₁
      exact ⟨idx₁, rfl⟩
    · intro _ _ _ idx₂
      exact ⟨idx₂, rfl⟩
    · rintro u _ rfl idx₁ _ rfl
      exact ih (M.childModel idx₁) (childRel_childModel M idx₁) (M.trans u idx₁)
    · rintro u _ rfl c
      cases h : M.assign u c with
      | none => exact Or.inl ⟨rfl, rfl⟩
      | some idx =>
        exact Or.inr ⟨idx, idx, rfl, rfl,
          ih (M.childModel idx) (childRel_childModel M idx) (M.trans u idx)⟩
    · rintro u _ rfl u' hu'
      exact ⟨u', hu', rfl, fun _ _ h ↦ h⟩
    · rintro u _ rfl v' hv'
      exact ⟨v', hv', rfl, fun _ _ h ↦ h⟩

/-- Symmetry of bisimilarity: if $(\mathcal{M}, s)$ is bisimilar to $(\mathcal{N}, t)$, then
$(\mathcal{N}, t)$ is bisimilar to $(\mathcal{M}, s)$. -/
theorem Bisimilar.symm {M : KripkeModel.{u, v, w₁} P C} {s : M.World}
    {N : KripkeModel.{u, v, w₂} P C} {t : N.World}
    (h : Bisimilar M s N t) : Bisimilar N t M s := by
  induction M using wellFounded_childRel.induction generalizing N t with
  | h M ih =>
    rw [bisimilar_def] at h ⊢
    rcases h with ⟨Z, f, hroot, hval, hcf, hcb, hcbisim, hass, hrf, hrb⟩
    refine ⟨fun v u ↦ Z u v, fun v u idx₂ idx₁ ↦ f u v idx₁ idx₂, hroot, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun v u huv p ↦ (hval u v huv p).symm
    · exact fun v u huv idx₂ ↦ hcb u v huv idx₂
    · exact fun v u huv idx₁ ↦ hcf u v huv idx₁
    · exact fun v u huv idx₂ idx₁ hf ↦
        ih (M.childModel idx₁) (childRel_childModel M idx₁) (hcbisim u v huv idx₁ idx₂ hf)
    · intro v u huv c
      rcases hass u v huv c with ⟨h1, h2⟩ | ⟨idx₁, idx₂, h1, h2, hb⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨idx₂, idx₁, h2, h1,
          ih (M.childModel idx₁) (childRel_childModel M idx₁) hb⟩
    · intro v u huv v' hvv'
      obtain ⟨u', huu', hu'v', hf'⟩ := hrb u v huv v' hvv'
      exact ⟨u', huu', hu'v', fun idx₂ idx₁ hf ↦ hf' idx₁ idx₂ hf⟩
    · intro v u huv u' huu'
      obtain ⟨v', hvv', hu'v', hf'⟩ := hrf u v huv u' huu'
      exact ⟨v', hvv', hu'v', fun idx₂ idx₁ hf ↦ hf' idx₁ idx₂ hf⟩

/-- Leaf child model for the concrete bisimilarity example. -/
abbrev exampleChildModel : KripkeModel.{0, 0, 0} Bool Unit :=
  KripkeModel.mk' ⟨()⟩ (fun _ _ ↦ False) (fun p _ ↦ p)
    PEmpty PEmpty.elim (fun i ↦ PEmpty.elim i)
    (fun _ _ ↦ none) (fun _ i ↦ PEmpty.elim i)

/-- One-world self-loop model with one child and a constant pointing to it. -/
abbrev exampleOneWorldModel : KripkeModel.{0, 0, 0} Bool Unit :=
  KripkeModel.mk' ⟨()⟩ (fun _ _ ↦ True) (fun p _ ↦ p)
    Unit (fun _ ↦ Unit) (fun _ ↦ exampleChildModel.model)
    (fun _ _ ↦ some ()) (fun _ _ ↦ ())

/-- Two-world cycle model with two children and a world-dependent constant assignment. -/
abbrev exampleTwoWorldCycleModel : KripkeModel.{0, 0, 0} Bool Unit :=
  KripkeModel.mk' ⟨false⟩ (fun b₁ b₂ ↦ b₁ ≠ b₂) (fun p _ ↦ p)
    Bool (fun _ ↦ Unit) (fun _ ↦ exampleChildModel.model)
    (fun b _ ↦ some b) (fun _ _ ↦ ())

/-- Concrete non-trivial bisimilarity example: a one-world self-loop model with one child and a
constant pointing to it is bisimilar to a two-world cycle model with two children and a
world-dependent constant assignment. -/
theorem example_oneWorld_bisimilar_twoWorldCycle :
    Bisimilar exampleOneWorldModel () exampleTwoWorldCycleModel false := by
  rw [bisimilar_def]
  refine ⟨fun _ _ ↦ True, fun _ _ _ _ ↦ True, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ p
    rfl
  · intro _ _ _ _
    exact ⟨false, trivial⟩
  · intro _ _ _ _
    exact ⟨(), trivial⟩
  · intro u v _ idx₁ idx₂ _
    exact Bisimilar.refl exampleChildModel ()
  · intro u v _ c
    exact Or.inr ⟨(), v, rfl, rfl, Bisimilar.refl exampleChildModel ()⟩
  · intro u v _ _ _
    exact ⟨!v, by cases v <;> decide, trivial, fun _ _ _ ↦ trivial⟩
  · intro u v _ v' _
    exact ⟨(), trivial, trivial, fun _ _ _ ↦ trivial⟩

end Bisimulation

section BisimulationInvariance

variable {P : Type u} {C : Type v}

/-- Key inductive invariant for bisimulation invariance: along any reachable `EvalOK` evaluation
state, if two worlds `u` and `v` are `w.Z`-related and `i'` simulates `i` up to `w.f u v`, then
`u ∈ eval M i j φ ↔ v ∈ eval N i' j φ`. -/
theorem eval_iff_of_bisimulation
    (k : EvalKey.{u, v, w₁} P C)
    (M : KripkeModel.{u, v, w₁} P C) (φ : Formula P C)
    (hk : k = ⟨M, φ.unguardedFVarCount, φ.size⟩)
    (N : KripkeModel.{u, v, w₂} P C) (s : M.World) (t : N.World)
    (w : Bisimulation M s N t) (u : M.World) (v : N.World) (huv : w.Z u v)
    (i : ModelEnv M) (i' : ModelEnv N) (j : FormulaEnv P C)
    (hokM : EvalOK M i j φ) (hokN : EvalOK N i' j φ)
    (hmap : ∀ x idx₁, i x = some idx₁ → ∃ idx₂, i' x = some idx₂ ∧ w.f u v idx₁ idx₂) :
    u ∈ eval M i j φ ↔ v ∈ eval N i' j φ := by
  induction k using wellFounded_evalKeyRel.induction generalizing
      M φ N s t u v i i' j with
  | h k ih =>
    subst hk
    cases φ with
    | fvar X =>
      obtain ⟨ψ, hjM, h0, hokMψ⟩ := hokM.fvar
      obtain ⟨ψ', hjN, _, hokNψ⟩ := hokN.fvar
      rw [hjM] at hjN
      injection hjN with hψ
      subst hψ
      rw [eval_fvar_of_eq M i j hjM h0, eval_fvar_of_eq N i' j hjM h0]
      have hlt : ψ.unguardedFVarCount < 1 := by omega
      exact ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_fvar M X hlt)
        M ψ rfl N s t w u v huv i i' j hokMψ hokNψ hmap
    | top =>
      simp only [eval_top, Set.mem_univ]
    | prop p =>
      simp only [eval_prop, Set.mem_ofPred_eq]
      exact w.val_iff u v huv p
    | queryVar ψ x =>
      obtain ⟨idx₁, hiM, hokMψ⟩ := hokM.queryVar
      obtain ⟨idx₂, hiN, hf⟩ := hmap x idx₁ hiM
      obtain ⟨idx₂', hiN', hokNψ⟩ := hokN.queryVar
      rw [hiN] at hiN'
      injection hiN' with hidx
      subst hidx
      rw [eval_queryVar_of_eq M i j ψ hiM, eval_queryVar_of_eq N i' j ψ hiN]
      obtain ⟨w'⟩ := (bisimilar_iff _ _ _ _).mp (w.child_bisim u v huv idx₁ idx₂ hf)
      refine ih ⟨M.childModel idx₁, ψ.unguardedFVarCount, ψ.size⟩
        (evalKeyRel_queryVar M idx₁ ψ x)
        (M.childModel idx₁) ψ rfl (N.childModel idx₂)
        (M.trans u idx₁) (N.trans v idx₂) w'
        (M.trans u idx₁) (N.trans v idx₂) w'.root
        (emptyModelEnv _) (emptyModelEnv _) j hokMψ hokNψ fun y idx₁' hy ↦ ?_
      simp at hy
    | queryConst ψ c =>
      rw [eval_queryConst, eval_queryConst]
      rcases w.assign_rel u v huv c with ⟨hMnone, hNnone⟩ | ⟨idx₁, idx₂, hM, hN, hb⟩
      · simp [hMnone, hNnone]
      · simp only [Set.mem_ofPred_eq, hM, hN, Option.some.injEq, exists_eq_left']
        obtain ⟨w'⟩ := (bisimilar_iff _ _ _ _).mp hb
        refine ih ⟨M.childModel idx₁, ψ.unguardedFVarCount, ψ.size⟩
          (evalKeyRel_queryConst M idx₁ ψ c)
          (M.childModel idx₁) ψ rfl (N.childModel idx₂)
          (M.trans u idx₁) (N.trans v idx₂) w'
          (M.trans u idx₁) (N.trans v idx₂) w'.root
          (emptyModelEnv _) (emptyModelEnv _) j
          (hokM.queryConst idx₁) (hokN.queryConst idx₂) fun y idx₁' hy ↦ ?_
        simp at hy
    | neg ψ =>
      simp only [eval_neg, Set.mem_compl_iff]
      exact not_congr (ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_neg M ψ)
        M ψ rfl N s t w u v huv i i' j hokM.neg hokN.neg hmap)
    | and ψ χ =>
      simp only [eval_and, Set.mem_inter_iff]
      exact and_congr
        (ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_and_left M ψ χ)
          M ψ rfl N s t w u v huv i i' j hokM.and_left hokN.and_left hmap)
        (ih ⟨M, χ.unguardedFVarCount, χ.size⟩ (evalKeyRel_and_right M ψ χ)
          M χ rfl N s t w u v huv i i' j hokM.and_right hokN.and_right hmap)
    | box ψ =>
      simp only [eval_box, Set.mem_ofPred_eq]
      constructor
      · intro hu v' hvv'
        obtain ⟨u', huu', hu'v', hf'⟩ := w.rel_back u v huv v' hvv'
        have hmap' : ∀ x idx₁, i x = some idx₁ →
            ∃ idx₂, i' x = some idx₂ ∧ w.f u' v' idx₁ idx₂ := fun x idx₁ hx ↦ by
          obtain ⟨idx₂, hx', hf⟩ := hmap x idx₁ hx
          exact ⟨idx₂, hx', hf' idx₁ idx₂ hf⟩
        exact (ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_box M ψ)
          M ψ rfl N s t w u' v' hu'v' i i' j hokM.box hokN.box hmap').mp (hu u' huu')
      · intro hv u' huu'
        obtain ⟨v', hvv', hu'v', hf'⟩ := w.rel_forth u v huv u' huu'
        have hmap' : ∀ x idx₁, i x = some idx₁ →
            ∃ idx₂, i' x = some idx₂ ∧ w.f u' v' idx₁ idx₂ := fun x idx₁ hx ↦ by
          obtain ⟨idx₂, hx', hf⟩ := hmap x idx₁ hx
          exact ⟨idx₂, hx', hf' idx₁ idx₂ hf⟩
        exact (ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_box M ψ)
          M ψ rfl N s t w u' v' hu'v' i i' j hokM.box hokN.box hmap').mpr (hv v' hvv')
    | all x ψ =>
      simp only [eval_all, Set.mem_ofPred_eq]
      constructor
      · intro hu idx₂
        obtain ⟨idx₁, hf⟩ := w.child_back u v huv idx₂
        have hmap' : ∀ y idx₁', updateModelEnv i x idx₁ y = some idx₁' →
            ∃ idx₂', updateModelEnv i' x idx₂ y = some idx₂' ∧ w.f u v idx₁' idx₂' := by
          intro y idx₁' hy
          by_cases hyx : y = x
          · subst hyx
            simp only [updateModelEnv_self, Option.some.injEq] at hy ⊢
            subst hy
            exact ⟨idx₂, rfl, hf⟩
          · simp only [updateModelEnv_of_ne _ hyx] at hy ⊢
            exact hmap y idx₁' hy
        exact (ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_all M x ψ)
          M ψ rfl N s t w u v huv (updateModelEnv i x idx₁) (updateModelEnv i' x idx₂) j
          (hokM.all idx₁) (hokN.all idx₂) hmap').mp (hu idx₁)
      · intro hv idx₁
        obtain ⟨idx₂, hf⟩ := w.child_forth u v huv idx₁
        have hmap' : ∀ y idx₁', updateModelEnv i x idx₁ y = some idx₁' →
            ∃ idx₂', updateModelEnv i' x idx₂ y = some idx₂' ∧ w.f u v idx₁' idx₂' := by
          intro y idx₁' hy
          by_cases hyx : y = x
          · subst hyx
            simp only [updateModelEnv_self, Option.some.injEq] at hy ⊢
            subst hy
            exact ⟨idx₂, rfl, hf⟩
          · simp only [updateModelEnv_of_ne _ hyx] at hy ⊢
            exact hmap y idx₁' hy
        exact (ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_all M x ψ)
          M ψ rfl N s t w u v huv (updateModelEnv i x idx₁) (updateModelEnv i' x idx₂) j
          (hokM.all idx₁) (hokN.all idx₂) hmap').mpr (hv idx₂)
    | xi X ψ =>
      rw [eval_xi, eval_xi]
      exact ih ⟨M, ψ.unguardedFVarCount, ψ.size⟩ (evalKeyRel_xi M X ψ)
        M ψ rfl N s t w u v huv i i' (updateFormulaEnv j X ψ) hokM.xi hokN.xi hmap

/-- Bisimulation invariance theorem: if pointed genealogical Kripke models $(\mathcal{M}, s)$
and $(\mathcal{N}, t)$ are bisimilar, then they satisfy the exact same $\mathrm{FOMC}$-sentences. -/
theorem bisimulation_invariance
    {M : KripkeModel.{u, v, w₁} P C} {s : M.World}
    {N : KripkeModel.{u, v, w₂} P C} {t : N.World}
    (hbis : Bisimilar M s N t) {φ : Formula P C} (hφ : φ.IsSentence) :
    Models M s φ ↔ Models N t φ := by
  obtain ⟨w⟩ := (bisimilar_iff M s N t).mp hbis
  simp only [models_def]
  refine eval_iff_of_bisimulation ⟨M, φ.unguardedFVarCount, φ.size⟩ M φ rfl
    N s t w s t w.root (emptyModelEnv M) (emptyModelEnv N) (emptyFormulaEnv P C)
    hφ.evalOK hφ.evalOK fun x idx₁ hx ↦ ?_
  simp at hx

/-- Pointed-model form of bisimulation invariance: bisimilar pointed genealogical Kripke models
satisfy the exact same $\mathrm{FOMC}$-sentences. -/
theorem PointedKripkeModel.bisimulation_invariance
    {M₁ : PointedKripkeModel.{u, v, w₁} P C}
    {M₂ : PointedKripkeModel.{u, v, w₂} P C}
    (hbis : Bisimilar M₁.model M₁.world M₂.model M₂.world)
    {φ : Formula P C} (hφ : φ.IsSentence) :
    Models M₁.model M₁.world φ ↔ Models M₂.model M₂.world φ :=
  Papers.arxiv_2110_07689.bisimulation_invariance hbis hφ

/-- On the concrete one-world self-loop model and two-world cycle model, every
$\mathrm{FOMC}$-sentence has the exact same truth value. -/
theorem example_oneWorld_models_iff_twoWorldCycle
    {φ : Formula Bool Unit} (hφ : φ.IsSentence) :
    Models exampleOneWorldModel () φ ↔ Models exampleTwoWorldCycleModel false φ :=
  bisimulation_invariance example_oneWorld_bisimilar_twoWorldCycle hφ

end BisimulationInvariance

end Papers.arxiv_2110_07689
