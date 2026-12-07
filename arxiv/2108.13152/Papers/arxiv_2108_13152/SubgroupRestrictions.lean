module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reemon Spector, "On the Smallest
   Non-trivial Action of SAut(Fn) for Small n", arXiv:2108.13152,
   https://arxiv.org/abs/2108.13152. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Automorphism.SpecialAut
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Papers.arxiv_2108_13152.Defs

import PaperLib.GroupTheory.SpecificGroups.SteinbergModTwo
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.Group

/-!
# Subgroup Restrictions and Factorization Lemmas for $\mathrm{SAut}(F_n)$

This module formalizes the structural subgroup-restriction results from Reemon Spector,
*"On the Smallest Non-trivial Action of $\mathrm{SAut}(F_n)$ for Small $n$"*
(`arXiv:2108.13152v2`, `main.tex`, lines 155–209), together with
reusable permutation-reduction and mod-$2$ factorization lemmas, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Structural helpers and projections**:
  - `exists_alt_map_pair_or_swap`: transitivity of $A_n$ on unordered pairs of distinct indices.
  - `alternatingGroup_hom_of_perm_hom`: reduces any action of $\mathrm{SAut}(F_n)$ ($n \ge 3$) on
    a finite set $X$ with $|X| \le m$ to a homomorphism $\mathrm{SAut}(F_n) \to A_m$ preserving
    triviality, using perfection of $\mathrm{SAut}(F_n)$.
  - `evenSignedPermProj`, `ker_evenSignedPermProj`, `evenSignedPermProj_surjective`,
    `altToEvenSignedPerm`: canonical projection $D_n' \twoheadrightarrow A_n$
    with kernel $(\mathbb{Z}/2\mathbb{Z})^{n-1}$ and canonical embedding $A_n \hookrightarrow D_n'$.
  - `eq_one_of_rho_eq_one_pair`: triviality of $\psi : \mathrm{SAut}(F_n) \to G$ ($n \ge 3$)
    whenever a single right transvection $\rho_{ab}$ lies in $\ker \psi$.
  - `eq_one_of_rho_sq_eq_one_of_slModTwo_trivial`,
    `factors_through_toSLModTwo_of_evenSign_le_ker`: factorization of homomorphisms killing
    $(\mathbb{Z}/2\mathbb{Z})^{n-1}$ (or squaring transvections to $1$) through
    $\mathrm{SL}_n(\mathbb{Z}/2\mathbb{Z})$.
- **Generation and uniqueness from $(D_n', \rho_{12})$**:
  - `rhoZeroOne`, `sup_evenSignedPerm_rho_eq_top`,
    `unique_hom_of_restrict_evenSignedPerm_rho`, `unique_perm_hom_of_restrict_evenSignedPerm_rho`.
- **Centralizer of $\rho_{12}$ inside $D_n'$**:
  - `fixFirstTwoSubgroup`, `fixFirstTwoSubgroup_eq_centralizer`,
    `fixFirstTwoSubgroup_eq_centralizer_five_le`,
    `commute_map_rhoZeroOne_of_mem_fixFirstTwo`, `map_rhoZeroOne_mem_centralizer_fixFirstTwo`.
- **Homomorphism classes and $A_n$-compatibility**:
  - `AreRelatedHoms`, `areRelatedHoms_equivalence`, `homClassSetoid`, `HomClass`,
    `homClass_mk_eq_iff`.
  - `restrict_evenSignedPerm_comp_alt_eq`, `not_extendable_of_non_conjugate_alt_images`,
    `not_extendable_of_homClass_reps_non_conjugate_alt_images`.

## Source correspondence

- `main.tex`:
  - Lemma 3.4 (``, lines 157–170): `sup_evenSignedPerm_rho_eq_top`,
    `unique_hom_of_restrict_evenSignedPerm_rho`, `unique_perm_hom_of_restrict_evenSignedPerm_rho`.
  - Lemma 3.5 (``, lines 174–191): `fixFirstTwoSubgroup`,
    `fixFirstTwoSubgroup_eq_centralizer`, `fixFirstTwoSubgroup_eq_centralizer_five_le`.
  - Corollary 3.6 (``, lines 193–196):
    `commute_map_rhoZeroOne_of_mem_fixFirstTwo`, `map_rhoZeroOne_mem_centralizer_fixFirstTwo`.
  - Definition 3.7 (``, lines 198–201): `AreRelatedHoms`, `homClassSetoid`,
    `HomClass`.
  - Remark 3.8 (``, lines 203–209): `restrict_evenSignedPerm_comp_alt_eq`,
    `not_extendable_of_non_conjugate_alt_images`,
    `not_extendable_of_homClass_reps_non_conjugate_alt_images`.

## Formalization Notes

- **Lemma 3.4 (``, `main.tex:157-170`)**:
  1. The compiled statement omits the rank lower bound $n \ge 3$ (when $n = 2$,
     $\langle D_2', \rho_{12} \rangle$ does not generate $\mathrm{SAut}(F_2)$). Here
     `sup_evenSignedPerm_rho_eq_top` and its uniqueness corollaries require `3 ≤ n`.
  2. The compiled proof claims $A_n$ acts transitively on ordered pairs $(i, j)$ of distinct
     indices, which fails at $n = 3$ (where $A_3$ has two orbits of size $3$ on ordered distinct
     pairs). The proof here repairs that step using the $3$-cycle $(0\,1\,2) \in A_n$ and Gersten's
     relation $(r_2)$ to generate both $\rho_{01}$ and $\rho_{10}$, from which $A_n$-transitivity
     on unordered pairs yields all $\rho_{ij}$.
- **Lemma 3.5 (``, `main.tex:188`)**: The compiled proof writes
  $g(a_1) \ne a_1^{\pm 1}$ directly after assuming $g(a_1) \ne a_1$; spelling out the
  $g(a_1) = a_1^{-1}$ contradiction covers all cases, and the identity $S = C_{D_n'}(\rho_{12})$
  is proved for all $n \ge 2$ (`fixFirstTwoSubgroup_eq_centralizer`) as well as specialized to
  $n \ge 5$ (`fixFirstTwoSubgroup_eq_centralizer_five_le`).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2108_13152

/-! ### Structural Helpers and Projections -/

section StructuralHelpers

private lemma exists_third_fin {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  have hcard := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) {i, j}
  have hle : ({i, j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
  have hinter : (Finset.univ : Finset (Fin n)) ∩ {i, j} = {i, j} := by simp
  rw [hinter, Finset.card_fin] at hcard
  obtain ⟨k, hk⟩ := Finset.card_pos.mp
    (by omega : 0 < (Finset.univ \ {i, j} : Finset (Fin n)).card)
  exact ⟨k, fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h]),
    fun h ↦ (Finset.mem_sdiff.mp hk).2 (by simp [h])⟩

/-- For any $n$ and any two pairs of distinct indices $(a, b)$ and $(i, j)$ in `Fin n`, there is an
even permutation $\sigma \in A_n$ mapping $(a, b)$ to either $(i, j)$ or $(j, i)$. -/
theorem exists_alt_map_pair_or_swap {n : ℕ} {a b i j : Fin n}
    (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : alternatingGroup (Fin n),
      (σ.1 a = i ∧ σ.1 b = j) ∨ (σ.1 a = j ∧ σ.1 b = i) := by
  let τ₁ : Equiv.Perm (Fin n) := Equiv.swap a i
  let τ₂ : Equiv.Perm (Fin n) := Equiv.swap (τ₁ b) j
  let τ : Equiv.Perm (Fin n) := τ₂ * τ₁
  have hτ₁b : τ₁ b ≠ i :=
    fun h ↦ hab (τ₁.injective (h.trans (Equiv.swap_apply_left a i).symm)).symm
  have hτa : τ a = i := by
    simp [τ, τ₁, τ₂, Equiv.swap_apply_of_ne_of_ne hτ₁b.symm hij]
  have hτb : τ b = j := by simp [τ, τ₂]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hsign | hsign
  · exact ⟨⟨τ, Equiv.Perm.mem_alternatingGroup.mpr hsign⟩, Or.inl ⟨hτa, hτb⟩⟩
  · have hswap : Equiv.Perm.sign (Equiv.swap i j * τ) = 1 := by
      rw [map_mul, Equiv.Perm.sign_swap hij, hsign]; decide
    refine ⟨⟨Equiv.swap i j * τ, Equiv.Perm.mem_alternatingGroup.mpr hswap⟩, Or.inr ⟨?_, ?_⟩⟩
    · simp [Equiv.Perm.mul_apply, hτa]
    · simp [Equiv.Perm.mul_apply, hτb]

private lemma subgroup_eq_top_of_eq_on_sup {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H ⊔ K = ⊤) {M : Type*} [Monoid M] {f g : G →* M}
    (hH : ∀ x ∈ H, f x = g x) (hK : ∀ x ∈ K, f x = g x) : f = g := by
  let E : Subgroup G :=
    { carrier := { x | f x = g x }
      one_mem' := by simp
      mul_mem' := fun hx hy ↦ by simp only [Set.mem_ofPred_eq, map_mul] at hx hy ⊢; rw [hx, hy]
      inv_mem' := fun {x} hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        calc f x⁻¹ = f x⁻¹ * 1 := (mul_one _).symm
          _ = f x⁻¹ * (g x * g x⁻¹) := by rw [← map_mul, mul_inv_cancel, map_one]
          _ = f x⁻¹ * (f x * g x⁻¹) := by rw [hx]
          _ = (f x⁻¹ * f x) * g x⁻¹ := (mul_assoc _ _ _).symm
          _ = g x⁻¹ := by rw [← map_mul, inv_mul_cancel, map_one, one_mul] }
  have htop : (⊤ : Subgroup G) ≤ E := hHK ▸ sup_le hH hK
  exact MonoidHom.ext fun x ↦ htop (Subgroup.mem_top x)

/-- For $n \ge 3$, every action of $\mathrm{SAut}(F_n)$ on a finite set $X$ of cardinality at most
$m$ yields a homomorphism $\mathrm{SAut}(F_n) \to A_m$ that is trivial if and only if the
original action is trivial. -/
theorem alternatingGroup_hom_of_perm_hom {n m : ℕ} (hn : 3 ≤ n) {X : Type*} [Finite X]
    (hX : Nat.card X ≤ m) (ψ : FreeGroup.specialAut n →* Equiv.Perm X) :
    ∃ ψ' : FreeGroup.specialAut n →* alternatingGroup (Fin m), (ψ' = 1 ↔ ψ = 1) := by
  classical
  let e : X ≃ Fin (Nat.card X) := Finite.equivFinOfCardEq rfl
  let p : Fin m → Prop := fun j ↦ j.val < Nat.card X
  let f : X ≃ Subtype p := e.trans
    { toFun := fun k ↦ ⟨⟨k.val, lt_of_lt_of_le k.isLt hX⟩, k.isLt⟩
      invFun := fun j ↦ ⟨j.1.val, j.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let ι : Equiv.Perm X →* Equiv.Perm (Fin m) := Equiv.Perm.extendDomainHom f
  let φ : FreeGroup.specialAut n →* Equiv.Perm (Fin m) := ι.comp ψ
  have hperfect := FreeGroup.isPerfect_specialAut hn
  have hsign : ∀ g : FreeGroup.specialAut n, φ g ∈ alternatingGroup (Fin m) := by
    let χ : FreeGroup.specialAut n →* ℤˣ := Equiv.Perm.sign.comp φ
    have hker : commutator (FreeGroup.specialAut n) ≤ χ.ker := by
      rw [commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      change χ ⁅a, b⁆ = 1
      simp only [commutatorElement_def, map_mul, map_inv]
      rw [mul_comm (χ a) (χ b)]
      group
    intro g
    rw [Equiv.Perm.mem_alternatingGroup]
    exact MonoidHom.mem_ker.mp (hker (hperfect.commutator_eq_top ▸ Subgroup.mem_top g))
  refine ⟨φ.codRestrict (alternatingGroup (Fin m)) hsign, ?_⟩
  constructor
  · intro h
    ext g : 1
    have hg : φ g = 1 := congrArg Subtype.val (DFunLike.congr_fun h g)
    exact Equiv.Perm.extendDomainHom_injective f (hg.trans (map_one ι).symm)
  · intro h
    ext g : 1
    simp [φ, h]

/-- Canonical projection $D_n' \twoheadrightarrow A_n$ forgetting the sign vector $\varepsilon$. -/
noncomputable def evenSignedPermProj (n : ℕ) :
    FreeGroup.evenSignedPermSubgroup n →* alternatingGroup (Fin n) where
  toFun g :=
    let h := FreeGroup.mem_evenSignedPermSubgroup_iff.mp g.2
    ⟨h.choose, h.choose_spec.choose_spec.1⟩
  map_one' := by
    apply Subtype.ext
    have h := FreeGroup.mem_evenSignedPermSubgroup_iff.mp (1 : FreeGroup.evenSignedPermSubgroup n).2
    have h1 : (1 : FreeGroup.evenSignedPermSubgroup n).1.1 =
        FreeGroup.signedPermAut (1 : Equiv.Perm (Fin n)) (fun _ ↦ true) :=
      (FreeGroup.signedPermAut_refl n).symm
    exact (FreeGroup.signedPermAut_injective
      (h.choose_spec.choose_spec.2.2.symm.trans h1)).1
  map_mul' g₁ g₂ := by
    apply Subtype.ext
    have h₁ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp g₁.2
    have h₂ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp g₂.2
    have h₁₂ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp (g₁ * g₂).2
    have hg₁ := h₁.choose_spec.choose_spec.2.2
    have hg₂ := h₂.choose_spec.choose_spec.2.2
    have hmul : (g₁ * g₂).1.1 =
        FreeGroup.signedPermAut (h₁.choose * h₂.choose)
          (fun i ↦ h₂.choose_spec.choose i == h₁.choose_spec.choose (h₂.choose i)) :=
      calc (g₁ * g₂).1.1 = g₁.1.1 * g₂.1.1 := rfl
        _ = FreeGroup.signedPermAut h₁.choose h₁.choose_spec.choose *
              FreeGroup.signedPermAut h₂.choose h₂.choose_spec.choose :=
          congrArg₂ (· * ·) hg₁ hg₂
        _ = _ := FreeGroup.signedPermAut_mul_signedPermAut _ _ _ _
    exact (FreeGroup.signedPermAut_injective
      (h₁₂.choose_spec.choose_spec.2.2.symm.trans hmul)).1

lemma evenSignedPermProj_def (n : ℕ) (g : FreeGroup.evenSignedPermSubgroup n) :
    (evenSignedPermProj n g : Equiv.Perm (Fin n)) =
      (FreeGroup.mem_evenSignedPermSubgroup_iff.mp g.2).choose := by rfl

/-- Evaluation of `evenSignedPermProj` on a signed-permutation presentation of `g`. -/
theorem evenSignedPermProj_signedPermAut {n : ℕ} {g : FreeGroup.evenSignedPermSubgroup n}
    {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool}
    (hσ : σ ∈ alternatingGroup (Fin n)) (hg : g.1.1 = FreeGroup.signedPermAut σ ε) :
    evenSignedPermProj n g = ⟨σ, hσ⟩ := by
  apply Subtype.ext
  have h := FreeGroup.mem_evenSignedPermSubgroup_iff.mp g.2
  exact (FreeGroup.signedPermAut_injective (h.choose_spec.choose_spec.2.2.symm.trans hg)).1

/-- The kernel of `evenSignedPermProj n` is the even-sign subgroup
$(\mathbb{Z}/2\mathbb{Z})^{n-1}$ inside $D_n'$. -/
theorem ker_evenSignedPermProj (n : ℕ) :
    (evenSignedPermProj n).ker =
      (FreeGroup.evenSignSubgroup n).subgroupOf (FreeGroup.evenSignedPermSubgroup n) := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, FreeGroup.mem_evenSignSubgroup_iff]
  constructor
  · intro hg
    obtain ⟨σ, ε, hσ, hε, hge⟩ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp g.2
    rw [evenSignedPermProj_signedPermAut hσ hge, Subtype.ext_iff, Subgroup.coe_one] at hg
    dsimp only at hg
    subst hg
    exact ⟨ε, hε, hge⟩
  · rintro ⟨ε, _, hge⟩
    exact evenSignedPermProj_signedPermAut (Subgroup.one_mem _) hge

theorem mem_ker_evenSignedPermProj_iff {n : ℕ} (g : FreeGroup.evenSignedPermSubgroup n) :
    g ∈ (evenSignedPermProj n).ker ↔ g.1 ∈ FreeGroup.evenSignSubgroup n := by
  rw [ker_evenSignedPermProj, Subgroup.mem_subgroupOf]

@[simp, grind =]
theorem evenSignedPermProj_eq_one_iff {n : ℕ} (g : FreeGroup.evenSignedPermSubgroup n) :
    evenSignedPermProj n g = 1 ↔ g.1 ∈ FreeGroup.evenSignSubgroup n := by
  rw [← MonoidHom.mem_ker, mem_ker_evenSignedPermProj_iff]

/-- Canonical embedding $A_n \hookrightarrow D_n'$. -/
@[expose] noncomputable def altToEvenSignedPerm (n : ℕ) :
    alternatingGroup (Fin n) →* FreeGroup.evenSignedPermSubgroup n where
  toFun σ := ⟨FreeGroup.altSubgroupHom n σ,
    FreeGroup.mem_evenSignedPermSubgroup_iff.mpr ⟨σ.1, fun _ ↦ true, σ.2, by simp, rfl⟩⟩
  map_one' := Subtype.ext (_root_.map_one (FreeGroup.altSubgroupHom n))
  map_mul' σ₁ σ₂ := Subtype.ext (_root_.map_mul (FreeGroup.altSubgroupHom n) σ₁ σ₂)

lemma altToEvenSignedPerm_def (n : ℕ) (σ : alternatingGroup (Fin n)) :
    altToEvenSignedPerm n σ = ⟨FreeGroup.altSubgroupHom n σ,
      FreeGroup.mem_evenSignedPermSubgroup_iff.mpr ⟨σ.1, fun _ ↦ true, σ.2, by simp, rfl⟩⟩ :=
  rfl

@[simp, grind =]
lemma coe_altToEvenSignedPerm (n : ℕ) (σ : alternatingGroup (Fin n)) :
    (altToEvenSignedPerm n σ : FreeGroup.specialAut n) = FreeGroup.altSubgroupHom n σ := rfl

theorem altToEvenSignedPerm_injective (n : ℕ) :
    Function.Injective (altToEvenSignedPerm n) :=
  fun _ _ h ↦ FreeGroup.altSubgroupHom_injective n (congrArg Subtype.val h)

@[simp, grind =]
theorem evenSignedPermProj_altToEvenSignedPerm (n : ℕ) (σ : alternatingGroup (Fin n)) :
    evenSignedPermProj n (altToEvenSignedPerm n σ) = σ :=
  evenSignedPermProj_signedPermAut σ.2 rfl

@[simp, grind =]
theorem evenSignedPermProj_comp_altToEvenSignedPerm (n : ℕ) :
    (evenSignedPermProj n).comp (altToEvenSignedPerm n) = MonoidHom.id _ :=
  MonoidHom.ext (evenSignedPermProj_altToEvenSignedPerm n)

theorem evenSignedPermProj_surjective (n : ℕ) : Function.Surjective (evenSignedPermProj n) :=
  fun σ ↦ ⟨altToEvenSignedPerm n σ, evenSignedPermProj_altToEvenSignedPerm n σ⟩

private lemma altSubgroupHom_conj_rhoTransvection {n : ℕ} (σ : alternatingGroup (Fin n))
    {i j : Fin n} (hij : i ≠ j) :
    FreeGroup.altSubgroupHom n σ * FreeGroup.rhoTransvection hij *
      (FreeGroup.altSubgroupHom n σ)⁻¹ =
      FreeGroup.rhoTransvection (σ.1.injective.ne hij) := by
  ext1
  exact FreeGroup.permSubgroupHom_conj_rhoTransvection σ.1 hij

/-- For $n \ge 3$, if a homomorphism out of $\mathrm{SAut}(F_n)$ annihilates a single right
transvection $\rho_{ab}$, then it is trivial. -/
theorem eq_one_of_rho_eq_one_pair {n : ℕ} (hn : 3 ≤ n) {G : Type*} [Group G]
    (ψ : FreeGroup.specialAut n →* G) {a b : Fin n} (hab : a ≠ b)
    (h : ψ (FreeGroup.rhoTransvection hab) = 1) : ψ = 1 := by
  have hrho_all : ∀ {i j : Fin n} (hij : i ≠ j), ψ (FreeGroup.rhoTransvection hij) = 1 := by
    have hfrom : ∀ {c d : Fin n} (hcd : c ≠ d) (σ : alternatingGroup (Fin n)),
        ψ (FreeGroup.rhoTransvection hcd) = 1 →
        ψ (FreeGroup.rhoTransvection (σ.1.injective.ne hcd)) = 1 := by
      intro c d hcd σ hc
      rw [← altSubgroupHom_conj_rhoTransvection σ hcd, map_mul, map_mul, map_inv, hc, mul_one,
        mul_inv_cancel]
    have hsymm_from : ∀ {c d : Fin n} (hcd : c ≠ d),
        ψ (FreeGroup.rhoTransvection hcd.symm) = 1 → ψ (FreeGroup.rhoTransvection hcd) = 1 := by
      intro c d hcd hsymm
      have hg := congrArg ψ (FreeGroup.gerstenW_conj_rhoTransvection hcd)
      rw [map_mul, map_mul, map_inv, map_inv, hsymm, inv_one] at hg
      have hconj1 : ψ (FreeGroup.gerstenW hcd) * ψ (FreeGroup.rhoTransvection hcd) *
          (ψ (FreeGroup.gerstenW hcd))⁻¹ = 1 := hg
      have h1 := congrArg (fun z ↦ (ψ (FreeGroup.gerstenW hcd))⁻¹ * z * ψ (FreeGroup.gerstenW hcd))
        hconj1
      simpa [mul_assoc] using h1
    intro i j hij
    obtain ⟨σ, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := exists_alt_map_pair_or_swap hab hij
    · exact hfrom hab σ h
    · exact hsymm_from hij (hfrom hab σ h)
  have hker : Subgroup.closure (FreeGroup.transvectionGens n) ≤ ψ.ker := by
    rw [Subgroup.closure_le]
    rintro g ⟨i, j, hij, rfl | rfl⟩
    · exact hrho_all hij
    · change ψ (FreeGroup.lambdaTransvection hij) = 1
      rw [← FreeGroup.gerstenW_sq_conj_rhoTransvection hij, map_mul, map_mul, map_inv,
        hrho_all hij, mul_one, mul_inv_cancel]
  rw [FreeGroup.closure_transvections_eq_top (by omega)] at hker
  ext x
  exact hker (Subgroup.mem_top x)

/-- The even-sign subgroup $(\mathbb{Z}/2\mathbb{Z})^{n-1}$ is contained in $D_n'$. -/
theorem evenSignSubgroup_le_evenSignedPermSubgroup (n : ℕ) :
    FreeGroup.evenSignSubgroup n ≤ FreeGroup.evenSignedPermSubgroup n := by
  rw [FreeGroup.evenSignedPermSubgroup_eq_sup]
  exact le_sup_left

/-- For any distinct indices $i \ne j$, the square $w_{ij}^2$ of the Gersten Weyl element lies in
the even-sign subgroup $(\mathbb{Z}/2\mathbb{Z})^{n-1}$. -/
theorem gerstenW_sq_mem_evenSignSubgroup {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    FreeGroup.gerstenW hij ^ 2 ∈ FreeGroup.evenSignSubgroup n := by
  rw [FreeGroup.mem_evenSignSubgroup_iff]
  refine ⟨fun k ↦ decide (k ≠ i ∧ k ≠ j), ?_, FreeGroup.mulAut_ext_of fun k ↦ ?_⟩
  · have hset : (Finset.univ.filter fun k : Fin n ↦ decide (k ≠ i ∧ k ≠ j) = false) =
        {i, j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, decide_eq_false_iff_not, not_and_or, not_ne_iff]
    rw [hset, Finset.card_pair hij]
    exact ⟨1, rfl⟩
  · rw [FreeGroup.gerstenW_sq, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq,
      MulAut.mul_apply]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hki]
      · simp [hki, hkj]

private lemma inv_conj_involution_comm {G : Type*} [Group G] {a b c : G}
    (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) (hc : c ^ 2 = 1) (hcomm : ⁅a⁻¹, b⁆ = c) :
    Commute a c := by
  have ha_inv : a⁻¹ = a := inv_eq_of_mul_eq_one_left (by simpa [sq] using ha)
  have hb_inv : b⁻¹ = b := inv_eq_of_mul_eq_one_left (by simpa [sq] using hb)
  have hc_inv : c⁻¹ = c := inv_eq_of_mul_eq_one_left (by simpa [sq] using hc)
  have hcab : c = a * b * a * b := by
    simpa [commutatorElement_def, ha_inv, hb_inv, mul_assoc] using hcomm.symm
  have hcba : c = b * a * b * a := by
    rw [← hc_inv, hcab]
    simp [mul_assoc, ha_inv, hb_inv]
  rw [commute_iff_eq]
  calc a * c = a * (a * b * a * b) := by rw [hcab]
    _ = (a * a) * b * a * b := by group
    _ = b * a * b := by rw [← sq, ha, one_mul]
    _ = (b * a * b) * (a * a) := by rw [← sq, ha, mul_one]
    _ = (b * a * b * a) * a := by group
    _ = c * a := by rw [← hcba]

private lemma slModTwoHom_of_rho_sq_eq_one {n : ℕ} (hn : 3 ≤ n) {G : Type*} [Group G]
    (ψ : FreeGroup.specialAut n →* G)
    (hsq : ∀ {i j : Fin n} (hij : i ≠ j), ψ (FreeGroup.rhoTransvection hij) ^ 2 = 1) :
    ∃ Φ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →* G,
      ∀ {i j : Fin n} (hij : i ≠ j),
        Φ (Matrix.SpecialLinearGroup.transvection hij 1) =
          ψ (FreeGroup.rhoTransvection hij.symm) := by
  let x : ∀ {i j : Fin n}, i ≠ j → G := fun {i j} hij ↦ ψ (FreeGroup.rhoTransvection hij.symm)
  have hx_inv : ∀ {i j : Fin n} (hij : i ≠ j), (x hij)⁻¹ = x hij := fun {i j} hij ↦
    inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq hij.symm)
  have hx_sq : ∀ {i j : Fin n} (hij : i ≠ j), x hij * x hij = 1 := fun {i j} hij ↦ by
    simpa [sq] using hsq hij.symm
  have hx_comm : ∀ {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l),
      j ≠ k → i ≠ l → Commute (x hij) (x hkl) := by
    intro i j k l hij hkl hjk hil
    by_cases hjl : j = l
    · subst hjl
      by_cases hik : i = k
      · subst hik; exact Commute.refl _
      · have hcomm_rho := congrArg ψ (FreeGroup.transvection_r2_rho hij.symm hik hkl.symm)
        rw [map_commutatorElement, map_inv] at hcomm_rho
        exact inv_conj_involution_comm (hsq hij.symm) (hsq hik) (hsq hkl.symm) hcomm_rho
    · exact (FreeGroup.transvection_r1_rho hij.symm hkl.symm hjl hjk hil).map ψ
  have hx_chev : ∀ {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      ⁅x hij, x hjk⁆ = x hik := by
    intro i j k hij hjk hik
    have hrel := congrArg ψ (FreeGroup.transvection_r2_rho hjk.symm hij.symm hik.symm)
    rw [map_commutatorElement, map_inv] at hrel
    change ⁅(x hjk)⁻¹, x hij⁆ = x hik at hrel
    rw [hx_inv hjk] at hrel
    calc ⁅x hij, x hjk⁆ = (⁅x hjk, x hij⁆)⁻¹ := by
          rw [commutatorElement_def, commutatorElement_def]; group
      _ = (x hik)⁻¹ := by rw [hrel]
      _ = x hik := hx_inv hik
  let Φst : TauCeti.UnstableSteinbergGroup n (ZMod 2) →* G :=
    TauCeti.UnstableSteinbergGroup.liftModTwo x hx_sq hx_comm hx_chev
  let Φ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →* G :=
    Φst.comp (TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv hn).symm.toMonoidHom
  refine ⟨Φ, fun {i j} hij ↦ ?_⟩
  have hgen : (TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv hn).symm
      (Matrix.SpecialLinearGroup.transvection hij 1) =
      TauCeti.IndexedSteinbergGroup.gen hij (1 : ZMod 2) := by
    apply (TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv hn).injective
    rw [MulEquiv.apply_symm_apply, TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv_apply,
      TauCeti.UnstableSteinbergGroup.toSLModTwo_gen]
  change Φst ((TauCeti.UnstableSteinbergGroup.toSLModTwoEquiv hn).symm
    (Matrix.SpecialLinearGroup.transvection hij 1)) = x hij
  rw [hgen, TauCeti.UnstableSteinbergGroup.liftModTwo_gen_one]

/-- For $n \ge 3$, if $\psi : \mathrm{SAut}(F_n) \to G$ sends every right transvection to an
element squaring to $1$ and every homomorphism $\mathrm{SL}_n(\mathbb{Z}/2\mathbb{Z}) \to G$ is
trivial, then $\psi$ is trivial. -/
theorem eq_one_of_rho_sq_eq_one_of_slModTwo_trivial {n : ℕ} (hn : 3 ≤ n) {G : Type*} [Group G]
    (ψ : FreeGroup.specialAut n →* G)
    (hsq : ∀ {i j : Fin n} (hij : i ≠ j), ψ (FreeGroup.rhoTransvection hij) ^ 2 = 1)
    (htriv : ∀ Φ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →* G, Φ = 1) : ψ = 1 := by
  obtain ⟨Φ, hΦ⟩ := slModTwoHom_of_rho_sq_eq_one hn ψ hsq
  have hΦ1 : Φ = 1 := htriv Φ
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hkill : ψ (FreeGroup.rhoTransvection h01) = 1 := by
    have h := hΦ h01.symm
    rw [hΦ1, MonoidHom.one_apply] at h
    exact h.symm
  exact eq_one_of_rho_eq_one_pair hn ψ h01 hkill

/-- For $n \ge 3$, any homomorphism $\psi : \mathrm{SAut}(F_n) \to G$ whose kernel contains the
even-sign subgroup $(\mathbb{Z}/2\mathbb{Z})^{n-1}$ factors through the mod-$2$ reduction
$\mathrm{SAut}(F_n) \to \mathrm{SL}_n(\mathbb{Z}/2\mathbb{Z})$. -/
theorem factors_through_toSLModTwo_of_evenSign_le_ker {n : ℕ} (hn : 3 ≤ n) {G : Type*} [Group G]
    (ψ : FreeGroup.specialAut n →* G) (hle : FreeGroup.evenSignSubgroup n ≤ ψ.ker) :
    ∃ Φ : Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →* G,
      ψ = Φ.comp (FreeGroup.toSLModTwo n) := by
  have hsq : ∀ {i j : Fin n} (hij : i ≠ j), ψ (FreeGroup.rhoTransvection hij) ^ 2 = 1 := by
    intro i j hij
    obtain ⟨k, hki, hkj⟩ := exists_third_fin hn i j
    have hconj : FreeGroup.gerstenW hkj.symm ^ 2 * FreeGroup.rhoTransvection hij *
        (FreeGroup.gerstenW hkj.symm ^ 2)⁻¹ = (FreeGroup.rhoTransvection hij)⁻¹ := by
      ext1
      have hinv : ((FreeGroup.gerstenW hkj.symm ^ 2)⁻¹).1 =
          FreeGroup.flipAut k * FreeGroup.flipAut j := by
        rw [Subgroup.coe_inv]
        apply inv_eq_of_mul_eq_one_right
        rw [FreeGroup.gerstenW_sq]
        calc FreeGroup.flipAut j * FreeGroup.flipAut k *
              (FreeGroup.flipAut k * FreeGroup.flipAut j)
            = FreeGroup.flipAut j * (FreeGroup.flipAut k * FreeGroup.flipAut k) *
                FreeGroup.flipAut j := by group
          _ = 1 := by
              rw [FreeGroup.flipAut_mul_self, mul_one, FreeGroup.flipAut_mul_self]
      rw [Subgroup.coe_mul, Subgroup.coe_mul, FreeGroup.gerstenW_sq, hinv]
      calc FreeGroup.flipAut j * FreeGroup.flipAut k * (FreeGroup.rhoTransvection hij).1 *
            (FreeGroup.flipAut k * FreeGroup.flipAut j)
          = FreeGroup.flipAut j * (FreeGroup.flipAut k * (FreeGroup.rhoTransvection hij).1 *
              FreeGroup.flipAut k) * FreeGroup.flipAut j := by group
        _ = FreeGroup.flipAut j * ((FreeGroup.rhoTransvection hij).1 *
              (FreeGroup.flipAut k * FreeGroup.flipAut k)) * FreeGroup.flipAut j := by
              rw [(FreeGroup.flipAut_conj_rhoTransvection_ne hij hki hkj).eq]; group
        _ = FreeGroup.flipAut j * (FreeGroup.rhoTransvection hij).1 * FreeGroup.flipAut j := by
              rw [FreeGroup.flipAut_mul_self, mul_one]
        _ = ((FreeGroup.rhoTransvection hij)⁻¹).1 :=
              FreeGroup.flipAut_conj_rhoTransvection_right hij
    have hw : ψ (FreeGroup.gerstenW hkj.symm ^ 2) = 1 :=
      hle (gerstenW_sq_mem_evenSignSubgroup hkj.symm)
    have hinv_eq : ψ (FreeGroup.rhoTransvection hij) = (ψ (FreeGroup.rhoTransvection hij))⁻¹ := by
      have h := congrArg ψ hconj
      simpa [hw] using h
    rw [sq]
    nth_rw 2 [hinv_eq]
    rw [mul_inv_cancel]
  have hlam : ∀ {i j : Fin n} (hij : i ≠ j),
      ψ (FreeGroup.lambdaTransvection hij) = ψ (FreeGroup.rhoTransvection hij) := by
    intro i j hij
    have hw : ψ (FreeGroup.gerstenW hij ^ 2) = 1 := hle (gerstenW_sq_mem_evenSignSubgroup hij)
    have h := congrArg ψ (FreeGroup.gerstenW_sq_conj_rhoTransvection hij)
    simpa [hw] using h.symm
  obtain ⟨Φ, hΦ⟩ := slModTwoHom_of_rho_sq_eq_one hn ψ hsq
  refine ⟨Φ, ?_⟩
  have hagree : ∀ g ∈ Subgroup.closure (FreeGroup.transvectionGens n),
      ψ g = Φ.comp (FreeGroup.toSLModTwo n) g := by
    intro g hg
    refine Subgroup.closure_induction (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by simp [ha, hb]) (fun a _ ha ↦ by simp [ha]) hg
    rcases hy with ⟨i, j, hij, rfl | rfl⟩
    · simp only [MonoidHom.comp_apply, FreeGroup.toSLModTwo_def,
        FreeGroup.specialAutToSL_rhoTransvection, Matrix.SpecialLinearGroup.map_transvection,
        map_one]
      exact (hΦ hij.symm).symm
    · simp only [MonoidHom.comp_apply, FreeGroup.toSLModTwo_def,
        FreeGroup.specialAutToSL_lambdaTransvection, Matrix.SpecialLinearGroup.map_transvection,
        map_one]
      rw [hlam hij, ← hΦ hij.symm]
  exact MonoidHom.ext fun g ↦
    hagree g ((FreeGroup.closure_transvections_eq_top (n := n) (by omega)).symm ▸
      Subgroup.mem_top g)

end StructuralHelpers

/-! ### Generation and Uniqueness from $(D_n', \rho_{12})$ -/

section HomomorphismUniqueness

/-- The distinguished elementary right transvection $\rho_{12} \in \mathrm{SAut}(F_n)$ (in
$0$-based indexing, $\rho_{01} : a_0 \mapsto a_0 a_1$). -/
noncomputable def rhoZeroOne {n : ℕ} (hn : 2 ≤ n) : FreeGroup.specialAut n :=
  FreeGroup.rhoTransvection (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])

lemma rhoZeroOne_def {n : ℕ} (hn : 2 ≤ n) :
    rhoZeroOne hn =
      FreeGroup.rhoTransvection (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]) :=
  by rfl

@[simp, grind =]
lemma rhoZeroOne_of_zero {n : ℕ} (hn : 2 ≤ n) :
    (rhoZeroOne hn).1 (FreeGroup.of ⟨0, by omega⟩) =
      FreeGroup.of ⟨0, by omega⟩ * FreeGroup.of ⟨1, by omega⟩ := by
  simp [rhoZeroOne_def]

@[simp, grind =]
lemma rhoZeroOne_of_ne {n : ℕ} (hn : 2 ≤ n) {k : Fin n} (hk : k ≠ ⟨0, by omega⟩) :
    (rhoZeroOne hn).1 (FreeGroup.of k) = FreeGroup.of k := by
  simp [rhoZeroOne_def, hk]

/-- For $n \ge 3$, the subgroup $D_n'$ together with $\rho_{01}$ generates all of
$\mathrm{SAut}(F_n)$. -/
theorem sup_evenSignedPerm_rho_eq_top {n : ℕ} (hn : 3 ≤ n) :
    FreeGroup.evenSignedPermSubgroup n ⊔ Subgroup.zpowers (rhoZeroOne (by omega)) = ⊤ := by
  let H : Subgroup (FreeGroup.specialAut n) :=
    FreeGroup.evenSignedPermSubgroup n ⊔ Subgroup.zpowers (rhoZeroOne (by omega))
  have hmem_alt : ∀ σ : alternatingGroup (Fin n), FreeGroup.altSubgroupHom n σ ∈ H := fun σ ↦
    Subgroup.mem_sup_left (FreeGroup.evenSignedPermSubgroup_eq_sup n ▸
      Subgroup.mem_sup_right (FreeGroup.mem_altSubgroup_iff.mpr ⟨σ.1, σ.2, rfl⟩))
  have hconj_mem : ∀ {i j : Fin n} (hij : i ≠ j) (σ : alternatingGroup (Fin n)),
      FreeGroup.rhoTransvection hij ∈ H →
      FreeGroup.rhoTransvection (σ.1.injective.ne hij) ∈ H := by
    intro i j hij σ hρ
    rw [← altSubgroupHom_conj_rhoTransvection σ hij]
    exact H.mul_mem (H.mul_mem (hmem_alt σ) hρ) (H.inv_mem (hmem_alt σ))
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have hρ01 : FreeGroup.rhoTransvection h01 ∈ H :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers (rhoZeroOne (by omega)))
  let c : Equiv.Perm (Fin n) := Equiv.swap i₀ i₁ * Equiv.swap i₁ i₂
  have hc_alt : c ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, Equiv.Perm.sign_swap h01,
      Equiv.Perm.sign_swap h12]
    norm_num
  have hc0 : c i₀ = i₁ := by simp [c, Equiv.swap_apply_of_ne_of_ne h01 h02]
  have hc1 : c i₁ = i₂ := by simp [c, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  have hc2 : c i₂ = i₀ := by simp [c]
  have hρ12 : FreeGroup.rhoTransvection h12 ∈ H := by
    have h := hconj_mem h01 ⟨c, hc_alt⟩ hρ01
    convert h using 2 <;> [exact hc0.symm; exact hc1.symm]
  have hρ20 : FreeGroup.rhoTransvection h02.symm ∈ H := by
    have h := hconj_mem h12 ⟨c, hc_alt⟩ hρ12
    convert h using 2 <;> [exact hc1.symm; exact hc2.symm]
  have hρ10 : FreeGroup.rhoTransvection h01.symm ∈ H := by
    rw [← FreeGroup.transvection_r2_rho h12 h02.symm h01.symm, commutatorElement_def, inv_inv]
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.inv_mem hρ12) hρ20) hρ12) (H.inv_mem hρ20)
  have hρ_all : ∀ {i j : Fin n} (hij : i ≠ j), FreeGroup.rhoTransvection hij ∈ H := by
    intro i j hij
    obtain ⟨σ, ⟨hsi, hsj⟩ | ⟨hsj, hsi⟩⟩ := exists_alt_map_pair_or_swap h01 hij
    · have h := hconj_mem h01 σ hρ01
      convert h using 2 <;> [exact hsi.symm; exact hsj.symm]
    · have h := hconj_mem h01.symm σ hρ10
      convert h using 2 <;> [exact hsi.symm; exact hsj.symm]
  rw [eq_top_iff, ← FreeGroup.closure_transvections_eq_top (by omega), Subgroup.closure_le]
  rintro g ⟨i, j, hij, rfl | rfl⟩
  · exact hρ_all hij
  · rw [← FreeGroup.gerstenW_sq_conj_rhoTransvection hij]
    have hw : FreeGroup.gerstenW hij ^ 2 ∈ H :=
      Subgroup.mem_sup_left
        (evenSignSubgroup_le_evenSignedPermSubgroup n (gerstenW_sq_mem_evenSignSubgroup hij))
    exact H.mul_mem (H.mul_mem hw (hρ_all hij)) (H.inv_mem hw)

/-- For $n \ge 3$, any homomorphism $\psi : \mathrm{SAut}(F_n) \to G$ is uniquely determined by
its restriction $\psi|_{D_n'}$ and the image $\psi(\rho_{01})$. -/
theorem unique_hom_of_restrict_evenSignedPerm_rho {n : ℕ} (hn : 3 ≤ n) {G : Type*} [Group G]
    (α : FreeGroup.evenSignedPermSubgroup n →* G) (τ : G)
    (ψ₁ ψ₂ : FreeGroup.specialAut n →* G)
    (hα₁ : ψ₁.comp (FreeGroup.evenSignedPermSubgroup n).subtype = α)
    (hτ₁ : ψ₁ (rhoZeroOne (by omega)) = τ)
    (hα₂ : ψ₂.comp (FreeGroup.evenSignedPermSubgroup n).subtype = α)
    (hτ₂ : ψ₂ (rhoZeroOne (by omega)) = τ) : ψ₁ = ψ₂ := by
  refine subgroup_eq_top_of_eq_on_sup (sup_evenSignedPerm_rho_eq_top hn) ?_ ?_
  · intro x hx
    exact (DFunLike.congr_fun hα₁ ⟨x, hx⟩).trans (DFunLike.congr_fun hα₂ ⟨x, hx⟩).symm
  · intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    simp only [map_zpow]
    rw [hτ₁, hτ₂]

/-- Permutation-group specialization of uniqueness from $(D_n', \rho_{01})$ for $n \ge 3$. -/
theorem unique_perm_hom_of_restrict_evenSignedPerm_rho {n m : ℕ} (hn : 3 ≤ n)
    (α : FreeGroup.evenSignedPermSubgroup n →* Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin m))
    (ψ₁ ψ₂ : FreeGroup.specialAut n →* Equiv.Perm (Fin m))
    (hα₁ : ψ₁.comp (FreeGroup.evenSignedPermSubgroup n).subtype = α)
    (hτ₁ : ψ₁ (rhoZeroOne (by omega)) = τ)
    (hα₂ : ψ₂.comp (FreeGroup.evenSignedPermSubgroup n).subtype = α)
    (hτ₂ : ψ₂ (rhoZeroOne (by omega)) = τ) : ψ₁ = ψ₂ :=
  unique_hom_of_restrict_evenSignedPerm_rho hn α τ ψ₁ ψ₂ hα₁ hτ₁ hα₂ hτ₂

end HomomorphismUniqueness

/-! ### Centralizer of $\rho_{12}$ Inside $D_n'$ -/

section CentralizerSubgroup

/-- Subgroup $S \le D_n'$ consisting of elements of $D_n'$ fixing the first two basis generators
$a_0$ and $a_1$. -/
noncomputable def fixFirstTwoSubgroup (n : ℕ) (hn : 2 ≤ n) :
    Subgroup (FreeGroup.evenSignedPermSubgroup n) where
  carrier := { g |
    g.1.1 (FreeGroup.of ⟨0, by omega⟩) = FreeGroup.of ⟨0, by omega⟩ ∧
    g.1.1 (FreeGroup.of ⟨1, by omega⟩) = FreeGroup.of ⟨1, by omega⟩ }
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' {a b} ha hb := by
    change a.1.1 (b.1.1 (FreeGroup.of ⟨0, by omega⟩)) = FreeGroup.of ⟨0, by omega⟩ ∧
      a.1.1 (b.1.1 (FreeGroup.of ⟨1, by omega⟩)) = FreeGroup.of ⟨1, by omega⟩
    rw [hb.1, hb.2]
    exact ha
  inv_mem' {a} ha := by
    have hinv : a⁻¹.1.1 = (a.1.1)⁻¹ := rfl
    rw [Set.mem_ofPred_eq, hinv]
    exact ⟨(MulEquiv.symm_apply_eq a.1.1).mpr ha.1.symm,
      (MulEquiv.symm_apply_eq a.1.1).mpr ha.2.symm⟩

lemma fixFirstTwoSubgroup_def (n : ℕ) (hn : 2 ≤ n) :
    (fixFirstTwoSubgroup n hn : Set (FreeGroup.evenSignedPermSubgroup n)) =
      { g |
        g.1.1 (FreeGroup.of ⟨0, by omega⟩) = FreeGroup.of ⟨0, by omega⟩ ∧
        g.1.1 (FreeGroup.of ⟨1, by omega⟩) = FreeGroup.of ⟨1, by omega⟩ } := by rfl

@[simp, grind =]
lemma mem_fixFirstTwoSubgroup_iff (n : ℕ) (hn : 2 ≤ n)
    (g : FreeGroup.evenSignedPermSubgroup n) :
    g ∈ fixFirstTwoSubgroup n hn ↔
      g.1.1 (FreeGroup.of ⟨0, by omega⟩) = FreeGroup.of ⟨0, by omega⟩ ∧
      g.1.1 (FreeGroup.of ⟨1, by omega⟩) = FreeGroup.of ⟨1, by omega⟩ := Iff.rfl

private lemma signedPermAut_of_eq_of_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)
    (i : Fin n) :
    FreeGroup.signedPermAut σ ε (FreeGroup.of i) = FreeGroup.of i ↔ σ i = i ∧ ε i = true := by
  rw [FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
  constructor
  · intro h
    have hexp := congrArg (FreeGroup.expSum i) h
    cases hε : ε i
    · rw [hε] at hexp
      simp only [Bool.false_eq_true, ↓reduceIte, FreeGroup.expSum_inv, FreeGroup.expSum_of] at hexp
      split_ifs at hexp; omega
    · rw [hε] at hexp
      simp only [↓reduceIte, FreeGroup.expSum_of] at hexp
      split_ifs at hexp with hsi
      · exact ⟨hsi, rfl⟩
      · omega
  · rintro ⟨hσ, hε⟩
    simp [hσ, hε]

theorem mem_fixFirstTwoSubgroup_signedPermAut_iff {n : ℕ} (hn : 2 ≤ n)
    {g : FreeGroup.evenSignedPermSubgroup n} {σ : Equiv.Perm (Fin n)} {ε : Fin n → Bool}
    (hg : g.1.1 = FreeGroup.signedPermAut σ ε) :
    g ∈ fixFirstTwoSubgroup n hn ↔
      σ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ ε ⟨0, by omega⟩ = true ∧
      σ ⟨1, by omega⟩ = ⟨1, by omega⟩ ∧ ε ⟨1, by omega⟩ = true := by
  rw [mem_fixFirstTwoSubgroup_iff, hg, signedPermAut_of_eq_of_iff, signedPermAut_of_eq_of_iff]
  tauto

/-- For every $n \ge 2$, the subgroup $S \le D_n'$ fixing $a_0$ and $a_1$ equals the centralizer
$C_{D_n'}(\rho_{01})$. -/
theorem fixFirstTwoSubgroup_eq_centralizer {n : ℕ} (hn : 2 ≤ n) :
    fixFirstTwoSubgroup n hn =
      (Subgroup.centralizer ({rhoZeroOne hn} : Set (FreeGroup.specialAut n))).subgroupOf
        (FreeGroup.evenSignedPermSubgroup n) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  ext g
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
  obtain ⟨σ, ε, _, _, hg⟩ := FreeGroup.mem_evenSignedPermSubgroup_iff.mp g.2
  constructor
  · intro hs
    obtain ⟨hσ0, hε0, hσ1, hε1⟩ := (mem_fixFirstTwoSubgroup_signedPermAut_iff hn hg).mp hs
    ext1
    refine FreeGroup.mulAut_ext_of fun k ↦ ?_
    rw [Subgroup.coe_mul, Subgroup.coe_mul, MulAut.mul_apply, MulAut.mul_apply]
    by_cases hk0 : k = i₀
    · subst hk0
      rw [rhoZeroOne_of_zero hn, map_mul, ((mem_fixFirstTwoSubgroup_iff n hn g).mp hs).1,
        ((mem_fixFirstTwoSubgroup_iff n hn g).mp hs).2, rhoZeroOne_of_zero hn]
    · by_cases hk1 : k = i₁
      · subst hk1
        rw [rhoZeroOne_of_ne hn h01.symm, ((mem_fixFirstTwoSubgroup_iff n hn g).mp hs).2,
          rhoZeroOne_of_ne hn h01.symm]
      · have hσk : σ k ≠ i₀ := fun h ↦ hk0 (σ.injective (h.trans hσ0.symm))
        rw [rhoZeroOne_of_ne hn hk0, hg, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
        cases hεk : ε k
        · simp [map_inv, rhoZeroOne_of_ne hn hσk]
        · simp [rhoZeroOne_of_ne hn hσk]
  · intro hcomm
    have hcomm_aut : (rhoZeroOne hn).1 * g.1.1 = g.1.1 * (rhoZeroOne hn).1 :=
      congrArg (fun φ : FreeGroup.specialAut n ↦ φ.1) hcomm.symm
    have h0 := DFunLike.congr_fun hcomm_aut (FreeGroup.of i₀)
    rw [MulAut.mul_apply, MulAut.mul_apply, rhoZeroOne_of_zero hn, map_mul] at h0
    have hσ0 : σ i₀ = i₀ := by
      by_contra hne
      have hfix : (rhoZeroOne hn).1 (g.1.1 (FreeGroup.of i₀)) = g.1.1 (FreeGroup.of i₀) := by
        rw [hg, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq]
        cases ε i₀
        · simp [map_inv, rhoZeroOne_of_ne hn hne]
        · simp [rhoZeroOne_of_ne hn hne]
      rw [hfix] at h0
      have htriv : g.1.1 (FreeGroup.of i₁) = 1 :=
        mul_left_cancel ((h0.symm).trans (mul_one _).symm)
      have hinj : FreeGroup.of i₁ = (1 : FreeGroup (Fin n)) :=
        g.1.1.injective (htriv.trans (map_one _).symm)
      have hexp := congrArg (FreeGroup.expSum i₁) hinj
      simp at hexp
    have hε0 : ε i₀ = true := by
      by_contra hfalse
      have hεf : ε i₀ = false := Bool.eq_false_iff.mpr hfalse
      have hg0 : g.1.1 (FreeGroup.of i₀) = (FreeGroup.of i₀)⁻¹ := by
        rw [hg, FreeGroup.signedPermAut_of, FreeGroup.mk_singleton_eq, hσ0, hεf]; rfl
      rw [hg0, map_inv, rhoZeroOne_of_zero hn, mul_inv_rev] at h0
      have hg1 : g.1.1 (FreeGroup.of i₁) = FreeGroup.mk [(σ i₁, ε i₁)] := by
        rw [hg, FreeGroup.signedPermAut_of]
      have hne01 : i₀ ≠ σ i₁ := fun h ↦ h01 (σ.injective (hσ0.trans h))
      have hlhs : FreeGroup.mk [(i₀, false), (σ i₁, ε i₁)] =
          FreeGroup.mk [(i₁, false), (i₀, false)] := by
        calc FreeGroup.mk [(i₀, false), (σ i₁, ε i₁)]
            = (FreeGroup.of i₀)⁻¹ * FreeGroup.mk [(σ i₁, ε i₁)] := rfl
          _ = (FreeGroup.of i₀)⁻¹ * g.1.1 (FreeGroup.of i₁) := by rw [hg1]
          _ = (FreeGroup.of i₁)⁻¹ * (FreeGroup.of i₀)⁻¹ := h0.symm
          _ = FreeGroup.mk [(i₁, false), (i₀, false)] := rfl
      have hr1 : FreeGroup.IsReduced [(i₀, false), (σ i₁, ε i₁)] :=
        (FreeGroup.isReduced_cons_cons_iff _ _ _).mpr
          ⟨fun h ↦ hne01 (congrArg Prod.fst h), FreeGroup.IsReduced.singleton⟩
      have hr2 : FreeGroup.IsReduced [(i₁, false), (i₀, false)] :=
        (FreeGroup.isReduced_cons_cons_iff _ _ _).mpr
          ⟨fun h ↦ h01 (congrArg Prod.fst h).symm, FreeGroup.IsReduced.singleton⟩
      have hw := congrArg FreeGroup.toWord hlhs
      rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hr1.reduce_eq, hr2.reduce_eq] at hw
      exact h01 (congrArg Prod.fst (List.cons.inj hw).1)
    have hgf0 : g.1.1 (FreeGroup.of i₀) = FreeGroup.of i₀ := by
      rw [hg, signedPermAut_of_eq_of_iff]; exact ⟨hσ0, hε0⟩
    rw [hgf0, rhoZeroOne_of_zero hn] at h0
    have hgf1 : g.1.1 (FreeGroup.of i₁) = FreeGroup.of i₁ := mul_left_cancel h0.symm
    exact (mem_fixFirstTwoSubgroup_iff n hn g).mpr ⟨hgf0, hgf1⟩

/-- Specialization of `fixFirstTwoSubgroup_eq_centralizer` to ranks $n \ge 5$. -/
theorem fixFirstTwoSubgroup_eq_centralizer_five_le {n : ℕ} (hn : 5 ≤ n) :
    fixFirstTwoSubgroup n (by omega) =
      (Subgroup.centralizer ({rhoZeroOne (by omega)} : Set (FreeGroup.specialAut n))).subgroupOf
        (FreeGroup.evenSignedPermSubgroup n) :=
  fixFirstTwoSubgroup_eq_centralizer (by omega)

/-- For every homomorphism $\psi : \mathrm{SAut}(F_n) \to G$ ($n \ge 2$), $\psi(\rho_{01})$
commutes with every element of $\psi(S)$. -/
theorem commute_map_rhoZeroOne_of_mem_fixFirstTwo {n : ℕ} (hn : 2 ≤ n) {G : Type*} [Group G]
    (ψ : FreeGroup.specialAut n →* G) {s : FreeGroup.evenSignedPermSubgroup n}
    (hs : s ∈ fixFirstTwoSubgroup n hn) : Commute (ψ (rhoZeroOne hn)) (ψ s.1) := by
  have hmem : s ∈ (Subgroup.centralizer ({rhoZeroOne hn} : Set (FreeGroup.specialAut n))).subgroupOf
      (FreeGroup.evenSignedPermSubgroup n) :=
    fixFirstTwoSubgroup_eq_centralizer hn ▸ hs
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff] at hmem
  change ψ (rhoZeroOne hn) * ψ s.1 = ψ s.1 * ψ (rhoZeroOne hn)
  rw [← map_mul, ← map_mul, hmem]

/-- General-target centralizer form: $\psi(\rho_{01})$ lies in $C_G(\psi(S))$. -/
theorem map_rhoZeroOne_mem_centralizer_fixFirstTwo_gen {n : ℕ} (hn : 2 ≤ n) {G : Type*} [Group G]
    (ψ : FreeGroup.specialAut n →* G) :
    ψ (rhoZeroOne hn) ∈
      Subgroup.centralizer
        (ψ '' (Subtype.val '' (fixFirstTwoSubgroup n hn :
          Set (FreeGroup.evenSignedPermSubgroup n)))) := by
  rw [Subgroup.mem_centralizer_iff]
  rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  exact (commute_map_rhoZeroOne_of_mem_fixFirstTwo hn ψ hs).symm.eq

/-- For every homomorphism $\psi : \mathrm{SAut}(F_n) \to A_m$ ($n \ge 2$), $\psi(\rho_{01})$ lies
in the centralizer $C_{A_m}(\psi(S))$. -/
theorem map_rhoZeroOne_mem_centralizer_fixFirstTwo {n m : ℕ} (hn : 2 ≤ n)
    (ψ : FreeGroup.specialAut n →* alternatingGroup (Fin m)) :
    ψ (rhoZeroOne hn) ∈
      Subgroup.centralizer
        (ψ '' (Subtype.val '' (fixFirstTwoSubgroup n hn :
          Set (FreeGroup.evenSignedPermSubgroup n)))) :=
  map_rhoZeroOne_mem_centralizer_fixFirstTwo_gen hn ψ

end CentralizerSubgroup

/-! ### Homomorphism Classes and $A_n$-Compatibility -/

section HomomorphismClasses

/-- Two homomorphisms $f, g : G \to H$ are **related** if they are conjugate in $H$, i.e.,
$\exists h \in H,\; \forall x \in G,\; g(x) = h f(x) h^{-1}$. -/
def AreRelatedHoms {G H : Type*} [Group G] [Group H] (f g : G →* H) : Prop :=
  ∃ h : H, ∀ x : G, g x = h * f x * h⁻¹

lemma areRelatedHoms_def {G H : Type*} [Group G] [Group H] (f g : G →* H) :
    AreRelatedHoms f g ↔ ∃ h : H, ∀ x : G, g x = h * f x * h⁻¹ := Iff.rfl

@[simp]
theorem areRelatedHoms_refl {G H : Type*} [Group G] [Group H] (f : G →* H) :
    AreRelatedHoms f f :=
  ⟨1, fun x ↦ by simp⟩

theorem areRelatedHoms_equivalence (G H : Type*) [Group G] [Group H] :
    Equivalence (AreRelatedHoms (G := G) (H := H)) where
  refl f := areRelatedHoms_refl f
  symm {f g} hfg := by
    obtain ⟨h, hh⟩ := hfg
    refine ⟨h⁻¹, fun x ↦ ?_⟩
    rw [hh x]
    group
  trans {f g k} hfg hgk := by
    obtain ⟨h₁, hh₁⟩ := hfg
    obtain ⟨h₂, hh₂⟩ := hgk
    refine ⟨h₂ * h₁, fun x ↦ ?_⟩
    rw [hh₂ x, hh₁ x]
    group

/-- Setoid on `G →* H` given by conjugacy in `H`. -/
@[expose] def homClassSetoid (G H : Type*) [Group G] [Group H] : Setoid (G →* H) :=
  ⟨AreRelatedHoms, areRelatedHoms_equivalence G H⟩

lemma homClassSetoid_iff {G H : Type*} [Group G] [Group H] (f g : G →* H) :
    (homClassSetoid G H).r f g ↔ AreRelatedHoms f g := Iff.rfl

/-- Homomorphism classes between $G$ and $H$ (equivalence classes of homomorphisms $G \to H$ up
to conjugation in $H$). -/
abbrev HomClass (G H : Type*) [Group G] [Group H] : Type _ :=
  Quotient (homClassSetoid G H)

@[simp, grind =]
lemma homClass_mk_eq_iff {G H : Type*} [Group G] [Group H] (f g : G →* H) :
    (Quotient.mk (homClassSetoid G H) f : HomClass G H) =
      Quotient.mk (homClassSetoid G H) g ↔ AreRelatedHoms f g :=
  Quotient.eq

/-- For any homomorphism $\psi : \mathrm{SAut}(F_n) \to G$, the restrictions of $\psi|_{D_n'}$
and $\psi|_{A_{n+1}}$ to the common subgroup $A_n$ coincide. -/
theorem restrict_evenSignedPerm_comp_alt_eq (n : ℕ) {G : Type*} [Group G]
    (ψ : FreeGroup.specialAut n →* G) :
    (ψ.comp (FreeGroup.evenSignedPermSubgroup n).subtype).comp (altToEvenSignedPerm n) =
      (ψ.comp (FreeGroup.altNextHom n)).comp (altToAltNext n) := by
  ext σ
  simp

/-- If a homomorphism $\alpha : D_n' \to A_m$ has no homomorphism $\beta : A_{n+1} \to A_m$
whose $A_n$-image subgroup is conjugate in $A_m$ to $\alpha(A_n)$, then $\alpha$ cannot extend
to $\mathrm{SAut}(F_n)$. -/
theorem not_extendable_of_non_conjugate_alt_images {n m : ℕ}
    (α : FreeGroup.evenSignedPermSubgroup n →* alternatingGroup (Fin m))
    (hno : ∀ β : alternatingGroup (Fin (n + 1)) →* alternatingGroup (Fin m),
      ∀ h : alternatingGroup (Fin m),
        (α.comp (altToEvenSignedPerm n)).range.map (MulAut.conj h).toMonoidHom ≠
          (β.comp (altToAltNext n)).range) :
    ¬ ∃ ψ : FreeGroup.specialAut n →* alternatingGroup (Fin m),
      ψ.comp (FreeGroup.evenSignedPermSubgroup n).subtype = α := by
  rintro ⟨ψ, rfl⟩
  refine hno (ψ.comp (FreeGroup.altNextHom n)) 1 ?_
  have hid : (MulAut.conj (1 : alternatingGroup (Fin m))).toMonoidHom = MonoidHom.id _ := by
    ext g; simp
  rw [hid, Subgroup.map_id, restrict_evenSignedPerm_comp_alt_eq]

/-- Representative form of the $A_n$-conjugacy obstruction to extending $\alpha : D_n' \to A_m$:
checking one representative $\beta$ per homomorphism class of $A_{n+1} \to A_m$ suffices. -/
theorem not_extendable_of_homClass_reps_non_conjugate_alt_images {n m : ℕ}
    (α : FreeGroup.evenSignedPermSubgroup n →* alternatingGroup (Fin m))
    (hno : ∀ c : HomClass (alternatingGroup (Fin (n + 1))) (alternatingGroup (Fin m)),
      ∃ β : alternatingGroup (Fin (n + 1)) →* alternatingGroup (Fin m),
        Quotient.mk (homClassSetoid _ _) β = c ∧
        ∀ h : alternatingGroup (Fin m),
          (α.comp (altToEvenSignedPerm n)).range.map (MulAut.conj h).toMonoidHom ≠
            (β.comp (altToAltNext n)).range) :
    ¬ ∃ ψ : FreeGroup.specialAut n →* alternatingGroup (Fin m),
      ψ.comp (FreeGroup.evenSignedPermSubgroup n).subtype = α := by
  rintro ⟨ψ, rfl⟩
  let β₀ := ψ.comp (FreeGroup.altNextHom n)
  obtain ⟨β, hmk, hne⟩ := hno (Quotient.mk (homClassSetoid _ _) β₀)
  obtain ⟨h, hh⟩ := (homClass_mk_eq_iff β₀ β).mp hmk.symm
  refine hne h ?_
  ext x
  simp only [Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply]
  constructor
  · rintro ⟨y, ⟨σ, rfl⟩, rfl⟩
    refine ⟨σ, ?_⟩
    have heq := DFunLike.congr_fun (restrict_evenSignedPerm_comp_alt_eq n ψ) σ
    dsimp only [MonoidHom.comp_apply, β₀] at heq hh ⊢
    rw [hh (altToAltNext n σ), heq]
  · rintro ⟨σ, rfl⟩
    refine ⟨(ψ.comp (FreeGroup.evenSignedPermSubgroup n).subtype) (altToEvenSignedPerm n σ),
      ⟨σ, rfl⟩, ?_⟩
    have heq := DFunLike.congr_fun (restrict_evenSignedPerm_comp_alt_eq n ψ) σ
    dsimp only [MonoidHom.comp_apply, β₀] at heq hh ⊢
    rw [hh (altToAltNext n σ), heq]

end HomomorphismClasses

end Papers.arxiv_2108_13152
