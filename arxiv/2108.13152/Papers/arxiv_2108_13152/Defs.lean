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
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Lattice.Nat
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.FinCases

/-!
# Canonical Action-Degree Carriers and Mod-$2$ Upper Bounds for $\mathrm{SAut}(F_n)$

Shared definitions and foundational bridges for Reemon Spector, *"On the Smallest Non-trivial
Action of $\mathrm{SAut}(F_n)$ for Small $n$"* (`arXiv:2108.13152v2`,
`main.tex`), proved under standard Lean axioms:

- **Nontrivial group actions**: `HasNontrivialAction G X`, `NontrivialActionCard n m`, and
  universe-polymorphic equivalences connecting permutation homomorphisms
  $\mathrm{SAut}(F_n) \to \mathrm{Sym}(\mathrm{Fin}\,m)$ with arbitrary finite actions (`[Finite X]`
  and `Nat.card X = m`) and cardinal-guarded arbitrary actions (`ENat.card X = m` /
  `ENat.card X < k`, avoiding `Nat.card = 0` on infinite types).
- **Minimum nontrivial permutation degree $x_n$**: `smallestActionCard n`, together with the
  canonical mod-$2$ linear action `slModTwoNonzeroAction n` on
  $\mathbb{F}_2^n \setminus \{0\}$ establishing nonemptiness, `IsLeast`, and the universal upper
  bound $x_n \le 2^n - 1$ for every $n \ge 2$.
- **Closing question predicate**: `QuestionFourOne n` formalizing the subgroup-monomorphism
  extension question in Section 4 (`main.tex:271-273`).

## Main declarations

- `Papers.arxiv_2108_13152.HasNontrivialAction`,
  `Papers.arxiv_2108_13152.NontrivialActionCard`,
  `Papers.arxiv_2108_13152.smallestActionCard`,
  `Papers.arxiv_2108_13152.slModTwoNonzeroAction`,
  `Papers.arxiv_2108_13152.isLeast_smallestActionCard`,
  `Papers.arxiv_2108_13152.smallestActionCard_le_two_pow_sub_one`,
  `Papers.arxiv_2108_13152.QuestionFourOne`

## Source correspondence

- `main.tex`: Introduction (`main.tex:36-42`), Proposition 3.11
  definition of $x_n$ (``, `main.tex:244-247`), and Question 4.1
  (`main.tex:271-273`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_13152

/-! ### Nontrivial Actions and Finite Action Cardinalities -/

/-- A multiplicative action of a group $G$ on a type $X$ is **nontrivial** if some group element
moves some point of $X$. -/
def HasNontrivialAction (G X : Type*) [Group G] [MulAction G X] : Prop :=
  ∃ (g : G) (x : X), g • x ≠ x

lemma hasNontrivialAction_def (G X : Type*) [Group G] [MulAction G X] :
    HasNontrivialAction G X ↔ ∃ (g : G) (x : X), g • x ≠ x := Iff.rfl

@[simp, grind =]
theorem not_hasNontrivialAction_iff (G X : Type*) [Group G] [MulAction G X] :
    ¬ HasNontrivialAction G X ↔ ∀ (g : G) (x : X), g • x = x := by
  simp [HasNontrivialAction]

theorem hasNontrivialAction_iff_toPermHom_ne_one (G X : Type*) [Group G] [MulAction G X] :
    HasNontrivialAction G X ↔ MulAction.toPermHom G X ≠ 1 := by
  constructor
  · rintro ⟨g, x, hne⟩ h1
    exact hne (DFunLike.congr_fun (DFunLike.congr_fun h1 g) x)
  · intro hne
    by_contra htriv
    rw [not_hasNontrivialAction_iff] at htriv
    exact hne (MonoidHom.ext fun g ↦ Equiv.ext fun x ↦ htriv g x)

/-- $\mathrm{SAut}(F_n)$ admits a nontrivial action on a finite set of cardinality $m$. -/
def NontrivialActionCard (n m : ℕ) : Prop :=
  ∃ ψ : FreeGroup.specialAut n →* Equiv.Perm (Fin m), ψ ≠ 1

lemma nontrivialActionCard_def (n m : ℕ) :
    NontrivialActionCard n m ↔ ∃ ψ : FreeGroup.specialAut n →* Equiv.Perm (Fin m), ψ ≠ 1 :=
  Iff.rfl

@[simp, grind =]
theorem not_nontrivialActionCard_iff (n m : ℕ) :
    ¬ NontrivialActionCard n m ↔ ∀ ψ : FreeGroup.specialAut n →* Equiv.Perm (Fin m), ψ = 1 := by
  simp [NontrivialActionCard]

/-- Every nontrivial finite action has cardinality at least $2$. -/
theorem two_le_of_nontrivialActionCard {n m : ℕ} (h : NontrivialActionCard n m) : 2 ≤ m := by
  obtain ⟨ψ, hψ⟩ := h
  by_contra hlt
  have hsub : Subsingleton (Fin m) := by
    have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> infer_instance
  exact hψ (MonoidHom.ext fun g ↦ Equiv.ext fun x ↦ Subsingleton.elim _ _)

/-- Universe-polymorphic equivalence between `NontrivialActionCard n m` and the existence of a
type `X : Type u` with `[Finite X]`, `Nat.card X = m`, and a nontrivial `MulAction` of
$\mathrm{SAut}(F_n)$. -/
theorem nontrivialActionCard_iff_exists_mulAction.{u} (n m : ℕ) :
    NontrivialActionCard n m ↔
      ∃ (X : Type u) (_ : Finite X) (_ : MulAction (FreeGroup.specialAut n) X),
        Nat.card X = m ∧ HasNontrivialAction (FreeGroup.specialAut n) X := by
  constructor
  · rintro ⟨ψ, hψ⟩
    let e : ULift.{u} (Fin m) ≃ Fin m := Equiv.ulift
    let ψu : FreeGroup.specialAut n →* Equiv.Perm (ULift.{u} (Fin m)) :=
      e.symm.permCongrHom.toMonoidHom.comp ψ
    let instAct : MulAction (FreeGroup.specialAut n) (ULift.{u} (Fin m)) :=
      MulAction.compHom (ULift.{u} (Fin m)) ψu
    refine ⟨ULift.{u} (Fin m), inferInstance, instAct, ?_, ?_⟩
    · rw [Nat.card_congr e, Nat.card_fin]
    · rw [@hasNontrivialAction_iff_toPermHom_ne_one _ _ _ instAct]
      intro h1
      apply hψ
      refine MonoidHom.ext fun g ↦ Equiv.ext fun i ↦ ?_
      have hgi := DFunLike.congr_fun (DFunLike.congr_fun h1 g) (ULift.up i)
      exact congrArg ULift.down hgi
  · rintro ⟨X, hfin, hact, hcard, hnt⟩
    let e : X ≃ Fin m := Finite.equivFinOfCardEq hcard
    let ψ : FreeGroup.specialAut n →* Equiv.Perm (Fin m) :=
      e.permCongrHom.toMonoidHom.comp (@MulAction.toPermHom _ X _ hact)
    refine ⟨ψ, fun h1 ↦ ?_⟩
    obtain ⟨g, x, hgx⟩ := hnt
    have hgi := DFunLike.congr_fun (DFunLike.congr_fun h1 g) (e x)
    dsimp only [ψ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
      Equiv.permCongr_apply, MonoidHom.one_apply, Equiv.Perm.coe_one, id_eq] at hgi
    rw [Equiv.symm_apply_apply] at hgi
    exact hgx (e.injective hgi)

/-- Transport triviality of permutation homomorphisms on `Fin m` ($m < k$) to any finite set `X`
with `Nat.card X < k`. -/
theorem hom_perm_eq_one_of_forall_fin_lt {n k : ℕ}
    (h : ∀ {m : ℕ}, m < k → ∀ ψ : FreeGroup.specialAut n →* Equiv.Perm (Fin m), ψ = 1)
    {X : Type*} [Finite X] (hX : Nat.card X < k)
    (ψ : FreeGroup.specialAut n →* Equiv.Perm X) : ψ = 1 := by
  let e : X ≃ Fin (Nat.card X) := Finite.equivFinOfCardEq rfl
  have h1 := h hX (e.permCongrHom.toMonoidHom.comp ψ)
  refine MonoidHom.ext fun g ↦ Equiv.ext fun x ↦ ?_
  have hgx := DFunLike.congr_fun (DFunLike.congr_fun h1 g) (e x)
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, MonoidHom.one_apply, Equiv.Perm.coe_one, id_eq] at hgx
  rw [Equiv.symm_apply_apply] at hgx
  exact e.injective hgx

/-- Transport triviality on `Fin m` ($m < k$) to any `MulAction` on a finite set `X` with
`Nat.card X < k`. -/
theorem smul_eq_self_of_forall_fin_lt {n k : ℕ}
    (h : ∀ {m : ℕ}, m < k → ∀ ψ : FreeGroup.specialAut n →* Equiv.Perm (Fin m), ψ = 1)
    {X : Type*} [Finite X] [MulAction (FreeGroup.specialAut n) X] (hX : Nat.card X < k)
    (g : FreeGroup.specialAut n) (x : X) : g • x = x := by
  have h1 := hom_perm_eq_one_of_forall_fin_lt h hX (MulAction.toPermHom (FreeGroup.specialAut n) X)
  exact DFunLike.congr_fun (DFunLike.congr_fun h1 g) x

/-- Cardinal-guarded form for arbitrary `(X : Type*)` (no `[Finite X]` assumption needed: when `X`
is infinite, `ENat.card X = ⊤`, so `ENat.card X < k` implies `Finite X` and `Nat.card X < k`). -/
theorem smul_eq_self_of_enatCard_lt {n k : ℕ}
    (h : ∀ {m : ℕ}, m < k → ∀ ψ : FreeGroup.specialAut n →* Equiv.Perm (Fin m), ψ = 1)
    {X : Type*} [MulAction (FreeGroup.specialAut n) X] (hX : ENat.card X < (k : ℕ∞))
    (g : FreeGroup.specialAut n) (x : X) : g • x = x := by
  have hfin : Finite X := ENat.card_lt_top.mp (lt_of_lt_of_le hX (le_top))
  have hnat : Nat.card X < k := by
    rw [ENat.card_eq_coe_natCard] at hX
    exact Nat.cast_lt.mp hX
  exact smul_eq_self_of_forall_fin_lt h hnat g x

/-! ### Mod-$2$ Nonzero Vector Action and Minimum Degree $x_n$ -/

private lemma slModTwo_mulVec_inv {n : ℕ} (M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2))
    (v : Fin n → ZMod 2) : M⁻¹.1.mulVec (M.1.mulVec v) = v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]

/-- Canonical linear permutation action of $\mathrm{SL}_n(\mathbb{F}_2)$ on the $2^n - 1$ nonzero
vectors of $\mathbb{F}_2^n$. -/
noncomputable def slModTwoAction (n : ℕ) :
    Matrix.SpecialLinearGroup (Fin n) (ZMod 2) →*
      Equiv.Perm { v : Fin n → ZMod 2 // v ≠ 0 } where
  toFun M :=
    { toFun := fun v ↦ ⟨M.1.mulVec v.1, fun h0 ↦
        v.2 (by rw [← slModTwo_mulVec_inv M v.1, h0, Matrix.mulVec_zero])⟩
      invFun := fun v ↦ ⟨M⁻¹.1.mulVec v.1, fun h0 ↦ v.2 (by
        have h1 : M.1.mulVec (M⁻¹.1.mulVec v.1) = v.1 := by
          simpa using slModTwo_mulVec_inv M⁻¹ v.1
        rw [← h1, h0, Matrix.mulVec_zero])⟩
      left_inv := fun v ↦ Subtype.ext (slModTwo_mulVec_inv M v.1)
      right_inv := fun v ↦ Subtype.ext (by simpa using slModTwo_mulVec_inv M⁻¹ v.1) }
  map_one' := Equiv.ext fun v ↦ Subtype.ext (by simp)
  map_mul' M N := Equiv.ext fun v ↦ Subtype.ext (by
    simp [Equiv.Perm.mul_apply, Matrix.mulVec_mulVec])

@[simp, grind =]
theorem slModTwoAction_apply_coe {n : ℕ} (M : Matrix.SpecialLinearGroup (Fin n) (ZMod 2))
    (v : { v : Fin n → ZMod 2 // v ≠ 0 }) :
    (slModTwoAction n M v).1 = M.1.mulVec v.1 := by rfl

/-- Induced action of $\mathrm{SAut}(F_n)$ on $\mathbb{F}_2^n \setminus \{0\}$ via mod-$2$
abelianization. -/
noncomputable def slModTwoNonzeroAction (n : ℕ) :
    FreeGroup.specialAut n →* Equiv.Perm { v : Fin n → ZMod 2 // v ≠ 0 } :=
  (slModTwoAction n).comp (FreeGroup.toSLModTwo n)

@[simp, grind =]
theorem slModTwoNonzeroAction_apply_coe {n : ℕ} (g : FreeGroup.specialAut n)
    (v : { v : Fin n → ZMod 2 // v ≠ 0 }) :
    (slModTwoNonzeroAction n g v).1 = (FreeGroup.toSLModTwo n g).1.mulVec v.1 := by rfl

/-- Image of a right transvection $\rho_{ij}$ under `FreeGroup.toSLModTwo n`. -/
theorem toSLModTwo_rhoTransvection {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    FreeGroup.toSLModTwo n (FreeGroup.rhoTransvection hij) =
      Matrix.SpecialLinearGroup.transvection hij.symm (1 : ZMod 2) := by
  rw [FreeGroup.toSLModTwo_def, FreeGroup.specialAutToSL_rhoTransvection,
    Matrix.SpecialLinearGroup.map_transvection, _root_.map_one]

/-- Cardinality of $\mathbb{F}_2^n \setminus \{0\}$ is $2^n - 1$. -/
theorem card_nonzeroVec_modTwo (n : ℕ) :
    Fintype.card { v : Fin n → ZMod 2 // v ≠ 0 } = 2 ^ n - 1 := by
  have h1 : Fintype.card { v : Fin n → ZMod 2 // v = 0 } = 1 := by
    let _ : Unique { v : Fin n → ZMod 2 // v = 0 } := ⟨⟨⟨0, rfl⟩⟩, fun ⟨v, hv⟩ ↦ Subtype.ext hv⟩
    exact Fintype.card_unique
  have hfull : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  change Fintype.card { v : Fin n → ZMod 2 // ¬ v = 0 } = 2 ^ n - 1
  rw [Fintype.card_subtype_compl, hfull, h1]

/-- For $n \ge 2$, `slModTwoNonzeroAction n` is nontrivial. -/
theorem slModTwoNonzeroAction_ne_one {n : ℕ} (hn : 2 ≤ n) : slModTwoNonzeroAction n ≠ 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let ρ : FreeGroup.specialAut n := FreeGroup.rhoTransvection h01
  let v₀ : { v : Fin n → ZMod 2 // v ≠ 0 } :=
    ⟨fun k ↦ if k = i₀ then 1 else 0, fun h0 ↦ by
      have := congrFun h0 i₀; simp at this⟩
  intro h1
  have hv := congrArg (fun w : { v : Fin n → ZMod 2 // v ≠ 0 } ↦ w.1 i₁)
    (DFunLike.congr_fun (DFunLike.congr_fun h1 ρ) v₀)
  change ((FreeGroup.toSLModTwo n ρ).1.mulVec v₀.1) i₁ = v₀.1 i₁ at hv
  rw [toSLModTwo_rhoTransvection h01, Matrix.SpecialLinearGroup.transvection_coe,
    Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec] at hv
  simp [v₀, h01.symm] at hv

/-- For every $n \ge 2$, $\mathrm{SAut}(F_n)$ acts nontrivially on $2^n - 1$ points. -/
theorem nontrivialActionCard_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    NontrivialActionCard n (2 ^ n - 1) := by
  let e : { v : Fin n → ZMod 2 // v ≠ 0 } ≃ Fin (2 ^ n - 1) :=
    Fintype.equivFinOfCardEq (card_nonzeroVec_modTwo n)
  refine ⟨e.permCongrHom.toMonoidHom.comp (slModTwoNonzeroAction n), fun h1 ↦ ?_⟩
  apply slModTwoNonzeroAction_ne_one hn
  refine MonoidHom.ext fun g ↦ Equiv.ext fun v ↦ e.injective ?_
  have hgv := DFunLike.congr_fun (DFunLike.congr_fun h1 g) (e v)
  dsimp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe,
    Equiv.permCongr_apply, MonoidHom.one_apply, Equiv.Perm.coe_one, id_eq] at hgv
  simpa [Equiv.symm_apply_apply] using hgv

/-- Minimum cardinality $x_n$ of a finite set admitting a nontrivial action of
$\mathrm{SAut}(F_n)$. -/
noncomputable def smallestActionCard (n : ℕ) : ℕ :=
  sInf { m : ℕ | NontrivialActionCard n m }

lemma smallestActionCard_def (n : ℕ) :
    smallestActionCard n = sInf { m : ℕ | NontrivialActionCard n m } := by rfl

/-- For every $n \ge 2$, `smallestActionCard n` is the least element of
`{ m : ℕ | NontrivialActionCard n m }`. -/
theorem isLeast_smallestActionCard {n : ℕ} (hn : 2 ≤ n) :
    IsLeast { m : ℕ | NontrivialActionCard n m } (smallestActionCard n) :=
  Nat.sInf_mem ⟨2 ^ n - 1, nontrivialActionCard_two_pow_sub_one hn⟩ |> fun hmem ↦
    ⟨hmem, fun _ hm ↦ Nat.sInf_le hm⟩

/-- For every $n \ge 2$, $x_n \le 2^n - 1$. -/
theorem smallestActionCard_le_two_pow_sub_one {n : ℕ} (hn : 2 ≤ n) :
    smallestActionCard n ≤ 2 ^ n - 1 :=
  (isLeast_smallestActionCard hn).2 (nontrivialActionCard_two_pow_sub_one hn)

/-- Characterization of `smallestActionCard n = k` for $n \ge 2$. -/
theorem smallestActionCard_eq_iff {n k : ℕ} (hn : 2 ≤ n) :
    smallestActionCard n = k ↔
      NontrivialActionCard n k ∧ ∀ {m : ℕ}, m < k → ¬ NontrivialActionCard n m := by
  constructor
  · rintro rfl
    exact ⟨(isLeast_smallestActionCard hn).1,
      fun hm hnt ↦ Nat.not_le_of_gt hm ((isLeast_smallestActionCard hn).2 hnt)⟩
  · rintro ⟨hk, hmin⟩
    refine le_antisymm ((isLeast_smallestActionCard hn).2 hk) ?_
    by_contra hlt
    exact hmin (Nat.lt_of_not_ge hlt) (isLeast_smallestActionCard hn).1

/-! ### Closing Question Predicate (`main.tex:271-273`) -/

/-- Canonical inclusion of $A_n$ into $K_n = B_n \cap \mathrm{SAut}(F_n)$. -/
@[expose] noncomputable def altToSignedSpecial (n : ℕ) :
    alternatingGroup (Fin n) →* FreeGroup.signedSpecialSubgroup n where
  toFun σ := ⟨FreeGroup.altSubgroupHom n σ,
    FreeGroup.mem_signedSpecialSubgroup_iff.mpr ⟨σ.1, fun _ ↦ true, rfl⟩⟩
  map_one' := Subtype.ext (_root_.map_one (FreeGroup.altSubgroupHom n))
  map_mul' σ₁ σ₂ := Subtype.ext (_root_.map_mul (FreeGroup.altSubgroupHom n) σ₁ σ₂)

@[simp, grind =]
theorem coe_altToSignedSpecial (n : ℕ) (σ : alternatingGroup (Fin n)) :
    (altToSignedSpecial n σ : FreeGroup.specialAut n) = FreeGroup.altSubgroupHom n σ := rfl

/-- Canonical inclusion $A_n \hookrightarrow A_{n+1}$ fixing the last coordinate `Fin.last n`. -/
@[expose] def altToAltNext (n : ℕ) :
    alternatingGroup (Fin n) →* alternatingGroup (Fin (n + 1)) where
  toFun σ := ⟨FreeGroup.permCastSuccHom n σ.1, by
    rw [Equiv.Perm.mem_alternatingGroup, FreeGroup.sign_permCastSuccHom]
    exact Equiv.Perm.mem_alternatingGroup.mp σ.2⟩
  map_one' := Subtype.ext (_root_.map_one (FreeGroup.permCastSuccHom n))
  map_mul' σ₁ σ₂ := Subtype.ext (_root_.map_mul (FreeGroup.permCastSuccHom n) σ₁.1 σ₂.1)

lemma altToAltNext_def (n : ℕ) (σ : alternatingGroup (Fin n)) :
    (altToAltNext n σ : Equiv.Perm (Fin (n + 1))) = FreeGroup.permCastSuccHom n σ.1 := rfl

@[simp, grind =]
theorem coe_altToAltNext (n : ℕ) (σ : alternatingGroup (Fin n)) :
    (altToAltNext n σ : Equiv.Perm (Fin (n + 1))) = FreeGroup.permCastSuccHom n σ.1 := rfl

/-- The canonical inclusion $A_n \hookrightarrow A_{n+1}$ is injective. -/
theorem altToAltNext_injective (n : ℕ) : Function.Injective (altToAltNext n) := by
  intro σ₁ σ₂ h
  refine Subtype.ext (Equiv.ext fun i ↦ Fin.castSucc_inj.mp ?_)
  have h' := DFunLike.congr_fun (congrArg Subtype.val h) i.castSucc
  simpa using h'

@[simp, grind =]
theorem altNextHom_altToAltNext (n : ℕ) (σ : alternatingGroup (Fin n)) :
    FreeGroup.altNextHom n (altToAltNext n σ) = FreeGroup.altSubgroupHom n σ := by
  ext1
  change FreeGroup.symmNextHom n (FreeGroup.permCastSuccHom n σ.1) =
    FreeGroup.permSubgroupHom n σ.1
  exact FreeGroup.symmNextHom_permCastSuccHom n σ.1

@[simp, grind =]
theorem altNextHom_comp_altToAltNext (n : ℕ) :
    (FreeGroup.altNextHom n).comp (altToAltNext n) = FreeGroup.altSubgroupHom n :=
  MonoidHom.ext (altNextHom_altToAltNext n)

/-- Spector's closing question (`main.tex:271-273`): for rank $n$, does there exist an integer $m$
and injective homomorphisms $\beta : A_{n+1} \hookrightarrow A_m$ and
$\gamma : K_n \hookrightarrow A_m$ agreeing on $A_n$, such that every action of
$\mathrm{SAut}(F_n)$ on a set of $m$ elements is trivial? -/
def QuestionFourOne (n : ℕ) : Prop :=
  ∃ (m : ℕ) (β : alternatingGroup (Fin (n + 1)) →* alternatingGroup (Fin m))
    (γ : FreeGroup.signedSpecialSubgroup n →* alternatingGroup (Fin m)),
    Function.Injective β ∧ Function.Injective γ ∧
    β.comp (altToAltNext n) = γ.comp (altToSignedSpecial n) ∧
    ¬ NontrivialActionCard n m

@[simp, grind =]
theorem questionFourOne_iff (n : ℕ) :
    QuestionFourOne n ↔
      ∃ (m : ℕ) (β : alternatingGroup (Fin (n + 1)) →* alternatingGroup (Fin m))
        (γ : FreeGroup.signedSpecialSubgroup n →* alternatingGroup (Fin m)),
        Function.Injective β ∧ Function.Injective γ ∧
        β.comp (altToAltNext n) = γ.comp (altToSignedSpecial n) ∧
        ¬ NontrivialActionCard n m := Iff.rfl

end Papers.arxiv_2108_13152
