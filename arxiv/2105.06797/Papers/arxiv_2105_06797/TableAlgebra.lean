module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Leibniz algebras", arXiv:2105.06797 (v1),
   https://arxiv.org/abs/2105.06797. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06797.Tables
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Generic Coordinate-Model Infrastructure for Section 5 Classification Tables

This module provides a lightweight coordinate-vector carrier `SpecAlgebra S` over `Fin n → F`
bundled from a bilinear right-Leibniz multiplication specification `BracketSpec F n`, together with
uniform solvability, nilpotency, and `α`/`β` bound lemmas used across the 82 entries of Section 5
(Tables 1--9) of Ceballos and Towers (`arXiv:2105.06797v1`).
-/

public section

namespace Papers.arxiv_2105_06797

universe u

/-- Specification of a bilinear right-Leibniz bracket on `Fin n → F`. -/
structure BracketSpec (F : Type u) [Field F] (n : ℕ) where
  /-- Coordinate-level bilinear bracket on `Fin n → F`. -/
  mul : (Fin n → F) → (Fin n → F) → (Fin n → F)
  /-- Left additivity of `mul`. -/
  add_mul : ∀ a b c, mul (a + b) c = mul a c + mul b c
  /-- Right additivity of `mul`. -/
  mul_add : ∀ a b c, mul a (b + c) = mul a b + mul a c
  /-- Left scalar homogeneity of `mul`. -/
  smul_mul : ∀ (r : F) a b, mul (r • a) b = r • mul a b
  /-- Right scalar homogeneity of `mul`. -/
  mul_smul : ∀ (r : F) a b, mul a (r • b) = r • mul a b
  /-- Right Leibniz identity for `mul`. -/
  mul_leibniz : ∀ a b c, mul (mul a b) c = mul (mul a c) b + mul a (mul b c)

/-- Concrete `n`-dimensional right Leibniz algebra on `Fin n → F` induced by `S`. -/
@[ext]
structure SpecAlgebra {F : Type u} [Field F] {n : ℕ} (S : BracketSpec F n) where
  /-- Coordinate vector in `Fin n → F`. -/
  vec : Fin n → F

namespace SpecAlgebra

section Instances

variable {F : Type u} [Field F] {n : ℕ} {S : BracketSpec F n}

instance : Add (SpecAlgebra S) where add a b := ⟨a.vec + b.vec⟩
instance : Zero (SpecAlgebra S) where zero := ⟨0⟩
instance : Neg (SpecAlgebra S) where neg a := ⟨-a.vec⟩
instance : Sub (SpecAlgebra S) where sub a b := ⟨a.vec - b.vec⟩
instance : SMul F (SpecAlgebra S) where smul c a := ⟨c • a.vec⟩

@[simp] theorem add_vec (a b : SpecAlgebra S) : (a + b).vec = a.vec + b.vec := rfl
@[simp] theorem zero_vec : (0 : SpecAlgebra S).vec = 0 := rfl
@[simp] theorem neg_vec (a : SpecAlgebra S) : (-a).vec = -a.vec := rfl
@[simp] theorem sub_vec (a b : SpecAlgebra S) : (a - b).vec = a.vec - b.vec := rfl
@[simp] theorem smul_vec (c : F) (a : SpecAlgebra S) : (c • a).vec = c • a.vec := rfl

instance : AddCommGroup (SpecAlgebra S) where
  add_assoc a b c := by ext i; exact add_assoc (a.vec i) (b.vec i) (c.vec i)
  zero_add a := by ext i; exact zero_add (a.vec i)
  add_zero a := by ext i; exact add_zero (a.vec i)
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.vec i)
  add_comm a b := by ext i; exact add_comm (a.vec i) (b.vec i)
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg (a.vec i) (b.vec i)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module F (SpecAlgebra S) where
  one_smul a := by ext i; exact one_smul F (a.vec i)
  mul_smul c d a := by ext i; exact mul_smul c d (a.vec i)
  smul_zero c := by ext i; exact smul_zero c
  smul_add c a b := by ext i; exact smul_add c (a.vec i) (b.vec i)
  add_smul c d a := by ext i; exact add_smul c d (a.vec i)
  zero_smul a := by ext i; exact zero_smul F (a.vec i)

instance : Bracket (SpecAlgebra S) (SpecAlgebra S) where
  bracket a b := ⟨S.mul a.vec b.vec⟩

@[simp] theorem bracket_vec (a b : SpecAlgebra S) : ⁅a, b⁆.vec = S.mul a.vec b.vec := rfl

instance : RightLeibnizRing (SpecAlgebra S) where
  add_lie a b c := by ext i; exact congrFun (S.add_mul a.vec b.vec c.vec) i
  lie_add a b c := by ext i; exact congrFun (S.mul_add a.vec b.vec c.vec) i
  lie_leibniz a b c := by
    ext i
    exact (eq_sub_of_add_eq' (congrFun (S.mul_leibniz a.vec b.vec c.vec) i).symm)

instance : RightLeibnizAlgebra F (SpecAlgebra S) where
  smul_lie c a b := by ext i; exact congrFun (S.smul_mul c a.vec b.vec) i
  lie_smul c a b := by ext i; exact congrFun (S.mul_smul c a.vec b.vec) i

/-- Coordinate linear equivalence `SpecAlgebra S ≃ₗ[F] (Fin n → F)`. -/
private noncomputable def equivFun : SpecAlgebra S ≃ₗ[F] (Fin n → F) where
  toFun a := a.vec
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finiteDimensional : FiniteDimensional F (SpecAlgebra S) :=
  (equivFun (S := S)).symm.finiteDimensional

theorem finrank_eq : Module.finrank F (SpecAlgebra S) = n := by
  rw [(equivFun (S := S)).finrank_eq, Module.finrank_fin_fun]

end Instances

section Helpers

variable {F : Type u} [Field F]

/-- Solvability in at most `3` derived steps via coordinate-vanishing predicates `P₁`, `P₂`. -/
theorem isSolvable_of_coord_support {n : ℕ} (S : BracketSpec F n)
    (P₁ P₂ : Fin n → Prop)
    (h1 : ∀ a b : Fin n → F, ∀ i, P₁ i → (S.mul a b) i = 0)
    (h2 : ∀ a b : Fin n → F, (∀ i, P₁ i → a i = 0) → (∀ i, P₁ i → b i = 0) →
      ∀ i, P₂ i → (S.mul a b) i = 0)
    (h3 : ∀ a b : Fin n → F, (∀ i, P₂ i → a i = 0) → (∀ i, P₂ i → b i = 0) →
      S.mul a b = 0) :
    IsSolvable F (SpecAlgebra S) := by
  refine ⟨3, ?_⟩
  have hd1 : ∀ x ∈ derivedSeries F (SpecAlgebra S) 1, ∀ i, P₁ i → x.vec i = 0 := by
    intro x hx i hi
    rw [derivedSeries_succ, derivedSeries_zero] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.vec i = 0) ?_ rfl
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
    rintro _ ⟨a, _, b, _, rfl⟩
    exact h1 a.vec b.vec i hi
  have hd2 : ∀ x ∈ derivedSeries F (SpecAlgebra S) 2, ∀ i, P₂ i → x.vec i = 0 := by
    intro x hx i hi
    rw [derivedSeries_succ] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.vec i = 0) ?_ rfl
      (fun u v _ _ hu hv ↦ by simp [hu, hv]) (fun c u _ hu ↦ by simp [hu]) hx
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact h2 a.vec b.vec (hd1 a ha) (hd1 b hb) i hi
  rw [eq_bot_iff, derivedSeries_succ, RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro a ha b hb
  ext i
  exact congrFun (h3 a.vec b.vec (hd2 a ha) (hd2 b hb)) i

/-- Uniform nilpotency (class `≤ 5`) for 6-dimensional tables with strictly increasing support. -/
theorem isNilpotent_of_triang (S : BracketSpec F 6)
    (h1 : ∀ a b : Fin 6 → F, (S.mul a b) 0 = 0 ∧ (S.mul a b) 1 = 0)
    (h2 : ∀ a b : Fin 6 → F, a 0 = 0 → a 1 = 0 → (S.mul a b) 2 = 0)
    (h3 : ∀ a b : Fin 6 → F, a 0 = 0 → a 1 = 0 → a 2 = 0 → (S.mul a b) 3 = 0)
    (h4 : ∀ a b : Fin 6 → F, a 0 = 0 → a 1 = 0 → a 2 = 0 → a 3 = 0 → (S.mul a b) 4 = 0)
    (h5 : ∀ a b : Fin 6 → F, a 0 = 0 → a 1 = 0 → a 2 = 0 → a 3 = 0 → a 4 = 0 →
      (S.mul a b) 5 = 0) :
    RightLeibnizAlgebra.IsNilpotent F (SpecAlgebra S) := by
  refine ⟨5, ?_⟩
  have hl1 : ∀ x ∈ RightLeibnizAlgebra.lowerCentralSeries F (SpecAlgebra S) 1,
      x.vec 0 = 0 ∧ x.vec 1 = 0 := by
    intro x hx
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ, RightLeibnizAlgebra.lowerCentralSeries_zero]
      at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.vec 0 = 0 ∧ y.vec 1 = 0) ?_ ⟨rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
      (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hx
    rintro _ ⟨a, _, b, _, rfl⟩
    exact h1 a.vec b.vec
  have hl2 : ∀ x ∈ RightLeibnizAlgebra.lowerCentralSeries F (SpecAlgebra S) 2,
      x.vec 0 = 0 ∧ x.vec 1 = 0 ∧ x.vec 2 = 0 := by
    intro x hx
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ] at hx
    refine Submodule.span_induction (p := fun y _ ↦ y.vec 0 = 0 ∧ y.vec 1 = 0 ∧ y.vec 2 = 0)
      ?_ ⟨rfl, rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
        by simp [hu.2.2, hv.2.2]⟩)
      (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2]⟩) hx
    rintro _ ⟨a, ha, b, _, rfl⟩
    obtain ⟨ha0, ha1⟩ := hl1 a ha
    exact ⟨(h1 a.vec b.vec).1, (h1 a.vec b.vec).2, h2 a.vec b.vec ha0 ha1⟩
  have hl3 : ∀ x ∈ RightLeibnizAlgebra.lowerCentralSeries F (SpecAlgebra S) 3,
      x.vec 0 = 0 ∧ x.vec 1 = 0 ∧ x.vec 2 = 0 ∧ x.vec 3 = 0 := by
    intro x hx
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ] at hx
    refine Submodule.span_induction
      (p := fun y _ ↦ y.vec 0 = 0 ∧ y.vec 1 = 0 ∧ y.vec 2 = 0 ∧ y.vec 3 = 0)
      ?_ ⟨rfl, rfl, rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
        by simp [hu.2.2.1, hv.2.2.1], by simp [hu.2.2.2, hv.2.2.2]⟩)
      (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2.1], by simp [hu.2.2.2]⟩)
      hx
    rintro _ ⟨a, ha, b, _, rfl⟩
    obtain ⟨ha0, ha1, ha2⟩ := hl2 a ha
    exact ⟨(h1 a.vec b.vec).1, (h1 a.vec b.vec).2, h2 a.vec b.vec ha0 ha1,
      h3 a.vec b.vec ha0 ha1 ha2⟩
  have hl4 : ∀ x ∈ RightLeibnizAlgebra.lowerCentralSeries F (SpecAlgebra S) 4,
      x.vec 0 = 0 ∧ x.vec 1 = 0 ∧ x.vec 2 = 0 ∧ x.vec 3 = 0 ∧ x.vec 4 = 0 := by
    intro x hx
    rw [RightLeibnizAlgebra.lowerCentralSeries_succ] at hx
    refine Submodule.span_induction
      (p := fun y _ ↦ y.vec 0 = 0 ∧ y.vec 1 = 0 ∧ y.vec 2 = 0 ∧ y.vec 3 = 0 ∧ y.vec 4 = 0)
      ?_ ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2.1, hv.2.1],
        by simp [hu.2.2.1, hv.2.2.1], by simp [hu.2.2.2.1, hv.2.2.2.1],
        by simp [hu.2.2.2.2, hv.2.2.2.2]⟩)
      (fun c u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2.1], by simp [hu.2.2.1],
        by simp [hu.2.2.2.1], by simp [hu.2.2.2.2]⟩) hx
    rintro _ ⟨a, ha, b, _, rfl⟩
    obtain ⟨ha0, ha1, ha2, ha3⟩ := hl3 a ha
    exact ⟨(h1 a.vec b.vec).1, (h1 a.vec b.vec).2, h2 a.vec b.vec ha0 ha1,
      h3 a.vec b.vec ha0 ha1 ha2, h4 a.vec b.vec ha0 ha1 ha2 ha3⟩
  rw [eq_bot_iff, RightLeibnizAlgebra.lowerCentralSeries_succ,
    RightLeibnizAlgebra.bracketSubmodule_le_iff]
  intro a ha b _
  obtain ⟨ha0, ha1, ha2, ha3, ha4⟩ := hl4 a ha
  ext i
  fin_cases i
  · exact (h1 a.vec b.vec).1
  · exact (h1 a.vec b.vec).2
  · exact h2 a.vec b.vec ha0 ha1
  · exact h3 a.vec b.vec ha0 ha1 ha2
  · exact h4 a.vec b.vec ha0 ha1 ha2 ha3
  · exact h5 a.vec b.vec ha0 ha1 ha2 ha3 ha4

/-- Lower bound `k ≤ beta F (SpecAlgebra S)` from a coordinate-vanishing abelian ideal. -/
theorem card_le_beta_of_coord_ideal {n : ℕ} (S : BracketSpec F n)
    (P : Fin n → Prop) [DecidablePred P]
    (hleft : ∀ a b : Fin n → F, (∀ i, P i → a i = 0) → ∀ i, P i → (S.mul a b) i = 0)
    (hright : ∀ a b : Fin n → F, (∀ i, P i → b i = 0) → ∀ i, P i → (S.mul a b) i = 0)
    (hab : ∀ a b : Fin n → F, (∀ i, P i → a i = 0) → (∀ i, P i → b i = 0) → S.mul a b = 0) :
    Fintype.card {i : Fin n // ¬ P i} ≤ beta F (SpecAlgebra S) := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  let W : Submodule F (SpecAlgebra S) :=
    { carrier := {x : SpecAlgebra S | ∀ i, P i → x.vec i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi] }
  let J : Ideal F (SpecAlgebra S) :=
    { toSubmodule := W
      lie_mem_left' := fun {a b} ha i hi ↦ hleft a.vec b.vec ha i hi
      lie_mem_right' := fun {a b} hb i hi ↦ hright a.vec b.vec hb i hi }
  have hJab : J.IsAbelian := by
    rw [Ideal.isAbelian_iff]
    intro x hx y hy
    ext i
    exact congrFun (hab x.vec y.vec hx hy) i
  have hdim : Module.finrank F ↥J.toSubmodule = Fintype.card {i : Fin n // ¬ P i} := by
    let e : ↥J.toSubmodule ≃ₗ[F] ({i : Fin n // ¬ P i} → F) :=
      { toFun := fun x i ↦ x.1.vec i.1
        invFun := fun f ↦ ⟨⟨fun i ↦ if hi : P i then 0 else f ⟨i, hi⟩⟩,
          fun i hi ↦ by simp [hi]⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (SpecAlgebra.ext (funext fun i ↦ by
          by_cases hi : P i
          · simp [hi, hx i hi]
          · simp [hi]))
        right_inv := fun f ↦ funext fun ⟨i, hi⟩ ↦ by simp [hi]
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
      Module.finrank_self, mul_one, Finset.card_univ]
  exact hdim ▸ finrank_le_beta_of_isAbelian hJab

/-- Upper bound `alpha F (SpecAlgebra S) ≤ n - 1` whenever `S` is non-abelian. -/
theorem alpha_le_pred_of_nonabelian {n : ℕ} (S : BracketSpec F n)
    (hne : ∃ a b : Fin n → F, S.mul a b ≠ 0) :
    alpha F (SpecAlgebra S) ≤ n - 1 := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  rw [alpha_le_iff]
  intro A hA
  by_contra hgt
  have hle : Module.finrank F ↥A.toSubmodule ≤ n := by
    simpa [finrank_eq] using Submodule.finrank_le A.toSubmodule
  have htop_dim : Module.finrank F ↥A.toSubmodule = n := by omega
  have hAtop : A = ⊤ :=
    Subalgebra.toSubmodule_injective
      (Submodule.eq_top_of_finrank_eq (by rw [finrank_eq, htop_dim]))
  have hLab : RightLeibnizAlgebra.IsAbelian F (SpecAlgebra S) :=
    Subalgebra.isAbelian_top_iff.mp (hAtop ▸ hA)
  obtain ⟨a, b, hab⟩ := hne
  have h0 := RightLeibnizAlgebra.isAbelian_iff.mp hLab (⟨a⟩ : SpecAlgebra S) ⟨b⟩
  exact hab (congrArg SpecAlgebra.vec h0)

private lemma finrank_ker_le_of_vanish {n : ℕ} {S : BracketSpec F n}
    {A : Subalgebra F (SpecAlgebra S)} {M : Type*} [AddCommGroup M] [Module F M]
    (π : ↥A.toSubmodule →ₗ[F] M) (P : Fin n → Prop) [DecidablePred P]
    (hP : ∀ x ∈ LinearMap.ker π, ∀ i, ¬ P i → x.1.vec i = 0) :
    Module.finrank F ↥(LinearMap.ker π) ≤ Fintype.card {i : Fin n // P i} := by
  let f : ↥(LinearMap.ker π) →ₗ[F] ({i : Fin n // P i} → F) :=
    { toFun := fun x i ↦ x.1.1.vec i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hfx
    apply Subtype.ext; apply Subtype.ext; ext i
    by_cases hi : P i
    · exact congrFun hfx ⟨i, hi⟩
    · exact hP x.1 x.2 i hi
  calc Module.finrank F ↥(LinearMap.ker π)
      ≤ Module.finrank F ({i : Fin n // P i} → F) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card {i : Fin n // P i} := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, smul_eq_mul,
          Module.finrank_self, mul_one, Finset.card_univ]

private def coordProj2 {n : ℕ} {S : BracketSpec F n} (A : Subalgebra F (SpecAlgebra S))
    (i j : Fin n) : ↥A.toSubmodule →ₗ[F] (F × F) where
  toFun x := (x.1.vec i, x.1.vec j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordProj1 {n : ℕ} {S : BracketSpec F n} (A : Subalgebra F (SpecAlgebra S))
    (i : Fin n) : ↥A.toSubmodule →ₗ[F] F where
  toFun x := x.1.vec i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Uniform upper bound `alpha F (SpecAlgebra S) ≤ 4` for the 6-dimensional nilpotent tables
satisfying `x₁ = x₂ = 0` on all brackets, `[e₁, e₂] = e₃ = -[e₂, e₁]` as the sole `e₃`-term,
and trivial centralizer extension of `span{e₃, e₄, e₅, e₆}` into `span{e₁, e₂}`. -/
theorem alpha_le_four_of_e3_bracket (S : BracketSpec F 6)
    (he3 : ∀ a b : Fin 6 → F, (S.mul a b) 2 = a 0 * b 1 - a 1 * b 0)
    (hext : ∀ c₁ c₂ : F,
      let v : Fin 6 → F := ![c₁, c₂, 0, 0, 0, 0]
      S.mul v v = 0 → S.mul v ![0, 0, 1, 0, 0, 0] = 0 →
      S.mul v ![0, 0, 0, 1, 0, 0] = 0 → S.mul v ![0, 0, 0, 0, 1, 0] = 0 →
      c₁ = 0 ∧ c₂ = 0) :
    alpha F (SpecAlgebra S) ≤ 4 := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  rw [alpha_le_iff]
  intro A hA
  let π := coordProj2 A 0 1
  have hrn : Module.finrank F ↥(LinearMap.range π) +
      Module.finrank F ↥(LinearMap.ker π) = Module.finrank F ↥A.toSubmodule :=
    LinearMap.finrank_range_add_finrank_ker π
  have hker_le : Module.finrank F ↥(LinearMap.ker π) ≤ 4 := by
    have hle := finrank_ker_le_of_vanish π (fun i : Fin 6 ↦ 2 ≤ i.val) (fun x hx i hi ↦ by
      rw [LinearMap.mem_ker] at hx
      fin_cases i
      · exact congrArg Prod.fst hx
      · exact congrArg Prod.snd hx
      all_goals exact absurd (by decide) hi)
    exact hle.trans (by decide)
  have hrange_le : Module.finrank F ↥(LinearMap.range π) ≤ 1 := by
    by_contra hgt
    have htop : LinearMap.range π = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by
        have hle2 := Submodule.finrank_le (LinearMap.range π)
        rw [Module.finrank_prod, Module.finrank_self] at hle2 ⊢
        omega)
    obtain ⟨u, hu⟩ := (htop ▸ Submodule.mem_top : (1, (0 : F)) ∈ LinearMap.range π)
    obtain ⟨w, hw⟩ := (htop ▸ Submodule.mem_top : ((0 : F), 1) ∈ LinearMap.range π)
    obtain ⟨hu0, hu1⟩ := Prod.mk.inj hu
    obtain ⟨hw0, hw1⟩ := Prod.mk.inj hw
    have h0 := Subalgebra.isAbelian_iff.mp hA u.1 u.2 w.1 w.2
    have h2 : (S.mul u.1.vec w.1.vec) 2 = 0 := congrArg (fun z : SpecAlgebra S ↦ z.vec 2) h0
    rw [he3, hu0, hu1, hw0, hw1, mul_one, zero_mul, sub_zero] at h2
    exact one_ne_zero h2
  by_contra hgt4
  have hrange_eq1 : Module.finrank F ↥(LinearMap.range π) = 1 := by omega
  have hker_eq4 : Module.finrank F ↥(LinearMap.ker π) = 4 := by omega
  let W : Submodule F (SpecAlgebra S) :=
    { carrier := {x : SpecAlgebra S | x.vec 0 = 0 ∧ x.vec 1 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun hx hy ↦ ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
      smul_mem' := fun c _ hx ↦ ⟨by simp [hx.1], by simp [hx.2]⟩ }
  have hW_dim : Module.finrank F ↥W = 4 := by
    let eW : ↥W ≃ₗ[F] (Fin 4 → F) :=
      { toFun := fun x i ↦ x.1.vec ⟨i.val + 2, by omega⟩
        invFun := fun f ↦ ⟨⟨![0, 0, f 0, f 1, f 2, f 3]⟩, ⟨rfl, rfl⟩⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (SpecAlgebra.ext (funext fun i ↦ by
          fin_cases i
          · exact hx.1.symm
          · exact hx.2.symm
          all_goals rfl))
        right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eW.finrank_eq, Module.finrank_fin_fun]
  have hker_sub_W : (LinearMap.ker π).map A.toSubmodule.subtype ≤ W := by
    rintro x ⟨y, hy, rfl⟩
    change (y.1.vec 0, y.1.vec 1) = 0 at hy
    exact ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  have hmap_eq_W : (LinearMap.ker π).map A.toSubmodule.subtype = W :=
    Submodule.eq_of_le_of_finrank_eq hker_sub_W (by
      rw [Submodule.finrank_map_subtype_eq, hker_eq4, hW_dim])
  have hmem_W_A : ∀ x : SpecAlgebra S, x ∈ W → x ∈ A := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := hmap_eq_W ▸ hx
    exact y.2
  have hrange_ne : LinearMap.range π ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hrange_eq1; omega
  obtain ⟨p, ⟨y, hy⟩, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
  let tail : SpecAlgebra S := ⟨![0, 0, y.1.vec 2, y.1.vec 3, y.1.vec 4, y.1.vec 5]⟩
  let v : SpecAlgebra S := y.1 - tail
  have hv_A : v ∈ A := A.sub_mem y.2 (hmem_W_A tail ⟨rfl, rfl⟩)
  have hv_vec : v.vec = ![y.1.vec 0, y.1.vec 1, 0, 0, 0, 0] := by
    ext i; fin_cases i <;> simp [v, tail]
  have hvv : S.mul v.vec v.vec = 0 :=
    congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA v hv_A v hv_A)
  have hv3 : S.mul v.vec ![0, 0, 1, 0, 0, 0] = 0 :=
    congrArg SpecAlgebra.vec
      (Subalgebra.isAbelian_iff.mp hA v hv_A ⟨![0, 0, 1, 0, 0, 0]⟩ (hmem_W_A _ ⟨rfl, rfl⟩))
  have hv4 : S.mul v.vec ![0, 0, 0, 1, 0, 0] = 0 :=
    congrArg SpecAlgebra.vec
      (Subalgebra.isAbelian_iff.mp hA v hv_A ⟨![0, 0, 0, 1, 0, 0]⟩ (hmem_W_A _ ⟨rfl, rfl⟩))
  have hv5 : S.mul v.vec ![0, 0, 0, 0, 1, 0] = 0 :=
    congrArg SpecAlgebra.vec
      (Subalgebra.isAbelian_iff.mp hA v hv_A ⟨![0, 0, 0, 0, 1, 0]⟩ (hmem_W_A _ ⟨rfl, rfl⟩))
  rw [hv_vec] at hvv hv3 hv4 hv5
  obtain ⟨h0, h1⟩ := hext (y.1.vec 0) (y.1.vec 1) hvv hv3 hv4 hv5
  exact hp_ne (hy ▸ Prod.ext h0 h1)

/-- Uniform upper bound `alpha F (SpecAlgebra S) ≤ 3` for 5-dimensional tables via the `(x₄, x₅)`
projection (`Tables 3` and `4`, `L₅..L₂₂`). -/
theorem alpha_le_three_of_proj45 (S : BracketSpec F 5)
    (h1 : ∀ u : Fin 5 → F, (u 3 ≠ 0 ∨ u 4 ≠ 0) →
      ∃ idx : Fin 3, ∀ v : Fin 5 → F, v 3 = 0 → v 4 = 0 → S.mul v u = 0 →
        v ⟨idx.val, by omega⟩ = 0)
    (h2 : ∃ idx : Fin 3, ∀ u w : Fin 5 → F, u 3 = 1 → u 4 = 0 → w 3 = 0 → w 4 = 1 →
      ∀ v : Fin 5 → F, v 3 = 0 → v 4 = 0 → S.mul v u = 0 → S.mul v w = 0 →
      ∀ j : Fin 3, j ≠ idx → v ⟨j.val, by omega⟩ = 0) :
    alpha F (SpecAlgebra S) ≤ 3 := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  rw [alpha_le_iff]
  intro A hA
  let π := coordProj2 A 3 4
  have hrn : Module.finrank F ↥(LinearMap.range π) +
      Module.finrank F ↥(LinearMap.ker π) = Module.finrank F ↥A.toSubmodule :=
    LinearMap.finrank_range_add_finrank_ker π
  have hrange_le : Module.finrank F ↥(LinearMap.range π) ≤ 2 := by
    simpa [Module.finrank_prod, Module.finrank_self] using Submodule.finrank_le (LinearMap.range π)
  have hker_le3 : Module.finrank F ↥(LinearMap.ker π) ≤ 3 := by
    have hle := finrank_ker_le_of_vanish π (fun i : Fin 5 ↦ i.val < 3) (fun x hx i hi ↦ by
      rw [LinearMap.mem_ker] at hx
      fin_cases i
      all_goals first | exact absurd (by decide) hi | exact congrArg Prod.fst hx |
        exact congrArg Prod.snd hx)
    exact hle.trans (by decide)
  have hr_cases : Module.finrank F ↥(LinearMap.range π) = 0 ∨
      Module.finrank F ↥(LinearMap.range π) = 1 ∨
      Module.finrank F ↥(LinearMap.range π) = 2 := by omega
  rcases hr_cases with hr0 | hr1 | hr2
  · omega
  · have hrange_ne : LinearMap.range π ≠ ⊥ := by
      intro hbot; rw [hbot, finrank_bot] at hr1; omega
    obtain ⟨p, ⟨u, hu⟩, hp_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hrange_ne
    have hu34 : u.1.vec 3 ≠ 0 ∨ u.1.vec 4 ≠ 0 := by
      by_contra hboth; push Not at hboth
      exact hp_ne (hu ▸ Prod.ext hboth.1 hboth.2)
    obtain ⟨idx, hidx⟩ := h1 u.1.vec hu34
    have hker_le2 : Module.finrank F ↥(LinearMap.ker π) ≤ 2 := by
      have hle := finrank_ker_le_of_vanish π
        (fun i : Fin 5 ↦ i.val < 3 ∧ i.val ≠ idx.val) (fun x hx i hi ↦ by
          change (x.1.vec 3, x.1.vec 4) = 0 at hx
          have hx3 : x.1.vec 3 = 0 := congrArg Prod.fst hx
          have hx4 : x.1.vec 4 = 0 := congrArg Prod.snd hx
          by_cases hi3 : i.val = 3
          · rw [show i = 3 from Fin.ext hi3]; exact hx3
          · by_cases hi4 : i.val = 4
            · rw [show i = 4 from Fin.ext hi4]; exact hx4
            · have hxu : S.mul x.1.vec u.1.vec = 0 :=
                congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA x.1 x.2 u.1 u.2)
              have hidx0 := hidx x.1.vec hx3 hx4 hxu
              have hival : i.val = idx.val := by omega
              rw [show i = ⟨idx.val, by omega⟩ from Fin.ext hival]
              exact hidx0)
      calc Module.finrank F ↥(LinearMap.ker π)
          ≤ Fintype.card {i : Fin 5 // i.val < 3 ∧ i.val ≠ idx.val} := hle
        _ = 2 := by fin_cases idx <;> decide
    omega
  · have htop : LinearMap.range π = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_prod, Module.finrank_self]; omega)
    obtain ⟨u, hu⟩ := (htop ▸ Submodule.mem_top : (1, (0 : F)) ∈ LinearMap.range π)
    obtain ⟨w, hw⟩ := (htop ▸ Submodule.mem_top : ((0 : F), 1) ∈ LinearMap.range π)
    obtain ⟨idx, hidx⟩ := h2
    have hker_le1 : Module.finrank F ↥(LinearMap.ker π) ≤ 1 := by
      have hle := finrank_ker_le_of_vanish π (fun i : Fin 5 ↦ i.val = idx.val) (fun x hx i hi ↦ by
        change (x.1.vec 3, x.1.vec 4) = 0 at hx
        have hx3 : x.1.vec 3 = 0 := congrArg Prod.fst hx
        have hx4 : x.1.vec 4 = 0 := congrArg Prod.snd hx
        by_cases hi3 : i.val = 3
        · rw [show i = 3 from Fin.ext hi3]; exact hx3
        · by_cases hi4 : i.val = 4
          · rw [show i = 4 from Fin.ext hi4]; exact hx4
          · have hxu : S.mul x.1.vec u.1.vec = 0 :=
              congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA x.1 x.2 u.1 u.2)
            have hxw : S.mul x.1.vec w.1.vec = 0 :=
              congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA x.1 x.2 w.1 w.2)
            change (u.1.vec 3, u.1.vec 4) = (1, 0) at hu
            change (w.1.vec 3, w.1.vec 4) = (0, 1) at hw
            let j : Fin 3 := ⟨i.val, by omega⟩
            have hjne : j ≠ idx := fun h ↦ hi (congrArg Fin.val h)
            exact hidx u.1.vec w.1.vec (congrArg Prod.fst hu) (congrArg Prod.snd hu)
              (congrArg Prod.fst hw) (congrArg Prod.snd hw) x.1.vec hx3 hx4 hxu hxw j hjne)
      calc Module.finrank F ↥(LinearMap.ker π)
          ≤ Fintype.card {i : Fin 5 // i.val = idx.val} := hle
        _ = 1 := by fin_cases idx <;> decide
    omega

/-- Uniform upper bound `alpha F (SpecAlgebra S) ≤ 3` for 5-dimensional tables via the `x₅`
projection (`Tables 1` and `2`, `L₄..L₁₅`). -/
theorem alpha_le_three_of_proj5 (S : BracketSpec F 5)
    (hnonab : ∃ a b : Fin 5 → F, a 4 = 0 ∧ b 4 = 0 ∧ S.mul a b ≠ 0)
    (hker : ∀ u : Fin 5 → F, u 4 = 1 → S.mul u u = 0 →
      ∃ i j : Fin 4, i ≠ j ∧
        ∀ v : Fin 5 → F, v 4 = 0 → S.mul v u = 0 → S.mul u v = 0 → S.mul v v = 0 →
          v i.castSucc = 0 ∧ v j.castSucc = 0) :
    alpha F (SpecAlgebra S) ≤ 3 := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  rw [alpha_le_iff]
  intro A hA
  let π := coordProj1 A 4
  have hrn : Module.finrank F ↥(LinearMap.range π) +
      Module.finrank F ↥(LinearMap.ker π) = Module.finrank F ↥A.toSubmodule :=
    LinearMap.finrank_range_add_finrank_ker π
  have hrange_le : Module.finrank F ↥(LinearMap.range π) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range π)
  by_cases hr0 : Module.finrank F ↥(LinearMap.range π) = 0
  · have hpi0 : π = 0 := by
      ext x
      have hx : π x ∈ (⊥ : Submodule F F) :=
        Submodule.finrank_eq_zero.mp hr0 ▸ LinearMap.mem_range_self π x
      exact (Submodule.mem_bot F).mp hx
    let W : Submodule F (SpecAlgebra S) :=
      { carrier := {x : SpecAlgebra S | x.vec 4 = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} hx hy ↦ by
          change a.vec 4 + b.vec 4 = 0
          rw [show a.vec 4 = 0 from hx, show b.vec 4 = 0 from hy, add_zero]
        smul_mem' := fun c {x} hx ↦ by
          change c * x.vec 4 = 0
          rw [show x.vec 4 = 0 from hx, mul_zero] }
    have hW_dim : Module.finrank F ↥W = 4 := by
      let eW : ↥W ≃ₗ[F] (Fin 4 → F) :=
        { toFun := fun x i ↦ x.1.vec i.castSucc
          invFun := fun f ↦ ⟨⟨![f 0, f 1, f 2, f 3, 0]⟩, rfl⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (SpecAlgebra.ext (funext fun i ↦ by
            fin_cases i <;> first | rfl | exact hx.symm))
          right_inv := fun f ↦ funext fun i ↦ by fin_cases i <;> rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      rw [eW.finrank_eq, Module.finrank_fin_fun]
    have hAW : A.toSubmodule ≤ W := fun x hx ↦ LinearMap.congr_fun hpi0 ⟨x, hx⟩
    have hle4 : Module.finrank F ↥A.toSubmodule ≤ 4 := hW_dim ▸ Submodule.finrank_mono hAW
    by_contra hgt
    have hAeqW : A.toSubmodule = W :=
      Submodule.eq_of_le_of_finrank_eq hAW (by rw [hW_dim]; omega)
    obtain ⟨a, b, ha4, hb4, hab⟩ := hnonab
    have haA : (⟨a⟩ : SpecAlgebra S) ∈ A.toSubmodule :=
      hAeqW.symm ▸ (show (⟨a⟩ : SpecAlgebra S) ∈ W from ha4)
    have hbA : (⟨b⟩ : SpecAlgebra S) ∈ A.toSubmodule :=
      hAeqW.symm ▸ (show (⟨b⟩ : SpecAlgebra S) ∈ W from hb4)
    exact hab (congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA _ haA _ hbA))
  · have hrange_eq1 : Module.finrank F ↥(LinearMap.range π) = 1 := by omega
    have htop : LinearMap.range π = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self, hrange_eq1])
    obtain ⟨u, hu⟩ := (htop ▸ Submodule.mem_top : (1 : F) ∈ LinearMap.range π)
    have huu : S.mul u.1.vec u.1.vec = 0 :=
      congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA u.1 u.2 u.1 u.2)
    obtain ⟨i₀, j₀, hij, hk⟩ := hker u.1.vec hu huu
    have hker_le2 : Module.finrank F ↥(LinearMap.ker π) ≤ 2 := by
      have hle := finrank_ker_le_of_vanish π
        (fun k : Fin 5 ↦ k.val < 4 ∧ k.val ≠ i₀.val ∧ k.val ≠ j₀.val) (fun x hx k hnk ↦ by
          change π x = 0 at hx
          by_cases hk4 : k.val = 4
          · rw [show k = 4 from Fin.ext hk4]; exact hx
          · have hxu : S.mul x.1.vec u.1.vec = 0 :=
              congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA x.1 x.2 u.1 u.2)
            have hux : S.mul u.1.vec x.1.vec = 0 :=
              congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA u.1 u.2 x.1 x.2)
            have hxx : S.mul x.1.vec x.1.vec = 0 :=
              congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA x.1 x.2 x.1 x.2)
            obtain ⟨hi0, hj0⟩ := hk x.1.vec hx hxu hux hxx
            have hor : k.val = i₀.val ∨ k.val = j₀.val := by omega
            rcases hor with h | h
            · rw [show k = i₀.castSucc from Fin.ext h]; exact hi0
            · rw [show k = j₀.castSucc from Fin.ext h]; exact hj0)
      calc Module.finrank F ↥(LinearMap.ker π)
          ≤ Fintype.card {k : Fin 5 // k.val < 4 ∧ k.val ≠ i₀.val ∧ k.val ≠ j₀.val} := hle
        _ = 2 := by fin_cases i₀ <;> fin_cases j₀ <;> first | exact absurd rfl hij | decide
    omega

/-- Lower bound `n - k ≤ beta F (SpecAlgebra S)` from a surjective linear map `g` whose kernel
is an abelian ideal of `SpecAlgebra S`. -/
theorem sub_le_beta_of_surj_ker_ideal {n k : ℕ} (S : BracketSpec F n)
    (g : (Fin n → F) →ₗ[F] (Fin k → F)) (hsurj : Function.Surjective g)
    (hleft : ∀ a b : Fin n → F, g a = 0 → g (S.mul a b) = 0)
    (hright : ∀ a b : Fin n → F, g b = 0 → g (S.mul a b) = 0)
    (hab : ∀ a b : Fin n → F, g a = 0 → g b = 0 → S.mul a b = 0) :
    n - k ≤ beta F (SpecAlgebra S) := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  let φ : SpecAlgebra S →ₗ[F] (Fin k → F) := g.comp equivFun.toLinearMap
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨⟨x⟩, hx⟩
  let J : Ideal F (SpecAlgebra S) :=
    { toSubmodule := LinearMap.ker φ
      lie_mem_left' := fun {a b} ha ↦ hleft a.vec b.vec ha
      lie_mem_right' := fun {a b} hb ↦ hright a.vec b.vec hb }
  have hJab : J.IsAbelian := by
    rw [Ideal.isAbelian_iff]
    intro x hx y hy
    exact SpecAlgebra.ext (hab x.vec y.vec hx hy)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
  rw [hrange, finrank_top, Module.finrank_fin_fun, finrank_eq] at hrn
  have hk_le : n - k ≤ Module.finrank F ↥J.toSubmodule := by
    change n - k ≤ Module.finrank F ↥(LinearMap.ker φ)
    omega
  exact hk_le.trans (finrank_le_beta_of_isAbelian hJab)

/-- Uniform upper bound `alpha F (SpecAlgebra S) ≤ 2` for 5-dimensional tables `L₁₆..L₁₈`
of Table 2, using `x₅` projection and the `e₄` bracket on `{x₅ = 0}`. -/
theorem alpha_le_two_of_proj5_quad (S : BracketSpec F 5)
    (h4 : ∀ u : Fin 5 → F, u 4 = 1 → ∀ v : Fin 5 → F, v 4 = 0 →
      S.mul v u = 0 → S.mul v v = 0 → v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0)
    (h0sq : ∀ v : Fin 5 → F, v 4 = 0 → S.mul v v = 0 → v 2 = 0)
    (h0symp : ∀ u w : Fin 5 → F, u 4 = 0 → w 4 = 0 → u 2 = 0 → w 2 = 0 →
      u 0 = 1 → u 1 = 0 → w 0 = 0 → w 1 = 1 → S.mul u w ≠ 0) :
    alpha F (SpecAlgebra S) ≤ 2 := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  rw [alpha_le_iff]
  intro A hA
  let π := coordProj1 A 4
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  have hrange_le : Module.finrank F ↥(LinearMap.range π) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range π)
  by_cases hr0 : Module.finrank F ↥(LinearMap.range π) = 0
  · have hpi0 : π = 0 := by
      ext x
      have hx : π x ∈ (⊥ : Submodule F F) :=
        Submodule.finrank_eq_zero.mp hr0 ▸ LinearMap.mem_range_self π x
      exact (Submodule.mem_bot F).mp hx
    have hx4 : ∀ x : ↥A.toSubmodule, x.1.vec 4 = 0 :=
      fun x ↦ LinearMap.congr_fun hpi0 x
    have hx2 : ∀ x : ↥A.toSubmodule, x.1.vec 2 = 0 := fun x ↦
      h0sq x.1.vec (hx4 x) (congrArg SpecAlgebra.vec
        (Subalgebra.isAbelian_iff.mp hA x.1 x.2 x.1 x.2))
    let π₂ := coordProj2 A 0 1
    have hrn₂ := LinearMap.finrank_range_add_finrank_ker π₂
    have hker₂ : Module.finrank F ↥(LinearMap.ker π₂) ≤ 1 := by
      have hle := finrank_ker_le_of_vanish π₂ (fun i : Fin 5 ↦ i.val = 3) (fun x hx i hi ↦ by
        change (x.1.vec 0, x.1.vec 1) = 0 at hx
        fin_cases i
        · exact congrArg Prod.fst hx
        · exact congrArg Prod.snd hx
        · exact hx2 x
        · exact absurd rfl hi
        · exact hx4 x)
      exact hle.trans (by decide)
    have hrange₂ : Module.finrank F ↥(LinearMap.range π₂) ≤ 1 := by
      by_contra hgt
      have htop₂ : LinearMap.range π₂ = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by
          have hle2 := Submodule.finrank_le (LinearMap.range π₂)
          rw [Module.finrank_prod, Module.finrank_self] at hle2 ⊢
          omega)
      obtain ⟨u, hu⟩ := (htop₂ ▸ Submodule.mem_top : (1, (0 : F)) ∈ LinearMap.range π₂)
      obtain ⟨w, hw⟩ := (htop₂ ▸ Submodule.mem_top : ((0 : F), 1) ∈ LinearMap.range π₂)
      change (u.1.vec 0, u.1.vec 1) = (1, 0) at hu
      change (w.1.vec 0, w.1.vec 1) = (0, 1) at hw
      exact h0symp u.1.vec w.1.vec (hx4 u) (hx4 w) (hx2 u) (hx2 w)
        (congrArg Prod.fst hu) (congrArg Prod.snd hu)
        (congrArg Prod.fst hw) (congrArg Prod.snd hw)
        (congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA u.1 u.2 w.1 w.2))
    omega
  · have hrange_eq1 : Module.finrank F ↥(LinearMap.range π) = 1 := by omega
    have htop : LinearMap.range π = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_self, hrange_eq1])
    obtain ⟨u, hu⟩ := (htop ▸ Submodule.mem_top : (1 : F) ∈ LinearMap.range π)
    have hker_le1 : Module.finrank F ↥(LinearMap.ker π) ≤ 1 := by
      have hle := finrank_ker_le_of_vanish π (fun i : Fin 5 ↦ i.val = 3) (fun x hx i hi ↦ by
        change x.1.vec 4 = 0 at hx
        obtain ⟨h0, h1, h2⟩ := h4 u.1.vec hu x.1.vec hx
          (congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA x.1 x.2 u.1 u.2))
          (congrArg SpecAlgebra.vec (Subalgebra.isAbelian_iff.mp hA x.1 x.2 x.1 x.2))
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
        · exact absurd rfl hi
        · exact hx)
      exact hle.trans (by decide)
    omega

/-- Combine upper bound on `alpha` and lower bound on `beta` to conclude `alpha = k`. -/
theorem alpha_eq_of_bounds {n : ℕ} {S : BracketSpec F n} {k : ℕ}
    (hle : alpha F (SpecAlgebra S) ≤ k) (hge : k ≤ beta F (SpecAlgebra S)) :
    alpha F (SpecAlgebra S) = k := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  have hba := beta_le_alpha (F := F) (L := SpecAlgebra S)
  omega

/-- Combine upper bound on `alpha` and lower bound on `beta` to conclude `beta = k`. -/
theorem beta_eq_of_bounds {n : ℕ} {S : BracketSpec F n} {k : ℕ}
    (hle : alpha F (SpecAlgebra S) ≤ k) (hge : k ≤ beta F (SpecAlgebra S)) :
    beta F (SpecAlgebra S) = k := by
  have : FiniteDimensional F (SpecAlgebra S) := finiteDimensional
  have hba := beta_le_alpha (F := F) (L := SpecAlgebra S)
  omega

end Helpers

end SpecAlgebra

end Papers.arxiv_2105_06797
