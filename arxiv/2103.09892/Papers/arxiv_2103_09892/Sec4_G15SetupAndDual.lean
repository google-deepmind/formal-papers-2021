module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen P. Humphries, Nathan L. Nicholson,
   "Difference sets disjoint from a subgroup II: groups of order $4p^2$", arXiv:2103.09892,
   https://arxiv.org/abs/2103.09892, DOI: https://doi.org/10.1007/s00373-021-02355-0. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MenonDifferenceSet.Drad
public import PaperLib.Combinatorics.MenonDifferenceSet.PresentedGroups
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Ideal.Span

import Papers.arxiv_2103_09892.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Section 4 of `arxiv-2103.09892`, Part 1: $G_{15}$ Setup, Quotient Rings, and Dual Sums

Formalizes `main.tex:312-576` of Humphries–Nicholson (`arXiv:2103.09892`) under standard Lean
axioms: normal forms, subgroups, true normal-form inverses with the $p = 5, f = 2$ errata
counterexample (`main.tex:380-381`), $R / \mathcal{I}$, $\mathcal{E}$-nontriviality, $Z_k$,
$\Sigma_{\mathcal{Y}}$, dual-pairing coset evaluations (Lemma 4.2), and orbit-sum
identities (Lemma 4.3).

## Main declarations

- `Papers.arxiv_2103_09892.g15Elem`, `Papers.arxiv_2103_09892.g15NormalEquiv`
- `Papers.arxiv_2103_09892.g15Elem_inv_zero`, `g15Elem_inv_one`, `g15Elem_inv_two`,
  `g15Elem_inv_three`
- `Papers.arxiv_2103_09892.g15_inv_errata_counterexample_p5_f2`
- `Papers.arxiv_2103_09892.g15SubgroupH`, `g15SubgroupY`, `g15SubgroupN`, `g15SubgroupA`
- `Papers.arxiv_2103_09892.g15_drad_subgroup_eq`
- `Papers.arxiv_2103_09892.g15PolyRing`, `g15Eps`, `g15IdealI`, `g15QuotRing`, `g15Mk`,
  `g15EpsBar`
- `Papers.arxiv_2103_09892.g15PolyE`, `g15IdealE`, `g15_quot_idealE_nontrivial`
- `Papers.arxiv_2103_09892.g15Z`, `g15SigmaY`, `g15CosetSumOn`, `g15Z1`–`g15Z6`
- `Papers.arxiv_2103_09892.g15Z1_eq_one`, `g15Z2_eq_zero`, `g15Z3_eq_zero`
- `Papers.arxiv_2103_09892.g15SigmaY_add_inv_of_notMem`, `g15SigmaY_of_mem`, `g15SigmaY_mul_inv`

## Source correspondence

- `main.tex` (`arXiv:2103.09892`):
  - `main.tex:315-318`: `g15SubgroupH`, `g15_drad_subgroup_eq`.
  - `main.tex:338-369`: `g15PolyRing`, `g15Eps`, `g15IdealI`, `g15QuotRing`, `g15PolyE`.
  - `main.tex:373-382`: `g15Elem`, `g15NormalEquiv`, `g15Elem_inv_{zero,one,two,three}`, and
    `g15_inv_errata_counterexample_p5_f2`.
  - `main.tex:397-445`: `g15Subgroup{Y,N,A}`, `g15Z`, `g15SigmaY`, `g15IdealE`,
    `g15_quot_idealE_nontrivial`, `g15Z1`–`g15Z6`, `g15Z_{x,xz2,xp2z2}_eq`.
  - Lemma 4.2 (`main.tex:457-535`): `g15Z1_eq_one`, `g15Z2_eq_zero`, `g15Z3_eq_zero`.
  - Lemma 4.3 (`main.tex:547-575`): `g15SigmaY_add_inv_of_notMem`, `g15SigmaY_of_mem`,
    `g15SigmaY_mul_inv`.

## Formalization notes

- At `main.tex:380-381`, three of the four displayed normal-form inverse formulas are incorrect
  (see `g15_inv_errata_counterexample_p5_f2` at `p = 5, f = 2, i = 1, j = 1`); the verified true
  inverses are proved in `g15Elem_inv_one`, `g15Elem_inv_two`, and `g15Elem_inv_three` and used
  downstream. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2103_09892

open Finset PresentedGroup PaperLib.Combinatorics.MenonDifferenceSet PaperLib.GroupTheory

section NormalFormAndSubgroups

/-- Normal-form element $x^i y^j z^w$ in `IiamsG15 p f` (`main.tex:373`). -/
def g15Elem (p f : ℕ) (i j : ZMod p) (w : ZMod 4) : IiamsG15 p f :=
  (IiamsG15.x p f) ^ i.val * (IiamsG15.y p f) ^ j.val * (IiamsG15.z p f) ^ w.val
theorem g15Elem_def (p f : ℕ) (i j : ZMod p) (w : ZMod 4) : g15Elem p f i j w =
    (IiamsG15.x p f) ^ i.val * (IiamsG15.y p f) ^ j.val * (IiamsG15.z p f) ^ w.val := by rfl

/-- Normal-form equivalence `IiamsG15 p f ≃ (ZMod p × ZMod p) × ZMod 4`. -/
def g15NormalEquiv {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    IiamsG15 p f ≃ (ZMod p × ZMod p) × ZMod 4 := (iiamsG15MulEquiv hp hf).toEquiv.trans
  (SemidirectProduct.equivProd.trans (Equiv.prodCongr Multiplicative.toAdd Multiplicative.toAdd))
@[simp] theorem g15NormalEquiv_symm_apply {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i j : ZMod p) (w : ZMod 4) : (g15NormalEquiv hp hf).symm ((i, j), w) = g15Elem p f i j w :=
  by rfl
@[simp] theorem g15NormalEquiv_apply_g15Elem {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i j : ZMod p) (w : ZMod 4) : g15NormalEquiv hp hf (g15Elem p f i j w) = ((i, j), w) :=
  (g15NormalEquiv hp hf).apply_symm_apply ((i, j), w)
theorem exists_g15Elem {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (g : IiamsG15 p f) :
    ∃ i j : ZMod p, ∃ w : ZMod 4, g = g15Elem p f i j w := by
  rcases (g15NormalEquiv hp hf).symm.surjective g with ⟨⟨⟨i, j⟩, w⟩, rfl⟩; exact ⟨i, j, w, rfl⟩

private lemma iiamsG15MulEquiv_g15Elem {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i j : ZMod p) (w : ZMod 4) : iiamsG15MulEquiv hp hf (g15Elem p f i j w) =
      ⟨Multiplicative.ofAdd (i, j), Multiplicative.ofAdd w⟩ :=
  (iiamsG15MulEquiv hp hf).apply_symm_apply ⟨Multiplicative.ofAdd (i, j), Multiplicative.ofAdd w⟩
private lemma g15Aut_symm_sq {p f : ℕ} (hf : (f ^ 2 + 1) % p = 0) (v : ZMod p × ZMod p) :
    (iiamsG15Aut p f hf).symm ((iiamsG15Aut p f hf).symm v) = (v.1, -v.2) := by
  ext; · simp [iiamsG15Aut_symm_apply]
  · simp only [iiamsG15Aut_symm_apply]
    calc -(f : ZMod p) * (-(f : ZMod p) * v.2) = ((f : ZMod p) ^ 2) * v.2 := by ring
      _ = -v.2 := by rw [zmod_sq_eq_neg_one hf]; ring
@[simp] theorem g15Elem_zero {p f : ℕ} : g15Elem p f 0 0 0 = 1 := by simp [g15Elem]

theorem g15Elem_x_pow {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (n : ℕ) :
    (IiamsG15.x p f) ^ n = g15Elem p f (n : ZMod p) 0 0 := (iiamsG15MulEquiv hp hf).injective <| by
  rw [map_pow, iiamsG15MulEquiv_apply_x, iiamsG15MulEquiv_g15Elem, ← map_pow, ← ofAdd_nsmul]
  ext <;> simp
theorem g15Elem_y_pow {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (n : ℕ) :
    (IiamsG15.y p f) ^ n = g15Elem p f 0 (n : ZMod p) 0 := (iiamsG15MulEquiv hp hf).injective <| by
  rw [map_pow, iiamsG15MulEquiv_apply_y, iiamsG15MulEquiv_g15Elem, ← map_pow, ← ofAdd_nsmul]
  ext <;> simp
theorem g15Elem_z_pow {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (n : ℕ) :
    (IiamsG15.z p f) ^ n = g15Elem p f 0 0 (n : ZMod 4) := (iiamsG15MulEquiv hp hf).injective <| by
  rw [map_pow, iiamsG15MulEquiv_apply_z, iiamsG15MulEquiv_g15Elem, ← map_pow, ← ofAdd_nsmul]
  ext <;> simp
lemma g15Elem_x_one {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    IiamsG15.x p f = g15Elem p f 1 0 0 := by simpa using g15Elem_x_pow hp hf 1
lemma g15Elem_y_one {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    IiamsG15.y p f = g15Elem p f 0 1 0 := by simpa using g15Elem_y_pow hp hf 1
lemma g15Elem_z_two {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    (IiamsG15.z p f) ^ 2 = g15Elem p f 0 0 2 := by
  simpa [show ((2 : ℕ) : ZMod 4) = 2 by decide] using g15Elem_z_pow hp hf 2

private lemma g15Elem_mul_action {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i₁ j₁ i₂ j₂ : ZMod p) (w₁ w₂ : ZMod 4) (u : ZMod p × ZMod p)
    (hu : zmodFourAction (iiamsG15Aut p f hf) (iiamsG15Aut_iter_four p f hf)
      (Multiplicative.ofAdd w₁) (Multiplicative.ofAdd (i₂, j₂)) = Multiplicative.ofAdd u) :
    g15Elem p f i₁ j₁ w₁ * g15Elem p f i₂ j₂ w₂ = g15Elem p f (i₁ + u.1) (j₁ + u.2) (w₁ + w₂) := by
  apply (iiamsG15MulEquiv hp hf).injective; simp only [map_mul, iiamsG15MulEquiv_g15Elem]
  refine SemidirectProduct.ext ?_ (by change Multiplicative.ofAdd w₁ * _ = _; rw [← ofAdd_add])
  change Multiplicative.ofAdd (i₁, j₁) * zmodFourAction _ _ _ _ = _; rw [hu, ← ofAdd_add]; rfl
theorem g15Elem_mul_zero {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i₁ j₁ i₂ j₂ : ZMod p) (w₂ : ZMod 4) :
    g15Elem p f i₁ j₁ 0 * g15Elem p f i₂ j₂ w₂ = g15Elem p f (i₁ + i₂) (j₁ + j₂) w₂ := by
  simpa using g15Elem_mul_action hp hf i₁ j₁ i₂ j₂ 0 w₂ (i₂, j₂)
    (by change zmodFourAction _ _ 1 _ = _; rw [map_one, MulAut.one_apply])
theorem g15Elem_mul_one {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i₁ j₁ i₂ j₂ : ZMod p) (w₂ : ZMod 4) : g15Elem p f i₁ j₁ 1 * g15Elem p f i₂ j₂ w₂ =
      g15Elem p f (i₁ - i₂) (j₁ - (f : ZMod p) * j₂) (1 + w₂) := by
  simpa [sub_eq_add_neg] using g15Elem_mul_action hp hf i₁ j₁ i₂ j₂ 1 w₂ (-i₂, -(f : ZMod p) * j₂)
    (by rw [zmodFourAction_ofAdd_one]; change Multiplicative.ofAdd ((iiamsG15Aut p f hf).symm
          (i₂, j₂)) = _; rw [iiamsG15Aut_symm_apply])
theorem g15Elem_mul_two {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i₁ j₁ i₂ j₂ : ZMod p) (w₂ : ZMod 4) :
    g15Elem p f i₁ j₁ 2 * g15Elem p f i₂ j₂ w₂ = g15Elem p f (i₁ + i₂) (j₁ - j₂) (2 + w₂) := by
  simpa [sub_eq_add_neg] using g15Elem_mul_action hp hf i₁ j₁ i₂ j₂ 2 w₂ (i₂, -j₂)
    (by rw [zmodFourAction_ofAdd_two_apply, g15Aut_symm_sq hf])
theorem g15Elem_mul_three {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i₁ j₁ i₂ j₂ : ZMod p) (w₂ : ZMod 4) : g15Elem p f i₁ j₁ 3 * g15Elem p f i₂ j₂ w₂ =
      g15Elem p f (i₁ - i₂) (j₁ + (f : ZMod p) * j₂) (3 + w₂) := by
  simpa [sub_eq_add_neg] using g15Elem_mul_action hp hf i₁ j₁ i₂ j₂ 3 w₂ (-i₂, (f : ZMod p) * j₂)
    (by rw [zmodFourAction_ofAdd_three_apply]; change Multiplicative.ofAdd (iiamsG15Aut p f hf
          (i₂, j₂)) = _; rw [iiamsG15Aut_apply])

private lemma zmod_one_add_f_sq {p f : ℕ} (hf : (f ^ 2 + 1) % p = 0) :
    (1 : ZMod p) + (f : ZMod p) ^ 2 = 0 := by rw [zmod_sq_eq_neg_one hf]; ring
/-- True inverse `(x^i y^j)⁻¹ = x^{-i} y^{-j}` (`main.tex:380`). -/
theorem g15Elem_inv_zero {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (i j : ZMod p) :
    (g15Elem p f i j 0)⁻¹ = g15Elem p f (-i) (-j) 0 :=
  inv_eq_of_mul_eq_one_right (by rw [g15Elem_mul_zero hp hf]; simp)
/-- True inverse `(x^i y^j z^2)⁻¹ = x^{-i} y^j z^2` (correcting `main.tex:380`). -/
theorem g15Elem_inv_two {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (i j : ZMod p) :
    (g15Elem p f i j 2)⁻¹ = g15Elem p f (-i) j 2 := inv_eq_of_mul_eq_one_right <| by
  rw [g15Elem_mul_two hp hf, add_neg_cancel, sub_self, show (2 : ZMod 4) + 2 = 0 by decide]; simp
/-- True inverse `(x^i y^j z)⁻¹ = x^i y^{-fj} z^3` (correcting `main.tex:380`). -/
theorem g15Elem_inv_one {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (i j : ZMod p) :
    (g15Elem p f i j 1)⁻¹ = g15Elem p f i (-(f : ZMod p) * j) 3 := inv_eq_of_mul_eq_one_right <| by
  rw [g15Elem_mul_one hp hf, sub_self, show (1 : ZMod 4) + 3 = 0 by decide,
    show j - (f : ZMod p) * (-(f : ZMod p) * j) = (1 + (f : ZMod p) ^ 2) * j by ring,
    zmod_one_add_f_sq hf, zero_mul, g15Elem_zero]
/-- True inverse `(x^i y^j z^3)⁻¹ = x^i y^{fj} z` (correcting `main.tex:381`). -/
theorem g15Elem_inv_three {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (i j : ZMod p) :
    (g15Elem p f i j 3)⁻¹ = g15Elem p f i ((f : ZMod p) * j) 1 := inv_eq_of_mul_eq_one_right <| by
  rw [g15Elem_mul_three hp hf, sub_self, show (3 : ZMod 4) + 1 = 0 by decide,
    show j + (f : ZMod p) * ((f : ZMod p) * j) = (1 + (f : ZMod p) ^ 2) * j by ring,
    zmod_one_add_f_sq hf, zero_mul, g15Elem_zero]

/-- Counterexample at `p = 5, f = 2, i = 1, j = 1` refuting `main.tex:380-381`. -/
theorem g15_inv_errata_counterexample_p5_f2 :
    (IiamsG15.x 5 2 * IiamsG15.y 5 2 * (IiamsG15.z 5 2) ^ 2)⁻¹ ≠
        IiamsG15.x 5 2 * (IiamsG15.y 5 2)⁻¹ * (IiamsG15.z 5 2) ^ 2 ∧
      (IiamsG15.x 5 2 * IiamsG15.y 5 2 * IiamsG15.z 5 2)⁻¹ ≠
        (IiamsG15.x 5 2)⁻¹ * (IiamsG15.y 5 2) ^ (-2 : ℤ) * (IiamsG15.z 5 2) ^ 3 ∧
      (IiamsG15.x 5 2 * IiamsG15.y 5 2 * (IiamsG15.z 5 2) ^ 3)⁻¹ ≠
        (IiamsG15.x 5 2)⁻¹ * (IiamsG15.y 5 2) ^ 2 * IiamsG15.z 5 2 := by
  let e := iiamsG15MulEquiv (by decide : Nat.Prime 5) (by decide : (2 ^ 2 + 1) % 5 = 0)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;> exact absurd (by
    simpa [e, iiamsG15MulEquiv_apply_x, iiamsG15MulEquiv_apply_y, iiamsG15MulEquiv_apply_z] using
      congrArg e h) (by decide)

/-- Involution subgroup $H = \langle y, z^2 \rangle \le G_{15}$ (`main.tex:318`). -/
def g15SubgroupH (p f : ℕ) : Subgroup (IiamsG15 p f) :=
  Subgroup.closure {IiamsG15.y p f, (IiamsG15.z p f) ^ 2}
/-- Subgroup $Y = \langle y \rangle \le G_{15}$ (`main.tex:397`). -/
def g15SubgroupY (p f : ℕ) : Subgroup (IiamsG15 p f) := Subgroup.closure {IiamsG15.y p f}
/-- Index-2 subgroup $N = \langle x, y, z^2 \rangle \le G_{15}$ (`main.tex:397`). -/
def g15SubgroupN (p f : ℕ) : Subgroup (IiamsG15 p f) :=
  Subgroup.closure {IiamsG15.x p f, IiamsG15.y p f, (IiamsG15.z p f) ^ 2}
/-- Subgroup $A = \langle x, y \rangle \le G_{15}$ (`main.tex:397`). -/
def g15SubgroupA (p f : ℕ) : Subgroup (IiamsG15 p f) :=
  Subgroup.closure {IiamsG15.x p f, IiamsG15.y p f}
theorem g15SubgroupH_def (p f : ℕ) :
    g15SubgroupH p f = Subgroup.closure {IiamsG15.y p f, (IiamsG15.z p f) ^ 2} := by rfl
theorem g15SubgroupY_def (p f : ℕ) : g15SubgroupY p f = Subgroup.closure {IiamsG15.y p f} := by rfl
theorem g15SubgroupN_def (p f : ℕ) : g15SubgroupN p f =
    Subgroup.closure {IiamsG15.x p f, IiamsG15.y p f, (IiamsG15.z p f) ^ 2} := by rfl
theorem g15SubgroupA_def (p f : ℕ) :
    g15SubgroupA p f = Subgroup.closure {IiamsG15.x p f, IiamsG15.y p f} := by rfl
theorem g15SubgroupH_le_N (p f : ℕ) : g15SubgroupH p f ≤ g15SubgroupN p f :=
  Subgroup.closure_mono (by intro u hu; rcases hu with rfl | rfl <;> simp)
theorem g15SubgroupY_le_H (p f : ℕ) : g15SubgroupY p f ≤ g15SubgroupH p f :=
  Subgroup.closure_mono (by simp)

private lemma g15Elem_mem_H {p f : ℕ} (j : ZMod p) (b : Bool) :
    g15Elem p f 0 j (if b then 2 else 0) ∈ g15SubgroupH p f := by
  have hy : IiamsG15.y p f ^ j.val ∈ g15SubgroupH p f :=
    (g15SubgroupH p f).pow_mem (Subgroup.subset_closure (by simp)) _
  have hz : (IiamsG15.z p f) ^ 2 ∈ g15SubgroupH p f := Subgroup.subset_closure (by simp)
  cases b <;> simp [g15Elem, show (2 : ZMod 4).val = 2 by decide, hy, Subgroup.mul_mem _ hy hz]

private def g15EvenZSubgroup {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (zeroX : Prop) :
    Subgroup (IiamsG15 p f) where
  carrier := {g | (zeroX → (g15NormalEquiv hp hf g).1.1 = 0) ∧
    ((g15NormalEquiv hp hf g).2 = 0 ∨ (g15NormalEquiv hp hf g).2 = 2)}
  one_mem' := by change _ ∧ _; rw [← g15Elem_zero, g15NormalEquiv_apply_g15Elem]; simp
  mul_mem' := fun {a b} ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦ by
    rcases exists_g15Elem hp hf a with ⟨_, _, _, rfl⟩
    rcases exists_g15Elem hp hf b with ⟨_, _, _, rfl⟩
    simp only [Set.mem_ofPred_eq, g15NormalEquiv_apply_g15Elem] at ha1 ha2 hb1 hb2 ⊢
    rcases ha2 with rfl | rfl <;> rcases hb2 with rfl | rfl <;> simp_all
      [g15Elem_mul_zero hp hf, g15Elem_mul_two hp hf, show (2 : ZMod 4) + 2 = 0 by decide]
  inv_mem' := fun {a} ⟨ha1, ha2⟩ ↦ by
    rcases exists_g15Elem hp hf a with ⟨_, _, _, rfl⟩
    simp only [Set.mem_ofPred_eq, g15NormalEquiv_apply_g15Elem] at ha1 ha2 ⊢
    rcases ha2 with rfl | rfl <;> simp_all [g15Elem_inv_zero hp hf, g15Elem_inv_two hp hf]

theorem mem_g15SubgroupN_iff {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (g : IiamsG15 p f) : g ∈ g15SubgroupN p f ↔
      (g15NormalEquiv hp hf g).2 = 0 ∨ (g15NormalEquiv hp hf g).2 = 2 := by
  refine ⟨fun hg ↦ ((Subgroup.closure_le (g15EvenZSubgroup hp hf False)).mpr (fun u hu ↦ by
    rcases hu with rfl | rfl | rfl <;> change _ ∧ _ <;>
      simp [g15Elem_x_one hp hf, g15Elem_y_one hp hf, g15Elem_z_two hp hf]) hg).2, fun hg ↦ ?_⟩
  rcases exists_g15Elem hp hf g with ⟨i, j, _, rfl⟩; simp only [g15NormalEquiv_apply_g15Elem] at hg
  have hx : IiamsG15.x p f ^ i.val ∈ g15SubgroupN p f :=
    (g15SubgroupN p f).pow_mem (Subgroup.subset_closure (by simp)) _
  rcases hg with rfl | rfl
  · rw [show g15Elem p f i j 0 = IiamsG15.x p f ^ i.val * g15Elem p f 0 j 0 by
      simp [g15Elem]]
    exact Subgroup.mul_mem _ hx (g15SubgroupH_le_N p f (g15Elem_mem_H j false))
  · rw [show g15Elem p f i j 2 = IiamsG15.x p f ^ i.val * g15Elem p f 0 j 2 by
      simp [g15Elem, mul_assoc]]
    exact Subgroup.mul_mem _ hx (g15SubgroupH_le_N p f (g15Elem_mem_H j true))

theorem mem_g15SubgroupH_iff {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (g : IiamsG15 p f) : g ∈ g15SubgroupH p f ↔ (g15NormalEquiv hp hf g).1.1 = 0 ∧
      ((g15NormalEquiv hp hf g).2 = 0 ∨ (g15NormalEquiv hp hf g).2 = 2) := by
  refine ⟨fun hg ↦ ?_, fun ⟨hg1, hg2⟩ ↦ ?_⟩
  · have h := (Subgroup.closure_le (g15EvenZSubgroup hp hf True)).mpr (fun u hu ↦ by
      rcases hu with rfl | rfl <;> change _ ∧ _ <;>
        simp [g15Elem_y_one hp hf, g15Elem_z_two hp hf]) hg
    exact ⟨h.1 trivial, h.2⟩
  · rcases exists_g15Elem hp hf g with ⟨_, j, _, rfl⟩
    simp only [g15NormalEquiv_apply_g15Elem] at hg1 hg2; subst hg1
    rcases hg2 with rfl | rfl <;> [exact g15Elem_mem_H j false; exact g15Elem_mem_H j true]

lemma g15Elem_mem_N_iff {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (a b : ZMod p) (w : ZMod 4) : g15Elem p f a b w ∈ g15SubgroupN p f ↔ w = 0 ∨ w = 2 := by
  rw [mem_g15SubgroupN_iff hp hf, g15NormalEquiv_apply_g15Elem]
lemma g15Elem_mem_H_iff {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (a b : ZMod p)
    (w : ZMod 4) : g15Elem p f a b w ∈ g15SubgroupH p f ↔ a = 0 ∧ (w = 0 ∨ w = 2) := by
  rw [mem_g15SubgroupH_iff hp hf, g15NormalEquiv_apply_g15Elem]

theorem g15SubgroupH_card {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) :
    Nat.card (g15SubgroupH p f) = 2 * p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩; have hne : (0 : ZMod 4) ≠ 2 := by decide
  let e : g15SubgroupH p f ≃ ZMod p × Bool :=
    ⟨fun ⟨g, _⟩ ↦ ((g15NormalEquiv hp hf g).1.2, decide ((g15NormalEquiv hp hf g).2 = 2)),
     fun ⟨j, b⟩ ↦ ⟨g15Elem p f 0 j (if b then 2 else 0), g15Elem_mem_H j b⟩,
     fun ⟨g, hg⟩ ↦ by
       have hm := (mem_g15SubgroupH_iff hp hf g).mp hg
       rcases exists_g15Elem hp hf g with ⟨_, j, _, rfl⟩
       simp only [g15NormalEquiv_apply_g15Elem] at hm ⊢
       rcases hm with ⟨rfl, rfl | rfl⟩ <;> ext <;> simp [hne],
     fun ⟨j, b⟩ ↦ by cases b <;> simp [hne]⟩
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_bool,
    mul_comm]

/-- Every DRAD difference set in `IiamsG15 p f` has subgroup `g15SubgroupH p f`
(`main.tex:317-318`). -/
theorem g15_drad_subgroup_eq {p f v k l : ℕ} (hp : p.Prime) (_hp_odd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG15 p f)] [DecidableEq (IiamsG15 p f)]
    {H : Subgroup (IiamsG15 p f)} {D : Finset (IiamsG15 p f)}
    (hD : D.IsDradDifferenceSet v k l H) : H = g15SubgroupH p f := by
  have hle : g15SubgroupH p f ≤ H := by
    rw [g15SubgroupH_def, Subgroup.closure_le]
    have hneq (j : ZMod p) : g15Elem p f 0 j 2 ≠ 1 := fun h ↦ absurd (by
      have hc := congrArg (fun g ↦ (g15NormalEquiv hp hf g).2) h
      rwa [← g15Elem_zero, g15NormalEquiv_apply_g15Elem, g15NormalEquiv_apply_g15Elem] at hc)
      (by decide : (2 : ZMod 4) ≠ 0)
    have hz2_mem := hD.closure_involutions_le (Subgroup.subset_closure (orderOf_eq_prime
      (by rw [← pow_mul, show 2 * 2 = 4 from rfl]; exact IiamsG15.z_pow_four p f)
      (g15Elem_z_two hp hf ▸ hneq 0)))
    have hy_mem : IiamsG15.y p f ∈ H := by
      have hyz2 : IiamsG15.y p f * (IiamsG15.z p f) ^ 2 = g15Elem p f 0 1 2 := by
        rw [g15Elem_y_one hp hf, g15Elem_z_two hp hf, g15Elem_mul_zero hp hf]; simp
      have hm := hD.closure_involutions_le (Subgroup.subset_closure (orderOf_eq_prime (by
        rw [hyz2, sq, g15Elem_mul_two hp hf, add_zero, sub_self,
          show (2 : ZMod 4) + 2 = 0 by decide, g15Elem_zero]) (hyz2 ▸ hneq 1)))
      simpa using H.mul_mem hm (H.inv_mem hz2_mem)
    rintro u (rfl | rfl) <;> [exact hy_mem; exact hz2_mem]
  exact (Subgroup.eq_of_le_of_card_ge hle (by rw [(drad_four_mul_prime_sq_params hp
    (Nat.card_eq_fintype_card.symm.trans (IiamsG15.natCard_eq hp hf)) hD).1,
    g15SubgroupH_card hp hf])).symm

end NormalFormAndSubgroups

section PolynomialSetup

/-- Polynomial ring $R = \mathbb{Z}[\varepsilon_g]_{g \in G_{15}}$ (`main.tex:338`). -/
abbrev g15PolyRing (p f : ℕ) : Type := MvPolynomial (IiamsG15 p f) ℤ
/-- Polynomial indeterminate $\varepsilon_g \in \mathbb{Z}[\varepsilon_g]_{g \in G_{15}}$. -/
noncomputable def g15Eps (p f : ℕ) (g : IiamsG15 p f) : g15PolyRing p f := MvPolynomial.X g
theorem g15Eps_def (p f : ℕ) (g : IiamsG15 p f) : g15Eps p f g = MvPolynomial.X g := by rfl
/-- Ideal $\mathcal{I} \subset \mathbb{Z}[\varepsilon_g]$ (Eq. (4.2), `main.tex:343-350`). -/
noncomputable def g15IdealI (p f : ℕ) : Ideal (g15PolyRing p f) := Ideal.span
  ({(2 : g15PolyRing p f)} ∪ {r | ∃ g : IiamsG15 p f, r = g15Eps p f g ^ 2 - g15Eps p f g} ∪
   {r | ∃ g : IiamsG15 p f, g ∉ g15SubgroupH p f ∧ r = g15Eps p f g + g15Eps p f g⁻¹ - 1} ∪
   {r | ∃ g ∈ g15SubgroupH p f, r = g15Eps p f g})
theorem g15IdealI_def (p f : ℕ) : g15IdealI p f = Ideal.span ({(2 : g15PolyRing p f)} ∪
    {r | ∃ g : IiamsG15 p f, r = g15Eps p f g ^ 2 - g15Eps p f g} ∪
    {r | ∃ g : IiamsG15 p f, g ∉ g15SubgroupH p f ∧ r = g15Eps p f g + g15Eps p f g⁻¹ - 1} ∪
    {r | ∃ g ∈ g15SubgroupH p f, r = g15Eps p f g}) := by rfl
/-- Quotient ring $\mathbb{Z}[\varepsilon_g] / \mathcal{I}$ (`main.tex:386`). -/
abbrev g15QuotRing (p f : ℕ) : Type := g15PolyRing p f ⧸ g15IdealI p f
/-- Quotient map $\mathbb{Z}[\varepsilon_g] \to \mathbb{Z}[\varepsilon_g] / \mathcal{I}$. -/
noncomputable def g15Mk (p f : ℕ) : g15PolyRing p f →+* g15QuotRing p f :=
  Ideal.Quotient.mk (g15IdealI p f)
theorem g15Mk_def (p f : ℕ) : g15Mk p f = Ideal.Quotient.mk (g15IdealI p f) := by rfl
/-- Image $\bar{\varepsilon}_g$ of $\varepsilon_g$ in `g15QuotRing p f`. -/
noncomputable def g15EpsBar (p f : ℕ) (g : IiamsG15 p f) : g15QuotRing p f :=
  g15Mk p f (g15Eps p f g)
theorem g15EpsBar_def (p f : ℕ) (g : IiamsG15 p f) :
    g15EpsBar p f g = g15Mk p f (g15Eps p f g) := by rfl
private lemma g15IdealI_mem {p f : ℕ} {r : g15PolyRing p f} (hr : r ∈ ({(2 : g15PolyRing p f)} ∪
    {r | ∃ g : IiamsG15 p f, r = g15Eps p f g ^ 2 - g15Eps p f g} ∪
    {r | ∃ g : IiamsG15 p f, g ∉ g15SubgroupH p f ∧ r = g15Eps p f g + g15Eps p f g⁻¹ - 1} ∪
    {r | ∃ g ∈ g15SubgroupH p f, r = g15Eps p f g})) : g15Mk p f r = 0 := by
  rw [g15Mk_def, Ideal.Quotient.eq_zero_iff_mem, g15IdealI_def]; exact Ideal.subset_span hr

namespace g15QuotRing
@[simp] theorem two_eq_zero {p f : ℕ} : (2 : g15QuotRing p f) = 0 := by
  simpa [g15Mk_def, map_ofNat] using g15IdealI_mem (p := p) (f := f) (r := 2) (by simp)
@[simp] theorem add_self_eq_zero {p f : ℕ} (a : g15QuotRing p f) : a + a = 0 := by
  rw [← two_mul, two_eq_zero, zero_mul]
@[simp] theorem neg_eq_self {p f : ℕ} (a : g15QuotRing p f) : -a = a :=
  (add_eq_zero_iff_eq_neg.mp (add_self_eq_zero a)).symm
@[simp] theorem sub_eq_add {p f : ℕ} (a b : g15QuotRing p f) : a - b = a + b := by
  rw [_root_.sub_eq_add_neg, neg_eq_self]
theorem natCast_even {p f : ℕ} {n : ℕ} (hn : Even n) : (n : g15QuotRing p f) = 0 := by
  rcases hn with ⟨m, rfl⟩; push_cast; exact add_self_eq_zero _
theorem natCast_odd {p f : ℕ} {n : ℕ} (hn : Odd n) : (n : g15QuotRing p f) = 1 := by
  rcases hn with ⟨m, rfl⟩; push_cast; rw [two_eq_zero, zero_mul, zero_add]
theorem sum_sq_eq_sum {p f : ℕ} {ι : Type*} (s : Finset ι) (φ : ι → g15QuotRing p f) :
    (∑ i ∈ s, φ i) ^ 2 = ∑ i ∈ s, φ i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_sq, ih,
      show 2 * φ a * ∑ i ∈ s, φ i = 0 by rw [two_eq_zero, zero_mul, zero_mul], add_zero]
end g15QuotRing

@[simp] theorem g15EpsBar_sq {p f : ℕ} (g : IiamsG15 p f) :
    g15EpsBar p f g ^ 2 = g15EpsBar p f g := sub_eq_zero.mp <| by
  simpa [g15EpsBar_def] using
    g15IdealI_mem (p := p) (f := f) (r := _ - _) (Or.inl (Or.inl (Or.inr ⟨g, rfl⟩)))
@[simp] theorem g15EpsBar_mul_self {p f : ℕ} (g : IiamsG15 p f) :
    g15EpsBar p f g * g15EpsBar p f g = g15EpsBar p f g := by
  simpa [sq] using g15EpsBar_sq (p := p) (f := f) g
@[simp] theorem g15EpsBar_add_inv_of_notMem {p f : ℕ} {g : IiamsG15 p f}
    (hg : g ∉ g15SubgroupH p f) : g15EpsBar p f g + g15EpsBar p f g⁻¹ = 1 := sub_eq_zero.mp <| by
  simpa [g15EpsBar_def] using
    g15IdealI_mem (p := p) (f := f) (r := _ - 1) (Or.inl (Or.inr ⟨g, hg, rfl⟩))
theorem g15EpsBar_inv_of_notMem {p f : ℕ} {g : IiamsG15 p f} (hg : g ∉ g15SubgroupH p f) :
    g15EpsBar p f g⁻¹ = 1 + g15EpsBar p f g := by
  rw [← zero_add (g15EpsBar p f g⁻¹), ← g15QuotRing.add_self_eq_zero (g15EpsBar p f g),
    add_assoc, g15EpsBar_add_inv_of_notMem hg, add_comm]
@[simp] theorem g15EpsBar_of_mem {p f : ℕ} {g : IiamsG15 p f} (hg : g ∈ g15SubgroupH p f) :
    g15EpsBar p f g = 0 := by
  simpa [g15EpsBar_def] using g15IdealI_mem (p := p) (f := f) (r := _) (Or.inr ⟨g, hg, rfl⟩)

/-- Difference-set polynomial $E_k$ (Eq. (4.4), `main.tex:368`). -/
noncomputable def g15PolyE (p f : ℕ) [Fintype (IiamsG15 p f)] (k : IiamsG15 p f) :
    g15PolyRing p f :=
  (∑ h : IiamsG15 p f, g15Eps p f (k * h) * g15Eps p f h) - ((p ^ 2 - p : ℕ) : g15PolyRing p f)
theorem g15PolyE_def (p f : ℕ) [Fintype (IiamsG15 p f)] (k : IiamsG15 p f) : g15PolyE p f k =
    (∑ h : IiamsG15 p f, g15Eps p f (k * h) * g15Eps p f h) -
      ((p ^ 2 - p : ℕ) : g15PolyRing p f) := by rfl
/-- Ideal $\mathcal{E}$ generated by $\mathcal{I}$ and $\{E_k : k \ne 1\}$ (`main.tex:420`). -/
noncomputable def g15IdealE (p f : ℕ) [Fintype (IiamsG15 p f)] : Ideal (g15PolyRing p f) :=
  g15IdealI p f ⊔ Ideal.span {r | ∃ k : IiamsG15 p f, k ≠ 1 ∧ r = g15PolyE p f k}
theorem g15IdealE_def (p f : ℕ) [Fintype (IiamsG15 p f)] : g15IdealE p f =
    g15IdealI p f ⊔ Ideal.span {r | ∃ k : IiamsG15 p f, k ≠ 1 ∧ r = g15PolyE p f k} := by rfl
theorem g15IdealI_le_idealE (p f : ℕ) [Fintype (IiamsG15 p f)] :
    g15IdealI p f ≤ g15IdealE p f := by rw [g15IdealE_def]; exact le_sup_left
theorem g15PolyE_mem_idealE {p f : ℕ} [Fintype (IiamsG15 p f)] {k : IiamsG15 p f} (hk : k ≠ 1) :
    g15PolyE p f k ∈ g15IdealE p f := by
  rw [g15IdealE_def]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨k, hk, rfl⟩)
theorem g15Mk_polyE (p f : ℕ) [Fintype (IiamsG15 p f)] (k : IiamsG15 p f) :
    g15Mk p f (g15PolyE p f k) = ∑ h : IiamsG15 p f, g15EpsBar p f (k * h) * g15EpsBar p f h := by
  rw [g15PolyE_def, map_sub, map_sum, map_natCast]
  have hev : Even (p ^ 2 - p) := by
    rw [sq, ← Nat.mul_sub_one p p, Nat.even_mul]
    rcases Nat.even_or_odd p with hp | ⟨m, rfl⟩ <;> [exact Or.inl hp; exact Or.inr ⟨m, by omega⟩]
  rw [g15QuotRing.natCast_even hev, g15QuotRing.sub_eq_add, add_zero]
  exact Finset.sum_congr rfl fun h _ ↦ by rw [map_mul, g15EpsBar_def, g15EpsBar_def]

/-- Quotient `g15PolyRing p f ⧸ g15IdealE p f` is nontrivial under a DRAD difference set
(`main.tex:421`). -/
theorem g15_quot_idealE_nontrivial {p f v k l : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG15 p f)] [DecidableEq (IiamsG15 p f)]
    {H : Subgroup (IiamsG15 p f)} {D : Finset (IiamsG15 p f)}
    (hD : D.IsDradDifferenceSet v k l H) : Nontrivial (g15PolyRing p f ⧸ g15IdealE p f) := by
  have hH_eq := g15_drad_subgroup_eq hp hp_odd hf hD
  have hl : l = p ^ 2 - p := (drad_four_mul_prime_sq_params hp
    (Nat.card_eq_fintype_card.symm.trans (IiamsG15.natCard_eq hp hf)) hD).2.2.2.2.2.1
  let evalD : g15PolyRing p f →+* ZMod 2 :=
    (Int.castRingHom (ZMod 2)).comp (MvPolynomial.eval fun g ↦ if g ∈ D then (1 : ℤ) else 0)
  have heval (g : IiamsG15 p f) : evalD (g15Eps p f g) = if g ∈ D then 1 else 0 := by
    simp [evalD, g15Eps_def]
  have hkerE : g15IdealE p f ≤ RingHom.ker evalD := by
    rw [g15IdealE_def, sup_le_iff, g15IdealI_def, Ideal.span_le]; refine ⟨?_, Ideal.span_le.mpr ?_⟩
    · rintro r (((rfl | ⟨g, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker, map_ofNat]; decide
      · simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_pow, heval]; split_ifs <;> simp
      · have hiff := hD.mem_iff_inv_notMem_of_notMem_subgroup (hH_eq ▸ hg)
        simp only [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_add, map_one, heval]
        by_cases hgD : g ∈ D <;> simp [hgD, hiff.mp, not_not.mp, mt hiff.mpr]
      · simp [SetLike.mem_coe, RingHom.mem_ker, heval, hD.notMem_of_mem_subgroup (hH_eq ▸ hg)]
    · rintro r ⟨m, hm1, rfl⟩
      rw [SetLike.mem_coe, RingHom.mem_ker, g15PolyE_def, map_sub, map_sum, map_natCast]
      have hcard_eq : #((univ : Finset (IiamsG15 p f)).filter fun h ↦ m * h ∈ D ∧ h ∈ D) =
          mulDiffCount D D m := by
        rw [mulDiffCount_def]; exact Finset.card_bij (fun h _ ↦ (m * h, h))
          (fun _ hh ↦ mem_filter.mpr ⟨mem_product.mpr (mem_filter.mp hh).2, by group⟩)
          (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2) fun ⟨_, b⟩ hab ↦ by
            rw [mem_filter, mem_product] at hab; have ha := eq_mul_of_mul_inv_eq hab.2
            exact ⟨b, mem_filter.mpr ⟨mem_univ _, ha ▸ hab.1.1, hab.1.2⟩, Prod.ext ha.symm rfl⟩
      have hterm h : evalD (g15Eps p f (m * h) * g15Eps p f h) =
          if m * h ∈ D ∧ h ∈ D then (1 : ZMod 2) else 0 := by
        rw [map_mul, heval, heval]
        by_cases h1 : m * h ∈ D <;> by_cases h2 : h ∈ D <;> simp [h1, h2]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
        nsmul_eq_mul, mul_one, hcard_eq, hD.isMulDifferenceSet.mulDiffCount_eq hm1, hl, sub_self]
  exact ⟨⟨0, 1, fun h01 ↦ absurd (congrArg
    (Ideal.Quotient.lift (g15IdealE p f) evalD fun _ ha ↦ hkerE ha) h01) (by simp)⟩⟩

end PolynomialSetup

section DualAndSigmaY

/-- Coset-sum polynomial $Z_k$ (Eq. (4.5), `main.tex:406-408`). -/
noncomputable def g15Z (p f : ℕ) [Fintype (IiamsG15 p f)] (k : IiamsG15 p f) : g15QuotRing p f :=
  ∑ i ∈ Finset.range p, ∑ h : IiamsG15 p f,
    g15EpsBar p f ((IiamsG15.y p f) ^ i * k * h) * g15EpsBar p f h
theorem g15Z_def (p f : ℕ) [Fintype (IiamsG15 p f)] (k : IiamsG15 p f) : g15Z p f k =
    ∑ i ∈ Finset.range p, ∑ h : IiamsG15 p f,
      g15EpsBar p f ((IiamsG15.y p f) ^ i * k * h) * g15EpsBar p f h := by rfl
theorem g15Z_eq_sum_mk_polyE (p f : ℕ) [Fintype (IiamsG15 p f)] (k : IiamsG15 p f) :
    g15Z p f k = ∑ i ∈ Finset.range p, g15Mk p f (g15PolyE p f ((IiamsG15.y p f) ^ i * k)) := by
  rw [g15Z_def]; exact Finset.sum_congr rfl fun i _ ↦ (g15Mk_polyE p f _).symm
/-- Orbit sum $\Sigma_{\mathcal{Y}}(g) = \sum_{i=0}^{p-1} \bar{\varepsilon}_{y^i g}$
(`main.tex:415-418`). -/
noncomputable def g15SigmaY (p f : ℕ) (g : IiamsG15 p f) : g15QuotRing p f :=
  ∑ i ∈ Finset.range p, g15EpsBar p f ((IiamsG15.y p f) ^ i * g)
theorem g15SigmaY_def (p f : ℕ) (g : IiamsG15 p f) :
    g15SigmaY p f g = ∑ i ∈ Finset.range p, g15EpsBar p f ((IiamsG15.y p f) ^ i * g) := by rfl
/-- Restricted sum $\sum_{i=0}^{p-1} \sum_{h \in S} \bar{\varepsilon}_{y^i k h}
\bar{\varepsilon}_h$. -/
noncomputable def g15CosetSumOn (p f : ℕ) [Fintype (IiamsG15 p f)]
    (S : Set (IiamsG15 p f)) (k : IiamsG15 p f) : g15QuotRing p f := by
  classical exact ∑ i ∈ Finset.range p, ∑ h : IiamsG15 p f,
    if h ∈ S then g15EpsBar p f ((IiamsG15.y p f) ^ i * k * h) * g15EpsBar p f h else 0
theorem g15CosetSumOn_def (p f : ℕ) [Fintype (IiamsG15 p f)]
    (S : Set (IiamsG15 p f)) (k : IiamsG15 p f) : g15CosetSumOn p f S k = by
      classical exact ∑ i ∈ Finset.range p, ∑ h : IiamsG15 p f,
        if h ∈ S then g15EpsBar p f ((IiamsG15.y p f) ^ i * k * h) * g15EpsBar p f h else 0 := by
  rfl

/-- $Z_1$ (`main.tex:431`). -/
noncomputable def g15Z1 (p f : ℕ) [Fintype (IiamsG15 p f)] : g15QuotRing p f :=
  g15CosetSumOn p f {h | h ∉ g15SubgroupN p f} (IiamsG15.x p f)
/-- $Z_2$ (`main.tex:433`). -/
noncomputable def g15Z2 (p f : ℕ) [Fintype (IiamsG15 p f)] : g15QuotRing p f :=
  g15CosetSumOn p f {h | h ∉ g15SubgroupN p f} (IiamsG15.x p f * (IiamsG15.z p f) ^ 2)
/-- $Z_3$ (`main.tex:435`). -/
noncomputable def g15Z3 (p f : ℕ) [Fintype (IiamsG15 p f)] : g15QuotRing p f := g15CosetSumOn p f
  {h | h ∉ g15SubgroupN p f} ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2)
/-- $Z_4$ (`main.tex:437`). -/
noncomputable def g15Z4 (p f : ℕ) [Fintype (IiamsG15 p f)] : g15QuotRing p f :=
  g15CosetSumOn p f {h | h ∈ g15SubgroupN p f ∧ h ∉ g15SubgroupH p f} (IiamsG15.x p f)
/-- $Z_5$ (`main.tex:439`). -/
noncomputable def g15Z5 (p f : ℕ) [Fintype (IiamsG15 p f)] : g15QuotRing p f := g15CosetSumOn p f
  {h | h ∈ g15SubgroupN p f ∧ h ∉ g15SubgroupH p f} (IiamsG15.x p f * (IiamsG15.z p f) ^ 2)
/-- $Z_6$ (`main.tex:440`). -/
noncomputable def g15Z6 (p f : ℕ) [Fintype (IiamsG15 p f)] : g15QuotRing p f := g15CosetSumOn p f
  {h | h ∈ g15SubgroupN p f ∧ h ∉ g15SubgroupH p f}
  ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2)
theorem g15Z1_def (p f : ℕ) [Fintype (IiamsG15 p f)] :
    g15Z1 p f = g15CosetSumOn p f {h | h ∉ g15SubgroupN p f} (IiamsG15.x p f) := by rfl
theorem g15Z2_def (p f : ℕ) [Fintype (IiamsG15 p f)] : g15Z2 p f =
    g15CosetSumOn p f {h | h ∉ g15SubgroupN p f} (IiamsG15.x p f * (IiamsG15.z p f) ^ 2) := by rfl
theorem g15Z3_def (p f : ℕ) [Fintype (IiamsG15 p f)] : g15Z3 p f = g15CosetSumOn p f
    {h | h ∉ g15SubgroupN p f} ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2) := by rfl
theorem g15Z4_def (p f : ℕ) [Fintype (IiamsG15 p f)] : g15Z4 p f =
    g15CosetSumOn p f {h | h ∈ g15SubgroupN p f ∧ h ∉ g15SubgroupH p f} (IiamsG15.x p f) := by rfl
theorem g15Z5_def (p f : ℕ) [Fintype (IiamsG15 p f)] : g15Z5 p f = g15CosetSumOn p f
    {h | h ∈ g15SubgroupN p f ∧ h ∉ g15SubgroupH p f}
    (IiamsG15.x p f * (IiamsG15.z p f) ^ 2) := by rfl
theorem g15Z6_def (p f : ℕ) [Fintype (IiamsG15 p f)] : g15Z6 p f = g15CosetSumOn p f
    {h | h ∈ g15SubgroupN p f ∧ h ∉ g15SubgroupH p f}
    ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2) := by rfl

private lemma g15Z_eq_split (p f : ℕ) [Fintype (IiamsG15 p f)] (k : IiamsG15 p f) :
    g15Z p f k = g15CosetSumOn p f {h | h ∉ g15SubgroupN p f} k +
      g15CosetSumOn p f {h | h ∈ g15SubgroupN p f ∧ h ∉ g15SubgroupH p f} k := by
  rw [g15Z_def, g15CosetSumOn_def, g15CosetSumOn_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun h _ ↦ by
    by_cases hN : h ∈ g15SubgroupN p f <;> by_cases hH : h ∈ g15SubgroupH p f <;> simp [hN, hH]
theorem g15Z_x_eq (p f : ℕ) [Fintype (IiamsG15 p f)] :
    g15Z p f (IiamsG15.x p f) = g15Z1 p f + g15Z4 p f := g15Z_eq_split p f _
theorem g15Z_xz2_eq (p f : ℕ) [Fintype (IiamsG15 p f)] :
    g15Z p f (IiamsG15.x p f * (IiamsG15.z p f) ^ 2) = g15Z2 p f + g15Z5 p f := g15Z_eq_split p f _
theorem g15Z_xp2z2_eq (p f : ℕ) [Fintype (IiamsG15 p f)] : g15Z p f
    ((IiamsG15.x p f) ^ ((p - 1) / 2) * (IiamsG15.z p f) ^ 2) = g15Z3 p f + g15Z6 p f :=
  g15Z_eq_split p f _

lemma g15_sum_zmod_const {p f : ℕ} [NeZero p] (hp_odd : Odd p) (a : g15QuotRing p f) :
    (∑ _ : ZMod p, a) = a := by
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, g15QuotRing.natCast_odd hp_odd,
    one_mul]
lemma g15_sum_range_eq_sum_zmod {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (φ : ZMod p → M) : (∑ i ∈ Finset.range p, φ (i : ZMod p)) = ∑ i : ZMod p, φ i :=
  Finset.sum_bij (fun i _ ↦ (i : ZMod p)) (fun _ _ ↦ mem_univ _)
    (fun _ ha _ hb hab ↦ by have hv := congrArg ZMod.val hab; rwa [ZMod.val_natCast_of_lt
      (mem_range.mp ha), ZMod.val_natCast_of_lt (mem_range.mp hb)] at hv)
    (fun i _ ↦ ⟨i.val, mem_range.mpr (ZMod.val_lt i), ZMod.natCast_zmod_val i⟩) (fun _ _ ↦ rfl)
lemma g15_sum_zmod_bij_affine {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (a a' b : ZMod p) (ha : a' * a = 1) (φ : ZMod p → M) :
    (∑ i : ZMod p, φ (a * i + b)) = ∑ i : ZMod p, φ i :=
  Finset.sum_bij (fun i _ ↦ a * i + b) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ heq ↦ by
      simpa only [← mul_assoc, ha, one_mul] using congrArg (a' * ·) (add_right_cancel heq))
    (fun j _ ↦ ⟨a' * (j - b), mem_univ _, by rw [← mul_assoc, mul_comm a a', ha]; ring⟩)
    (fun _ _ ↦ rfl)
private lemma zmod_neg_f_mul_f {p f : ℕ} (hf : (f ^ 2 + 1) % p = 0) :
    -(f : ZMod p) * (f : ZMod p) = 1 := by
  calc -(f : ZMod p) * (f : ZMod p) = -((f : ZMod p) ^ 2) := by ring
    _ = 1 := by rw [zmod_sq_eq_neg_one hf]; ring
private lemma zmod_f_mul_neg_f {p f : ℕ} (hf : (f ^ 2 + 1) % p = 0) :
    (f : ZMod p) * (-(f : ZMod p)) = 1 := by rw [mul_comm, zmod_neg_f_mul_f hf]

lemma g15_sum_zmod4 {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) [NeZero p]
    [Fintype (IiamsG15 p f)] {M : Type*} [AddCommMonoid M] (F : IiamsG15 p f → M) :
    (∑ h : IiamsG15 p f, F h) = ∑ a : ZMod p, ∑ b : ZMod p,
      (F (g15Elem p f a b 0) + F (g15Elem p f a b 1) +
        F (g15Elem p f a b 2) + F (g15Elem p f a b 3)) := by
  rw [Fintype.sum_equiv (g15NormalEquiv hp hf) F (fun t ↦ F ((g15NormalEquiv hp hf).symm t))
    (fun _ ↦ by simp), Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [show (univ : Finset (ZMod 4)) = {0, 1, 2, 3} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_singleton]; simp; abel
private lemma notMem_H_of_z_odd {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (a b : ZMod p) {w : ZMod 4} (hw : w = 1 ∨ w = 3) : g15Elem p f a b w ∉ g15SubgroupH p f := by
  rw [g15Elem_mem_H_iff hp hf]; rintro ⟨_, h | h⟩ <;> rcases hw with rfl | rfl <;>
    exact absurd h (by decide)
lemma g15CosetSumOn_eq_sum_zmod {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    [NeZero p] [Fintype (IiamsG15 p f)] (S : Set (IiamsG15 p f)) (k : IiamsG15 p f) :
    g15CosetSumOn p f S k = by
      classical exact ∑ i : ZMod p, ∑ h : IiamsG15 p f,
        if h ∈ S then g15EpsBar p f (g15Elem p f 0 i 0 * k * h) * g15EpsBar p f h else 0 := by
  classical
  rw [g15CosetSumOn_def]; simp_rw [g15Elem_y_pow hp hf]
  exact g15_sum_range_eq_sum_zmod fun i ↦ ∑ h : IiamsG15 p f,
    if h ∈ S then g15EpsBar p f (g15Elem p f 0 i 0 * k * h) * g15EpsBar p f h else 0
lemma g15Elem_yk0 {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (i c a b : ZMod p)
    (w : ZMod 4) :
    g15Elem p f 0 i 0 * g15Elem p f c 0 0 * g15Elem p f a b w = g15Elem p f (c + a) (i + b) w := by
  rw [g15Elem_mul_zero hp hf, g15Elem_mul_zero hp hf, zero_add, add_zero]
lemma g15Elem_yk2 {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    (i c a b : ZMod p) (w : ZMod 4) : g15Elem p f 0 i 0 * g15Elem p f c 0 2 * g15Elem p f a b w =
      g15Elem p f (c + a) (i - b) (2 + w) := by
  rw [g15Elem_mul_zero hp hf, g15Elem_mul_two hp hf, zero_add, add_zero]
private lemma sum_zmod_swap3 {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M]
    (F : ZMod p → ZMod p → ZMod p → M) : (∑ i : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, F i a b) =
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ i : ZMod p, F i a b := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
private lemma sum_zmod2_bij {p : ℕ} [NeZero p] {M : Type*} [AddCommMonoid M] (c m m' s : ZMod p)
    (hm : m' * m = 1) (F : ZMod p → ZMod p → M) :
    (∑ a : ZMod p, ∑ b : ZMod p, F (1 * a + c) (m * b + s)) =
      ∑ a : ZMod p, ∑ b : ZMod p, F a b :=
  (g15_sum_zmod_bij_affine 1 1 c (one_mul 1) fun a ↦ ∑ b, F a (m * b + s)).trans
    (Finset.sum_congr rfl fun a _ ↦ g15_sum_zmod_bij_affine m m' s hm (F a))

private lemma g15CosetSumOn_G_sdiff_N_eq {p f : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG15 p f)] (c : ZMod p) (d : Bool) :
    g15CosetSumOn p f {h | h ∉ g15SubgroupN p f} (g15Elem p f c 0 (if d then 2 else 0)) =
      if d then 0 else 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩; let E := g15EpsBar p f
  let P a b := g15Elem p f a b 1; let Y i := g15Elem p f 0 i 0
  let k : IiamsG15 p f := g15Elem p f c 0 (if d then 2 else 0)
  have hEinv : ∀ g ∉ g15SubgroupH p f, E g⁻¹ = 1 + E g := fun _ hg ↦ g15EpsBar_inv_of_notMem hg
  have hbi (i a : ZMod p) : (∑ b : ZMod p, E (Y i * k * g15Elem p f a b 3) *
      E (g15Elem p f a b 3)) = ∑ b : ZMod p, E (Y i * k * (P a b)⁻¹) * E (P a b)⁻¹ := by
    rw [← g15_sum_zmod_bij_affine (-(f : ZMod p)) (f : ZMod p) 0 (zmod_f_mul_neg_f hf)]
    exact Finset.sum_congr rfl fun b _ ↦ by dsimp only [P]; rw [add_zero, g15Elem_inv_one hp hf]
  have hpair (a b : ZMod p) : (∑ i : ZMod p, (E (Y i * k * P a b) * E (P a b) +
      E (Y i * k * (P a b)⁻¹) * E (P a b)⁻¹)) =
      ∑ i : ZMod p, (1 + E (Y i * k * P a b) + E (P a b)) := by
    rw [Finset.sum_add_distrib]
    have hdual : (∑ i : ZMod p, E (Y i * k * (P a b)⁻¹) * E (P a b)⁻¹) =
        ∑ i : ZMod p, E ((Y i * k * P a b)⁻¹) * E (P a b)⁻¹ := by
      cases d
      · rw [← g15_sum_zmod_bij_affine (-(f : ZMod p)) (f : ZMod p) 0 (zmod_f_mul_neg_f hf)]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (· * _) <| congrArg E <| by
          dsimp only [P, Y, k]; simp [g15Elem_inv_one hp hf, g15Elem_yk0 hp hf]; ring_nf
      · rw [← g15_sum_zmod_bij_affine (f : ZMod p) (-(f : ZMod p)) (-2 * (f : ZMod p) * b)
          (zmod_neg_f_mul_f hf)]
        exact Finset.sum_congr rfl fun i _ ↦ congrArg (· * _) <| congrArg E <| by
          dsimp only [P, Y, k]; simp [g15Elem_inv_one hp hf, g15Elem_yk2 hp hf,
            show (2 : ZMod 4) + 3 = 1 by decide, show (2 : ZMod 4) + 1 = 3 by decide,
            g15Elem_inv_three hp hf]; ring_nf
    rw [hdual, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hykhH : Y i * k * P a b ∉ g15SubgroupH p f := by
      cases d <;> simp only [Y, P, k, ↓reduceIte, Bool.false_eq_true]
      · rw [g15Elem_yk0 hp hf]; exact notMem_H_of_z_odd hp hf _ _ (Or.inl rfl)
      · rw [g15Elem_yk2 hp hf]; exact notMem_H_of_z_odd hp hf _ _ (Or.inr (by decide))
    rw [hEinv _ (notMem_H_of_z_odd hp hf a b (Or.inl rfl)), hEinv _ hykhH]
    set u := E (Y i * k * P a b); set v := E (P a b)
    rw [show u * v + (1 + u) * (1 + v) = 1 + u + v + (u * v + u * v) by ring,
      g15QuotRing.add_self_eq_zero, add_zero]
  have hi (i : ZMod p) : (∑ a : ZMod p, ∑ b : ZMod p, (1 + E (Y i * k * P a b) + E (P a b))) =
      if d then 0 else 1 := by
    have hshift : (∑ a : ZMod p, ∑ b : ZMod p, E (Y i * k * P a b)) =
        (if d then 1 else 0) + ∑ a : ZMod p, ∑ b : ZMod p, E (P a b) := by
      cases d
      · simp only [↓reduceIte, Bool.false_eq_true, zero_add]
        rw [← sum_zmod2_bij c 1 1 i (one_mul 1) fun a b ↦ E (P a b)]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ congrArg E ?_
        simp [Y, P, k, g15Elem_yk0 hp hf, add_comm]
      · have hstep a b : E (Y i * k * P a b) =
            1 + E (P (1 * a + c) (-(f : ZMod p) * b + (f : ZMod p) * i)) := by
          simp only [Y, P, k, ↓reduceIte, g15Elem_yk2 hp hf, show (2 : ZMod 4) + 1 = 3 by decide]
          rw [← hEinv _ (notMem_H_of_z_odd hp hf _ _ (Or.inl rfl)), show g15Elem p f (c + a)
              (i - b) 3 = (g15Elem p f (1 * a + c) (-(f : ZMod p) * b + (f : ZMod p) * i) 1)⁻¹ by
            rw [g15Elem_inv_one hp hf]; congr 1; · ring
            rw [show i - b = (-(f : ZMod p) * (f : ZMod p)) * (i - b) by
              rw [zmod_neg_f_mul_f hf, one_mul]]; ring]
        simp_rw [hstep, Finset.sum_add_distrib, g15_sum_zmod_const hp_odd,
          sum_zmod2_bij c _ _ _ (zmod_f_mul_neg_f hf) fun a b ↦ E (P a b)]; simp
    simp_rw [add_assoc, Finset.sum_add_distrib, g15_sum_zmod_const hp_odd, hshift]
    cases d <;> simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
    · rw [g15QuotRing.add_self_eq_zero, add_zero]
    · rw [← add_assoc, ← add_assoc, g15QuotRing.add_self_eq_zero, zero_add,
        g15QuotRing.add_self_eq_zero]
  rw [g15CosetSumOn_eq_sum_zmod hp hf]
  trans ∑ i : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
      (E (Y i * k * P a b) * E (P a b) + E (Y i * k * g15Elem p f a b 3) * E (g15Elem p f a b 3))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [g15_sum_zmod4 hp hf]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    simp [E, P, Y, k, g15Elem_mem_N_iff hp hf, show (1 : ZMod 4) ≠ 0 ∧ (1 : ZMod 4) ≠ 2 ∧
      (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 2 by decide]
  · simp_rw [Finset.sum_add_distrib, hbi, ← Finset.sum_add_distrib]
    rw [sum_zmod_swap3]; simp_rw [hpair]; rw [← sum_zmod_swap3]
    simp_rw [hi, g15_sum_zmod_const hp_odd]

/-- Dual-pairing evaluation over $G \setminus N$ (Lemma 4.2, `main.tex:457`):
$Z_1 = 1$. -/
theorem g15Z1_eq_one {p f : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hf : (f ^ 2 + 1) % p = 0)
    [Fintype (IiamsG15 p f)] : g15Z1 p f = 1 := by
  rw [g15Z1_def, g15Elem_x_one hp hf]; simpa using g15CosetSumOn_G_sdiff_N_eq hp hp_odd hf 1 false
/-- Dual-pairing evaluation over $G \setminus N$ (Lemma 4.2, `main.tex:457`):
$Z_2 = 0$. -/
theorem g15Z2_eq_zero {p f : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hf : (f ^ 2 + 1) % p = 0)
    [Fintype (IiamsG15 p f)] : g15Z2 p f = 0 := by
  rw [g15Z2_def, g15Elem_x_one hp hf, g15Elem_z_two hp hf, g15Elem_mul_zero hp hf]
  simpa using g15CosetSumOn_G_sdiff_N_eq hp hp_odd hf 1 true
/-- Dual-pairing evaluation over $G \setminus N$ (Lemma 4.2, `main.tex:457`):
$Z_3 = 0$. -/
theorem g15Z3_eq_zero {p f : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hf : (f ^ 2 + 1) % p = 0)
    [Fintype (IiamsG15 p f)] : g15Z3 p f = 0 := by
  rw [g15Z3_def, g15Elem_x_pow hp hf, g15Elem_z_two hp hf, g15Elem_mul_zero hp hf]
  simpa using g15CosetSumOn_G_sdiff_N_eq hp hp_odd hf ((p - 1) / 2 : ℕ) true

lemma g15SigmaY_eq_sum_zmod {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) [NeZero p]
    (g : IiamsG15 p f) : g15SigmaY p f g = ∑ i : ZMod p, g15EpsBar p f (g15Elem p f 0 i 0 * g) := by
  rw [g15SigmaY_def]; simp_rw [g15Elem_y_pow hp hf]
  exact g15_sum_range_eq_sum_zmod fun i ↦ g15EpsBar p f (g15Elem p f 0 i 0 * g)
theorem g15SigmaY_mul_y_pow {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0) (b : ZMod p)
    (g : IiamsG15 p f) : g15SigmaY p f (g15Elem p f 0 b 0 * g) = g15SigmaY p f g := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [g15SigmaY_eq_sum_zmod hp hf, g15SigmaY_eq_sum_zmod hp hf,
    ← g15_sum_zmod_bij_affine (1 : ZMod p) 1 (-b) (one_mul 1)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, g15Elem_mul_zero hp hf]; simp

private lemma g15SigmaY_eq_sum_right {p f : ℕ} (hp : p.Prime) (hf : (f ^ 2 + 1) % p = 0)
    [NeZero p] (g : IiamsG15 p f) :
    g15SigmaY p f g = ∑ i : ZMod p, g15EpsBar p f (g * g15Elem p f 0 i 0) := by
  rw [g15SigmaY_eq_sum_zmod hp hf]; rcases exists_g15Elem hp hf g with ⟨a, b, w, rfl⟩
  have hrw {c c' : ZMod p} (hc : c' * c = 1) (F : ZMod p → g15QuotRing p f) :
      (∑ i : ZMod p, F i) = ∑ i : ZMod p, F (c * i) :=
    (g15_sum_zmod_bij_affine c c' 0 hc F).symm.trans (Finset.sum_congr rfl fun i _ ↦ by simp)
  rcases (by fin_cases w <;> tauto : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
  · exact Finset.sum_congr rfl fun i _ ↦ by
      rw [g15Elem_mul_zero hp hf, g15Elem_mul_zero hp hf, zero_add, add_zero, add_comm i b]
  · rw [hrw (zmod_f_mul_neg_f hf)]; exact Finset.sum_congr rfl fun i _ ↦ congrArg _
      (by simp [g15Elem_mul_zero hp hf, g15Elem_mul_one hp hf]; ring_nf)
  · rw [hrw (by ring : (-1 : ZMod p) * -1 = 1)]; exact Finset.sum_congr rfl fun i _ ↦ congrArg _
      (by simp [g15Elem_mul_zero hp hf, g15Elem_mul_two hp hf]; ring_nf)
  · rw [hrw (zmod_neg_f_mul_f hf)]; exact Finset.sum_congr rfl fun i _ ↦ congrArg _
      (by simp [g15Elem_mul_zero hp hf, g15Elem_mul_three hp hf]; ring_nf)

/-- Orbit-sum inversion relation for $g \in G \setminus H$ (Lemma 4.3(i), `main.tex:547`):
$\Sigma_{\mathcal{Y}}(g) + \Sigma_{\mathcal{Y}}(g^{-1}) = 1 \pmod{\mathcal{I}}$. -/
theorem g15SigmaY_add_inv_of_notMem {p f : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) {g : IiamsG15 p f} (hg : g ∉ g15SubgroupH p f) :
    g15SigmaY p f g + g15SigmaY p f g⁻¹ = 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [g15SigmaY_eq_sum_zmod hp hf g, g15SigmaY_eq_sum_right hp hf g⁻¹]
  have hinv_sum : (∑ i : ZMod p, g15EpsBar p f (g⁻¹ * g15Elem p f 0 i 0)) =
      ∑ i : ZMod p, g15EpsBar p f ((g15Elem p f 0 i 0 * g)⁻¹) := by
    rw [← g15_sum_zmod_bij_affine (-1 : ZMod p) (-1) 0 (by ring)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show g15Elem p f 0 (-1 * i + 0) 0 = (g15Elem p f 0 i 0)⁻¹ by
        rw [g15Elem_inv_zero hp hf, neg_zero]; simp, ← mul_inv_rev]
  have hterm i : g15EpsBar p f (g15Elem p f 0 i 0 * g) +
      g15EpsBar p f ((g15Elem p f 0 i 0 * g)⁻¹) = 1 := g15EpsBar_add_inv_of_notMem fun hm ↦ hg <| by
    have hy := (g15Elem_mem_H_iff hp hf 0 i 0).mpr ⟨rfl, Or.inl rfl⟩
    simpa using (g15SubgroupH p f).mul_mem ((g15SubgroupH p f).inv_mem hy) hm
  rw [hinv_sum, ← Finset.sum_add_distrib]; simp_rw [hterm, g15_sum_zmod_const hp_odd]
theorem g15SigmaY_inv_of_notMem {p f : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) {g : IiamsG15 p f} (hg : g ∉ g15SubgroupH p f) :
    g15SigmaY p f g⁻¹ = 1 + g15SigmaY p f g := by
  rw [← zero_add (g15SigmaY p f g⁻¹), ← g15QuotRing.add_self_eq_zero (g15SigmaY p f g),
    add_assoc, g15SigmaY_add_inv_of_notMem hp hp_odd hf hg, add_comm]
/-- Vanishing of the orbit sum on $H$ (Lemma 4.3(ii), `main.tex:549`): for $h \in H$,
$\Sigma_{\mathcal{Y}}(h) = 0 \pmod{\mathcal{I}}$. -/
theorem g15SigmaY_of_mem {p f : ℕ} {h : IiamsG15 p f} (hh : h ∈ g15SubgroupH p f) :
    g15SigmaY p f h = 0 :=
  g15SigmaY_def p f h ▸ Finset.sum_eq_zero fun i _ ↦ g15EpsBar_of_mem
    ((g15SubgroupH p f).mul_mem ((g15SubgroupH p f).pow_mem (Subgroup.subset_closure (by simp)) i)
      hh)
theorem g15SigmaY_sq {p f : ℕ} (g : IiamsG15 p f) : g15SigmaY p f g ^ 2 = g15SigmaY p f g := by
  rw [g15SigmaY_def, g15QuotRing.sum_sq_eq_sum]; exact Finset.sum_congr rfl fun i _ ↦ g15EpsBar_sq _
/-- Orbit-sum product vanishing (Lemma 4.3(iii), `main.tex:551`): for all $g \in G$,
$\Sigma_{\mathcal{Y}}(g) \cdot \Sigma_{\mathcal{Y}}(g^{-1}) = 0 \pmod{\mathcal{I}}$. -/
theorem g15SigmaY_mul_inv {p f : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) (g : IiamsG15 p f) :
    g15SigmaY p f g * g15SigmaY p f g⁻¹ = 0 := by
  by_cases hg : g ∈ g15SubgroupH p f
  · rw [g15SigmaY_of_mem hg, zero_mul]
  · rw [g15SigmaY_inv_of_notMem hp hp_odd hf hg, mul_add, mul_one, ← sq, g15SigmaY_sq,
      g15QuotRing.add_self_eq_zero]

end DualAndSigmaY

end Papers.arxiv_2103_09892
