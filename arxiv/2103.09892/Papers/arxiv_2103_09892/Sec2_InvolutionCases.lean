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

import Papers.arxiv_2103_09892.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Section 2: Elimination of the Involution Cases $G_4$, $G_{13}$, and $G_{16}$

This module formalizes the involution-subgroup eliminations in Section 2 (`main.tex:157-185`) of
Stephen P. Humphries and Nathan L. Nicholson, *Difference sets disjoint from a subgroup II: groups
of order $4p^2$* (`arXiv:2103.09892`), proving under standard Lean axioms that none of the
groups $G_4(p, f)$, $G_{13}(p)$, or $G_{16}(p, f)$ admits a DRAD difference set for an odd prime
$p$:

1. **Case $G_4$ (`main.tex:159-168`)**: from $z^{-1} x z = x^f$ and $f^2 \equiv -1 \pmod{p^2}$,
   $x^{z^2} = x^{-1}$, hence $(z^2)^{x^k} = x^{-2k} z^2$ and every $x^k z^2$ (and $x^{-2k} z^2$)
   has order $2$. These involutions generate $\langle x, z^2 \rangle$ of order $2p^2$ and index
   $2$, contradicting $|H| = 2p$ and involution containment (Theorem 1.1(iii)).
2. **Case $G_{13}$ (`main.tex:171-177`)**: from $x^z = y^{-1}$ and $y^z = x$, one obtains
   $x^{z^2} = x^{-1}$ and $y^{z^2} = y^{-1}$, so $z^2 x^a y^b$ has order $2$ for all $a, b$. These
   involutions generate $\langle x, y, z^2 \rangle$ of order $2p^2$ and index $2$, contradicting
   $|H| = 2p$.
3. **Case $G_{16}$ (`main.tex:180-184`)**: from $x^z = x^f$, $y^z = y^f$, and
   $f^2 \equiv -1 \pmod p$, one again obtains $x^{z^2} = x^{-1}$ and $y^{z^2} = y^{-1}$, so
   $z^2 x^a y^b$ has order $2$ and the involution closure $\langle x, y, z^2 \rangle$ has order
   $2p^2$ and index $2$, ruling out DRAD difference sets.

## Main declarations

- `Papers.arxiv_2103_09892.iiamsG4_conj_x_z_sq`
- `Papers.arxiv_2103_09892.iiamsG4_conj_z_sq_x_pow`
- `Papers.arxiv_2103_09892.iiamsG4_orderOf_pow_mul_z_sq`
- `Papers.arxiv_2103_09892.iiamsG4_natCard_closure_orderOf_two`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_iiamsG4`
- `Papers.arxiv_2103_09892.not_isDradGroup_iiamsG4`
- `Papers.arxiv_2103_09892.iiamsG13_conj_x_z_sq`
- `Papers.arxiv_2103_09892.iiamsG13_conj_y_z_sq`
- `Papers.arxiv_2103_09892.iiamsG13_z_sq_mul_pow_sq`
- `Papers.arxiv_2103_09892.iiamsG13_orderOf_z_sq_mul_pow`
- `Papers.arxiv_2103_09892.iiamsG13_natCard_closure_orderOf_two`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_iiamsG13`
- `Papers.arxiv_2103_09892.not_isDradGroup_iiamsG13`
- `Papers.arxiv_2103_09892.iiamsG16_conj_x_z_sq`
- `Papers.arxiv_2103_09892.iiamsG16_conj_y_z_sq`
- `Papers.arxiv_2103_09892.iiamsG16_z_sq_mul_pow_sq`
- `Papers.arxiv_2103_09892.iiamsG16_orderOf_z_sq_mul_pow`
- `Papers.arxiv_2103_09892.iiamsG16_natCard_closure_orderOf_two`
- `Papers.arxiv_2103_09892.not_isDradDifferenceSet_iiamsG16`
- `Papers.arxiv_2103_09892.not_isDradGroup_iiamsG16`

## Source correspondence

- `main.tex` (`arXiv:2103.09892`):
  - `main.tex:159-168`: Case $G_4$ declarations.
  - `main.tex:171-177`: Case $G_{13}$ declarations.
  - `main.tex:180-184`: Case $G_{16}$ declarations.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_09892

open PresentedGroup PaperLib.Combinatorics.MenonDifferenceSet PaperLib.GroupTheory

section Helpers

private lemma closure_orderOf_eq_two_eq_closure_sq_eq_one (G : Type*) [Group G] :
    Subgroup.closure {g : G | orderOf g = 2} = Subgroup.closure {g : G | g ^ 2 = 1} := by
  refine le_antisymm (Subgroup.closure_mono fun g hg ↦ ?_) ((Subgroup.closure_le _).mpr ?_)
  · exact hg ▸ pow_orderOf_eq_one g
  · intro g hg
    rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hg) with h1 | h2
    · rw [orderOf_eq_one_iff.mp h1]
      exact Subgroup.one_mem _
    · exact Subgroup.subset_closure h2

private lemma pow_sq_add_one_eq_one {G : Type*} [Group G] {g : G} {n f : ℕ}
    (hg : g ^ n = 1) (hf : (f ^ 2 + 1) % n = 0) : g ^ (f ^ 2) = g⁻¹ := by
  obtain ⟨m, hm⟩ := Nat.dvd_of_mod_eq_zero hf
  have h1 : g ^ (f ^ 2) * g = 1 := by
    rw [← pow_succ, hm, pow_mul, hg, one_pow]
  exact mul_eq_one_iff_eq_inv.mp h1

private lemma conj_pow_eq {G : Type*} [Group G] (u g : G) (n : ℕ) :
    u⁻¹ * g ^ n * u = (u⁻¹ * g * u) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    calc
      u⁻¹ * g ^ (m + 1) * u = (u⁻¹ * g ^ m * u) * (u⁻¹ * g * u) := by
          rw [pow_succ]; group
      _ = (u⁻¹ * g * u) ^ (m + 1) := by rw [ih, pow_succ]

private lemma sq_conj_pow_eq_inv_of_conj_pow_sq {G : Type*} [Group G] {x z : G} {n f : ℕ}
    (hx : x ^ n = 1) (hf : (f ^ 2 + 1) % n = 0) (hconj : z⁻¹ * x * z = x ^ f) :
    (z ^ 2)⁻¹ * x * z ^ 2 = x⁻¹ := by
  calc
    (z ^ 2)⁻¹ * x * z ^ 2 = z⁻¹ * (z⁻¹ * x * z) * z := by
        rw [sq, mul_inv_rev]; group
    _ = z⁻¹ * x ^ f * z := by rw [hconj]
    _ = (z⁻¹ * x * z) ^ f := conj_pow_eq z x f
    _ = (x ^ f) ^ f := by rw [hconj]
    _ = x ^ (f ^ 2) := by rw [← pow_mul, sq]
    _ = x⁻¹ := pow_sq_add_one_eq_one hx hf

private lemma orderOf_eq_two_of_sq_eq_one_of_ne_one {G : Type*} [Group G] {g : G}
    (hsq : g ^ 2 = 1) (hne : g ≠ 1) : orderOf g = 2 := by
  rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hsq) with h1 | h2
  · exact absurd (orderOf_eq_one_iff.mp h1) hne
  · exact h2

private lemma conj_by_involution_pow {G : Type*} [Group G] {u g : G} (hu2 : u ^ 2 = 1)
    (hcg : u⁻¹ * g * u = g⁻¹) (a : ℕ) : u * g ^ a * u = (g ^ a)⁻¹ := by
  have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_left (by rw [← sq, hu2])
  calc
    u * g ^ a * u = u⁻¹ * g ^ a * u := by rw [hu_inv]
    _ = (u⁻¹ * g * u) ^ a := conj_pow_eq u g a
    _ = (g⁻¹) ^ a := by rw [hcg]
    _ = (g ^ a)⁻¹ := inv_pow g a

private lemma mul_z_sq_sq_eq_one {G : Type*} [Group G] {x y z : G}
    (hz4 : z ^ 4 = 1) (hcomm : x * y = y * x)
    (hcx : (z ^ 2)⁻¹ * x * z ^ 2 = x⁻¹) (hcy : (z ^ 2)⁻¹ * y * z ^ 2 = y⁻¹) (a b : ℕ) :
    (z ^ 2 * x ^ a * y ^ b) ^ 2 = 1 := by
  have hz2_sq : (z ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hz4
  have hczxa := conj_by_involution_pow hz2_sq hcx a
  have hczyb := conj_by_involution_pow hz2_sq hcy b
  have hcomm_ab : x ^ a * y ^ b = y ^ b * x ^ a := (Commute.pow_pow hcomm a b).eq
  calc
    (z ^ 2 * x ^ a * y ^ b) ^ 2
      = z ^ 2 * x ^ a * 1 * y ^ b * z ^ 2 * (x ^ a * y ^ b) := by
          rw [sq]; simp only [mul_assoc, one_mul]
    _ = z ^ 2 * x ^ a * (z ^ 2 * z ^ 2) * y ^ b * z ^ 2 * (x ^ a * y ^ b) := by
          rw [← sq, hz2_sq]
    _ = (z ^ 2 * x ^ a * z ^ 2) * (z ^ 2 * y ^ b * z ^ 2) * (x ^ a * y ^ b) := by
          simp only [mul_assoc]
    _ = (x ^ a)⁻¹ * (y ^ b)⁻¹ * (x ^ a * y ^ b) := by rw [hczxa, hczyb]
    _ = (x ^ a)⁻¹ * (y ^ b)⁻¹ * (y ^ b * x ^ a) := by rw [hcomm_ab]
    _ = 1 := by group

private lemma zmodFour_ofAdd_two_ne_one :
    (Multiplicative.ofAdd (2 : ZMod 4)) ≠ 1 := by
  intro h
  have h2 : (2 : ZMod 4) = 0 := Multiplicative.ofAdd.injective h
  exact absurd h2 (by decide)

private lemma zmodFour_sq_eq_one_cases (r : ZMod 4)
    (hr : (Multiplicative.ofAdd r) ^ 2 = 1) : r = 0 ∨ r = 2 := by
  have hr2 : r + r = 0 := by
    apply Multiplicative.ofAdd.injective
    simpa [sq, ofAdd_add] using hr
  fin_cases r
  · exact Or.inl rfl
  · exact absurd hr2 (by decide)
  · exact Or.inr rfl
  · exact absurd hr2 (by decide)

private lemma not_isDradDifferenceSet_of_natCard_closure_orderOf_two {G : Type*} [Group G]
    [Fintype G] [DecidableEq G] {p v k l : ℕ} (hp : p.Prime)
    (hcard : Fintype.card G = 4 * p ^ 2)
    (hinv : Nat.card (Subgroup.closure {g : G | orderOf g = 2}) = 2 * p ^ 2)
    {H : Subgroup G} {D : Finset G} : ¬ D.IsDradDifferenceSet v k l H := by
  intro hD
  have hparams := drad_four_mul_prime_sq_params hp hcard hD
  have hH : Nat.card H = 2 * p := hparams.1
  have hle : Subgroup.closure {g : G | orderOf g = 2} ≤ H := drad_closure_involutions_le hD
  have hcard_le : Nat.card (Subgroup.closure {g : G | orderOf g = 2}) ≤ Nat.card H :=
    Subgroup.card_le_of_le hle
  rw [hinv, hH] at hcard_le
  have hp2 : 2 ≤ p := hp.two_le
  nlinarith

private lemma index_eq_two_of_natCard_eq {G : Type*} [Group G] {p : ℕ}
    (hp : p.Prime) (hG : Nat.card G = 4 * p ^ 2) {K : Subgroup G}
    (hK : Nat.card K = 2 * p ^ 2) : K.index = 2 := by
  have hmul := Subgroup.card_mul_index K
  rw [hK, hG] at hmul
  have hp_pos : 0 < p := hp.pos
  have hp2 : 0 < 2 * p ^ 2 := by positivity
  nlinarith

private lemma semidirect_right_toAdd_eq_zero_or_two {G N : Type*} [Group G] [Group N]
    {φ : Multiplicative (ZMod 4) →* MulAut N}
    (e : G ≃* N ⋊[φ] Multiplicative (ZMod 4)) {g : G} (hg : g ^ 2 = 1) :
    Multiplicative.toAdd (e g).right = 0 ∨ Multiplicative.toAdd (e g).right = 2 := by
  have hsq : (SemidirectProduct.rightHom (e g)) ^ 2 = 1 := by
    have h := congrArg (fun u ↦ SemidirectProduct.rightHom (e u)) hg
    simpa only [map_pow, map_one] using h
  exact zmodFour_sq_eq_one_cases _ (by
    simpa only [SemidirectProduct.rightHom_eq_right, ofAdd_toAdd] using hsq)

private lemma closure_orderOf_two_threeGen_eq {G : Type*} [Group G] {p : ℕ}
    (α : (ZMod p × ZMod p) ≃+ (ZMod p × ZMod p)) (hα : ∀ v, α (α (α (α v))) = v)
    (e : G ≃* SemidirectThreeGen p α hα) {x y z : G} (hz4 : z ^ 4 = 1)
    (hsymm : ∀ s : SemidirectThreeGen p α hα,
      e.symm s = x ^ (Multiplicative.toAdd s.left).1.val *
        y ^ (Multiplicative.toAdd s.left).2.val * z ^ (Multiplicative.toAdd s.right).val)
    (hz2 : orderOf (z ^ 2) = 2) (hz2x : orderOf (z ^ 2 * x) = 2)
    (hz2y : orderOf (z ^ 2 * y) = 2) :
    Subgroup.closure {g : G | orderOf g = 2} = Subgroup.closure {x, y, z ^ 2} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rw [closure_orderOf_eq_two_eq_closure_sq_eq_one, Subgroup.closure_le]
    intro g hg
    have hr := semidirect_right_toAdd_eq_zero_or_two e hg
    have hg_eq : g = x ^ (Multiplicative.toAdd (e g).left).1.val *
        y ^ (Multiplicative.toAdd (e g).left).2.val *
        z ^ (Multiplicative.toAdd (e g).right).val := by
      simpa only [hsymm] using (e.symm_apply_apply g).symm
    rw [hg_eq]
    refine mul_mem (mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _)
      (pow_mem (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) _)) ?_
    rcases hr with h0 | h2
    · rw [h0, ZMod.val_zero, pow_zero]
      exact Subgroup.one_mem _
    · rw [h2, show (2 : ZMod 4).val = 2 from rfl]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_singleton _)))
  · intro g hg
    have hz2_mem : z ^ 2 ∈ Subgroup.closure {g : G | orderOf g = 2} :=
      Subgroup.subset_closure hz2
    have hz2x_mem : z ^ 2 * x ∈ Subgroup.closure {g : G | orderOf g = 2} :=
      Subgroup.subset_closure hz2x
    have hz2y_mem : z ^ 2 * y ∈ Subgroup.closure {g : G | orderOf g = 2} :=
      Subgroup.subset_closure hz2y
    rcases hg with rfl | hgy | hgz
    · have hx_eq : g = z ^ 2 * (z ^ 2 * g) := by
        rw [← mul_assoc, ← sq, ← pow_mul, hz4, one_mul]
      rw [hx_eq]
      exact mul_mem hz2_mem hz2x_mem
    · rw [hgy]
      have hy_eq : y = z ^ 2 * (z ^ 2 * y) := by
        rw [← mul_assoc, ← sq, ← pow_mul, hz4, one_mul]
      rw [hy_eq]
      exact mul_mem hz2_mem hz2y_mem
    · rw [hgz]
      exact hz2_mem

end Helpers

/-! ### 1. Case $G_4$ (`main.tex:159-168`) -/

section CaseG4

/-- In `IiamsG4 p f`, when $(f^2 + 1) \bmod p^2 = 0$, conjugation by $z^2$ inverts $x$
(`main.tex:163`). -/
theorem iiamsG4_conj_x_z_sq {p f : ℕ} (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    (IiamsG4.z p f ^ 2)⁻¹ * IiamsG4.x p f * IiamsG4.z p f ^ 2 = (IiamsG4.x p f)⁻¹ :=
  sq_conj_pow_eq_inv_of_conj_pow_sq (IiamsG4.x_pow_sq p f) hf (IiamsG4.z_inv_mul_x_mul_z p f)

/-- Conjugation identity $(z^2)^{x^k} = x^{-2k} z^2$ in `IiamsG4 p f` (`main.tex:163-164`). -/
theorem iiamsG4_conj_z_sq_x_pow {p f : ℕ} (hf : (f ^ 2 + 1) % (p ^ 2) = 0) (k : ℕ) :
    (IiamsG4.x p f ^ k)⁻¹ * IiamsG4.z p f ^ 2 * IiamsG4.x p f ^ k =
      IiamsG4.x p f ^ (-(2 * (k : ℤ))) * IiamsG4.z p f ^ 2 := by
  have hz4 : IiamsG4.z p f ^ 4 = 1 := IiamsG4.z_pow_four p f
  have hz2_sq : (IiamsG4.z p f ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hz4
  have hz2_inv : (IiamsG4.z p f ^ 2)⁻¹ = IiamsG4.z p f ^ 2 :=
    inv_eq_of_mul_eq_one_left (by rw [← sq, hz2_sq])
  have hczx : IiamsG4.z p f ^ 2 * IiamsG4.x p f = (IiamsG4.x p f)⁻¹ * IiamsG4.z p f ^ 2 := by
    have h := iiamsG4_conj_x_z_sq hf
    rw [hz2_inv] at h
    calc
      IiamsG4.z p f ^ 2 * IiamsG4.x p f
        = (IiamsG4.z p f ^ 2 * IiamsG4.x p f * IiamsG4.z p f ^ 2) * IiamsG4.z p f ^ 2 := by
            rw [mul_assoc, mul_assoc, ← sq, hz2_sq, mul_one]
      _ = (IiamsG4.x p f)⁻¹ * IiamsG4.z p f ^ 2 := by rw [h]
  induction k with
  | zero => simp
  | succ m ih =>
    calc
      (IiamsG4.x p f ^ (m + 1))⁻¹ * IiamsG4.z p f ^ 2 * IiamsG4.x p f ^ (m + 1)
        = (IiamsG4.x p f)⁻¹ * ((IiamsG4.x p f ^ m)⁻¹ * IiamsG4.z p f ^ 2 *
            IiamsG4.x p f ^ m) * IiamsG4.x p f := by
            rw [pow_succ (IiamsG4.x p f) m, mul_inv_rev]
            group
      _ = (IiamsG4.x p f)⁻¹ * (IiamsG4.x p f ^ (-(2 * (m : ℤ))) * IiamsG4.z p f ^ 2) *
            IiamsG4.x p f := by rw [ih]
      _ = (IiamsG4.x p f)⁻¹ * IiamsG4.x p f ^ (-(2 * (m : ℤ))) *
            (IiamsG4.z p f ^ 2 * IiamsG4.x p f) := by group
      _ = (IiamsG4.x p f)⁻¹ * IiamsG4.x p f ^ (-(2 * (m : ℤ))) *
            ((IiamsG4.x p f)⁻¹ * IiamsG4.z p f ^ 2) := by rw [hczx]
      _ = (IiamsG4.x p f ^ (-1 : ℤ) * IiamsG4.x p f ^ (-(2 * (m : ℤ))) *
            IiamsG4.x p f ^ (-1 : ℤ)) * IiamsG4.z p f ^ 2 := by
            simp only [zpow_neg_one]; group
      _ = IiamsG4.x p f ^ (-(2 * ((m + 1 : ℕ) : ℤ))) * IiamsG4.z p f ^ 2 := by
            rw [← zpow_add, ← zpow_add]
            push_cast
            rw [show (-1 : ℤ) + -(2 * (m : ℤ)) + -1 = -(2 * ((m : ℤ) + 1)) by omega]

/-- Every element `x^k * z^2` in `IiamsG4 p f` has order `2` (`main.tex:166`). -/
theorem iiamsG4_orderOf_pow_mul_z_sq {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) (k : ℕ) :
    orderOf (IiamsG4.x p f ^ k * IiamsG4.z p f ^ 2) = 2 := by
  have hz2_sq : (IiamsG4.z p f ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]; exact IiamsG4.z_pow_four p f
  have hconj := conj_by_involution_pow hz2_sq (iiamsG4_conj_x_z_sq hf) k
  have hsq : (IiamsG4.x p f ^ k * IiamsG4.z p f ^ 2) ^ 2 = 1 := by
    calc
      (IiamsG4.x p f ^ k * IiamsG4.z p f ^ 2) ^ 2
        = IiamsG4.x p f ^ k * (IiamsG4.z p f ^ 2 * IiamsG4.x p f ^ k * IiamsG4.z p f ^ 2) := by
            rw [sq]; group
      _ = IiamsG4.x p f ^ k * (IiamsG4.x p f ^ k)⁻¹ := by rw [hconj]
      _ = 1 := mul_inv_cancel _
  refine orderOf_eq_two_of_sq_eq_one_of_ne_one hsq fun h1 ↦ zmodFour_ofAdd_two_ne_one ?_
  have hr := congrArg (fun g ↦ SemidirectProduct.rightHom (iiamsG4MulEquiv hp hf g)) h1
  simp only [map_mul, map_pow, iiamsG4MulEquiv_apply_x, iiamsG4MulEquiv_apply_z, map_one,
    SemidirectProduct.rightHom_inl, SemidirectProduct.rightHom_inr, one_pow, one_mul,
    ← ofAdd_nsmul, nsmul_one, Nat.cast_ofNat] at hr
  exact hr

/-- Every conjugate `(z^2)^{x^k} = x^{-2k} z^2` in `IiamsG4 p f` has order `2`
(`main.tex:166`). -/
theorem iiamsG4_orderOf_zpow_mul_z_sq {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) (k : ℕ) :
    orderOf (IiamsG4.x p f ^ (-(2 * (k : ℤ))) * IiamsG4.z p f ^ 2) = 2 := by
  rw [← iiamsG4_conj_z_sq_x_pow hf k]
  have hsq : ((IiamsG4.x p f ^ k)⁻¹ * IiamsG4.z p f ^ 2 * IiamsG4.x p f ^ k) ^ 2 = 1 := by
    calc
      ((IiamsG4.x p f ^ k)⁻¹ * IiamsG4.z p f ^ 2 * IiamsG4.x p f ^ k) ^ 2
        = (IiamsG4.x p f ^ k)⁻¹ * (IiamsG4.z p f ^ 2 *
            (IiamsG4.x p f ^ k * (IiamsG4.x p f ^ k)⁻¹) * IiamsG4.z p f ^ 2) *
            IiamsG4.x p f ^ k := by
            rw [sq]; simp only [mul_assoc]
      _ = (IiamsG4.x p f ^ k)⁻¹ * (IiamsG4.z p f ^ 2 * IiamsG4.z p f ^ 2) *
            IiamsG4.x p f ^ k := by
            rw [mul_inv_cancel, mul_one]
      _ = 1 := by rw [← sq, ← pow_mul, IiamsG4.z_pow_four, mul_one, inv_mul_cancel]
  refine orderOf_eq_two_of_sq_eq_one_of_ne_one hsq fun h1 ↦ zmodFour_ofAdd_two_ne_one ?_
  have hz2 : IiamsG4.z p f ^ 2 = 1 := by
    have h2 : IiamsG4.x p f ^ k = IiamsG4.z p f ^ 2 * IiamsG4.x p f ^ k :=
      inv_mul_eq_one.mp (by simpa only [mul_assoc] using h1)
    exact (mul_right_cancel (by simpa only [one_mul] using h2)).symm
  have hr := congrArg (fun g ↦ SemidirectProduct.rightHom (iiamsG4MulEquiv hp hf g)) hz2
  simp only [map_pow, iiamsG4MulEquiv_apply_z, map_one, SemidirectProduct.rightHom_inr,
    ← ofAdd_nsmul, nsmul_one, Nat.cast_ofNat] at hr
  exact hr

/-- In `IiamsG4 p f`, the subgroup generated by all elements of order `2` is
$\langle x, z^2 \rangle$ (`main.tex:166-167`). -/
theorem iiamsG4_closure_orderOf_two_eq {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    Subgroup.closure {g : IiamsG4 p f | orderOf g = 2} =
      Subgroup.closure {IiamsG4.x p f, IiamsG4.z p f ^ 2} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rw [closure_orderOf_eq_two_eq_closure_sq_eq_one, Subgroup.closure_le]
    intro g hg
    let e := iiamsG4MulEquiv hp hf
    have hr := semidirect_right_toAdd_eq_zero_or_two e hg
    have hg_eq : g = IiamsG4.x p f ^ (Multiplicative.toAdd (e g).left).val *
        IiamsG4.z p f ^ (Multiplicative.toAdd (e g).right).val := by
      simpa only [e, iiamsG4MulEquiv_symm_apply] using (e.symm_apply_apply g).symm
    rw [hg_eq]
    refine mul_mem (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _) ?_
    rcases hr with h0 | h2
    · rw [h0, ZMod.val_zero, pow_zero]
      exact Subgroup.one_mem _
    · rw [h2, show (2 : ZMod 4).val = 2 from rfl]
      exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · intro g hg
    have hz2 : IiamsG4.z p f ^ 2 ∈ Subgroup.closure {g : IiamsG4 p f | orderOf g = 2} :=
      Subgroup.subset_closure (show orderOf (IiamsG4.z p f ^ 2) = 2 by
        simpa only [pow_zero, one_mul] using iiamsG4_orderOf_pow_mul_z_sq hp hf 0)
    have hxz2 : IiamsG4.x p f * IiamsG4.z p f ^ 2 ∈
        Subgroup.closure {g : IiamsG4 p f | orderOf g = 2} :=
      Subgroup.subset_closure (show orderOf (IiamsG4.x p f * IiamsG4.z p f ^ 2) = 2 by
        simpa only [pow_one] using iiamsG4_orderOf_pow_mul_z_sq hp hf 1)
    rcases hg with rfl | rfl
    · have hx_eq : IiamsG4.x p f = (IiamsG4.x p f * IiamsG4.z p f ^ 2) * IiamsG4.z p f ^ 2 := by
        rw [mul_assoc, ← sq, ← pow_mul, IiamsG4.z_pow_four, mul_one]
      rw [hx_eq]
      exact mul_mem hxz2 hz2
    · exact hz2

/-- In `IiamsG4 p f` (`p` odd prime, `(f^2 + 1) % p^2 = 0`), the involution-generated subgroup has
cardinality `2 * p ^ 2` (`main.tex:166-167`). -/
theorem iiamsG4_natCard_closure_orderOf_two {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    Nat.card (Subgroup.closure {g : IiamsG4 p f | orderOf g = 2}) = 2 * p ^ 2 := by
  rw [closure_orderOf_eq_two_eq_closure_sq_eq_one]
  exact IiamsG4.natCard_closure_involutions_eq hp hodd hf

/-- The involution-generated subgroup of `IiamsG4 p f` has index `2` (`main.tex:166`). -/
theorem iiamsG4_index_closure_orderOf_two {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) :
    (Subgroup.closure {g : IiamsG4 p f | orderOf g = 2}).index = 2 := by
  have := IiamsG4.finite hp hf
  exact index_eq_two_of_natCard_eq hp (IiamsG4.natCard_eq hp hf)
    (iiamsG4_natCard_closure_orderOf_two hp hodd hf)

/-- `IiamsG4 p f` admits no DRAD difference set (`main.tex:159-168`). -/
theorem not_isDradDifferenceSet_iiamsG4 {p f v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) [Fintype (IiamsG4 p f)] [DecidableEq (IiamsG4 p f)]
    {H : Subgroup (IiamsG4 p f)} {D : Finset (IiamsG4 p f)} :
    ¬ D.IsDradDifferenceSet v k l H :=
  not_isDradDifferenceSet_of_natCard_closure_orderOf_two hp
    (Nat.card_eq_fintype_card.symm.trans (IiamsG4.natCard_eq hp hf))
    (iiamsG4_natCard_closure_orderOf_two hp hodd hf)

/-- `IiamsG4 p f` is not a DRAD difference set group (`main.tex:159-168`). -/
theorem not_isDradGroup_iiamsG4 {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % (p ^ 2) = 0) [Fintype (IiamsG4 p f)] [DecidableEq (IiamsG4 p f)]
    (v k l : ℕ) : ¬ Group.IsDradGroup v k l (IiamsG4 p f) := by
  rintro ⟨H, D, hD⟩
  exact not_isDradDifferenceSet_iiamsG4 hp hodd hf hD

end CaseG4

/-! ### 2. Case $G_{13}$ (`main.tex:171-177`) -/

section CaseG13

/-- In `IiamsG13 p`, conjugation by $z^2$ inverts $x$ (`main.tex:173`). -/
theorem iiamsG13_conj_x_z_sq (p : ℕ) :
    (IiamsG13.z p ^ 2)⁻¹ * IiamsG13.x p * IiamsG13.z p ^ 2 = (IiamsG13.x p)⁻¹ := by
  calc
    (IiamsG13.z p ^ 2)⁻¹ * IiamsG13.x p * IiamsG13.z p ^ 2
      = (IiamsG13.z p)⁻¹ * ((IiamsG13.z p)⁻¹ * IiamsG13.x p * IiamsG13.z p) * IiamsG13.z p := by
          rw [sq, mul_inv_rev]; group
    _ = (IiamsG13.z p)⁻¹ * (IiamsG13.y p)⁻¹ * IiamsG13.z p := by rw [IiamsG13.z_inv_mul_x_mul_z]
    _ = ((IiamsG13.z p)⁻¹ * IiamsG13.y p * IiamsG13.z p)⁻¹ := by group
    _ = (IiamsG13.x p)⁻¹ := by rw [IiamsG13.z_inv_mul_y_mul_z]

/-- In `IiamsG13 p`, conjugation by $z^2$ inverts $y$ (`main.tex:173`). -/
theorem iiamsG13_conj_y_z_sq (p : ℕ) :
    (IiamsG13.z p ^ 2)⁻¹ * IiamsG13.y p * IiamsG13.z p ^ 2 = (IiamsG13.y p)⁻¹ := by
  calc
    (IiamsG13.z p ^ 2)⁻¹ * IiamsG13.y p * IiamsG13.z p ^ 2
      = (IiamsG13.z p)⁻¹ * ((IiamsG13.z p)⁻¹ * IiamsG13.y p * IiamsG13.z p) * IiamsG13.z p := by
          rw [sq, mul_inv_rev]; group
    _ = (IiamsG13.z p)⁻¹ * IiamsG13.x p * IiamsG13.z p := by rw [IiamsG13.z_inv_mul_y_mul_z]
    _ = (IiamsG13.y p)⁻¹ := IiamsG13.z_inv_mul_x_mul_z p

/-- In `IiamsG13 p`, $(z^2 x^a y^b)^2 = 1$ for all $a, b$ (`main.tex:174`). -/
theorem iiamsG13_z_sq_mul_pow_sq (p a b : ℕ) :
    (IiamsG13.z p ^ 2 * IiamsG13.x p ^ a * IiamsG13.y p ^ b) ^ 2 = 1 :=
  mul_z_sq_sq_eq_one (IiamsG13.z_pow_four p) (IiamsG13.mul_comm_x_y p)
    (iiamsG13_conj_x_z_sq p) (iiamsG13_conj_y_z_sq p) a b

/-- Every element $z^2 x^a y^b$ in `IiamsG13 p` has order `2` (`main.tex:174`). -/
theorem iiamsG13_orderOf_z_sq_mul_pow {p : ℕ} (hp : p.Prime) (a b : ℕ) :
    orderOf (IiamsG13.z p ^ 2 * IiamsG13.x p ^ a * IiamsG13.y p ^ b) = 2 := by
  refine orderOf_eq_two_of_sq_eq_one_of_ne_one (iiamsG13_z_sq_mul_pow_sq p a b) fun h1 ↦
    zmodFour_ofAdd_two_ne_one ?_
  have hr := congrArg (fun g ↦ SemidirectProduct.rightHom (iiamsG13MulEquiv hp g)) h1
  simp only [map_mul, map_pow, iiamsG13MulEquiv_apply_x, iiamsG13MulEquiv_apply_y,
    iiamsG13MulEquiv_apply_z, map_one, SemidirectProduct.rightHom_inl,
    SemidirectProduct.rightHom_inr, one_pow, mul_one, ← ofAdd_nsmul, nsmul_one,
    Nat.cast_ofNat] at hr
  exact hr

/-- In `IiamsG13 p`, the subgroup generated by all elements of order `2` is
$\langle x, y, z^2 \rangle$ (`main.tex:175`). -/
theorem iiamsG13_closure_orderOf_two_eq {p : ℕ} (hp : p.Prime) :
    Subgroup.closure {g : IiamsG13 p | orderOf g = 2} =
      Subgroup.closure {IiamsG13.x p, IiamsG13.y p, IiamsG13.z p ^ 2} :=
  closure_orderOf_two_threeGen_eq (iiamsG13Aut p) (iiamsG13Aut_iter_four p)
    (iiamsG13MulEquiv hp) (IiamsG13.z_pow_four p) (iiamsG13MulEquiv_symm_apply hp)
    (by simpa only [pow_zero, mul_one] using iiamsG13_orderOf_z_sq_mul_pow hp 0 0)
    (by simpa only [pow_one, pow_zero, mul_one] using iiamsG13_orderOf_z_sq_mul_pow hp 1 0)
    (by simpa only [pow_zero, mul_one, pow_one] using iiamsG13_orderOf_z_sq_mul_pow hp 0 1)

/-- In `IiamsG13 p` (`p` odd prime), the involution-generated subgroup has cardinality `2 * p ^ 2`
(`main.tex:175-176`). -/
theorem iiamsG13_natCard_closure_orderOf_two {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Nat.card (Subgroup.closure {g : IiamsG13 p | orderOf g = 2}) = 2 * p ^ 2 := by
  rw [closure_orderOf_eq_two_eq_closure_sq_eq_one]
  exact IiamsG13.natCard_closure_involutions_eq hp hodd

/-- The involution-generated subgroup of `IiamsG13 p` has index `2` (`main.tex:176`). -/
theorem iiamsG13_index_closure_orderOf_two {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    (Subgroup.closure {g : IiamsG13 p | orderOf g = 2}).index = 2 := by
  have := IiamsG13.finite hp
  exact index_eq_two_of_natCard_eq hp (IiamsG13.natCard_eq hp)
    (iiamsG13_natCard_closure_orderOf_two hp hodd)

/-- `IiamsG13 p` admits no DRAD difference set (`main.tex:171-177`). -/
theorem not_isDradDifferenceSet_iiamsG13 {p v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    [Fintype (IiamsG13 p)] [DecidableEq (IiamsG13 p)]
    {H : Subgroup (IiamsG13 p)} {D : Finset (IiamsG13 p)} :
    ¬ D.IsDradDifferenceSet v k l H :=
  not_isDradDifferenceSet_of_natCard_closure_orderOf_two hp
    (Nat.card_eq_fintype_card.symm.trans (IiamsG13.natCard_eq hp))
    (iiamsG13_natCard_closure_orderOf_two hp hodd)

/-- `IiamsG13 p` is not a DRAD difference set group (`main.tex:171-177`). -/
theorem not_isDradGroup_iiamsG13 {p : ℕ} (hp : p.Prime) (hodd : Odd p)
    [Fintype (IiamsG13 p)] [DecidableEq (IiamsG13 p)] (v k l : ℕ) :
    ¬ Group.IsDradGroup v k l (IiamsG13 p) := by
  rintro ⟨H, D, hD⟩
  exact not_isDradDifferenceSet_iiamsG13 hp hodd hD

end CaseG13

/-! ### 3. Case $G_{16}$ (`main.tex:180-184`) -/

section CaseG16

/-- In `IiamsG16 p f`, when $(f^2 + 1) \bmod p = 0$, conjugation by $z^2$ inverts $x$
(`main.tex:182`). -/
theorem iiamsG16_conj_x_z_sq {p f : ℕ} (hf : (f ^ 2 + 1) % p = 0) :
    (IiamsG16.z p f ^ 2)⁻¹ * IiamsG16.x p f * IiamsG16.z p f ^ 2 = (IiamsG16.x p f)⁻¹ :=
  sq_conj_pow_eq_inv_of_conj_pow_sq (IiamsG16.x_pow p f) hf (IiamsG16.z_inv_mul_x_mul_z p f)

/-- In `IiamsG16 p f`, when $(f^2 + 1) \bmod p = 0$, conjugation by $z^2$ inverts $y$
(`main.tex:182`). -/
theorem iiamsG16_conj_y_z_sq {p f : ℕ} (hf : (f ^ 2 + 1) % p = 0) :
    (IiamsG16.z p f ^ 2)⁻¹ * IiamsG16.y p f * IiamsG16.z p f ^ 2 = (IiamsG16.y p f)⁻¹ :=
  sq_conj_pow_eq_inv_of_conj_pow_sq (IiamsG16.y_pow p f) hf (IiamsG16.z_inv_mul_y_mul_z p f)

/-- In `IiamsG16 p f`, $(z^2 x^a y^b)^2 = 1$ for all $a, b$ (`main.tex:182-183`). -/
theorem iiamsG16_z_sq_mul_pow_sq {p f : ℕ} (hf : (f ^ 2 + 1) % p = 0) (a b : ℕ) :
    (IiamsG16.z p f ^ 2 * IiamsG16.x p f ^ a * IiamsG16.y p f ^ b) ^ 2 = 1 :=
  mul_z_sq_sq_eq_one (IiamsG16.z_pow_four p f) (IiamsG16.mul_comm_x_y p f)
    (iiamsG16_conj_x_z_sq hf) (iiamsG16_conj_y_z_sq hf) a b

/-- Every element $z^2 x^a y^b$ in `IiamsG16 p f` has order `2` (`main.tex:182-183`). -/
theorem iiamsG16_orderOf_z_sq_mul_pow {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) (a b : ℕ) :
    orderOf (IiamsG16.z p f ^ 2 * IiamsG16.x p f ^ a * IiamsG16.y p f ^ b) = 2 := by
  refine orderOf_eq_two_of_sq_eq_one_of_ne_one (iiamsG16_z_sq_mul_pow_sq hf a b) fun h1 ↦
    zmodFour_ofAdd_two_ne_one ?_
  have hr := congrArg (fun g ↦ SemidirectProduct.rightHom (iiamsG16MulEquiv hp hf g)) h1
  simp only [map_mul, map_pow, iiamsG16MulEquiv_apply_x, iiamsG16MulEquiv_apply_y,
    iiamsG16MulEquiv_apply_z, map_one, SemidirectProduct.rightHom_inl,
    SemidirectProduct.rightHom_inr, one_pow, mul_one, ← ofAdd_nsmul, nsmul_one,
    Nat.cast_ofNat] at hr
  exact hr

/-- In `IiamsG16 p f`, the subgroup generated by all elements of order `2` is
$\langle x, y, z^2 \rangle$ (`main.tex:182-183`). -/
theorem iiamsG16_closure_orderOf_two_eq {p f : ℕ} (hp : p.Prime)
    (hf : (f ^ 2 + 1) % p = 0) :
    Subgroup.closure {g : IiamsG16 p f | orderOf g = 2} =
      Subgroup.closure {IiamsG16.x p f, IiamsG16.y p f, IiamsG16.z p f ^ 2} :=
  closure_orderOf_two_threeGen_eq (iiamsG16Aut p f hf) (iiamsG16Aut_iter_four p f hf)
    (iiamsG16MulEquiv hp hf) (IiamsG16.z_pow_four p f) (iiamsG16MulEquiv_symm_apply hp hf)
    (by simpa only [pow_zero, mul_one] using iiamsG16_orderOf_z_sq_mul_pow hp hf 0 0)
    (by simpa only [pow_one, pow_zero, mul_one] using iiamsG16_orderOf_z_sq_mul_pow hp hf 1 0)
    (by simpa only [pow_zero, mul_one, pow_one] using iiamsG16_orderOf_z_sq_mul_pow hp hf 0 1)

/-- In `IiamsG16 p f` (`p` odd prime, `(f^2 + 1) % p = 0`), the involution-generated subgroup has
cardinality `2 * p ^ 2` (`main.tex:182-183`). -/
theorem iiamsG16_natCard_closure_orderOf_two {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) :
    Nat.card (Subgroup.closure {g : IiamsG16 p f | orderOf g = 2}) = 2 * p ^ 2 := by
  rw [closure_orderOf_eq_two_eq_closure_sq_eq_one]
  exact IiamsG16.natCard_closure_involutions_eq hp hodd hf

/-- The involution-generated subgroup of `IiamsG16 p f` has index `2` (`main.tex:183`). -/
theorem iiamsG16_index_closure_orderOf_two {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) :
    (Subgroup.closure {g : IiamsG16 p f | orderOf g = 2}).index = 2 := by
  have := IiamsG16.finite hp hf
  exact index_eq_two_of_natCard_eq hp (IiamsG16.natCard_eq hp hf)
    (iiamsG16_natCard_closure_orderOf_two hp hodd hf)

/-- `IiamsG16 p f` admits no DRAD difference set (`main.tex:180-184`). -/
theorem not_isDradDifferenceSet_iiamsG16 {p f v k l : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG16 p f)] [DecidableEq (IiamsG16 p f)]
    {H : Subgroup (IiamsG16 p f)} {D : Finset (IiamsG16 p f)} :
    ¬ D.IsDradDifferenceSet v k l H :=
  not_isDradDifferenceSet_of_natCard_closure_orderOf_two hp
    (Nat.card_eq_fintype_card.symm.trans (IiamsG16.natCard_eq hp hf))
    (iiamsG16_natCard_closure_orderOf_two hp hodd hf)

/-- `IiamsG16 p f` is not a DRAD difference set group (`main.tex:180-184`). -/
theorem not_isDradGroup_iiamsG16 {p f : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hf : (f ^ 2 + 1) % p = 0) [Fintype (IiamsG16 p f)] [DecidableEq (IiamsG16 p f)]
    (v k l : ℕ) : ¬ Group.IsDradGroup v k l (IiamsG16 p f) := by
  rintro ⟨H, D, hD⟩
  exact not_isDradDifferenceSet_iiamsG16 hp hodd hf hD

end CaseG16

end Papers.arxiv_2103_09892
