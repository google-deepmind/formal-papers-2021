module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph W. Iverson, Emily J. King, Dustin G.
   Mixon, "A note on tight projective 2-designs", arXiv:2101.11756 (v2),
   https://arxiv.org/abs/2101.11756. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11756.ComplexEbrTheorem

import PaperLib.Combinatorics.DifferenceSet.Singer
import PaperLib.FieldTheory.Finite.QuadraticInvolution
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic

/-!
# Explicit Upper Bounds on $\mathrm{ebr}(\mathfrak{Z}_d)$, Zauner's Conjecture, and Carathéodory

Formalization of Corollary 5 (`cor_ebrZ_upper_bounds`), Proposition 3 (`prop.ebrZ` and its bridge
to `Projectivization.ZaunerConjectureFor`), and Corollary 6 (`cor_weighted2design_caratheodory`)
from Section 2 of Iverson–King–Mixon, *A note on tight projective $2$-designs*
(`arXiv:2101.11756v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_11756.cor_ebrZ_upper_bounds_a`,
  `Papers.arxiv_2101_11756.cor_ebrZ_upper_bounds_b`,
  `Papers.arxiv_2101_11756.cor_ebrZ_upper_bounds_c`,
  `Papers.arxiv_2101_11756.cor_ebrZ_upper_bounds_d`,
  `Papers.arxiv_2101_11756.cor_ebrZ_upper_bounds`:
  upper bounds on $\mathrm{ebr}(\mathfrak{Z}_d)$ via Bodmann–Haas, Roy–Scott, Singer difference
  sets, and Bose–Chowla Sidon sets.
- `Papers.arxiv_2101_11756.prop_ebrZ_a`,
  `Papers.arxiv_2101_11756.ebr_depolarizingZ_eq_sq_iff_zaunerConjectureFor`,
  `Papers.arxiv_2101_11756.prop_ebrZ_b`,
  `Papers.arxiv_2101_11756.prop_ebrZ`:
  $d^2 \le \mathrm{ebr}(\mathfrak{Z}_d)$ with equality iff a tight projective $2$-design (or
  Zauner SIC) exists, and $\mathrm{ebr}(\mathfrak{Z}_d) \le d^2 + d$ for prime powers $d$.
- `Papers.arxiv_2101_11756.cor_weighted2design_caratheodory_subfamily`,
  `Papers.arxiv_2101_11756.cor_weighted2design_caratheodory`,
  `Papers.arxiv_2101_11756.ebr_depolarizingZ_le_choose_sq`:
  conic Carathéodory reduction on Hermitian operators over
  $(\mathbb{C}^d)^{\otimes 2}_{\mathrm{sym}}$ yielding a weighted projective $2$-design of size
  $\binom{d+1}{2}^2$.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`, Section 2):
  - `prop.ebrZ` (`L173-L181`): `prop_ebrZ_a`, `prop_ebrZ_b`, `prop_ebrZ`,
    `ebr_depolarizingZ_eq_sq_iff_zaunerConjectureFor`.
  - Corollary 5 (`L206-L217`): `cor_ebrZ_upper_bounds_a`, `cor_ebrZ_upper_bounds_b`,
    `cor_ebrZ_upper_bounds_c`, `cor_ebrZ_upper_bounds_d`, `cor_ebrZ_upper_bounds`.
  - Corollary 6 (`L221-L235`): `cor_weighted2design_caratheodory_subfamily`,
    `cor_weighted2design_caratheodory`, `ebr_depolarizingZ_le_choose_sq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators Matrix Projectivization

/-! ### Corollary 5: Explicit Prime-Power Upper Bounds on $\mathrm{ebr}(\mathfrak{Z}_d)$ -/

private def prodAddChar {R₁ R₂ : Type*} [AddMonoid R₁] [AddMonoid R₂]
    (ψ₁ : AddChar R₁ ℂ) (ψ₂ : AddChar R₂ ℂ) : AddChar (R₁ × R₂) ℂ where
  toFun p := ψ₁ p.1 * ψ₂ p.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by
    simp only [Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul]
    ring

private theorem isPrimitive_prodAddChar {R₁ R₂ : Type*} [CommRing R₁] [CommRing R₂]
    {ψ₁ : AddChar R₁ ℂ} {ψ₂ : AddChar R₂ ℂ}
    (h₁ : ψ₁.IsPrimitive) (h₂ : ψ₂.IsPrimitive) :
    (prodAddChar ψ₁ ψ₂).IsPrimitive := by
  rintro ⟨a, b⟩ hab
  rw [AddChar.ne_one_iff]
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext ha hb0)
    obtain ⟨y, hy⟩ := AddChar.ne_one_iff.mp (h₂ hb)
    exact ⟨(0, y), by simpa [prodAddChar] using hy⟩
  · obtain ⟨x, hx⟩ := AddChar.ne_one_iff.mp (h₁ ha)
    exact ⟨(x, 0), by simpa [prodAddChar] using hx⟩

/-- For any natural numbers $k$ and $d$, if $kd + 1$ is a prime power, then
$\mathrm{ebr}(\mathfrak{Z}_d) \le k d^2 + 2d$. -/
theorem cor_ebrZ_upper_bounds_a (k d : ℕ) (h : IsPrimePow (k * d + 1)) :
    ebr (depolarizingZ d) ≤ k * d ^ 2 + 2 * d := by
  classical
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [ebr_depolarizingZ_zero]
  rcases eq_or_ne k 0 with rfl | hk0
  · exact False.elim (not_isPrimePow_one (by simpa using h))
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hk : 0 < k := Nat.pos_of_ne_zero hk0
  have : NeZero d := ⟨hd0⟩
  rcases h with ⟨p, m, hp_prime, hm, hpm⟩
  have hp : p.Prime := hp_prime.nat_prime
  have : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p m
  cases nonempty_fintype F
  have hcardF : Fintype.card F = k * d + 1 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p m hm.ne', hpm]
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  have hord : orderOf g = k * d := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, ← Fintype.card_eq_nat_card,
      Fintype.card_units, hcardF]
    omega
  let u : Fˣ := g ^ k
  have hu_pow_d : u ^ d = 1 := by
    dsimp [u]
    rw [← pow_mul, ← hord, pow_orderOf_eq_one]
  have hu_mod : ∀ a b : ℕ, u ^ ((a + b) % d) = u ^ a * u ^ b := fun a b ↦ by
    have hdiv := (Nat.div_add_mod (a + b) d).symm
    conv_rhs => rw [← pow_add, hdiv, pow_add, pow_mul, hu_pow_d, one_pow, one_mul]
  let R := F × ZMod d
  let v := (k * d + 1) * d
  have hv : 0 < v := by positivity
  have hcardR : Fintype.card R = v := by
    dsimp [R, v]
    rw [Fintype.card_prod, hcardF, ZMod.card]
  let ψ : AddChar R ℂ := prodAddChar (AddChar.FiniteField.stdAddChar F) (ZMod.stdAddChar (N := d))
  have hψ : ψ.IsPrimitive :=
    isPrimitive_prodAddChar (AddChar.FiniteField.isPrimitive_stdAddChar F)
      (ZMod.isPrimitive_stdAddChar d)
  let ι : Fin d → R := fun j ↦ (((u ^ j.val : Fˣ) : F), (j.val : ZMod d))
  have hι : ∀ j₁ j₂ j₃ j₄ : Fin d,
      j₁ ≠ j₂ → ι j₁ - ι j₂ = ι j₃ - ι j₄ → j₁ = j₃ ∧ j₂ = j₄ := by
    intro j₁ j₂ j₃ j₄ hj₁₂ heq
    have heq1 : ((u ^ j₁.val : Fˣ) : F) - ((u ^ j₂.val : Fˣ) : F) =
        ((u ^ j₃.val : Fˣ) : F) - ((u ^ j₄.val : Fˣ) : F) := congrArg Prod.fst heq
    have heq2 : (j₁.val : ZMod d) - (j₂.val : ZMod d) =
        (j₃.val : ZMod d) - (j₄.val : ZMod d) := congrArg Prod.snd heq
    let δ : ZMod d := (j₁.val : ZMod d) - (j₂.val : ZMod d)
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have hj_cast : (j₁.val : ZMod d) = (j₂.val : ZMod d) := sub_eq_zero.mp h0
      have hj_val := congrArg ZMod.val hj_cast
      rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hj_val
      exact hj₁₂ (Fin.ext hj_val)
    have hδ_pos : 0 < δ.val := Nat.pos_of_ne_zero (by rwa [ne_eq, ZMod.val_eq_zero])
    have hδ_lt : δ.val < d := ZMod.val_lt δ
    have hu12 : u ^ j₁.val = u ^ j₂.val * u ^ δ.val := by
      have hz : (j₂.val : ZMod d) + δ = (j₁.val : ZMod d) := add_sub_cancel _ _
      have hmod : (j₂.val + δ.val) % d = j₁.val := by
        have hv1 := congrArg ZMod.val hz
        rw [ZMod.val_add, ZMod.val_natCast_of_lt j₂.isLt,
          ZMod.val_natCast_of_lt j₁.isLt] at hv1
        exact hv1
      rw [← hmod, hu_mod]
    have hu34 : u ^ j₃.val = u ^ j₄.val * u ^ δ.val := by
      have hz : (j₄.val : ZMod d) + δ = (j₃.val : ZMod d) := by
        dsimp [δ]; rw [heq2]; exact add_sub_cancel _ _
      have hmod : (j₄.val + δ.val) % d = j₃.val := by
        have hv1 := congrArg ZMod.val hz
        rw [ZMod.val_add, ZMod.val_natCast_of_lt j₄.isLt,
          ZMod.val_natCast_of_lt j₃.isLt] at hv1
        exact hv1
      rw [← hmod, hu_mod]
    rw [hu12, hu34, Units.val_mul, Units.val_mul] at heq1
    have hfac : (((u ^ j₂.val : Fˣ) : F) - ((u ^ j₄.val : Fˣ) : F)) *
        (((u ^ δ.val : Fˣ) : F) - 1) = 0 := by linear_combination heq1
    have huδ_ne_one : ((u ^ δ.val : Fˣ) : F) - 1 ≠ 0 := by
      intro h0
      have hu1 : u ^ δ.val = 1 := Units.ext (sub_eq_zero.mp h0)
      dsimp [u] at hu1
      rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord] at hu1
      exact Nat.not_dvd_of_pos_of_lt (mul_pos hk hδ_pos)
        (Nat.mul_lt_mul_of_pos_left hδ_lt hk) hu1
    have hu24 : u ^ j₂.val = u ^ j₄.val :=
      Units.ext (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right huδ_ne_one))
    dsimp [u] at hu24
    rw [← pow_mul, ← pow_mul] at hu24
    have hj24_mul : k * j₂.val = k * j₄.val :=
      pow_injOn_Iio_orderOf
        (hord ▸ Nat.mul_lt_mul_of_pos_left j₂.isLt hk)
        (hord ▸ Nat.mul_lt_mul_of_pos_left j₄.isLt hk) hu24
    have hj24 : j₂ = j₄ := Fin.ext (Nat.eq_of_mul_eq_mul_left hk hj24_mul)
    subst hj24
    have hj13_cast : (j₁.val : ZMod d) = (j₃.val : ZMod d) := sub_left_inj.mp heq2
    have hj13_val := congrArg ZMod.val hj13_cast
    rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₃.isLt] at hj13_val
    exact ⟨Fin.ext hj13_val, rfl⟩
  obtain ⟨x, w, hw⟩ := weightedTwoDesign_of_sidon_commRing hd hv hcardR hψ hι
  have hle := ebr_depolarizingZ_le_of_weightedTwoDesign hd hw
  have hsize : v + d = k * d ^ 2 + 2 * d := by dsimp [v]; ring
  rwa [hsize] at hle

/-- If $p$ is prime and $d + 1 = p^k$ for $k \in \mathbb{N}$, then
$\mathrm{ebr}(\mathfrak{Z}_d) \le d^2 + (p + 1)d$. -/
theorem cor_ebrZ_upper_bounds_b (d p k : ℕ) (hp : p.Prime) (hd : d + 1 = p ^ k) :
    ebr (depolarizingZ d) ≤ d ^ 2 + (p + 1) * d := by
  rcases eq_or_ne k 0 with rfl | hk0
  · have hd0 : d = 0 := by simpa using hd
    subst hd0
    simp [ebr_depolarizingZ_zero]
  · have hpp : IsPrimePow (1 * d + 1) := by
      rw [one_mul, hd]
      exact hp.isPrimePow.pow hk0
    have ha := cor_ebrZ_upper_bounds_a 1 d hpp
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith

/-- If $d - 1$ is a prime power, then $\mathrm{ebr}(\mathfrak{Z}_d) \le d^2 + 1$. -/
theorem cor_ebrZ_upper_bounds_c (d : ℕ) (h : IsPrimePow (d - 1)) :
    ebr (depolarizingZ d) ≤ d ^ 2 + 1 := by
  let q := d - 1
  have hq2 : 2 ≤ q := h.two_le
  have hd_eq : q + 1 = d := by omega
  have hd_pos : 0 < d := by omega
  let v := q ^ 2 + q + 1
  have hv : 0 < v := by positivity
  have : NeZero v := ⟨hv.ne'⟩
  have hD := Finset.isDifferenceSet_singerDifferenceSet h
  have hcardD : (Finset.singerDifferenceSet q).card = d :=
    (Finset.card_singerDifferenceSet h).trans hd_eq
  let e : Fin d ≃ Finset.singerDifferenceSet q :=
    ((Finset.singerDifferenceSet q).equivFinOfCardEq hcardD).symm
  let ι : Fin d → ZMod v := fun j ↦ (e j).1
  have hι : ∀ j₁ j₂ j₃ j₄ : Fin d,
      j₁ ≠ j₂ → ι j₁ - ι j₂ = ι j₃ - ι j₄ → j₁ = j₃ ∧ j₂ = j₄ := by
    intro j₁ j₂ j₃ j₄ hj₁₂ heq
    have hne12 : ι j₁ ≠ ι j₂ := fun hval ↦ hj₁₂ (e.injective (Subtype.ext hval))
    have hne34 : ι j₃ ≠ ι j₄ := fun hval ↦ by
      rw [hval, sub_self, sub_eq_zero] at heq
      exact hne12 heq
    have hm12 : (ι j₁, ι j₂) ∈ (Finset.singerDifferenceSet q).offDiag :=
      Finset.mem_offDiag.mpr ⟨(e j₁).2, (e j₂).2, hne12⟩
    have hm34 : (ι j₃, ι j₄) ∈ (Finset.singerDifferenceSet q).offDiag :=
      Finset.mem_offDiag.mpr ⟨(e j₃).2, (e j₄).2, hne34⟩
    have hinj := hD.injOn_sub_of_one hm12 hm34 heq
    exact ⟨e.injective (Subtype.ext (Prod.mk.inj hinj).1),
      e.injective (Subtype.ext (Prod.mk.inj hinj).2)⟩
  obtain ⟨x, w, hw⟩ := weightedTwoDesign_of_sidon_commRing hd_pos hv (ZMod.card v)
    (ZMod.isPrimitive_stdAddChar v) hι
  have hle := ebr_depolarizingZ_le_of_weightedTwoDesign hd_pos hw
  have hsize : v + d = d ^ 2 + 1 := by
    rw [← hd_eq]
    dsimp [v]
    ring
  rwa [hsize] at hle

/-- If $d$ is a prime power, then $\mathrm{ebr}(\mathfrak{Z}_d) \le d^2 + d - 1$. -/
theorem cor_ebrZ_upper_bounds_d (d : ℕ) (h : IsPrimePow d) :
    ebr (depolarizingZ d) ≤ d ^ 2 + d - 1 := by
  classical
  rcases h with ⟨p, m, hp_prime, hm, rfl⟩
  have hp : p.Prime := hp_prime.nat_prime
  have : Fact p.Prime := ⟨hp⟩
  have hd_ge : 2 ≤ p ^ m := Nat.one_lt_pow hm.ne' hp.one_lt
  have hd_pos : 0 < p ^ m := by omega
  let E := GaloisField p (m * 2)
  cases nonempty_fintype E
  have hNatE : Nat.card E = p ^ (m * 2) := GaloisField.card p (m * 2) (by omega)
  let σ : E →+* E := iterateFrobenius E p m
  have : FiniteField.IsQuadraticInvolution σ :=
    FiniteField.isQuadraticInvolution_iterateFrobenius hNatE
  let K := σ.eqLocusField (RingHom.id E)
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = p ^ m := by
    have hsq := FiniteField.IsQuadraticInvolution.natCard_eq_natCard_eqLocusField_sq (σ := σ)
    rw [hNatE, pow_mul, Nat.card_eq_fintype_card] at hsq
    nlinarith
  obtain ⟨θ, hθ⟩ := RingHom.exists_notMem_eqLocusField
    (FiniteField.IsQuadraticInvolution.ne_id (σ := σ))
  have hθ_add_ne : ∀ a : K, θ + (a : E) ≠ 0 := fun a h0 ↦ by
    have hθ_eq : θ = (↑(-a) : E) := eq_neg_of_add_eq_zero_left h0
    rw [hθ_eq] at hθ
    exact hθ (-a).2
  let v := (p ^ m) ^ 2 - 1
  have hv : 0 < v := by
    have h4 : 4 ≤ (p ^ m) ^ 2 := by nlinarith
    dsimp [v]
    omega
  have : NeZero v := ⟨hv.ne'⟩
  have hcardE_units : Fintype.card Eˣ = v := by
    rw [Fintype.card_units, ← Nat.card_eq_fintype_card, hNatE, pow_mul]
  rcases IsCyclic.exists_generator (α := Eˣ) with ⟨g, hg⟩
  have hord : orderOf g = v := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, ← Fintype.card_eq_nat_card, hcardE_units]
  have hg_pow_v : g ^ v = 1 := hord ▸ pow_orderOf_eq_one g
  let φ : ZMod v → Eˣ := fun z ↦ g ^ z.val
  have hφ_inj : Function.Injective φ := fun z₁ z₂ heq ↦ by
    have hz₁ : z₁.val < orderOf g := hord.symm ▸ ZMod.val_lt z₁
    have hz₂ : z₂.val < orderOf g := hord.symm ▸ ZMod.val_lt z₂
    exact ZMod.val_injective v (pow_injOn_Iio_orderOf hz₁ hz₂ heq)
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by rw [ZMod.card, hcardE_units]⟩
  let dlog : Eˣ ≃ ZMod v := (Equiv.ofBijective φ hφ_bij).symm
  have hφ_add : ∀ z₁ z₂ : ZMod v, φ (z₁ + z₂) = φ z₁ * φ z₂ := fun z₁ z₂ ↦ by
    dsimp [φ]
    have hdiv := (Nat.div_add_mod (z₁.val + z₂.val) v).symm
    rw [ZMod.val_add]
    conv_rhs => rw [← pow_add, hdiv, pow_add, pow_mul, hg_pow_v, one_pow, one_mul]
  have hφ_dlog : ∀ u : Eˣ, φ (dlog u) = u := fun u ↦
    (Equiv.ofBijective φ hφ_bij).apply_symm_apply u
  let eK : Fin (p ^ m) ≃ K := Fintype.equivOfCardEq (by simp [hcardK])
  let ι : Fin (p ^ m) → ZMod v := fun j ↦ dlog (Units.mk0 (θ + (eK j : E)) (hθ_add_ne (eK j)))
  have hι : ∀ j₁ j₂ j₃ j₄ : Fin (p ^ m),
      j₁ ≠ j₂ → ι j₁ - ι j₂ = ι j₃ - ι j₄ → j₁ = j₃ ∧ j₂ = j₄ := by
    intro j₁ j₂ j₃ j₄ hj₁₂ heq
    have hadd : ι j₁ + ι j₄ = ι j₃ + ι j₂ := by linear_combination heq
    have hmul_u := congrArg φ hadd
    rw [hφ_add, hφ_add, hφ_dlog, hφ_dlog, hφ_dlog, hφ_dlog] at hmul_u
    have hmul_E : (θ + (eK j₁ : E)) * (θ + (eK j₄ : E)) =
        (θ + (eK j₃ : E)) * (θ + (eK j₂ : E)) := congrArg Units.val hmul_u
    let s : K := eK j₁ + eK j₄ - (eK j₃ + eK j₂)
    let t : K := eK j₃ * eK j₂ - eK j₁ * eK j₄
    have hrel : (s : E) * θ = (t : E) := by
      dsimp [s, t]
      linear_combination hmul_E
    have hs0 : s = 0 := by
      by_contra hs_ne
      have hsE : (s : E) ≠ 0 := fun h0 ↦ hs_ne (Subtype.ext h0)
      have hθ_mem : θ = ((s⁻¹ * t : K) : E) := by
        push_cast
        calc
          θ = (s : E)⁻¹ * ((s : E) * θ) := (inv_mul_cancel_left₀ hsE θ).symm
          _ = (s : E)⁻¹ * (t : E) := by rw [hrel]
      rw [hθ_mem] at hθ
      exact hθ (s⁻¹ * t).2
    have ht0 : t = 0 := by
      apply Subtype.ext
      rw [hs0, ZeroMemClass.coe_zero, zero_mul] at hrel
      exact hrel.symm
    have hquad : (eK j₁ - eK j₃) * (eK j₁ - eK j₂) = 0 := by
      linear_combination eK j₁ * hs0 + ht0
    have ha12_ne : eK j₁ - eK j₂ ≠ 0 :=
      sub_ne_zero.mpr fun h12 ↦ hj₁₂ (eK.injective h12)
    have ha13 : eK j₁ = eK j₃ := sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_right ha12_ne)
    have hj13 : j₁ = j₃ := eK.injective ha13
    subst hj13
    have ha42 : eK j₄ = eK j₂ := by
      dsimp [s] at hs0
      linear_combination hs0
    exact ⟨rfl, eK.injective ha42.symm⟩
  obtain ⟨x, w, hw⟩ := weightedTwoDesign_of_sidon_commRing hd_pos hv (ZMod.card v)
    (ZMod.isPrimitive_stdAddChar v) hι
  have hle := ebr_depolarizingZ_le_of_weightedTwoDesign hd_pos hw
  have hsize : v + p ^ m = (p ^ m) ^ 2 + p ^ m - 1 := by
    dsimp [v]
    omega
  rwa [hsize] at hle

/-- Combined prime-power upper bounds on the entanglement breaking rank
$\mathrm{ebr}(\mathfrak{Z}_d)$ when $kd + 1$, $d + 1$, $d - 1$, or $d$ is a prime power. -/
theorem cor_ebrZ_upper_bounds :
    (∀ k d : ℕ, IsPrimePow (k * d + 1) → ebr (depolarizingZ d) ≤ k * d ^ 2 + 2 * d) ∧
      (∀ d p k : ℕ, p.Prime → d + 1 = p ^ k →
        ebr (depolarizingZ d) ≤ d ^ 2 + (p + 1) * d) ∧
      (∀ d : ℕ, IsPrimePow (d - 1) → ebr (depolarizingZ d) ≤ d ^ 2 + 1) ∧
      (∀ d : ℕ, IsPrimePow d → ebr (depolarizingZ d) ≤ d ^ 2 + d - 1) :=
  ⟨cor_ebrZ_upper_bounds_a, cor_ebrZ_upper_bounds_b, cor_ebrZ_upper_bounds_c,
    cor_ebrZ_upper_bounds_d⟩

/-! ### Proposition 3: $d^2$ Lower Bound, Tight $2$-Designs, Zauner's Conjecture, and $d^2 + d$ -/

/-- For $0 < d$, the entanglement breaking rank satisfies $d^2 \le \mathrm{ebr}(\mathfrak{Z}_d)$,
with equality $\mathrm{ebr}(\mathfrak{Z}_d) = d^2$ if and only if there exists a tight complex
projective $2$-design for $\mathbb{C}^d$. -/
theorem prop_ebrZ_a {d : ℕ} (hd : 0 < d) :
    d ^ 2 ≤ ebr (depolarizingZ d) ∧
      (ebr (depolarizingZ d) = d ^ 2 ↔
        ∃ x : Fin (d ^ 2) → CSpace d, IsTightComplexProjectiveTwoDesign x) := by
  obtain ⟨x₀, w₀, hw₀⟩ := exists_weightedTwoDesign_ebr hd
  have hbt := weightedTwoDesign_bound_and_tight hd hw₀
  refine ⟨hbt.1, ⟨fun heq ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩⟩
  · have htight := (hbt.2 heq).2.2
    let e : Fin (d ^ 2) ≃ Fin (ebr (depolarizingZ d)) := finCongr heq.symm
    refine ⟨fun k ↦ x₀ (e k), ?_, rfl⟩
    rw [isComplexProjectiveTDesign_iff]
    refine ⟨by positivity, fun k ↦ htight.1.2.1 (e k), ?_⟩
    have hsum : (∑ k : Fin (d ^ 2), rankOneProj (tensorPower (x₀ (e k)) 2)) =
        ∑ r : Fin (ebr (depolarizingZ d)), rankOneProj (tensorPower (x₀ r) 2) :=
      e.sum_comp fun r ↦ rankOneProj (tensorPower (x₀ r) 2)
    rw [hsum, ← heq]
    exact htight.1.2.2
  · exact le_antisymm (ebr_depolarizingZ_le_of_weightedTwoDesign hd hx.1.toWeighted) hbt.1

/-- Bridge identifying $\mathrm{ebr}(\mathfrak{Z}_d) = d^2$ with Zauner's conjecture
`Projectivization.ZaunerConjectureFor d` in dimension $d$. -/
theorem ebr_depolarizingZ_eq_sq_iff_zaunerConjectureFor (d : ℕ) :
    ebr (depolarizingZ d) = d ^ 2 ↔ Projectivization.ZaunerConjectureFor d := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact ⟨fun _ ↦ Projectivization.zaunerConjectureFor_zero,
      fun _ ↦ by simp [ebr_depolarizingZ_zero]⟩
  · have hd : 0 < d := Nat.pos_of_ne_zero hd0
    rw [(prop_ebrZ_a hd).2, Projectivization.zaunerConjectureFor_iff_exists_unitVectors]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, ((weightedTwoDesign_bound_and_tight hd hx.1.toWeighted).2 rfl).2.1⟩,
      fun ⟨x, hx⟩ ↦ ?_⟩
    have hc_lt : 1 / ((d : ℝ) + 1) < 1 := by
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      exact (div_lt_one (by positivity)).mpr (by linarith)
    have heq : IsComplexEquiangularVectors x := ⟨1 / ((d : ℝ) + 1), hc_lt, hx⟩
    exact ⟨x, (prop_d_sq_threshold_part_b hd heq).2.mp rfl, rfl⟩

/-- If $d$ is a prime power, then $\mathrm{ebr}(\mathfrak{Z}_d) \le d^2 + d$. -/
theorem prop_ebrZ_b (d : ℕ) (hd : IsPrimePow d) :
    ebr (depolarizingZ d) ≤ d ^ 2 + d :=
  (cor_ebrZ_upper_bounds_d d hd).trans (by omega)

/-- For $0 < d$, $d^2 \le \mathrm{ebr}(\mathfrak{Z}_d)$ with equality if and only if a tight
complex projective $2$-design exists in $\mathbb{C}^d$, and $\mathrm{ebr}(\mathfrak{Z}_d) \le
d^2 + d$ whenever $d$ is a prime power. -/
theorem prop_ebrZ {d : ℕ} (hd : 0 < d) :
    (d ^ 2 ≤ ebr (depolarizingZ d) ∧
      (ebr (depolarizingZ d) = d ^ 2 ↔
        ∃ x : Fin (d ^ 2) → CSpace d, IsTightComplexProjectiveTwoDesign x)) ∧
      (IsPrimePow d → ebr (depolarizingZ d) ≤ d ^ 2 + d) :=
  ⟨prop_ebrZ_a hd, prop_ebrZ_b d⟩

/-! ### Corollary 6: Carathéodory Weighted $2$-Design of Size $\binom{d+1}{2}^2$ -/

private theorem exists_conic_caratheodory {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {ι : Type*} (S : Finset ι) (v : ι → V)
    (w : ι → ℝ) (hw : ∀ i ∈ S, 0 ≤ w i) :
    ∃ (T : Finset ι) (w' : ι → ℝ),
      T ⊆ S ∧ T.card ≤ Module.finrank ℝ V ∧
      (∀ i ∈ T, 0 ≤ w' i) ∧
      (∑ i ∈ T, w' i • v i) = ∑ i ∈ S, w i • v i := by
  classical
  induction hm : S.card using Nat.strong_induction_on generalizing S w with
  | _ m ih =>
    by_cases hzero : ∃ i₀ ∈ S, w i₀ = 0
    · obtain ⟨i₀, hi₀, hwi₀⟩ := hzero
      let S' := S.erase i₀
      have hcard_lt : S'.card < m := hm ▸ Finset.card_erase_lt_of_mem hi₀
      have hw' : ∀ i ∈ S', 0 ≤ w i := fun i hi ↦ hw i (Finset.mem_of_mem_erase hi)
      have hsum_eq : (∑ i ∈ S', w i • v i) = ∑ i ∈ S, w i • v i := by
        rw [← Finset.add_sum_erase S _ hi₀, hwi₀, zero_smul, zero_add]
      obtain ⟨T, w', hTS', hTcard, hw'T, hTsum⟩ := ih S'.card hcard_lt S' w hw' rfl
      exact ⟨T, w', hTS'.trans (Finset.erase_subset i₀ S), hTcard, hw'T, hTsum.trans hsum_eq⟩
    · push Not at hzero
      by_cases hli : LinearIndependent ℝ (fun s : S ↦ v s.1)
      · have hcard_le : S.card ≤ Module.finrank ℝ V := by
          simpa using hli.fintype_card_le_finrank
        exact ⟨S, w, Finset.Subset.refl S, hcard_le, hw, rfl⟩
      · obtain ⟨g, hg_sum, s₀, hgs₀⟩ := Fintype.not_linearIndependent_iff.mp hli
        let c : S → ℝ := if 0 < g s₀ then g else fun s ↦ -g s
        have hc_sum : (∑ s : S, c s • v s.1) = 0 := by
          dsimp only [c]
          split_ifs
          · exact hg_sum
          · simp_rw [neg_smul]
            rw [Finset.sum_neg_distrib, hg_sum, neg_zero]
        have hcs₀ : 0 < c s₀ := by
          dsimp [c]
          split_ifs with hpos
          · exact hpos
          · have hlt : g s₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hgs₀
            linarith
        let P : Finset S := Finset.univ.filter fun s : S ↦ 0 < c s
        have hP_ne : P.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ s₀, hcs₀⟩⟩
        obtain ⟨s_min, hs_minP, hs_min_le⟩ :=
          Finset.exists_min_image P (fun s : S ↦ w s.1 / c s) hP_ne
        have hc_min : 0 < c s_min := (Finset.mem_filter.mp hs_minP).2
        let t : ℝ := w s_min.1 / c s_min
        have ht_nn : 0 ≤ t := div_nonneg (hw s_min.1 s_min.2) hc_min.le
        let w₁ : ι → ℝ := fun i ↦ if hi : i ∈ S then w i - t * c ⟨i, hi⟩ else 0
        have hw₁_nn : ∀ i ∈ S, 0 ≤ w₁ i := fun i hi ↦ by
          simp only [w₁, hi, ↓reduceDIte]
          by_cases hci : 0 < c ⟨i, hi⟩
          · have hmemP : (⟨i, hi⟩ : S) ∈ P :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
            have hle := hs_min_le ⟨i, hi⟩ hmemP
            have hmul : t * c ⟨i, hi⟩ ≤ w i := (le_div_iff₀ hci).mp hle
            linarith
          · have hnp : t * c ⟨i, hi⟩ ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos ht_nn (not_lt.mp hci)
            linarith [hw i hi]
        have hw₁_min : w₁ s_min.1 = 0 := by
          simp only [w₁, t, s_min.2, ↓reduceDIte, div_mul_cancel₀ _ hc_min.ne', sub_self]
        have hw₁_sum : (∑ i ∈ S, w₁ i • v i) = ∑ i ∈ S, w i • v i := by
          rw [← Finset.sum_coe_sort S (fun i ↦ w₁ i • v i),
            ← Finset.sum_coe_sort S (fun i ↦ w i • v i)]
          have hterm : ∀ s : S, w₁ s.1 • v s.1 = w s.1 • v s.1 - t • (c s • v s.1) := fun s ↦ by
            simp only [w₁, s.2, ↓reduceDIte, sub_smul, mul_smul]
          simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum, hc_sum, smul_zero, sub_zero]
        let S' := S.erase s_min.1
        have hcard_lt : S'.card < m := hm ▸ Finset.card_erase_lt_of_mem s_min.2
        have hw₁_S' : ∀ i ∈ S', 0 ≤ w₁ i := fun i hi ↦ hw₁_nn i (Finset.mem_of_mem_erase hi)
        have hsum_S' : (∑ i ∈ S', w₁ i • v i) = ∑ i ∈ S, w i • v i := by
          rw [← hw₁_sum, ← Finset.add_sum_erase S _ s_min.2, hw₁_min, zero_smul, zero_add]
        obtain ⟨T, w', hTS', hTcard, hw'T, hTsum⟩ := ih S'.card hcard_lt S' w₁ hw₁_S' rfl
        exact ⟨T, w', hTS'.trans (Finset.erase_subset s_min.1 S), hTcard, hw'T,
          hTsum.trans hsum_S'⟩

private def hermToReal (K : ℕ) : Matrix (Fin K) (Fin K) ℂ →ₗ[ℝ] (Fin K × Fin K → ℝ) where
  toFun M p :=
    if p.1.val < p.2.val then (M p.1 p.2).re
    else if p.1.val = p.2.val then (M p.1 p.1).re
    else (M p.2 p.1).im
  map_add' M₁ M₂ := by
    ext p; dsimp; split_ifs <;> simp
  map_smul' r M := by
    ext p; dsimp; split_ifs <;> simp

private theorem hermToReal_eq_zero_of_conjTranspose_eq {K : ℕ} {M : Matrix (Fin K) (Fin K) ℂ}
    (hH : Mᴴ = M) (h0 : hermToReal K M = 0) : M = 0 := by
  have hlt_zero : ∀ i j : Fin K, i.val < j.val → M i j = 0 := fun i j hij ↦ by
    have hre := congrFun h0 (i, j)
    have him := congrFun h0 (j, i)
    have hnot_lt : ¬ j.val < i.val := by omega
    have hnot_eq : ¬ j.val = i.val := by omega
    simp only [hermToReal, LinearMap.coe_mk, AddHom.coe_mk, hij, ↓reduceIte, hnot_lt, hnot_eq,
      Pi.zero_apply] at hre him
    exact Complex.ext hre him
  ext i j
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact hlt_zero i j hij
  · have heq : i = j := Fin.ext hij
    subst heq
    have hre := congrFun h0 (i, i)
    have hnot_lt : ¬ i.val < i.val := lt_irrefl _
    simp only [hermToReal, LinearMap.coe_mk, AddHom.coe_mk, hnot_lt, ↓reduceIte,
      Pi.zero_apply] at hre
    have hdiag := congrFun (congrFun hH i) i
    rw [Matrix.conjTranspose_apply, Complex.star_def] at hdiag
    have him : (M i i).im = 0 := by
      have h1 := congrArg Complex.im hdiag
      simp only [Complex.conj_im] at h1
      linarith
    exact Complex.ext hre him
  · have hji0 := hlt_zero j i hji
    have hentry := congrFun (congrFun hH i) j
    rw [Matrix.conjTranspose_apply, hji0, star_zero] at hentry
    exact hentry.symm

/-- For $0 < d$, any weighted complex projective $2$-design $\{x_k\}_{k \in [n]}$ in $\mathbb{C}^d$
admits a subset $S \subseteq \mathrm{Fin}\, n$ of cardinality $|S| \le \binom{d+1}{2}^2$ and
nonnegative weights $\{w'_k\}_{k \in S}$ summing to $1$ such that
$\sum_{k \in S} w'_k (x_k^{\otimes 2})(x_k^{\otimes 2})^* = \binom{d+1}{2}^{-1} \Pi_d^{(2)}$. -/
theorem cor_weighted2design_caratheodory_subfamily {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} {w : Fin n → ℝ}
    (hw : IsWeightedComplexProjectiveTDesign x w 2) :
    ∃ (S : Finset (Fin n)) (w' : Fin n → ℝ),
      S.card ≤ Nat.choose (d + 1) 2 ^ 2 ∧
      (∀ k ∈ S, 0 ≤ w' k) ∧
      (∑ k ∈ S, w' k = 1) ∧
      (∑ k ∈ S, (w' k : ℂ) • rankOneProj (tensorPower (x k) 2)) =
        ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2 := by
  classical
  let K := Nat.choose (d + 1) 2
  have hsub_d : d + 2 - 1 = d + 1 := by omega
  have hdim : Module.finrank ℂ (symTensorSubspace d 2) = K := by
    simpa [K, hsub_d] using finrank_symTensorSubspace (t := 2) hd
  let b : Module.Basis (Fin K) ℂ (symTensorSubspace d 2) :=
    Module.finBasisOfFinrankEq ℂ (symTensorSubspace d 2) hdim
  let opToMat : (CTensor d 2 →L[ℂ] CTensor d 2) →ₗ[ℝ] Matrix (Fin K) (Fin K) ℂ :=
    { toFun := fun L ↦ Matrix.of fun p q ↦ inner ℂ (b p : CTensor d 2) (L (b q : CTensor d 2))
      map_add' := fun L₁ L₂ ↦ by ext p q; simp
      map_smul' := fun r L ↦ by
        ext p q
        change inner ℂ (b p : CTensor d 2) (r • L (b q : CTensor d 2)) =
          r • inner ℂ (b p : CTensor d 2) (L (b q : CTensor d 2))
        rw [← algebraMap_smul ℂ r (L (b q : CTensor d 2)), inner_smul_right,
          ← smul_eq_mul, algebraMap_smul] }
  let Φ : (CTensor d 2 →L[ℂ] CTensor d 2) →ₗ[ℝ] (Fin K × Fin K → ℝ) :=
    (hermToReal K).comp opToMat
  have hfinrank : Module.finrank ℝ (Fin K × Fin K → ℝ) = K ^ 2 := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, sq]
  let L_op : Fin n → (CTensor d 2 →L[ℂ] CTensor d 2) :=
    fun k ↦ rankOneProj (tensorPower (x k) 2)
  obtain ⟨S, w', _, hScard, hw'S, hΦ_sum⟩ :=
    exists_conic_caratheodory (Finset.univ : Finset (Fin n)) (fun k ↦ Φ (L_op k)) w
      (fun k _ ↦ hw.2.1 k)
  rw [hfinrank] at hScard
  have hreal_smul_op : ∀ (r : ℝ) (T : CTensor d 2 →L[ℂ] CTensor d 2),
      (r : ℂ) • T = r • T := fun r T ↦ algebraMap_smul ℂ r T
  have hΦ_eq : Φ ((∑ k ∈ S, (w' k : ℂ) • L_op k) -
      ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2) = 0 := by
    rw [map_sub, map_sum]
    simp_rw [hreal_smul_op, map_smul]
    have hfull : (∑ i : Fin n, w i • Φ (L_op i)) = Φ (∑ i : Fin n, w i • L_op i) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (map_smul Φ (w i) (L_op i)).symm
    rw [hΦ_sum, hfull]
    have hdes := hw.2.2.2
    simp_rw [hreal_smul_op] at hdes
    rw [hdes, sub_self]
  let D : CTensor d 2 →L[ℂ] CTensor d 2 :=
    (∑ k ∈ S, (w' k : ℂ) • L_op k) - ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2
  have hD_herm : (opToMat D)ᴴ = opToMat D := by
    have hL_herm : ∀ k : Fin n, (opToMat ((w' k : ℂ) • L_op k))ᴴ =
        opToMat ((w' k : ℂ) • L_op k) := fun k ↦ by
      ext p q
      change star (inner ℂ (b q : CTensor d 2) ((w' k : ℂ) • L_op k (b p : CTensor d 2))) =
        inner ℂ (b p : CTensor d 2) ((w' k : ℂ) • L_op k (b q : CTensor d 2))
      simp only [L_op, rankOneProj_apply, inner_smul_right, star_mul', Complex.star_def,
        Complex.conj_ofReal, inner_conj_symm]
      ring
    have hP_herm : (opToMat (((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2))ᴴ =
        opToMat (((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2) := by
      ext p q
      have hbp : symProjComplex d 2 (b p : CTensor d 2) = (b p : CTensor d 2) :=
        (symTensorSubspace d 2).starProjection_eq_self_iff.mpr (b p).2
      have hbq : symProjComplex d 2 (b q : CTensor d 2) = (b q : CTensor d 2) :=
        (symTensorSubspace d 2).starProjection_eq_self_iff.mpr (b q).2
      change star (inner ℂ (b q : CTensor d 2)
          (((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2 (b p : CTensor d 2))) =
        inner ℂ (b p : CTensor d 2)
          (((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2 (b q : CTensor d 2))
      rw [hbp, hbq, inner_smul_right, inner_smul_right, star_mul', Complex.star_def,
        inner_conj_symm]
      congr 1
      simp
    change (opToMat (_ - _))ᴴ = opToMat (_ - _)
    rw [map_sub, map_sum, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, hP_herm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ hL_herm k
  have hopMat_D : opToMat D = 0 := hermToReal_eq_zero_of_conjTranspose_eq hD_herm hΦ_eq
  have hD_apply : ∀ u : CTensor d 2,
      D u = (∑ k ∈ S, (w' k : ℂ) • L_op k u) -
        ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2 u := fun u ↦ by
    change (∑ k ∈ S, (w' k : ℂ) • L_op k) u - _ = _
    rw [FunLike.coe_sum, Finset.sum_apply]
    rfl
  have hD_mem : ∀ u : CTensor d 2, D u ∈ symTensorSubspace d 2 := fun u ↦ by
    rw [hD_apply u]
    refine Submodule.sub_mem _ (Submodule.sum_mem _ fun k _ ↦ ?_) ?_
    · dsimp only [L_op]
      rw [rankOneProj_apply, smul_smul]
      exact Submodule.smul_mem _ _ (tensorPower_mem_symTensorSubspace (x k) 2)
    · rw [symProjComplex_eq_symmetrizeTensor]
      exact Submodule.smul_mem _ _ (symmetrizeTensor_mem_symTensorSubspace u)
  have hD_orth : ∀ v ∈ (symTensorSubspace d 2)ᗮ, D v = 0 := fun v hv ↦ by
    rw [hD_apply v]
    have h1 : ∀ k ∈ S, (w' k : ℂ) • L_op k v = 0 := fun k _ ↦ by
      dsimp only [L_op]
      rw [rankOneProj_apply]
      have hin0 : inner ℂ (tensorPower (x k) 2) v = 0 :=
        (Submodule.mem_orthogonal _ _).mp hv _ (tensorPower_mem_symTensorSubspace (x k) 2)
      rw [hin0, zero_smul, smul_zero]
    have h2 : ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2 v = 0 := by
      rw [symProjComplex_apply, (symTensorSubspace d 2).starProjection_apply_eq_zero_iff.mpr hv,
        smul_zero]
    rw [Finset.sum_eq_zero h1, h2, sub_zero]
  have hD_sym : ∀ w₀ : symTensorSubspace d 2, D w₀.1 = 0 := fun w₀ ↦ by
    have hin_b : ∀ p q : Fin K, inner ℂ (b p : CTensor d 2) (D (b q : CTensor d 2)) = 0 :=
      fun p q ↦ by
        have h := congrFun (congrFun hopMat_D p) q
        simpa [opToMat] using h
    have hin_w₀_right : ∀ p : Fin K, inner ℂ (b p : CTensor d 2) (D w₀.1) = 0 := fun p ↦ by
      have hw₀_val : w₀.1 = ∑ q : Fin K, b.repr w₀ q • (b q : CTensor d 2) := by
        have h1 := congrArg Subtype.val (b.sum_repr w₀).symm
        rwa [Submodule.coe_sum] at h1
      rw [hw₀_val, map_sum, inner_sum]
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [map_smul, inner_smul_right, hin_b p q, mul_zero]
    let y : symTensorSubspace d 2 := ⟨D w₀.1, hD_mem w₀.1⟩
    have hy_val : y.1 = ∑ p : Fin K, b.repr y p • (b p : CTensor d 2) := by
      have h1 := congrArg Subtype.val (b.sum_repr y).symm
      rwa [Submodule.coe_sum] at h1
    have hself : inner ℂ y.1 (D w₀.1) = 0 := by
      rw [hy_val, sum_inner]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [inner_smul_left, hin_w₀_right p, mul_zero]
    exact inner_self_eq_zero.mp hself
  have hD_zero : D = 0 := by
    ext v f
    have hv_decomp : v = symmetrizeTensor v + (v - symmetrizeTensor v) := (add_sub_cancel _ _).symm
    have hv_val : D v = 0 := by
      rw [hv_decomp, map_add, hD_sym ⟨symmetrizeTensor v, symmetrizeTensor_mem_symTensorSubspace v⟩,
        hD_orth _ (sub_symmetrizeTensor_mem_orthogonal v), add_zero]
    rw [hv_val]
    rfl
  have hop_S : (∑ k ∈ S, (w' k : ℂ) • rankOneProj (tensorPower (x k) 2)) =
      ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2 :=
    sub_eq_zero.mp hD_zero
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let f_op : Fin n → (CTensor d 2 →L[ℂ] CTensor d 2) :=
    fun k ↦ (w' k : ℂ) • rankOneProj (tensorPower (x k) 2)
  have hop_fin : (∑ r : Fin S.card, f_op (eS r).1) =
      ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) • symProjComplex d 2 := by
    rw [(eS.sum_comp (fun s : S ↦ f_op s.1)).trans (Finset.sum_coe_sort S f_op)]
    exact hop_S
  have hw'_sum : ∑ k ∈ S, w' k = 1 := by
    have h1 := sum_weights_eq_one_of_symProj_eq hd (fun r : Fin S.card ↦ hw.1 (eS r).1) hop_fin
    rwa [(eS.sum_comp (fun s : S ↦ w' s.1)).trans (Finset.sum_coe_sort S w')] at h1
  exact ⟨S, w', hScard, hw'S, hw'_sum, hop_S⟩

/-- For every $0 < d$, there exists a weighted complex projective $2$-design in $\mathbb{C}^d$ of
cardinality $\binom{d+1}{2}^2$. -/
theorem cor_weighted2design_caratheodory {d : ℕ} (hd : 0 < d) :
    ∃ (x : Fin (Nat.choose (d + 1) 2 ^ 2) → CSpace d)
      (w : Fin (Nat.choose (d + 1) 2 ^ 2) → ℝ),
      IsWeightedComplexProjectiveTDesign x w 2 := by
  obtain ⟨x₀, w₀, hw₀⟩ := exists_weightedTwoDesign_ebr hd
  have hn_pos : 0 < ebr (depolarizingZ d) := by
    have hsq := (prop_ebrZ_a hd).1
    have hd2 : 0 < d ^ 2 := by positivity
    omega
  obtain ⟨S, w', hScard, hw'S, hw'_sum, hop_S⟩ :=
    cor_weighted2design_caratheodory_subfamily hd hw₀
  let M := Nat.choose (d + 1) 2 ^ 2
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let x : Fin M → CSpace d := fun r ↦
    if hr : r.val < S.card then x₀ (eS ⟨r.val, hr⟩).1 else x₀ ⟨0, hn_pos⟩
  let w : Fin M → ℝ := fun r ↦
    if hr : r.val < S.card then w' (eS ⟨r.val, hr⟩).1 else 0
  have hsum_pad : ∀ {A : Type} [AddCommMonoid A] (F : Fin (ebr (depolarizingZ d)) → A),
      (∑ r : Fin M, if hr : r.val < S.card then F (eS ⟨r.val, hr⟩).1 else 0) =
        ∑ k ∈ S, F k := by
    intro A _ F
    classical
    let emb : Fin S.card ↪ Fin M :=
      ⟨fun i ↦ ⟨i.val, i.isLt.trans_le hScard⟩, fun i j h ↦ Fin.ext (Fin.mk.inj h)⟩
    have hsub : (Finset.univ.map emb : Finset (Fin M)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_map]
      have hterm : ∀ i : Fin S.card,
          (if hr : (emb i).val < S.card then F (eS ⟨(emb i).val, hr⟩).1 else 0) = F (eS i).1 :=
        fun i ↦ by
          have hi : (emb i).val < S.card := i.isLt
          simp only [hi, ↓reduceDIte]
          rfl
      simp_rw [hterm]
      exact (eS.sum_comp (fun s : S ↦ F s.1)).trans (Finset.sum_coe_sort S F)
    · intro r _ hr_not
      have hnot_lt : ¬ r.val < S.card := fun hlt ↦
        hr_not (Finset.mem_map.mpr ⟨⟨r.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp only [hnot_lt, ↓reduceDIte]
  refine ⟨x, w, ?_, ?_, ?_, ?_⟩
  · intro r
    dsimp [x]
    split_ifs with hr
    · exact hw₀.1 _
    · exact hw₀.1 _
  · intro r
    dsimp [w]
    split_ifs with hr
    · exact hw'S _ (eS ⟨r.val, hr⟩).2
    · exact le_rfl
  · exact (hsum_pad w').trans hw'_sum
  · let F_op : Fin (ebr (depolarizingZ d)) → (CTensor d 2 →L[ℂ] CTensor d 2) :=
      fun k ↦ (w' k : ℂ) • rankOneProj (tensorPower (x₀ k) 2)
    have hop_pad : (∑ r : Fin M, (w r : ℂ) • rankOneProj (tensorPower (x r) 2)) =
        ∑ r : Fin M, if hr : r.val < S.card then F_op (eS ⟨r.val, hr⟩).1 else 0 :=
      Finset.sum_congr rfl fun r _ ↦ by
        dsimp [x, w, F_op]
        split_ifs <;> simp
    rw [hop_pad, hsum_pad F_op]
    exact hop_S

/-- For every $d \in \mathbb{N}$, the entanglement breaking rank of $\mathfrak{Z}_d$ satisfies
$\mathrm{ebr}(\mathfrak{Z}_d) \le \binom{d+1}{2}^2$. -/
theorem ebr_depolarizingZ_le_choose_sq (d : ℕ) :
    ebr (depolarizingZ d) ≤ Nat.choose (d + 1) 2 ^ 2 := by
  rcases eq_or_ne d 0 with rfl | hd0
  · simp [ebr_depolarizingZ_zero]
  · obtain ⟨_, _, hw⟩ := cor_weighted2design_caratheodory (Nat.pos_of_ne_zero hd0)
    exact ebr_depolarizingZ_le_of_weightedTwoDesign (Nat.pos_of_ne_zero hd0) hw

end Papers.arxiv_2101_11756
