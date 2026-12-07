module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Mohit Pal, Pantelimon
   Stanica, "Boomerang uniformity of a class of power maps", arXiv:2105.04284 (v3),
   https://arxiv.org/abs/2105.04284, DOI: https://doi.org/10.1007/s10623-021-00944-x. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2105_04284.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.FieldTheory.Finite.Basic

/-!
# DDT–BCT Inequalities and Boomerang Uniformity of APN Functions

This module establishes the general relationship between Difference Distribution Table (DDT)
entries and Boomerang Connectivity Table (BCT) entries over finite fields of characteristic $2$,
characterizes almost perfect nonlinear (APN) permutations via boomerang uniformity $2$, proves
that every APN function over $\mathbb{F}_{2^n}$ ($n \ge 2$) has boomerang uniformity $2$, provides
the boundary counterexample over $\mathbb{F}_2$ ($n = 1$), and exhibits explicit non-vacuity
witnesses on $\mathbb{F}_8$ and $\mathbb{F}_4$. All results are proved unconditionally under
standard Lean axioms via canonical `PaperLib.FieldTheory.Finite.BoomerangUniformity` and
`PaperLib.FieldTheory.Finite.DifferentialUniformity` theorems.

## Main declarations

- `Papers.arxiv_2105_04284.ddtEntry_le_bctEntry`: $\Delta_f(a, b) \le \mathcal{B}_f(a, b)$ for
  all $f : F \to F$ and $a, b \in F$.
- `Papers.arxiv_2105_04284.diffUniformity_le_boomerangUniformity_of_bijective`:
  $\Delta_f \le \mathcal{B}_f$ for every permutation $f : F \to F$.
- `Papers.arxiv_2105_04284.bctEntry_eq_ddtEntry_of_isAPN`: $\mathcal{B}_f(a, b) = \Delta_f(a, b)$
  for all $a, b \in F^*$ when $f$ is APN.
- `Papers.arxiv_2105_04284.bctEntry_eq_ddtEntry_of_bijective_of_isAPN`: BCT–DDT equality for
  APN permutations via the inverse-permutation BCT characterization.
- `Papers.arxiv_2105_04284.isAPN_of_bijective_of_boomerangUniformity_eq_two`: any bijection $f$
  with $\mathcal{B}_f = 2$ is APN.
- `Papers.arxiv_2105_04284.boomerangUniformity_le_two_of_isAPN`: $\mathcal{B}_f \le 2$ for every
  APN function $f$.
- `Papers.arxiv_2105_04284.boomerangUniformity_eq_two_of_isAPN`: $\mathcal{B}_f = 2$ for every
  APN function $f$ when $4 \le \lvert F \rvert$.
- `Papers.arxiv_2105_04284.boomerangUniformity_eq_two_of_isAPN_dim`: $\mathcal{B}_f = 2$ for
  every APN function $f$ over $\mathbb{F}_{2^n}$ when $n \ge 2$ (repaired Theorem 3.8
  `\label{P2}`).
- `Papers.arxiv_2105_04284.counterexample_theorem_P2_gf2`: the zero map on $\mathbb{F}_2$ is
  APN ($\Delta_f = 2$) with boomerang uniformity $\mathcal{B}_f = 0$.
- `Papers.arxiv_2105_04284.theorem_P2_disproof`: explicit negation of the unrestricted
  Theorem 3.8 over all $\mathbb{F}_{2^n}$ ($n \ge 1$).
- `Papers.arxiv_2105_04284.theorem_P2_standing_nonvacuity`: standing-hypothesis non-vacuity
  witnesses for Theorem 3.8 at $n = 1$ ($\mathbb{F}_2$) and $n = 3$ ($\mathbb{F}_8$).
- `Papers.arxiv_2105_04284.witness_apn_perm_gf8_cube`: the cube map $x \mapsto x^3$ on
  $\mathbb{F}_8$ is an APN permutation with boomerang uniformity $2$.
- `Papers.arxiv_2105_04284.witness_apn_gf4_cube`: the cube map $x \mapsto x^3$ on $\mathbb{F}_4$
  is a non-bijective APN function with boomerang uniformity $2$.

## Source correspondence

- `main.tex` line 94 (Section 1, Cid et al. / Mesnager et al.
  inequality $\Delta_f \le \mathcal{B}_f$ for permutations), lines 377–379 (`\label{LL1}`,
  Lemma 3.5), lines 381–383 (`\label{LL2}`, Lemma 3.6), lines 387–403 (Proposition 3.7), and
  lines 406–446 (`\label{P2}`, Theorem 3.8).

## Formalization notes

- For $n = 1$ ($\lvert F \rvert = 2$), the zero function on $\mathbb{F}_2$ is APN while its
  boomerang uniformity is $0$ rather than $2$; see `## Formalization Notes` and
  `## Refuted Key Results` in `Papers/arxiv_2105_04284/README.md`.
-/

namespace Papers.arxiv_2105_04284

public section

section APNProperties

variable {F : Type*} [Field F] [Finite F]

/-- Every DDT entry $\Delta_f(a, b)$ is bounded above by the corresponding BCT entry
$\mathcal{B}_f(a, b)$ over a finite field of characteristic $2$. -/
theorem ddtEntry_le_bctEntry [CharP F 2] (f : F → F) (a b : F) :
    ddtEntry f a b ≤ bctEntry f a b :=
  Function.diffTableCount_le_boomerangTableCount
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero f a b

/-- For any permutation $f$ on a finite field of characteristic $2$, the differential uniformity
is at most the boomerang uniformity: $\Delta_f \le \mathcal{B}_f$. -/
theorem diffUniformity_le_boomerangUniformity_of_bijective [CharP F 2] {f : F → F}
    (hbij : Function.Bijective f) :
    diffUniformity f ≤ boomerangUniformity f :=
  Function.differentialUniformity_le_boomerangUniformity_of_bijective
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero hbij

/-- Away from the first row and first column ($a \neq 0$ and $b \neq 0$), the BCT entries of an
APN function over a finite field of characteristic $2$ coincide with its DDT entries. -/
theorem bctEntry_eq_ddtEntry_of_isAPN [CharP F 2] {f : F → F} (hf : IsAPN f)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    bctEntry f a b = ddtEntry f a b :=
  Function.boomerangTableCount_eq_diffTableCount_of_isAPN
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero hf ha hb

/-- For an APN permutation over a finite field of characteristic $2$, the BCT entries equal the
DDT entries outside the first row and first column, proved via the inverse-permutation BCT
characterization. -/
theorem bctEntry_eq_ddtEntry_of_bijective_of_isAPN [CharP F 2] {f : F → F}
    (hbij : Function.Bijective f) (hf : IsAPN f) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    bctEntry f a b = ddtEntry f a b :=
  Function.boomerangTableCount_eq_diffTableCount_of_equiv_of_isAPN
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero (Equiv.ofBijective f hbij) hf ha hb

/-- Any bijection on a finite field of characteristic $2$ whose boomerang uniformity equals $2$
is APN. -/
theorem isAPN_of_bijective_of_boomerangUniformity_eq_two [CharP F 2] {f : F → F}
    (hbij : Function.Bijective f) (hb : boomerangUniformity f = 2) :
    IsAPN f :=
  Function.isAPN_of_bijective_of_boomerangUniformity_eq_two
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero hbij hb

/-- Every APN function over a finite field of characteristic $2$ has boomerang uniformity at
most $2$. -/
theorem boomerangUniformity_le_two_of_isAPN [CharP F 2] {f : F → F} (hf : IsAPN f) :
    boomerangUniformity f ≤ 2 :=
  Function.boomerangUniformity_le_two_of_isAPN
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero hf

/-- Every APN function over a finite field of characteristic $2$ with at least four elements
has boomerang uniformity equal to $2$. -/
theorem boomerangUniformity_eq_two_of_isAPN [CharP F 2] (hcard : 4 ≤ Nat.card F)
    {f : F → F} (hf : IsAPN f) :
    boomerangUniformity f = 2 :=
  Function.boomerangUniformity_eq_two_of_isAPN
    CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero hcard hf

/-- Every APN function over $\mathbb{F}_{2^n}$ ($n \ge 2$) has boomerang uniformity equal to
$2$ (repaired Theorem 3.8 `\label{P2}`). -/
theorem boomerangUniformity_eq_two_of_isAPN_dim {n : ℕ} (hn : 2 ≤ n)
    (hcard : Nat.card F = 2 ^ n) {f : F → F} (hf : IsAPN f) :
    boomerangUniformity f = 2 := by
  let _ := Fintype.ofFinite F
  have hchar : CharP F 2 := by
    apply ringChar.of_eq
    rw [FiniteField.even_card_iff_char_two, ← Nat.card_eq_fintype_card, hcard]
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ, Nat.mul_mod_left]
  have hcard4 : 4 ≤ Nat.card F := by
    rw [hcard]
    calc
      4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  exact boomerangUniformity_eq_two_of_isAPN hcard4 hf

end APNProperties

section CounterexampleAndWitnesses

/-- On $\mathbb{F}_2$, the constant zero function is APN ($\Delta_f = 2$) while its boomerang
uniformity is $\mathcal{B}_f = 0$. -/
theorem counterexample_theorem_P2_gf2 :
    IsAPN (fun _ : GaloisField 2 1 ↦ (0 : GaloisField 2 1)) ∧
      boomerangUniformity (fun _ : GaloisField 2 1 ↦ (0 : GaloisField 2 1)) = 0 := by
  let _ := Fintype.ofFinite (GaloisField 2 1)
  let K := GaloisField 2 1
  let f : K → K := fun _ ↦ 0
  have hcardK : Nat.card K = 2 := by
    change Nat.card (GaloisField 2 1) = 2
    rw [Nat.card_eq_fintype_card]
    simpa using GaloisField.card 2 1 one_ne_zero
  refine ⟨?_, ?_⟩
  · rw [isAPN_iff]
    refine le_antisymm ?_ ?_
    · rw [diffUniformity_le_iff]
      intro a _ b
      rw [ddtEntry_def]
      by_cases hb : b = 0
      · subst hb
        have e : {x : K // derivative f a x = 0} ≃ K :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, by simp [f]⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr e, hcardK]
      · have hempty : IsEmpty {x : K // derivative f a x = b} :=
          ⟨fun ⟨x, hx⟩ ↦ hb (by simpa [f] using hx.symm)⟩
        rw [Nat.card_eq_zero.2 (Or.inl hempty)]
        exact Nat.zero_le 2
    · have h10 : ddtEntry f 1 0 = 2 := by
        rw [ddtEntry_def]
        have e : {x : K // derivative f 1 x = 0} ≃ K :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, by simp [f]⟩
            left_inv := fun ⟨_, _⟩ ↦ rfl
            right_inv := fun _ ↦ rfl }
        rw [Nat.card_congr e, hcardK]
      calc
        2 = ddtEntry f 1 0 := h10.symm
        _ ≤ diffUniformity f := ddtEntry_le_diffUniformity f one_ne_zero 0
  · refine Nat.eq_zero_of_le_zero ?_
    rw [boomerangUniformity_le_iff]
    intro a _ b hb
    rw [bctEntry_eq_card_add_charTwo]
    have hempty : IsEmpty {p : K × K // f p.1 + f p.2 = b ∧ f (p.1 + a) + f (p.2 + a) = b} :=
      ⟨fun ⟨_, h1, _⟩ ↦ hb (by simpa [f] using h1.symm)⟩
    rw [Nat.card_eq_zero.2 (Or.inl hempty)]

/-- Explicit non-vacuity witness for APN permutations of boomerang uniformity $2$: the cube map
$x \mapsto x^3$ on $\mathbb{F}_8$ is bijective, APN, and has boomerang uniformity $2$. -/
theorem witness_apn_perm_gf8_cube :
    Function.Bijective (fun x : GaloisField 2 3 ↦ x ^ 3) ∧
      IsAPN (fun x : GaloisField 2 3 ↦ x ^ 3) ∧
      boomerangUniformity (fun x : GaloisField 2 3 ↦ x ^ 3) = 2 := by
  let _ := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 8 := by
    simpa using GaloisField.card 2 3 (by decide)
  have hpow8 : ∀ x : GaloisField 2 3, x ^ 8 = x := fun x ↦ by
    simpa [hcard] using FiniteField.pow_card x
  have hpow15 : ∀ x : GaloisField 2 3, x ^ 15 = x := fun x ↦ by
    calc
      x ^ 15 = x ^ 8 * x ^ 7 := by ring
      _ = x * x ^ 7 := by rw [hpow8]
      _ = x ^ 8 := by ring
      _ = x := hpow8 x
  have hbij : Function.Bijective (fun x : GaloisField 2 3 ↦ x ^ 3) := by
    refine Function.bijective_iff_has_inverse.2 ⟨fun x ↦ x ^ 5, ?_, ?_⟩
    · intro x
      simpa [← pow_mul] using hpow15 x
    · intro x
      simpa [← pow_mul] using hpow15 x
  have hapn : IsAPN (fun x : GaloisField 2 3 ↦ x ^ 3) :=
    FiniteField.isAPN_cube
  have hcard4 : 4 ≤ Nat.card (GaloisField 2 3) := by
    rw [Nat.card_eq_fintype_card, hcard]
    omega
  exact ⟨hbij, hapn, boomerangUniformity_eq_two_of_isAPN hcard4 hapn⟩

/-- Explicit non-vacuity witness for non-bijective APN functions of boomerang uniformity $2$:
the cube map $x \mapsto x^3$ on $\mathbb{F}_4$ is not bijective, is APN, and has boomerang
uniformity $2$. -/
theorem witness_apn_gf4_cube :
    ¬ Function.Bijective (fun x : GaloisField 2 2 ↦ x ^ 3) ∧
      IsAPN (fun x : GaloisField 2 2 ↦ x ^ 3) ∧
      boomerangUniformity (fun x : GaloisField 2 2 ↦ x ^ 3) = 2 := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  classical
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    simpa using GaloisField.card 2 2 (by decide)
  have hex : ∃ x : GaloisField 2 2, x ≠ 0 ∧ x ≠ 1 := by
    by_contra! hall
    have hsub : (Finset.univ : Finset (GaloisField 2 2)) ⊆ {0, 1} := by
      intro x _
      rcases eq_or_ne x 0 with rfl | hx0
      · simp
      · simp [hall x hx0]
    have hle : Fintype.card (GaloisField 2 2) ≤ ({0, 1} : Finset (GaloisField 2 2)).card :=
      Finset.card_le_card hsub
    have hcard01 : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
    omega
  have hnotbij : ¬ Function.Bijective (fun x : GaloisField 2 2 ↦ x ^ 3) := by
    intro hbij
    obtain ⟨x, hx0, hx1⟩ := hex
    have hx3 : x ^ 3 = 1 := by
      simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx0
    have h13 : (1 : GaloisField 2 2) ^ 3 = 1 := one_pow 3
    exact hx1 (hbij.injective (hx3.trans h13.symm))
  have hapn : IsAPN (fun x : GaloisField 2 2 ↦ x ^ 3) :=
    FiniteField.isAPN_cube_galoisField_two_two
  have hcard4 : 4 ≤ Nat.card (GaloisField 2 2) := by
    rw [Nat.card_eq_fintype_card, hcard]
  exact ⟨hnotbij, hapn, boomerangUniformity_eq_two_of_isAPN hcard4 hapn⟩

/-- Explicit universal refutation of unrestricted Theorem 3.8 over all finite
fields $\mathbb{F}_{2^n}$ ($n \ge 1$): it is false that every APN function over a finite field
of cardinality $2^n$ ($n \ge 1$) has boomerang uniformity $2$, witnessed at $n = 1$ by the
constant zero function on $\mathbb{F}_2$. -/
theorem theorem_P2_disproof :
    ¬ ∀ (n : ℕ), 1 ≤ n →
      ∀ (F : Type) [Field F] [Finite F],
        Nat.card F = 2 ^ n →
        ∀ f : F → F, IsAPN f → boomerangUniformity f = 2 := by
  intro h
  obtain ⟨hapn, hbu⟩ := counterexample_theorem_P2_gf2
  have hcard : Nat.card (GaloisField 2 1) = 2 ^ 1 := by
    let _ := Fintype.ofFinite (GaloisField 2 1)
    rw [Nat.card_eq_fintype_card]
    simpa using GaloisField.card 2 1 one_ne_zero
  have h2 := h 1 le_rfl (GaloisField 2 1) hcard (fun _ ↦ 0) hapn
  omega

/-- Standing-hypothesis non-vacuity witnesses for Theorem 3.8: the standing
hypotheses $n \ge 1$, $\lvert F \rvert = 2^n$, and `IsAPN f` are jointly satisfiable both at the
boundary $n = 1$ ($\mathbb{F}_2$, where $\mathcal{B}_f = 0$) and at $n = 3$ ($\mathbb{F}_8$, where
$x \mapsto x^3$ is an APN permutation with $\mathcal{B}_f = 2$). -/
theorem theorem_P2_standing_nonvacuity :
    (∃ (n : ℕ) (f : GaloisField 2 n → GaloisField 2 n),
      1 ≤ n ∧ Nat.card (GaloisField 2 n) = 2 ^ n ∧ IsAPN f ∧
        boomerangUniformity f = 0) ∧
    (∃ (n : ℕ) (f : GaloisField 2 n → GaloisField 2 n),
      2 ≤ n ∧ Nat.card (GaloisField 2 n) = 2 ^ n ∧ Function.Bijective f ∧ IsAPN f ∧
        boomerangUniformity f = 2) := by
  refine ⟨⟨1, fun _ ↦ 0, le_rfl, ?_, counterexample_theorem_P2_gf2⟩,
    ⟨3, fun x ↦ x ^ 3, by decide, ?_, witness_apn_perm_gf8_cube⟩⟩
  · let _ := Fintype.ofFinite (GaloisField 2 1)
    rw [Nat.card_eq_fintype_card]
    simpa using GaloisField.card 2 1 one_ne_zero
  · let _ := Fintype.ofFinite (GaloisField 2 3)
    rw [Nat.card_eq_fintype_card]
    simpa using GaloisField.card 2 3 (by decide)

end CounterexampleAndWitnesses

end

end Papers.arxiv_2105_04284
