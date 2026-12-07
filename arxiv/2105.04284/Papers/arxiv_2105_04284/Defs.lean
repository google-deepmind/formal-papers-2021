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

public import PaperLib.FieldTheory.Finite.BoomerangUniformity

import Mathlib.Algebra.CharP.Two

/-!
# Definitions for Differential and Boomerang Uniformity

Binds the paper's notation for directional derivatives, Difference Distribution Table (DDT)
entries, differential uniformity, perfect nonlinear (PN) and almost perfect nonlinear (APN)
functions, Boomerang Connectivity Table (BCT) entries, boomerang uniformity, and locally-APN
functions to `PaperLib.FieldTheory.Finite.DifferentialUniformity` and
`PaperLib.FieldTheory.Finite.BoomerangUniformity`, and recalls basic characteristic-`2` and
power-map scaling identities.

## Main declarations

- `derivative`, `ddtEntry`, `diffUniformity`, `IsPN`, `IsAPN`: transparent abbreviations for
  `Function.addDeriv`, `Function.diffTableCount`, `Function.differentialUniformity`,
  `Function.IsDiffUniform 1`, and `Function.IsAPN`.
- `bctEntry`, `boomerangUniformity`, `IsLocallyAPN`: transparent abbreviations for
  `Function.boomerangTableCount`, `Function.boomerangUniformity`, and `Function.IsLocallyAPN`.
- `even_diffUniformity`, `two_le_diffUniformity`, `not_isPN_of_charTwo`: evenness of $\Delta_f$,
  the lower bound $\Delta_f \ge 2$, and nonexistence of PN maps in characteristic~$2$.
- `bctEntry_eq_card_symm_of_bijective`: inverse-permutation reformulation of BCT entries in
  characteristic~$2$.

## Source correspondence & formalization notes

- `main.tex` (`\eqref{ddt}`, `\eqref{bs}`); see
  `## Formalization Notes` in `Papers/arxiv_2105_04284/README.md` for $n = 1$ in Theorem 3.8
  `\label{P2}`.
-/

namespace Papers.arxiv_2105_04284

public section

/-! ### Canonical Carrier Abbreviations -/

/-- Directional derivative $D_\varepsilon f(x)$ of $f : F \to F$. -/
abbrev derivative {F : Type*} [Add F] [Sub F] (f : F → F) (ε x : F) : F :=
  Function.addDeriv f ε x

/-- Difference Distribution Table (DDT) entry $\Delta_f(a, b)$ of $f : F \to F$. -/
noncomputable abbrev ddtEntry {F : Type*} [Add F] [Sub F] (f : F → F) (a b : F) : ℕ :=
  Function.diffTableCount f a b

/-- Differential uniformity $\Delta_f$ of $f : F \to F$. -/
noncomputable abbrev diffUniformity {F : Type*} [Add F] [Zero F] [Sub F] (f : F → F) : ℕ :=
  Function.differentialUniformity f

/-- Perfect nonlinear (PN) predicate $\Delta_f = 1$ on nontrivial domains. -/
abbrev IsPN {F : Type*} [Add F] [Zero F] [Sub F] (f : F → F) : Prop :=
  Function.IsDiffUniform 1 f

/-- Almost perfect nonlinear (APN) predicate $\Delta_f = 2$ on nontrivial domains. -/
abbrev IsAPN {F : Type*} [Add F] [Zero F] [Sub F] (f : F → F) : Prop :=
  Function.IsAPN f

/-- Boomerang Connectivity Table (BCT) entry $\mathcal{B}_f(a, b)$ of $f : F \to F$. -/
noncomputable abbrev bctEntry {F : Type*} [Add F] [Sub F] (f : F → F) (a b : F) : ℕ :=
  Function.boomerangTableCount f a b

/-- Boomerang uniformity $\mathcal{B}_f$ of $f : F \to F$. -/
noncomputable abbrev boomerangUniformity {F : Type*} [Add F] [Zero F] [Sub F] (f : F → F) : ℕ :=
  Function.boomerangUniformity f

/-- Locally-APN predicate: $\Delta_f(1, b) \le 2$ for all $b \in F \setminus \{0, 1\}$. -/
abbrev IsLocallyAPN {F : Type*} [Field F] (f : F → F) : Prop :=
  Function.IsLocallyAPN f

/-! ### Characteristic-2 Derivative Bridge Lemmas -/

section Derivative

variable {F : Type*}

theorem derivative_apply_charTwo [NonAssocRing F] [CharP F 2] (f : F → F) (ε x : F) :
    derivative f ε x = f (x + ε) + f x :=
  Function.addDeriv_eq_add_charTwo f ε x

theorem derivative_zero [AddGroup F] (f : F → F) (x : F) : derivative f 0 x = 0 :=
  Function.addDeriv_zero f x

theorem derivative_add_right [NonAssocRing F] [CharP F 2] (f : F → F) (a x : F) :
    derivative f a (x + a) = derivative f a x :=
  Function.addDeriv_add_self CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero f a x

theorem derivative_eq_zero_iff [AddGroup F] (f : F → F) (a x : F) :
    derivative f a x = 0 ↔ f (x + a) = f x := by
  simp [derivative, sub_eq_zero]

end Derivative

/-! ### DDT and Differential Uniformity Recalls -/

section DDT

variable {F : Type*}

theorem ddtEntry_def [Add F] [Sub F] (f : F → F) (a b : F) :
    ddtEntry f a b = Nat.card {x : F // derivative f a x = b} :=
  Function.diffTableCount_def f a b

theorem ddtEntry_eq_card_filter [Add F] [Sub F] [Fintype F] [DecidableEq F]
    (f : F → F) (a b : F) :
    ddtEntry f a b = (Finset.univ.filter fun x : F ↦ derivative f a x = b).card :=
  Function.diffTableCount_eq_card_filter f a b

theorem ddtEntry_le_card [Add F] [Sub F] [Finite F] (f : F → F) (a b : F) :
    ddtEntry f a b ≤ Nat.card F :=
  Function.diffTableCount_le_card f a b

theorem sum_ddtEntry_eq_card [Add F] [Sub F] [Fintype F] (f : F → F) (a : F) :
    ∑ b : F, ddtEntry f a b = Fintype.card F :=
  Function.sum_diffTableCount_eq_card f a

theorem ddtEntry_zero_right_eq_zero_of_injective [AddGroup F] {f : F → F}
    (hf : Function.Injective f) {a : F} (ha : a ≠ 0) :
    ddtEntry f a 0 = 0 :=
  Function.diffTableCount_zero_right_eq_zero_of_injective hf ha

theorem even_ddtEntry [NonAssocRing F] [Finite F] [CharP F 2]
    (f : F → F) {a : F} (ha : a ≠ 0) (b : F) :
    Even (ddtEntry f a b) :=
  Function.even_diffTableCount CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero f ha b

/-- Over a finite nontrivial ring of characteristic `2`, $\Delta_f$ is always even. -/
theorem even_diffUniformity [NonAssocRing F] [Finite F] [Nontrivial F] [CharP F 2] (f : F → F) :
    Even (diffUniformity f) :=
  Function.even_differentialUniformity CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero f

/-- Over a finite nontrivial ring of characteristic `2`, $\Delta_f \ge 2$. -/
theorem two_le_diffUniformity [NonAssocRing F] [Finite F] [Nontrivial F] [CharP F 2] (f : F → F) :
    2 ≤ diffUniformity f :=
  Function.two_le_differentialUniformity CharTwo.add_self_eq_zero CharTwo.add_self_eq_zero f

/-- Over a finite field of characteristic `2`, no function is perfect nonlinear (PN). -/
theorem not_isPN_of_charTwo [Field F] [Finite F] [CharP F 2] (f : F → F) : ¬ IsPN f := by
  intro h
  have h2 := two_le_diffUniformity f
  have h1 : diffUniformity f = 1 := h.2
  omega

theorem ddtEntry_le_diffUniformity [Add F] [Zero F] [Sub F] [Finite F]
    (f : F → F) {a : F} (ha : a ≠ 0) (b : F) :
    ddtEntry f a b ≤ diffUniformity f :=
  Function.le_differentialUniformity f ha b

theorem diffUniformity_le_iff [Add F] [Zero F] [Sub F] [Finite F] (f : F → F) (k : ℕ) :
    diffUniformity f ≤ k ↔ ∀ a : F, a ≠ 0 → ∀ b : F, ddtEntry f a b ≤ k :=
  Function.differentialUniformity_le_iff f k

theorem exists_ddtEntry_eq_diffUniformity [Add F] [Zero F] [Sub F]
    [Finite F] [Nontrivial F] (f : F → F) :
    ∃ a : F, a ≠ 0 ∧ ∃ b : F, ddtEntry f a b = diffUniformity f :=
  Function.exists_diffTableCount_eq_differentialUniformity f

theorem isPN_iff [Field F] (f : F → F) : IsPN f ↔ diffUniformity f = 1 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

theorem isAPN_iff [Field F] (f : F → F) : IsAPN f ↔ diffUniformity f = 2 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨inferInstance, h⟩⟩

theorem isAPN_iff_forall_ddtEntry_le_two [Field F] [Finite F] [CharP F 2] (f : F → F) :
    IsAPN f ↔ ∀ a : F, a ≠ 0 → ∀ b : F, ddtEntry f a b ≤ 2 :=
  Function.isAPN_iff_forall_diffTableCount_le_two CharTwo.add_self_eq_zero
    CharTwo.add_self_eq_zero

end DDT

/-! ### BCT, Boomerang Uniformity, and Locally-APN Recalls -/

section BCT

variable {F : Type*}

theorem bctEntry_def [Add F] [Sub F] (f : F → F) (a b : F) :
    bctEntry f a b =
      Nat.card {p : F × F // f p.2 - f p.1 = b ∧ f (p.2 + a) - f (p.1 + a) = b} :=
  Function.boomerangTableCount_def f a b

theorem bctEntry_eq_card_add_charTwo [NonAssocRing F] [CharP F 2] (f : F → F) (a b : F) :
    bctEntry f a b =
      Nat.card {p : F × F // f p.1 + f p.2 = b ∧ f (p.1 + a) + f (p.2 + a) = b} :=
  Function.boomerangTableCount_eq_card_add_charTwo f a b

/-- For a permutation $f : F \to F$ over a ring of characteristic `2`, the two-variable BCT
system coincides with the inverse-map formulation
$f^{-1}(f(x) + b) + f^{-1}(f(x + a) + b) = a$. -/
theorem bctEntry_eq_card_symm_of_bijective [NonAssocRing F] [CharP F 2] {f : F → F}
    (hf : Function.Bijective f) (a b : F) :
    bctEntry f a b =
      Nat.card {x : F //
        (Equiv.ofBijective f hf).symm (f x + b) +
          (Equiv.ofBijective f hf).symm (f (x + a) + b) = a} :=
  Function.boomerangTableCount_eq_card_symm_add CharTwo.add_self_eq_zero
    (Equiv.ofBijective f hf) a b

theorem bctEntry_le_boomerangUniformity [Add F] [Zero F] [Sub F] [Finite F]
    (f : F → F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    bctEntry f a b ≤ boomerangUniformity f :=
  Function.le_boomerangUniformity f ha hb

theorem boomerangUniformity_le_iff [Add F] [Zero F] [Sub F] [Finite F] (f : F → F) (k : ℕ) :
    boomerangUniformity f ≤ k ↔ ∀ a : F, a ≠ 0 → ∀ b : F, b ≠ 0 → bctEntry f a b ≤ k :=
  Function.boomerangUniformity_le_iff f k

theorem exists_bctEntry_eq_boomerangUniformity [Add F] [Zero F] [Sub F]
    [Finite F] [Nontrivial F] (f : F → F) :
    ∃ a : F, a ≠ 0 ∧ ∃ b : F, b ≠ 0 ∧ bctEntry f a b = boomerangUniformity f :=
  Function.exists_boomerangTableCount_eq_boomerangUniformity f

theorem isLocallyAPN_iff [Field F] (f : F → F) :
    IsLocallyAPN f ↔ ∀ b : F, b ≠ 0 → b ≠ 1 → ddtEntry f 1 b ≤ 2 :=
  Function.isLocallyAPN_iff f

end BCT

/-! ### Power-Map Scaling Recalls -/

section PowerMapScaling

variable {F : Type*} [Field F]

theorem ddtEntry_pow_eq_ddtEntry_one (d : ℕ) {a : F} (ha : a ≠ 0) (b : F) :
    ddtEntry (fun x : F ↦ x ^ d) a b = ddtEntry (fun x : F ↦ x ^ d) 1 (b / a ^ d) :=
  Function.diffTableCount_pow_eq_one d ha b

theorem diffUniformity_pow_le_iff [Finite F] (d k : ℕ) :
    diffUniformity (fun x : F ↦ x ^ d) ≤ k ↔
      ∀ b : F, ddtEntry (fun x : F ↦ x ^ d) 1 b ≤ k :=
  Function.differentialUniformity_pow_le_iff d k

theorem bctEntry_pow_eq_bctEntry_one (d : ℕ) {a : F} (ha : a ≠ 0) (b : F) :
    bctEntry (fun x : F ↦ x ^ d) a b = bctEntry (fun x : F ↦ x ^ d) 1 (b / a ^ d) :=
  Function.boomerangTableCount_pow_eq_one d ha b

theorem boomerangUniformity_pow_le_iff [Finite F] (d k : ℕ) :
    boomerangUniformity (fun x : F ↦ x ^ d) ≤ k ↔
      ∀ b : F, b ≠ 0 → bctEntry (fun x : F ↦ x ^ d) 1 b ≤ k :=
  Function.boomerangUniformity_pow_le_iff d k

end PowerMapScaling

end

end Papers.arxiv_2105_04284
