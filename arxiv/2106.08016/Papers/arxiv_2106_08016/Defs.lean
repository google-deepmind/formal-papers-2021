module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruscinski, Ryohei Fujii, Gen
   Kimura, Hiromichi Ohno, "Constraints for the spectra of generators of quantum dynamical
   semigroups", arXiv:2106.08016 (v2), https://arxiv.org/abs/2106.08016, DOI:
   https://doi.org/10.1016/j.laa.2021.08.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralSet
public import PaperLib.Analysis.OperatorSpace.LindbladGenerator
public import PaperLib.RingTheory.Noncommutative.PrimeInvolution.Basic
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.Analysis.Matrix.BottcherWenzel

/-!
# Core Definitions for Relaxation Bounds of Quantum Dynamical Semigroup Generators

This module defines the core paper-specific objects from Chruściński–Fujii–Kimura–Ohno,
*Constraints for the spectra of generators of quantum dynamical semigroups*
(`RFunctDynamicalSemigroup_LAA.tex`, `arXiv:2106.08016v2`),
strictly inside `namespace Papers.arxiv_2106_08016`, building on canonical carriers from
`Mathlib`, `TauCeti`, and `PaperLib`:

- `relaxationFunctional`: the real-valued $r$-function
  $$r(A, B) = \frac{1}{2}\bigl(\langle [B, A], B A \rangle +
  \langle [B, A^\ast], B A^\ast \rangle\bigr)$$
  with respect to the Hilbert–Schmidt inner product $\langle X, Y \rangle = \mathrm{tr}(X^\ast Y)$.
- `relaxationRateMultiset`: the multiset of $n^2 - 1$ reduced relaxation rates
  $\Gamma_\alpha = -\mathrm{Re}\,\lambda_\alpha$ obtained by erasing one trivial zero eigenvalue
  from
  $\chi_{\mathcal{L}}$.
- `IsUniversalRelaxationBound` and `optimalRelaxationBound`: the universal complete-positivity
  relaxation-rate bound predicate and optimal constant $r_{\mathrm{opt}}(n)$.
- `CKKSOptimalRelaxationConjecture`: the open conjecture $r_{\mathrm{opt}}(n) = 1 / n$ ($n \ge 2$).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

section RelaxationFunctionalDefs

variable {n : Type*} [Fintype n]

/-- The **relaxation functional** ($r$-function) of Chruściński–Fujii–Kimura–Ohno:
$$r(A, B) = \frac{1}{2}\bigl(\langle [B, A], B A \rangle +
\langle [B, A^\ast], B A^\ast \rangle\bigr).$$ -/
def relaxationFunctional (A B : Matrix n n ℂ) : ℝ :=
  ((1 / 2 : ℂ) * (⟪B * A - A * B, B * A⟫_ℂ + ⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ)).re

/-- Definitional expansion of `relaxationFunctional`. -/
theorem relaxationFunctional_def (A B : Matrix n n ℂ) :
    relaxationFunctional A B =
      ((1 / 2 : ℂ) * (⟪B * A - A * B, B * A⟫_ℂ + ⟪B * Aᴴ - Aᴴ * B, B * Aᴴ⟫_ℂ)).re :=
  by rfl

/-- With `A = 0`, `relaxationFunctional 0 B = 0`. -/
@[simp, grind =]
theorem relaxationFunctional_zero_left (B : Matrix n n ℂ) :
    relaxationFunctional 0 B = 0 := by
  simp [relaxationFunctional_def]

/-- With `B = 0`, `relaxationFunctional A 0 = 0`. -/
@[simp, grind =]
theorem relaxationFunctional_zero_right (A : Matrix n n ℂ) :
    relaxationFunctional A 0 = 0 := by
  simp [relaxationFunctional_def]

/-- Conjugating the first argument leaves `relaxationFunctional` unchanged:
`relaxationFunctional Aᴴ B = relaxationFunctional A B`. -/
@[simp, grind =]
theorem relaxationFunctional_conjTranspose_left (A B : Matrix n n ℂ) :
    relaxationFunctional Aᴴ B = relaxationFunctional A B := by
  rw [relaxationFunctional_def, relaxationFunctional_def, Matrix.conjTranspose_conjTranspose,
    add_comm]

/-- On a subsingleton index type, `relaxationFunctional A B = 0` for all `A, B`. -/
@[simp, grind =]
theorem relaxationFunctional_eq_zero_of_subsingleton [Subsingleton n] (A B : Matrix n n ℂ) :
    relaxationFunctional A B = 0 := by
  rw [relaxationFunctional_def, Matrix.mul_sub_mul_eq_zero_of_subsingleton B A,
    Matrix.mul_sub_mul_eq_zero_of_subsingleton B Aᴴ, inner_zero_left, inner_zero_left, add_zero,
    mul_zero, Complex.zero_re]

end RelaxationFunctionalDefs

section RelaxationRateDefs

variable {n : Type*} [Fintype n]

/-- Multiset of reduced relaxation rates $\Gamma_\alpha = -\mathrm{Re}\,\mu_\alpha$ of a matrix
superoperator $\mathcal{L} \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$, obtained by erasing one
copy of $0$ from the characteristic roots of $\mathcal{L}$ and negating real parts. -/
def relaxationRateMultiset (ℒ : Module.End ℂ (Matrix n n ℂ)) : Multiset ℝ :=
  (ℒ.charpoly.roots.erase 0).map (fun μ ↦ -μ.re)

/-- Definitional expansion of `relaxationRateMultiset`. -/
theorem relaxationRateMultiset_def (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    relaxationRateMultiset ℒ = (ℒ.charpoly.roots.erase 0).map (fun μ ↦ -μ.re) :=
  by rfl

/-- Membership characterization for `relaxationRateMultiset`. -/
@[simp, grind =]
theorem mem_relaxationRateMultiset {ℒ : Module.End ℂ (Matrix n n ℂ)} {Γ : ℝ} :
    Γ ∈ relaxationRateMultiset ℒ ↔ ∃ μ ∈ ℒ.charpoly.roots.erase 0, -μ.re = Γ := by
  rw [relaxationRateMultiset_def, Multiset.mem_map]

/-- For a nonempty finite index type `n` and any trace-annihilating superoperator `ℒ`,
`relaxationRateMultiset ℒ` has cardinality `Fintype.card n ^ 2 - 1`. -/
theorem card_relaxationRateMultiset_of_trace_eq_zero [Nonempty n]
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : ∀ ρ, (ℒ ρ).trace = 0) :
    (relaxationRateMultiset ℒ).card = Fintype.card n ^ 2 - 1 := by
  rw [relaxationRateMultiset_def, Multiset.card_map, Matrix.card_roots_charpoly_erase_zero hℒ]

/-- For a nonempty finite index type `n` and any quantum dynamical semigroup generator `ℒ`,
`relaxationRateMultiset ℒ` has cardinality `Fintype.card n ^ 2 - 1`. -/
theorem card_relaxationRateMultiset [Nonempty n] {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : Matrix.IsQDSGenerator ℒ) :
    (relaxationRateMultiset ℒ).card = Fintype.card n ^ 2 - 1 :=
  card_relaxationRateMultiset_of_trace_eq_zero hℒ.trace_apply_eq_zero

/-- On a subsingleton index type (`|n| ≤ 1`), the multiset of reduced relaxation rates of any
trace-annihilating superoperator is empty. -/
theorem relaxationRateMultiset_eq_zero_of_subsingleton [Subsingleton n]
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : ∀ ρ, (ℒ ρ).trace = 0) :
    relaxationRateMultiset ℒ = 0 := by
  rw [← Multiset.card_eq_zero]
  rcases isEmpty_or_nonempty n with _ | _
  · rw [relaxationRateMultiset_def, Multiset.card_map]
    have hdeg : ℒ.charpoly.natDegree = 0 := by
      rw [LinearMap.charpoly_natDegree, Module.finrank_matrix, Fintype.card_eq_zero, zero_mul,
        zero_mul]
    have hroots : ℒ.charpoly.roots.card = 0 := by
      have hle := Polynomial.card_roots' ℒ.charpoly
      omega
    simp [Multiset.card_eq_zero.mp hroots]
  · have hcard : Fintype.card n = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨Classical.arbitrary n, fun y ↦ Subsingleton.elim y _⟩
    rw [card_relaxationRateMultiset_of_trace_eq_zero hℒ, hcard]
    rfl

/-- On an empty index type, `relaxationRateMultiset ℒ = 0` for any superoperator `ℒ`. -/
@[simp]
theorem relaxationRateMultiset_eq_zero_of_isEmpty [IsEmpty n]
    (ℒ : Module.End ℂ (Matrix n n ℂ)) :
    relaxationRateMultiset ℒ = 0 :=
  relaxationRateMultiset_eq_zero_of_subsingleton fun ρ ↦ by simp [Matrix.trace]

end RelaxationRateDefs

section UniversalBoundsDefs

/-- A nonnegative real constant `r` is a **universal relaxation-rate bound** on `Matrix n n ℂ` if
every reduced relaxation rate `Γ ∈ relaxationRateMultiset ℒ` of every quantum dynamical semigroup
generator `ℒ` satisfies `Γ ≤ r * (relaxationRateMultiset ℒ).sum`. -/
def IsUniversalRelaxationBound (n : Type*) [Fintype n] (r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ ℒ : Module.End ℂ (Matrix n n ℂ), Matrix.IsQDSGenerator ℒ →
    ∀ Γ ∈ relaxationRateMultiset ℒ, Γ ≤ r * (relaxationRateMultiset ℒ).sum

/-- Definitional expansion of `IsUniversalRelaxationBound`. -/
theorem isUniversalRelaxationBound_def (n : Type*) [Fintype n] (r : ℝ) :
    IsUniversalRelaxationBound n r =
      (0 ≤ r ∧ ∀ ℒ : Module.End ℂ (Matrix n n ℂ), Matrix.IsQDSGenerator ℒ →
        ∀ Γ ∈ relaxationRateMultiset ℒ, Γ ≤ r * (relaxationRateMultiset ℒ).sum) :=
  by rfl

/-- Equivalence characterization for `IsUniversalRelaxationBound`. -/
@[simp, grind =]
theorem isUniversalRelaxationBound_iff {n : Type*} [Fintype n] {r : ℝ} :
    IsUniversalRelaxationBound n r ↔
      0 ≤ r ∧ ∀ ℒ : Module.End ℂ (Matrix n n ℂ), Matrix.IsQDSGenerator ℒ →
        ∀ Γ ∈ relaxationRateMultiset ℒ, Γ ≤ r * (relaxationRateMultiset ℒ).sum :=
  Iff.rfl

/-- The **optimal universal relaxation-rate bound** $r_{\mathrm{opt}}(n)$ for quantum dynamical
semigroups on $M_n(\mathbb{C})$, defined as the infimum of all universal relaxation-rate bounds. -/
def optimalRelaxationBound (n : Type*) [Fintype n] : ℝ :=
  sInf {r : ℝ | IsUniversalRelaxationBound n r}

/-- Definitional expansion of `optimalRelaxationBound`. -/
theorem optimalRelaxationBound_def (n : Type*) [Fintype n] :
    optimalRelaxationBound n = sInf {r : ℝ | IsUniversalRelaxationBound n r} :=
  by rfl

/-- The open Chruściński–Kimura–Kossakowski–Shishido conjecture (`arXiv:2011.10159`) discussed in
Section 6: for every $d \ge 2$, the optimal universal relaxation bound is
$r_{\mathrm{opt}}(d) = 1 / d$. -/
def CKKSOptimalRelaxationConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → optimalRelaxationBound (Fin d) = 1 / (d : ℝ)

/-- Definitional expansion of `CKKSOptimalRelaxationConjecture`. -/
theorem ckksOptimalRelaxationConjecture_def :
    CKKSOptimalRelaxationConjecture =
      (∀ d : ℕ, 2 ≤ d → optimalRelaxationBound (Fin d) = 1 / (d : ℝ)) :=
  by rfl

/-- Equivalence characterization for `CKKSOptimalRelaxationConjecture`. -/
@[simp, grind =]
theorem ckksOptimalRelaxationConjecture_iff :
    CKKSOptimalRelaxationConjecture ↔
      ∀ d : ℕ, 2 ≤ d → optimalRelaxationBound (Fin d) = 1 / (d : ℝ) :=
  Iff.rfl

end UniversalBoundsDefs

end Papers.arxiv_2106_08016
