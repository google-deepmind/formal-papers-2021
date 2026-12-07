module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Le Ngoc Long, Lorenzo
   Robbiano, "Restricted Gr\"obner fans and re-embeddings of affine algebras", arXiv:2110.05385,
   https://arxiv.org/abs/2110.05385. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_05385.TermRestrictedGFan
public import TauCeti.Data.Finsupp.MonomialOrder.Refinement

/-!
# Example 7.6: $T$-Restricted Gröbner Fan and Repaired Module Re-Embedding

This module formalizes the sound mathematical content of Example 7.6 (``,
`main.tex`, lines 1956–1981) of Martin Kreuzer, Le Ngoc Long, and
Lorenzo Robbiano, *Restricted Gröbner fans and re-embeddings of affine algebras*
(`arXiv:2110.05385v3`), proved under standard Lean axioms.

In $P = \mathbb{Q}[x, y, z, w]$ (`MvPolynomial (Fin 4) ℚ` with $x = X\,0$, $y = X\,1$,
$z = X\,2$, $w = X\,3$), take $T = \{x, yz\}$, $G = \{g_1, g_2, g_3\}$ where
$g_1 = x - y^2 - w + y$, $g_2 = w^2 + w - y$, and
$g_3 = yz + y^4 + 3 y^2 w - 2 y^3 - 3 y w + y^2 - 2 w + 2 y$, and $I = \langle G \rangle$.
Using the weight-refined lexicographic monomial order
`ex76Order = MonomialOrder.lex.weightRefinement ![4, 1, 5, 3]`, we establish:

- `ex76I_le_idealOfVars`: $I \subseteq \mathfrak{M} = \langle x, y, z, w \rangle$.
- `degree_ex76G₁`, `degree_ex76G₂`, `degree_ex76G₃`: $\mathrm{LT}_\sigma(g_1) = x$,
  $\mathrm{LT}_\sigma(g_2) = w^2$, $\mathrm{LT}_\sigma(g_3) = yz$, and all three generators are
  monic.
- `ex76Order_isReducedGroebnerBasis`, `ex76Ideal_mem_termRestrictedGroebnerFan`: $G$ is the reduced
  $\sigma$-Gröbner basis of $I$, and $\overline{G} \in \mathrm{GFan}_T(I)$.
- `termSupportVars_ex76T`, `mem_termOrderIdeal_ex76T_iff`, `ex76_termOrderIdeal_eq`: Example
  7.6(a), showing $Z = \{x, y, z\}$, $Y = \{w\}$, and
  $\mathcal{O}_T = \{y^i \mid i \in \mathbb{N}\} \cup \{z^j \mid j \ge 1\}$.
- `isModuleGroebnerBasis_ex76`, `ex76_moduleReembedding`, `ex76_moduleReembedding_symm_mk`,
  `ex76_moduleReembedding_mk_of_termNormalRemainder`: the repaired Proposition 7.4(b)–(c)
  $\sigma_M$-Gröbner basis of $I \cap M$ and $T$-separating $\mathbb{Q}[w]$-module re-embedding
  $P / I \simeq_{\mathbb{Q}[w]} M / (I \cap M)$.

## Source correspondence

- `main.tex` (``, lines 1956–1981):
  - Setup and reduced Gröbner basis: `ex76T`, `ex76G₁`, `ex76G₂`, `ex76G₃`, `ex76G`, `ex76I`,
    `ex76Order`, `ex76I_le_idealOfVars`, `degree_ex76G₁`, `degree_ex76G₂`, `degree_ex76G₃`,
    `ex76Order_isReducedGroebnerBasis`, `ex76Ideal_mem_termRestrictedGroebnerFan`.
  - Part (a): `termSupportVars_ex76T`, `mem_termOrderIdeal_ex76T_iff`, `ex76_termOrderIdeal_eq`.
  - Repaired parts (b)–(c): `isModuleGroebnerBasis_ex76`, `ex76_moduleReembedding`,
    `ex76_moduleReembedding_symm_mk`, `ex76_moduleReembedding_mk_of_termNormalRemainder`.

## Formalization Notes

- Example 7.6(b)–(c) (`main.tex`, lines 1973–1978) inherits the Proposition 7.4(b) discrepancy:
  applying the un-normalized formula $\{u g_2 \mid u \in \mathbb{T}(Z),\; \mathrm{Supp}(u g_2)
  \subseteq M\}$ yields $\{y^i g_2 \mid i \in \mathbb{N}\}$ and claims
  $I \cap M = \mathbb{Q}[y, w] \cdot g_2$, omitting $\mathrm{NF}_F(z g_2) = z g_2 + g_3 \in
  I \cap M$ (which has nonzero $z w^2$ term and therefore does not lie in
  $\mathbb{Q}[y, w] \cdot g_2$). The repaired module Gröbner basis in
  `isModuleGroebnerBasis_ex76` replaces raw products $u g_2$ with normal remainders modulo
  $F = \{g_1, g_3\}$.
-/

public section

open MvPolynomial
open scoped MonomialOrder

namespace Papers.arxiv_2110_05385

/-! ### Example 7.6 (``) -/

section Example7_6

attribute [local instance] complVarsAlgebra

/-- The non-unit term set $T = \{x, yz\}$ in $P = \mathbb{Q}[x, y, z, w]$. -/
noncomputable def ex76T : Finset ((Fin 4) →₀ ℕ) :=
  {Finsupp.single 0 1, Finsupp.single 1 1 + Finsupp.single 2 1}

/-- Unfolding lemma for `ex76T`. -/
theorem ex76T_def :
    ex76T = {Finsupp.single 0 1, Finsupp.single 1 1 + Finsupp.single 2 1} := by
  rw [ex76T]

/-- First generator $g_1 = x - y^2 - w + y \in \mathbb{Q}[x, y, z, w]$. -/
noncomputable def ex76G₁ : MvPolynomial (Fin 4) ℚ :=
  X 0 - X 1 ^ 2 - X 3 + X 1

/-- Unfolding lemma for `ex76G₁`. -/
theorem ex76G₁_def : ex76G₁ = X 0 - X 1 ^ 2 - X 3 + X 1 := by
  rw [ex76G₁]

/-- Second generator $g_2 = w^2 + w - y \in \mathbb{Q}[x, y, z, w]$. -/
noncomputable def ex76G₂ : MvPolynomial (Fin 4) ℚ :=
  X 3 ^ 2 + X 3 - X 1

/-- Unfolding lemma for `ex76G₂`. -/
theorem ex76G₂_def : ex76G₂ = X 3 ^ 2 + X 3 - X 1 := by
  rw [ex76G₂]

/-- Third generator $g_3 = yz + y^4 + 3 y^2 w - 2 y^3 - 3 y w + y^2 - 2 w + 2 y$ in
$\mathbb{Q}[x, y, z, w]$. -/
noncomputable def ex76G₃ : MvPolynomial (Fin 4) ℚ :=
  X 1 * X 2 + X 1 ^ 4 + 3 * X 1 ^ 2 * X 3 - 2 * X 1 ^ 3 - 3 * X 1 * X 3 + X 1 ^ 2 -
    2 * X 3 + 2 * X 1

/-- Unfolding lemma for `ex76G₃`. -/
theorem ex76G₃_def :
    ex76G₃ = X 1 * X 2 + X 1 ^ 4 + 3 * X 1 ^ 2 * X 3 - 2 * X 1 ^ 3 - 3 * X 1 * X 3 +
      X 1 ^ 2 - 2 * X 3 + 2 * X 1 := by
  rw [ex76G₃]

/-- The reduced Gröbner basis $G = \{g_1, g_2, g_3\}$ in $\mathbb{Q}[x, y, z, w]$. -/
noncomputable def ex76G : Set (MvPolynomial (Fin 4) ℚ) :=
  {ex76G₁, ex76G₂, ex76G₃}

/-- Unfolding lemma for `ex76G`. -/
theorem ex76G_def : ex76G = {ex76G₁, ex76G₂, ex76G₃} := by
  rw [ex76G]

/-- The ideal $I = \langle g_1, g_2, g_3 \rangle \subseteq \mathbb{Q}[x, y, z, w]$. -/
noncomputable def ex76I : Ideal (MvPolynomial (Fin 4) ℚ) :=
  Ideal.span ex76G

/-- Unfolding lemma for `ex76I`. -/
theorem ex76I_def : ex76I = Ideal.span ex76G := by
  rw [ex76I]

/-- Monomial order $\sigma$ on $\mathbb{Q}[x, y, z, w]$ obtained by refining `MonomialOrder.lex`
with the weight vector `(4, 1, 5, 3)`. -/
noncomputable def ex76Order : MonomialOrder (Fin 4) :=
  MonomialOrder.lex.weightRefinement ![4, 1, 5, 3]

/-- Unfolding lemma for `ex76Order`. -/
theorem ex76Order_def :
    ex76Order = MonomialOrder.lex.weightRefinement ![4, 1, 5, 3] := by
  rw [ex76Order]

/-- The ideal `ex76I` lies in the homogeneous maximal ideal $\mathfrak{M} = \langle x, y, z, w
\rangle$. -/
theorem ex76I_le_idealOfVars : ex76I ≤ idealOfVars (Fin 4) ℚ := by
  rw [ex76I, ex76G, Ideal.span_le]
  rintro g (rfl | rfl | rfl) <;>
    simp [SetLike.mem_coe, mem_idealOfVars_iff, ex76G₁, ex76G₂, ex76G₃]

private lemma weightRefinement_degree_monomial_add
    {σ K : Type*} [Field K] (m : MonomialOrder σ) (w : σ → ℕ)
    (d : σ →₀ ℕ) (r : MvPolynomial σ K)
    (hr : ∀ c ∈ r.support, Finsupp.weight w c < Finsupp.weight w d) :
    (m.weightRefinement w).degree (monomial d 1 + r) = d ∧
      (m.weightRefinement w).Monic (monomial d 1 + r) := by
  classical
  let m' := m.weightRefinement w
  have hd_not : d ∉ r.support := fun h ↦ (hr d h).false
  have hcoeff : (monomial d (1 : K) + r).coeff d = 1 := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      ite_eq_left_iff.2 fun h ↦ absurd rfl h, notMem_support_iff.1 hd_not, add_zero]
  have hdeg : m'.degree (monomial d (1 : K) + r) = d := by
    apply m'.toSyn.injective
    refine le_antisymm (m'.degree_le_iff.2 fun c hc ↦ ?_)
      (m'.le_degree (mem_support_iff.2 (by rw [hcoeff]; exact one_ne_zero)))
    rcases Finset.mem_union.1 (support_add hc) with hc₁ | hc₂
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc₁)]
    · exact (MonomialOrder.weightRefinement_lt_of_weight_lt m w (hr c hc₂)).le
  exact ⟨hdeg, by rw [MonomialOrder.Monic, MonomialOrder.leadingCoeff, hdeg, hcoeff]⟩

private noncomputable def ex76G₃Tail : MvPolynomial (Fin 4) ℚ :=
  monomial (Finsupp.single 1 4) 1 +
    monomial (Finsupp.single 1 2 + Finsupp.single 3 1) 3 -
    monomial (Finsupp.single 1 3) 2 -
    monomial (Finsupp.single 1 1 + Finsupp.single 3 1) 3 +
    monomial (Finsupp.single 1 2) 1 -
    monomial (Finsupp.single 3 1) 2 +
    monomial (Finsupp.single 1 1) 2

private lemma ex76G₁_eq_monomial_add :
    ex76G₁ = monomial (Finsupp.single 0 1) 1 +
      (-monomial (Finsupp.single 1 2) 1 - monomial (Finsupp.single 3 1) 1 +
        monomial (Finsupp.single 1 1) 1) := by
  have hx0 : (X 0 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 0 1) 1 := rfl
  have hx1 : (X 1 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hx3 : (X 3 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 3 1) 1 := rfl
  have hx1sq : (X 1 : MvPolynomial (Fin 4) ℚ) ^ 2 = monomial (Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial]
  rw [ex76G₁, hx0, hx1sq, hx3, hx1]
  ring

private lemma ex76G₂_eq_monomial_add :
    ex76G₂ = monomial (Finsupp.single 3 2) 1 +
      (monomial (Finsupp.single 3 1) 1 - monomial (Finsupp.single 1 1) 1) := by
  have hx1 : (X 1 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hx3 : (X 3 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 3 1) 1 := rfl
  have hx3sq : (X 3 : MvPolynomial (Fin 4) ℚ) ^ 2 = monomial (Finsupp.single 3 2) 1 := by
    rw [X_pow_eq_monomial]
  rw [ex76G₂, hx3sq, hx3, hx1]
  ring

private lemma ex76G₃_eq_monomial_add :
    ex76G₃ = monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 + ex76G₃Tail := by
  have hx12 : (X 1 * X 2 : MvPolynomial (Fin 4) ℚ) =
      monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  have hx1_4 : (X 1 : MvPolynomial (Fin 4) ℚ) ^ 4 = monomial (Finsupp.single 1 4) 1 := by
    rw [X_pow_eq_monomial]
  have hx1_3 : (X 1 : MvPolynomial (Fin 4) ℚ) ^ 3 = monomial (Finsupp.single 1 3) 1 := by
    rw [X_pow_eq_monomial]
  have hx1_2 : (X 1 : MvPolynomial (Fin 4) ℚ) ^ 2 = monomial (Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial]
  have hx1 : (X 1 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hx3 : (X 3 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 3 1) 1 := rfl
  have h3x12x3 : (3 * X 1 ^ 2 * X 3 : MvPolynomial (Fin 4) ℚ) =
      monomial (Finsupp.single 1 2 + Finsupp.single 3 1) 3 := by
    rw [hx1_2, hx3, mul_assoc, monomial_mul_monomial, one_mul,
      show (3 : MvPolynomial (Fin 4) ℚ) = C 3 from rfl, C_mul_monomial, mul_one]
  have h2x13 : (2 * X 1 ^ 3 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 1 3) 2 := by
    rw [hx1_3, show (2 : MvPolynomial (Fin 4) ℚ) = C 2 from rfl, C_mul_monomial, mul_one]
  have h3x1x3 : (3 * X 1 * X 3 : MvPolynomial (Fin 4) ℚ) =
      monomial (Finsupp.single 1 1 + Finsupp.single 3 1) 3 := by
    rw [hx1, hx3, mul_assoc, monomial_mul_monomial, one_mul,
      show (3 : MvPolynomial (Fin 4) ℚ) = C 3 from rfl, C_mul_monomial, mul_one]
  have h2x3 : (2 * X 3 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 3 1) 2 := by
    rw [hx3, show (2 : MvPolynomial (Fin 4) ℚ) = C 2 from rfl, C_mul_monomial, mul_one]
  have h2x1 : (2 * X 1 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 1 1) 2 := by
    rw [hx1, show (2 : MvPolynomial (Fin 4) ℚ) = C 2 from rfl, C_mul_monomial, mul_one]
  rw [ex76G₃, ex76G₃Tail, hx12, hx1_4, h3x12x3, h2x13, h3x1x3, hx1_2, h2x3, h2x1]
  ring

private lemma ex76G₃Tail_support_mem {c : Fin 4 →₀ ℕ} (hc : c ∈ ex76G₃Tail.support) :
    c = Finsupp.single 1 4 ∨
      c = Finsupp.single 1 2 + Finsupp.single 3 1 ∨
      c = Finsupp.single 1 3 ∨
      c = Finsupp.single 1 1 + Finsupp.single 3 1 ∨
      c = Finsupp.single 1 2 ∨
      c = Finsupp.single 3 1 ∨
      c = Finsupp.single 1 1 := by
  rw [ex76G₃Tail] at hc
  rcases Finset.mem_union.1 (support_add hc) with hc | hc
  · rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
    · rcases Finset.mem_union.1 (support_add hc) with hc | hc
      · rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
        · rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
          · rcases Finset.mem_union.1 (support_add hc) with hc | hc
            · exact Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc))
            · exact Or.inr (Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc)))
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc))))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            (Finset.mem_singleton.1 (support_monomial_subset hc)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (Finset.mem_singleton.1 (support_monomial_subset hc))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (Finset.mem_singleton.1 (support_monomial_subset hc)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Finset.mem_singleton.1 (support_monomial_subset hc)))))))

private lemma ex76G₁_support_mem {c : Fin 4 →₀ ℕ} (hc : c ∈ ex76G₁.support) :
    c = Finsupp.single 0 1 ∨ c = Finsupp.single 1 2 ∨
      c = Finsupp.single 3 1 ∨ c = Finsupp.single 1 1 := by
  rw [ex76G₁_eq_monomial_add] at hc
  rcases Finset.mem_union.1 (support_add hc) with hc | hc
  · exact Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc))
  · rcases Finset.mem_union.1 (support_add hc) with hc | hc
    · rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
      · rw [support_neg] at hc
        exact Or.inr (Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc)))
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc))))
    · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.1 (support_monomial_subset hc))))

private lemma ex76G₂_support_mem {c : Fin 4 →₀ ℕ} (hc : c ∈ ex76G₂.support) :
    c = Finsupp.single 3 2 ∨ c = Finsupp.single 3 1 ∨ c = Finsupp.single 1 1 := by
  rw [ex76G₂_eq_monomial_add] at hc
  rcases Finset.mem_union.1 (support_add hc) with hc | hc
  · exact Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc))
  · rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
    · exact Or.inr (Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc)))
    · exact Or.inr (Or.inr (Finset.mem_singleton.1 (support_monomial_subset hc)))

private lemma ex76G₃_support_mem {c : Fin 4 →₀ ℕ} (hc : c ∈ ex76G₃.support) :
    c = Finsupp.single 1 1 + Finsupp.single 2 1 ∨
      c = Finsupp.single 1 4 ∨
      c = Finsupp.single 1 2 + Finsupp.single 3 1 ∨
      c = Finsupp.single 1 3 ∨
      c = Finsupp.single 1 1 + Finsupp.single 3 1 ∨
      c = Finsupp.single 1 2 ∨
      c = Finsupp.single 3 1 ∨
      c = Finsupp.single 1 1 := by
  rw [ex76G₃_eq_monomial_add] at hc
  rcases Finset.mem_union.1 (support_add hc) with hc | hc
  · exact Or.inl (Finset.mem_singleton.1 (support_monomial_subset hc))
  · exact Or.inr (ex76G₃Tail_support_mem hc)

/-- Leading exponent and monicity of `ex76G₁`: $\mathrm{LT}_\sigma(g_1) = x$. -/
theorem degree_ex76G₁ :
    ex76Order.degree ex76G₁ = Finsupp.single 0 1 ∧ ex76Order.Monic ex76G₁ := by
  rw [ex76Order, ex76G₁_eq_monomial_add]
  refine weightRefinement_degree_monomial_add MonomialOrder.lex ![4, 1, 5, 3]
    (Finsupp.single 0 1) _ fun c hc ↦ ?_
  rcases Finset.mem_union.1 (support_add hc) with hc | hc
  · rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
    · rw [support_neg] at hc
      rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
      simp [Finsupp.weight_single]
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
      simp [Finsupp.weight_single]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
    simp [Finsupp.weight_single]

/-- Leading exponent and monicity of `ex76G₂`: $\mathrm{LT}_\sigma(g_2) = w^2$. -/
theorem degree_ex76G₂ :
    ex76Order.degree ex76G₂ = Finsupp.single 3 2 ∧ ex76Order.Monic ex76G₂ := by
  rw [ex76Order, ex76G₂_eq_monomial_add]
  refine weightRefinement_degree_monomial_add MonomialOrder.lex ![4, 1, 5, 3]
    (Finsupp.single 3 2) _ fun c hc ↦ ?_
  rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
    simp [Finsupp.weight_single]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
    simp [Finsupp.weight_single]

/-- Leading exponent and monicity of `ex76G₃`: $\mathrm{LT}_\sigma(g_3) = yz$. -/
theorem degree_ex76G₃ :
    ex76Order.degree ex76G₃ = Finsupp.single 1 1 + Finsupp.single 2 1 ∧ ex76Order.Monic ex76G₃ := by
  rw [ex76Order, ex76G₃_eq_monomial_add]
  refine weightRefinement_degree_monomial_add MonomialOrder.lex ![4, 1, 5, 3]
    (Finsupp.single 1 1 + Finsupp.single 2 1) _ fun c hc ↦ ?_
  rcases ex76G₃Tail_support_mem hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Finsupp.weight_single]

/-- The set `ex76G = {g_1, g_2, g_3}` is the reduced `ex76Order`-Gröbner basis of `ex76I`. -/
theorem ex76Order_isReducedGroebnerBasis :
    ex76Order.IsReducedGroebnerBasis ex76G ex76I := by
  have hd₁ := degree_ex76G₁
  have hd₂ := degree_ex76G₂
  have hd₃ := degree_ex76G₃
  have hdisj₁₂ : Disjoint (ex76Order.degree ex76G₁).support (ex76Order.degree ex76G₂).support := by
    rw [hd₁.1, hd₂.1, Finset.disjoint_left]
    intro i hi₁ hi₂
    fin_cases i <;> simp at hi₁ hi₂
  have hdisj₁₃ : Disjoint (ex76Order.degree ex76G₁).support (ex76Order.degree ex76G₃).support := by
    rw [hd₁.1, hd₃.1, Finset.disjoint_left]
    intro i hi₁ hi₃
    fin_cases i <;> simp at hi₁ hi₃
  have hdisj₂₃ : Disjoint (ex76Order.degree ex76G₂).support (ex76Order.degree ex76G₃).support := by
    rw [hd₂.1, hd₃.1, Finset.disjoint_left]
    intro i hi₂ hi₃
    fin_cases i <;> simp at hi₂ hi₃
  have hgb : ex76Order.IsGroebnerBasis ex76G ex76I := by
    rw [ex76I]
    refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
      (fun g _ hg ↦ ex76Order.isUnit_leadingCoeff.2 hg) ?_
    rintro p (rfl | rfl | rfl) q (rfl | rfl | rfl) hne <;>
      try exact absurd rfl hne
    · exact hdisj₁₂
    · exact hdisj₁₃
    · exact hdisj₁₂.symm
    · exact hdisj₂₃
    · exact hdisj₁₃.symm
    · exact hdisj₂₃.symm
  refine ⟨hgb, ?_, ?_, ?_⟩
  · rintro g (rfl | rfl | rfl)
    · exact hd₁.2.ne_zero
    · exact hd₂.2.ne_zero
    · exact hd₃.2.ne_zero
  · rintro g (rfl | rfl | rfl)
    · exact hd₁.2
    · exact hd₂.2
    · exact hd₃.2
  · rintro g (rfl | rfl | rfl) c hc q (rfl | rfl | rfl) hne hle <;>
      try exact absurd rfl hne
    · rw [hd₂.1] at hle
      have h3 := hle 3
      rcases ex76G₁_support_mem hc with rfl | rfl | rfl | rfl <;> simp at h3
    · rw [hd₃.1] at hle
      have h2 := hle 2
      rcases ex76G₁_support_mem hc with rfl | rfl | rfl | rfl <;> simp at h2
    · rw [hd₁.1] at hle
      have h0 := hle 0
      rcases ex76G₂_support_mem hc with rfl | rfl | rfl <;> simp at h0
    · rw [hd₃.1] at hle
      have h2 := hle 2
      rcases ex76G₂_support_mem hc with rfl | rfl | rfl <;> simp at h2
    · rw [hd₁.1] at hle
      have h0 := hle 0
      rcases ex76G₃_support_mem hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h0
    · rw [hd₂.1] at hle
      have h3 := hle 3
      rcases ex76G₃_support_mem hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h3

/-- The marked reduced Gröbner basis `MarkedReducedGB ex76Order ex76I` belongs to
`termRestrictedGroebnerFan ex76T ex76I`. -/
theorem ex76Ideal_mem_termRestrictedGroebnerFan :
    MarkedReducedGB ex76Order ex76I ∈ termRestrictedGroebnerFan.{0, 0, 0} ex76T ex76I := by
  refine ⟨?_, ex76Order, rfl, ?_⟩
  · intro t ht
    rw [ex76T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finsupp.single_ne_zero.2 one_ne_zero
    · intro h0
      have h1 := DFunLike.congr_fun h0 1
      simp at h1
  · intro t ht
    rw [Finset.mem_coe, ex76T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ⟨(ex76Order.degree ex76G₁, ex76G₁),
        ⟨ex76G, ex76Order_isReducedGroebnerBasis, ex76G₁, Or.inl rfl, rfl⟩,
        degree_ex76G₁.1⟩
    · exact ⟨(ex76Order.degree ex76G₃, ex76G₃),
        ⟨ex76G, ex76Order_isReducedGroebnerBasis, ex76G₃, Or.inr (Or.inr rfl), rfl⟩,
        degree_ex76G₃.1⟩

/-- Example 7.6(a): for $T = \{x, yz\}$, the support variable set is $Z = \{x, y, z\}$
(`{0, 1, 2}`). -/
@[simp]
theorem termSupportVars_ex76T : termSupportVars ex76T = {0, 1, 2} := by
  ext i
  fin_cases i <;> simp [mem_termSupportVars_iff, ex76T]

/-- Example 7.6(a): membership criterion for `termOrderIdeal ex76T`. -/
theorem mem_termOrderIdeal_ex76T_iff (u : termSupportVars ex76T →₀ ℕ) :
    u ∈ termOrderIdeal ex76T ↔
      u ⟨0, by simp⟩ = 0 ∧ (u ⟨1, by simp⟩ = 0 ∨ u ⟨2, by simp⟩ = 0) := by
  have hmap (z : termSupportVars ex76T) :
      (u.mapDomain Subtype.val) z.1 = u z :=
    Finsupp.mapDomain_apply' Set.univ u (Set.subset_univ _) Subtype.val_injective.injOn
      (Set.mem_univ z)
  have h0 : (u.mapDomain Subtype.val) 0 = u ⟨0, by simp⟩ := hmap ⟨0, by simp⟩
  have h1 : (u.mapDomain Subtype.val) 1 = u ⟨1, by simp⟩ := hmap ⟨1, by simp⟩
  have h2 : (u.mapDomain Subtype.val) 2 = u ⟨2, by simp⟩ := hmap ⟨2, by simp⟩
  have hle_single :
      (Finsupp.single (0 : Fin 4) 1 ≤ u.mapDomain Subtype.val) ↔ 1 ≤ u ⟨0, by simp⟩ := by
    rw [Finsupp.single_le_iff, h0]
  have hle_pair :
      (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1 ≤ u.mapDomain Subtype.val) ↔
        1 ≤ u ⟨1, by simp⟩ ∧ 1 ≤ u ⟨2, by simp⟩ := by
    constructor
    · intro h
      have h1' := h 1
      have h2' := h 2
      rw [Finsupp.add_apply, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 2), add_zero, h1] at h1'
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
        Finsupp.single_eq_same, zero_add, h2] at h2'
      exact ⟨h1', h2'⟩
    · rintro ⟨h1', h2'⟩ i
      fin_cases i
      · simp
      · simpa [h1] using h1'
      · simpa [h2] using h2'
      · simp
  have hz_eq : zPart (termSupportVars ex76T) (u.mapDomain Subtype.val) = u := by
    refine (eq_of_mapDomain_add_eq (termSupportVars ex76T)
      (d₁ := yPart (termSupportVars ex76T) (u.mapDomain Subtype.val)) (d₂ := 0) ?_).1
    rw [zPart_add_yPart, Finsupp.mapDomain_zero, add_zero]
  conv_lhs => rw [← hz_eq, ← forall_not_le_iff_zPart_mem]
  constructor
  · intro hu
    have hu0' := hu (Finsupp.single 0 1) (by rw [ex76T]; exact Finset.mem_insert_self _ _)
    have hu12' := hu (Finsupp.single 1 1 + Finsupp.single 2 1)
      (by rw [ex76T]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [hle_single] at hu0'
    rw [hle_pair] at hu12'
    omega
  · intro h t ht
    rw [ex76T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · rw [hle_single]
      omega
    · rw [hle_pair]
      omega

/-- Example 7.6(a): explicit description of $\mathcal{O}_T = \{y^i \mid i \in \mathbb{N}\} \cup
\{z^j \mid j \ge 1\} = \{1, y, z, y^2, z^2, \dots\}$. -/
theorem ex76_termOrderIdeal_eq :
    termOrderIdeal ex76T =
      ({u | ∃ i : ℕ, u = Finsupp.single ⟨1, by simp⟩ i} ∪
        {u | ∃ j : ℕ, 1 ≤ j ∧ u = Finsupp.single ⟨2, by simp⟩ j}) := by
  let z₀ : termSupportVars ex76T := ⟨0, by simp⟩
  let z₁ : termSupportVars ex76T := ⟨1, by simp⟩
  let z₂ : termSupportVars ex76T := ⟨2, by simp⟩
  have hcoord : ∀ z : termSupportVars ex76T, z = z₀ ∨ z = z₁ ∨ z = z₂ := by
    rintro ⟨i, hi⟩
    rw [termSupportVars_ex76T, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  ext u
  rw [mem_termOrderIdeal_ex76T_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hu0, hu1 | hu2⟩
    · by_cases h20 : u z₂ = 0
      · left
        refine ⟨0, ?_⟩
        ext z
        have hu0' : u z₀ = 0 := hu0
        have hu1' : u z₁ = 0 := hu1
        rcases hcoord z with rfl | rfl | rfl
        · simpa [z₀] using hu0'
        · simpa [z₁] using hu1'
        · simpa [z₂] using h20
      · right
        refine ⟨u z₂, Nat.pos_of_ne_zero h20, ?_⟩
        ext z
        have hu0' : u z₀ = 0 := hu0
        have hu1' : u z₁ = 0 := hu1
        rcases hcoord z with rfl | rfl | rfl
        · simp [z₀, z₂, hu0']
        · simp [z₁, z₂, hu1']
        · simp [z₂]
    · left
      refine ⟨u z₁, ?_⟩
      ext z
      have hu0' : u z₀ = 0 := hu0
      have hu2' : u z₂ = 0 := hu2
      rcases hcoord z with rfl | rfl | rfl
      · simp [z₀, z₁, hu0']
      · simp [z₁]
      · simp [z₁, z₂, hu2']
  · rintro (⟨i, rfl⟩ | ⟨j, _, rfl⟩)
    · refine ⟨?_, Or.inr ?_⟩
      · exact Finsupp.single_eq_of_ne (by intro h; have h' := congrArg Subtype.val h; simp at h')
      · exact Finsupp.single_eq_of_ne (by intro h; have h' := congrArg Subtype.val h; simp at h')
    · refine ⟨?_, Or.inl ?_⟩
      · exact Finsupp.single_eq_of_ne (by intro h; have h' := congrArg Subtype.val h; simp at h')
      · exact Finsupp.single_eq_of_ne (by intro h; have h' := congrArg Subtype.val h; simp at h')

private lemma ex76T_subset_degree_ex76G :
    (ex76T : Set ((Fin 4) →₀ ℕ)) ⊆ ex76Order.degree '' ex76G := by
  intro t ht
  rw [Finset.mem_coe, ex76T, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact ⟨ex76G₁, Or.inl rfl, degree_ex76G₁.1⟩
  · exact ⟨ex76G₃, Or.inr (Or.inr rfl), degree_ex76G₃.1⟩

/-- The $T$-separating subset of `ex76G` is `F = {g_1, g_3}`. -/
theorem ex76_sepBasis_eq :
    {g ∈ ex76G | ex76Order.degree g ∈ ex76T} = {ex76G₁, ex76G₃} := by
  have h1 : ex76Order.degree ex76G₁ ∈ ex76T := by
    rw [degree_ex76G₁.1, ex76T]; exact Finset.mem_insert_self _ _
  have h2 : ex76Order.degree ex76G₂ ∉ ex76T := by
    rw [degree_ex76G₂.1, ex76T, Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;> have h3 := DFunLike.congr_fun h 3 <;> simp at h3
  have h3 : ex76Order.degree ex76G₃ ∈ ex76T := by
    rw [degree_ex76G₃.1, ex76T]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  ext g
  simp only [Set.mem_ofPred_eq, ex76G, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hg⟩
    · exact Or.inl rfl
    · exact (h2 hg).elim
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, h1⟩
    · exact ⟨Or.inr (Or.inr rfl), h3⟩

/-- The complementary subset `ex76G \ {g ∈ ex76G | ex76Order.degree g ∈ ex76T}` is `{g_2}`. -/
theorem ex76G_sdiff_sepBasis_eq :
    ex76G \ {g ∈ ex76G | ex76Order.degree g ∈ ex76T} = {ex76G₂} := by
  rw [ex76_sepBasis_eq]
  have h21 : ex76G₂ ≠ ex76G₁ := by
    intro h
    have hd := congrArg ex76Order.degree h
    rw [degree_ex76G₂.1, degree_ex76G₁.1] at hd
    have h3 := DFunLike.congr_fun hd 3
    simp at h3
  have h23 : ex76G₂ ≠ ex76G₃ := by
    intro h
    have hd := congrArg ex76Order.degree h
    rw [degree_ex76G₂.1, degree_ex76G₃.1] at hd
    have h3 := DFunLike.congr_fun hd 3
    simp at h3
  ext g
  simp only [Set.mem_sdiff, ex76G, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨rfl | rfl | rfl, hg⟩
    · exact (hg (Or.inl rfl)).elim
    · rfl
    · exact (hg (Or.inr rfl)).elim
  · rintro rfl
    exact ⟨Or.inr (Or.inl rfl), fun h ↦ h.elim h21 h23⟩

/-- Repaired Proposition 7.4(b) on Example 7.6: the preimage in `TermRestrictedModule ex76T ℚ`
of `{termNormalRemainder ex76Order F (x^u * g) | u ∈ 𝕋(Z), g ∈ G \ F}` is a
`termModuleOrder ex76T ex76Order`-Gröbner basis of the submodule corresponding to $I \cap M$. -/
theorem isModuleGroebnerBasis_ex76 :
    let F := {g ∈ ex76G | ex76Order.degree g ∈ ex76T}
    MonomialOrder.IsModuleGroebnerBasis (termModuleOrder ex76T ex76Order)
      {v : TermRestrictedModule ex76T ℚ |
        ∃ u : termSupportVars ex76T →₀ ℕ, ∃ g ∈ ex76G \ F,
          termModuleToPoly ex76T ℚ v =
            termNormalRemainder ex76Order F (monomial (u.mapDomain Subtype.val) 1 * g)}
      (Submodule.comap (termModuleToPoly ex76T ℚ)
        (ex76I.restrictScalars (MvPolynomial (ComplVars (termSupportVars ex76T)) ℚ))) :=
  isModuleGroebnerBasis_termRestricted ex76Order_isReducedGroebnerBasis ex76T_subset_degree_ex76G

/-- Simplified form of `isModuleGroebnerBasis_ex76` using `F = {g_1, g_3}` and
`G \ F = {g_2}`. -/
theorem isModuleGroebnerBasis_ex76_explicit :
    MonomialOrder.IsModuleGroebnerBasis (termModuleOrder ex76T ex76Order)
      {v : TermRestrictedModule ex76T ℚ | ∃ u : termSupportVars ex76T →₀ ℕ,
        termModuleToPoly ex76T ℚ v =
          termNormalRemainder ex76Order {ex76G₁, ex76G₃}
            (monomial (u.mapDomain Subtype.val) 1 * ex76G₂)}
      (Submodule.comap (termModuleToPoly ex76T ℚ)
        (ex76I.restrictScalars (MvPolynomial (ComplVars (termSupportVars ex76T)) ℚ))) := by
  have hsdiff : ex76G \ {ex76G₁, ex76G₃} = {ex76G₂} := by
    rw [← ex76_sepBasis_eq, ex76G_sdiff_sepBasis_eq]
  have hset :
      {v : TermRestrictedModule ex76T ℚ | ∃ u : termSupportVars ex76T →₀ ℕ,
        termModuleToPoly ex76T ℚ v =
          termNormalRemainder ex76Order {ex76G₁, ex76G₃}
            (monomial (u.mapDomain Subtype.val) 1 * ex76G₂)} =
      {v : TermRestrictedModule ex76T ℚ |
        ∃ u : termSupportVars ex76T →₀ ℕ,
          ∃ g ∈ ex76G \ {g ∈ ex76G | ex76Order.degree g ∈ ex76T},
            termModuleToPoly ex76T ℚ v =
              termNormalRemainder ex76Order {g ∈ ex76G | ex76Order.degree g ∈ ex76T}
                (monomial (u.mapDomain Subtype.val) 1 * g)} := by
    ext v
    simp only [Set.mem_ofPred_eq, ex76_sepBasis_eq, hsdiff, Set.mem_singleton_iff, exists_eq_left]
  rw [hset]
  exact isModuleGroebnerBasis_ex76

/-- Repaired Proposition 7.4(c) on Example 7.6: the $\mathbb{Q}[w]$-module re-embedding
isomorphism $P / I \simeq_{\mathbb{Q}[w]} M / (I \cap M)$ induced by normal remainder modulo
$F = \{g_1, g_3\}$. -/
noncomputable def ex76_moduleReembedding :
    (MvPolynomial (Fin 4) ℚ ⧸ ex76I) ≃ₗ[MvPolynomial (ComplVars (termSupportVars ex76T)) ℚ]
      (TermRestrictedModule ex76T ℚ ⧸
        Submodule.comap (termModuleToPoly ex76T ℚ)
          (ex76I.restrictScalars (MvPolynomial (ComplVars (termSupportVars ex76T)) ℚ))) :=
  termSeparatingModuleReembedding ex76Order_isReducedGroebnerBasis ex76T_subset_degree_ex76G

/-- Inverse of `ex76_moduleReembedding` on a module quotient class `[v]`. -/
@[simp]
theorem ex76_moduleReembedding_symm_mk (v : TermRestrictedModule ex76T ℚ) :
    ex76_moduleReembedding.symm (Submodule.Quotient.mk v) =
      Ideal.Quotient.mk ex76I (termModuleToPoly ex76T ℚ v) :=
  termSeparatingModuleReembedding_symm_mk ex76Order_isReducedGroebnerBasis
    ex76T_subset_degree_ex76G v

/-- Evaluation of `ex76_moduleReembedding` on a polynomial quotient class `[p]` via
`termNormalRemainder`. -/
theorem ex76_moduleReembedding_mk_of_termNormalRemainder
    {p : MvPolynomial (Fin 4) ℚ} {v : TermRestrictedModule ex76T ℚ}
    (hv : termModuleToPoly ex76T ℚ v =
      termNormalRemainder ex76Order {g ∈ ex76G | ex76Order.degree g ∈ ex76T} p) :
    ex76_moduleReembedding (Ideal.Quotient.mk ex76I p) = Submodule.Quotient.mk v :=
  termSeparatingModuleReembedding_mk_of_termNormalRemainder ex76Order_isReducedGroebnerBasis
    ex76T_subset_degree_ex76G hv

private lemma X1_pow_mul_ex76G₂_eq (i : ℕ) :
    (X 1 : MvPolynomial (Fin 4) ℚ) ^ i * ex76G₂ =
      monomial (Finsupp.single (1 : Fin 4) i + Finsupp.single 3 2) 1 +
        monomial (Finsupp.single 1 i + Finsupp.single 3 1) 1 -
        monomial (Finsupp.single 1 (i + 1)) 1 := by
  have hx1i : (X 1 : MvPolynomial (Fin 4) ℚ) ^ i = monomial (Finsupp.single 1 i) 1 := by
    rw [X_pow_eq_monomial]
  have hx1 : (X 1 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hx3 : (X 3 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 3 1) 1 := rfl
  have hx3sq : (X 3 : MvPolynomial (Fin 4) ℚ) ^ 2 = monomial (Finsupp.single 3 2) 1 := by
    rw [X_pow_eq_monomial]
  rw [ex76G₂, hx1i, hx3sq, hx3, hx1, mul_sub, mul_add, monomial_mul_monomial,
    monomial_mul_monomial, monomial_mul_monomial, mul_one, ← Finsupp.single_add]

private lemma X1_pow_mul_ex76G₂_support_mem {i : ℕ} {c : Fin 4 →₀ ℕ}
    (hc : c ∈ (X 1 ^ i * ex76G₂).support) :
    c 0 = 0 ∧ c 2 = 0 := by
  rw [X1_pow_mul_ex76G₂_eq] at hc
  rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc' | hc'
  · rcases Finset.mem_union.1 (support_add hc') with hc'' | hc''
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc'')]; simp
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc'')]; simp
  · rw [Finset.mem_singleton.1 (support_monomial_subset hc')]; simp

/-- Normal remainder evaluation for `y^i * g_2`: since every monomial in `X 1 ^ i * ex76G₂` lies in
`M` (no $x$- or $z$-factors), `termNormalRemainder` leaves `X 1 ^ i * ex76G₂` unchanged. -/
theorem termNormalRemainder_X1_pow_mul_ex76G₂ (i : ℕ) :
    termNormalRemainder ex76Order {g ∈ ex76G | ex76Order.degree g ∈ ex76T}
      (X 1 ^ i * ex76G₂) = X 1 ^ i * ex76G₂ := by
  rw [ex76_sepBasis_eq]
  refine termNormalRemainder_eq_self_of_forall_not_le ex76Order {ex76G₁, ex76G₃}
    fun c hc f hf _ ↦ ?_
  have hc02 := X1_pow_mul_ex76G₂_support_mem hc
  rcases hf with rfl | rfl
  · rw [degree_ex76G₁.1]
    intro hle
    have h0 := hle 0
    simp [hc02.1] at h0
  · rw [degree_ex76G₃.1]
    intro hle
    have h2 := hle 2
    simp [hc02.2] at h2

private lemma X2_mul_ex76G₂_eq :
    (X 2 : MvPolynomial (Fin 4) ℚ) * ex76G₂ =
      monomial (Finsupp.single 2 1 + Finsupp.single 3 2) 1 +
        monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 1 -
        monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1 := by
  have hx1 : (X 1 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 1 1) 1 := rfl
  have hx2 : (X 2 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 2 1) 1 := rfl
  have hx3 : (X 3 : MvPolynomial (Fin 4) ℚ) = monomial (Finsupp.single 3 1) 1 := rfl
  have hx3sq : (X 3 : MvPolynomial (Fin 4) ℚ) ^ 2 = monomial (Finsupp.single 3 2) 1 := by
    rw [X_pow_eq_monomial]
  rw [ex76G₂, hx2, hx3sq, hx3, hx1, mul_sub, mul_add, monomial_mul_monomial,
    monomial_mul_monomial, monomial_mul_monomial, mul_one,
    add_comm (Finsupp.single (2 : Fin 4) 1) (Finsupp.single 1 1)]

/-- Normal remainder evaluation for `z * g_2`: reducing `X 2 * ex76G₂` modulo `F = {g_1, g_3}`
cancels the `-yz` term via `g_3`, producing `z * g_2 + g_3 ∈ I ∩ M`. -/
theorem termNormalRemainder_X2_mul_ex76G₂ :
    termNormalRemainder ex76Order {g ∈ ex76G | ex76Order.degree g ∈ ex76T}
      (X 2 * ex76G₂) = X 2 * ex76G₂ + ex76G₃ := by
  rw [ex76_sepBasis_eq]
  have hFgb : ex76Order.IsGroebnerBasis {ex76G₁, ex76G₃}
      (Ideal.span ({ex76G₁, ex76G₃} : Set (MvPolynomial (Fin 4) ℚ))) := by
    refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support
      (fun g _ hg ↦ ex76Order.isUnit_leadingCoeff.2 hg) ?_
    rintro p (rfl | rfl) q (rfl | rfl) hne <;> try exact absurd rfl hne
    · rw [degree_ex76G₁.1, degree_ex76G₃.1, Finset.disjoint_left]
      intro i hi₁ hi₃
      fin_cases i <;> simp at hi₁ hi₃
    · rw [degree_ex76G₃.1, degree_ex76G₁.1, Finset.disjoint_left]
      intro i hi₃ hi₁
      fin_cases i <;> simp at hi₃ hi₁
  let r : MvPolynomial (Fin 4) ℚ := X 2 * ex76G₂ + ex76G₃
  have hr_eq : r = monomial (Finsupp.single 2 1 + Finsupp.single 3 2) 1 +
      monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 1 + ex76G₃Tail := by
    dsimp only [r]
    rw [X2_mul_ex76G₂_eq, ex76G₃_eq_monomial_add]
    ring
  have hr_supp : ∀ c ∈ r.support, ∀ f ∈ ({ex76G₁, ex76G₃} : Set (MvPolynomial (Fin 4) ℚ)),
      f ≠ 0 → ¬ ex76Order.degree f ≤ c := by
    intro c hc f hf _
    have hc_cases : c 0 = 0 ∧ (c 1 = 0 ∨ c 2 = 0) := by
      rw [hr_eq] at hc
      rcases Finset.mem_union.1 (support_add hc) with hc | hc
      · rcases Finset.mem_union.1 (support_add hc) with hc | hc
        · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]; simp
        · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]; simp
      · rcases ex76G₃Tail_support_mem hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rcases hf with rfl | rfl
    · rw [degree_ex76G₁.1]
      intro hle
      have h0 := hle 0
      simp [hc_cases.1] at h0
    · rw [degree_ex76G₃.1]
      intro hle
      have h1 := hle 1
      have h2 := hle 2
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide :
        (1 : Fin 4) ≠ 2), Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
        add_zero, zero_add] at h1 h2
      rcases hc_cases.2 with hc1 | hc2 <;> omega
  have hdeg_p : ex76Order.degree (X 2 * ex76G₂) = Finsupp.single 2 1 + Finsupp.single 3 2 := by
    have hp_eq : (X 2 : MvPolynomial (Fin 4) ℚ) * ex76G₂ =
        monomial (Finsupp.single 2 1 + Finsupp.single 3 2) 1 +
          (monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 1 -
            monomial (Finsupp.single 1 1 + Finsupp.single 2 1) 1) := by
      rw [X2_mul_ex76G₂_eq, add_sub_assoc]
    rw [ex76Order, hp_eq]
    refine (weightRefinement_degree_monomial_add MonomialOrder.lex ![4, 1, 5, 3]
      (Finsupp.single 2 1 + Finsupp.single 3 2) _ fun c hc ↦ ?_).1
    rcases Finset.mem_union.1 (support_sub _ _ _ hc) with hc | hc
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
      simp [Finsupp.weight_single]
    · rw [Finset.mem_singleton.1 (support_monomial_subset hc)]
      simp [Finsupp.weight_single]
  have hrem : ex76Order.IsRemainder (X 2 * ex76G₂) ({ex76G₁, ex76G₃} : Set _) r := by
    rw [ex76Order.isRemainder_iff]
    refine ⟨⟨Finsupp.single ⟨ex76G₃, Or.inr rfl⟩ (-1), ?_, fun b ↦ ?_⟩, hr_supp⟩
    · simp only [Finsupp.linearCombination_single, smul_eq_mul, r]
      ring
    · rw [Finsupp.single_apply]
      split_ifs with hb
      · subst hb
        have hp0 : (X 2 * ex76G₂ : MvPolynomial (Fin 4) ℚ) ≠ 0 := by
          intro h0
          have hd0 : ex76Order.degree (X 2 * ex76G₂) = 0 := by rw [h0, ex76Order.degree_zero]
          rw [hdeg_p] at hd0
          have h3 := DFunLike.congr_fun hd0 3
          simp at h3
        rw [ex76Order.toWithBotSyn_withBotDegree_add_le_iff degree_ex76G₃.2.ne_zero
          (neg_ne_zero.2 one_ne_zero) hp0, degree_ex76G₃.1, ex76Order.degree_neg,
          ex76Order.degree_one, map_zero, add_zero, hdeg_p, ex76Order]
        exact (MonomialOrder.weightRefinement_lt_of_weight_lt MonomialOrder.lex ![4, 1, 5, 3]
          (by simp [Finsupp.weight_single])).le
      · simp
  exact hFgb.eq_of_isRemainder (isRemainder_termNormalRemainder ex76Order {ex76G₁, ex76G₃} _) hrem

/-- `z * g_2 + g_3` belongs to $I \cap M$, yet does not lie in $\mathbb{Q}[y, w] \cdot g_2$
(since it contains the monomial $z w^2$ with coefficient $1$). -/
theorem ex76_z_mul_g2_add_g3_mem_inter_and_notMem_span :
    (X 2 * ex76G₂ + ex76G₃ ∈ LinearMap.range (termModuleToPoly ex76T ℚ) ⊓
        ex76I.restrictScalars (MvPolynomial (ComplVars (termSupportVars ex76T)) ℚ)) ∧
      X 2 * ex76G₂ + ex76G₃ ∉
        Submodule.span (MvPolynomial (ComplVars (termSupportVars ex76T)) ℚ)
          ({X 1 ^ i * ex76G₂ | i : ℕ} : Set (MvPolynomial (Fin 4) ℚ)) := by
  have hFdeg : ex76Order.degree '' {g ∈ ex76G | ex76Order.degree g ∈ ex76T} =
      (ex76T : Set ((Fin 4) →₀ ℕ)) := by
    ext t
    refine ⟨?_, fun ht ↦ ?_⟩
    · rintro ⟨f, hf, rfl⟩
      exact hf.2
    · obtain ⟨g, hg, rfl⟩ := ex76T_subset_degree_ex76G ht
      exact ⟨g, ⟨hg, ht⟩, rfl⟩
  have hF0 : ∀ f ∈ ({g ∈ ex76G | ex76Order.degree g ∈ ex76T} : Set _), f ≠ 0 :=
    fun f hf ↦ ex76Order_isReducedGroebnerBasis.ne_zero f hf.1
  have hmem_range : X 2 * ex76G₂ + ex76G₃ ∈ LinearMap.range (termModuleToPoly ex76T ℚ) := by
    rw [← termNormalRemainder_X2_mul_ex76G₂]
    exact termNormalRemainder_mem_range_termModuleToPoly ex76Order hF0 hFdeg _
  have hmem_I : X 2 * ex76G₂ + ex76G₃ ∈ ex76I :=
    ex76I.add_mem (ex76I.mul_mem_left _ (Ideal.subset_span (Or.inr (Or.inl rfl))))
      (Ideal.subset_span (Or.inr (Or.inr rfl)))
  refine ⟨⟨hmem_range, hmem_I⟩, fun hspan ↦ ?_⟩
  have hspan_z0 : ∀ p ∈ Submodule.span (MvPolynomial (ComplVars (termSupportVars ex76T)) ℚ)
      ({X 1 ^ i * ex76G₂ | i : ℕ} : Set (MvPolynomial (Fin 4) ℚ)),
      ∀ c ∈ p.support, c 2 = 0 := by
    intro p hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro c hc
      exact (X1_pow_mul_ex76G₂_support_mem hc).2
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      intro c hc
      rcases Finset.mem_union.1 (support_add hc) with hc | hc
      · exact h₁ c hc
      · exact h₂ c hc
    | smul r x _ hx =>
      have hr : ∀ a ∈ (elimRename (termSupportVars ex76T) ℚ r).support, a 2 = 0 := fun a ha ↦
        (mem_range_elimRename_iff (termSupportVars ex76T)).1 ⟨r, rfl⟩ a ha ⟨2, by simp⟩
      intro c hc
      rw [elimRename_smul_def] at hc
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul _ _ hc)
      simp [hr a ha, hx b hb]
  have hz_not_tail : (Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 2) ∉
      (monomial (Finsupp.single 2 1 + Finsupp.single 3 1) (1 : ℚ) + ex76G₃Tail).support := by
    intro hc
    rcases Finset.mem_union.1 (support_add hc) with hc | hc
    · have h3 := DFunLike.congr_fun (Finset.mem_singleton.1 (support_monomial_subset hc)) 3
      simp at h3
    · rcases ex76G₃Tail_support_mem hc with h | h | h | h | h | h | h <;>
        exact absurd (DFunLike.congr_fun h 3) (by simp)
  have hsum_eq : X 2 * ex76G₂ + ex76G₃ =
      monomial (Finsupp.single 2 1 + Finsupp.single 3 2) 1 +
        (monomial (Finsupp.single 2 1 + Finsupp.single 3 1) 1 + ex76G₃Tail) := by
    rw [X2_mul_ex76G₂_eq, ex76G₃_eq_monomial_add]
    ring
  have hz_mem_supp : Finsupp.single 2 1 + Finsupp.single 3 2 ∈
      (X 2 * ex76G₂ + ex76G₃).support := by
    rw [hsum_eq, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial,
      ite_eq_left_iff.2 fun h ↦ absurd rfl h, notMem_support_iff.1 hz_not_tail, add_zero]
    exact one_ne_zero
  have hz0 := hspan_z0 _ hspan _ hz_mem_supp
  simp at hz0

end Example7_6

end Papers.arxiv_2110_05385
