module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magali Bardet, Rocco Mora, Jean-Pierre
   Tillich, "Decoding Reed-Solomon codes by solving a bilinear system with a Gr\"obner basis
   approach", arXiv:2102.02544 (v3), https://arxiv.org/abs/2102.02544. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02544.DecodingRegimes

/-!
# Counterexamples for Compiled-Source Statement Discrepancies

This module provides compiling counterexamples on genuine carriers for the three statement
discrepancies in `main.tex` (`arXiv:2102.02544v3`) documented in
`README.md#formalization-notes`:

1. **Stopping criterion of Algorithm 1 (`\label{algo:simpleGrobner}`, lines 323–335) and
   Proposition 3 (`\label{prop:S_1_elim}`, lines 404–409)**:
   - `erratum_algo_simpleGrobner`: on the span-equivalent degree-$2$ lists
     $\mathcal{S}_0 = [X_0^2 + X_1, X_0^2 + X_2]$ and $\mathcal{S}'_0 = [X_0^2 + X_2, X_1 - X_2]$
     over $\mathbb{F}_7$ at $D = 2$, the literal single-step dimension test (`naiveRepeatUntilDGB`)
     terminates after one pass on $\mathcal{S}_0$ with dimension $2$ and omits $X_0(X_1 - X_2)$,
     whereas it includes $X_0(X_1 - X_2)$ on $\mathcal{S}'_0$.
   - `erratum_prop_sudan_naive_dgb`: on the $[7, 2]_7$ Reed–Solomon code with $t = 3$ errors
     ($q_1 = 3 \ge 2$), every generator in `bilinearSystemList a b 2 3` has total degree $2$, so
     `naiveRepeatUntilDGB m 2 (bilinearSystemList a b 2 3)` stops after one pass and misses the
     $j = 2, u = 6$ Sudan polynomial `(sudanPoly (ZMod 7) a b 2 3 2).coeff 6`, whereas the
     fixed-point `dGroebnerSpan m 2 (bilinearSystemList a b 2 3)` contains it.
2. **Error-evaluator interpolation formula (`\label{eq:interpolation}`, line 456)**:
   - `erratum_eq_interpolation`: on a $[6, 2]_7$ Reed–Solomon code with $P(X) = 2 + 3X$, single
     error position $\mathcal{E} = \{1\}$, and $e_1 = 1 \neq 0$, the identity
     $\Lambda_{\mathcal{E}}(P - R) = \Omega G$ holds while $\Omega(a_1) \neq -e_1$ because
     $\prod_{j \notin \mathcal{E}}(a_1 - a_j) \equiv 3 \not\equiv 1 \pmod 7$.
3. **Boundary case $s = 0$ in Theorem 5 (`\label{th:main}`, lines 511–519) and Lemma 6
   (`\label{lem:chiss}`, line 535)**:
   - `erratum_lem_chiss_and_th_main_zero`: on a $[4, 2]_7$ Reed–Solomon code with $P(X) = 1 + 2X$
     and $t = 1$ nonzero error, $\chi(0, 0) = 0 \neq 1 = (\Lambda R + \Omega G)^0$ and
     $\chi(0, 0)\chi(1, 0) - \chi(1, 0) = -\Lambda \notin_{\mathrm{coef}} \mathcal{I}_2$.

## Main declarations

- `Papers.«arxiv-2102.02544».naiveRepeatUntilDGB`,
- `Papers.«arxiv-2102.02544».naiveRepeatUntilDGB_def`,
- `Papers.«arxiv-2102.02544».erratum_algo_simpleGrobner`,
- `Papers.«arxiv-2102.02544».erratum_prop_sudan_naive_dgb`,
- `Papers.«arxiv-2102.02544».erratum_eq_interpolation`,
- `Papers.«arxiv-2102.02544».erratum_lem_chiss_and_th_main_zero`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`):
  - Algorithm 1 (`\label{algo:simpleGrobner}`) and Proposition 3 (`\label{prop:S_1_elim}`):
    `Papers.«arxiv-2102.02544».naiveRepeatUntilDGB`,
    `Papers.«arxiv-2102.02544».erratum_algo_simpleGrobner`,
    `Papers.«arxiv-2102.02544».erratum_prop_sudan_naive_dgb`.
  - Equation `\label{eq:interpolation}`: `Papers.«arxiv-2102.02544».erratum_eq_interpolation`.
  - Theorem 5 (`\label{th:main}`) and Lemma 6 (`\label{lem:chiss}`):
    `Papers.«arxiv-2102.02544».erratum_lem_chiss_and_th_main_zero`.

## Formalization Notes

See `README.md#formalization-notes` for full mathematical context and repaired statements.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators MonomialOrder

attribute [local instance] fact_prime_seven

section ErrataCounterexamples

/-- Literal single-step dimension-increase loop updating `S` to `echelonPolys m D S` and repeating
only while the `F`-vector-space dimension strictly increases over the pre-step iterate `S`. -/
noncomputable def naiveRepeatUntilDGB {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    List (MvPolynomial σ F) :=
  let next := echelonPolys m D S
  if Module.finrank F (Submodule.span F {f | f ∈ S}) <
      Module.finrank F (Submodule.span F {f | f ∈ next}) then
    naiveRepeatUntilDGB m D next
  else
    next
termination_by (sortedMonomialsDegLE m D).length -
  Module.finrank F (Submodule.span F {f | f ∈ S})
decreasing_by
  rename_i h
  exact Nat.sub_lt_sub_left (h.trans_le (finrank_span_echelonPolys_le m D S)) h

/-- One-step unfolding equation for `naiveRepeatUntilDGB`. -/
theorem naiveRepeatUntilDGB_def {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F)) :
    naiveRepeatUntilDGB m D S =
      let next := echelonPolys m D S
      if Module.finrank F (Submodule.span F {f | f ∈ S}) <
          Module.finrank F (Submodule.span F {f | f ∈ next}) then
        naiveRepeatUntilDGB m D next
      else
        next := by
  conv_lhs => rw [naiveRepeatUntilDGB]

private lemma span_le_naiveRepeatUntilDGB {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    (m : MonomialOrder σ) (D : ℕ) (S : List (MvPolynomial σ F))
    (hdeg : ∀ f ∈ S, f.totalDegree ≤ D) :
    Submodule.span F {f | f ∈ S} ≤ Submodule.span F {g | g ∈ naiveRepeatUntilDGB m D S} := by
  induction S using naiveRepeatUntilDGB.induct m D with
  | case1 S next hlt ih =>
    rw [naiveRepeatUntilDGB_def, ite_eq_left hlt]
    exact (span_le_span_echelonPolys m D hdeg).trans
      (ih (fun g hg ↦ totalDegree_le_of_mem_echelonPolys m D S hg))
  | case2 S next hnot =>
    rw [naiveRepeatUntilDGB_def, ite_eq_right hnot]
    exact span_le_span_echelonPolys m D hdeg

/-- Over `ZMod 7` in three variables under `degRevLex` at `D = 2`, the lists
`S₀ = [X₀² + X₁, X₀² + X₂]` and `S'₀ = [X₀² + X₂, X₁ - X₂]` span the same 2-dimensional subspace,
yet `naiveRepeatUntilDGB m 2 S₀` stops after one pass with dimension `2` and omits `X₀(X₁ - X₂)`,
while `naiveRepeatUntilDGB m 2 S'₀` and `dGroebnerSpan m 2 S₀` both contain `X₀(X₁ - X₂)`. -/
theorem erratum_algo_simpleGrobner :
    let m : MonomialOrder (Fin 3) := TauCeti.MonomialOrder.degRevLex
    let x0 : MvPolynomial (Fin 3) (ZMod 7) := MvPolynomial.X 0
    let x1 : MvPolynomial (Fin 3) (ZMod 7) := MvPolynomial.X 1
    let x2 : MvPolynomial (Fin 3) (ZMod 7) := MvPolynomial.X 2
    let f1 : MvPolynomial (Fin 3) (ZMod 7) := x0 ^ 2 + x1
    let f2 : MvPolynomial (Fin 3) (ZMod 7) := x0 ^ 2 + x2
    let S0 : List (MvPolynomial (Fin 3) (ZMod 7)) := [f1, f2]
    let S0' : List (MvPolynomial (Fin 3) (ZMod 7)) := [f2, x1 - x2]
    Submodule.span (ZMod 7) {f | f ∈ S0} = Submodule.span (ZMod 7) {f | f ∈ S0'} ∧
      Module.finrank (ZMod 7) (Submodule.span (ZMod 7) {f | f ∈ naiveRepeatUntilDGB m 2 S0}) = 2 ∧
      x0 * (x1 - x2) ∉ Submodule.span (ZMod 7) {f | f ∈ naiveRepeatUntilDGB m 2 S0} ∧
      x0 * (x1 - x2) ∈ Submodule.span (ZMod 7) {f | f ∈ naiveRepeatUntilDGB m 2 S0'} ∧
      x0 * (x1 - x2) ∈ dGroebnerSpan m 2 S0 := by
  intro m x0 x1 x2 f1 f2 S0 S0'
  have hf12 : x1 - x2 = f1 - f2 := by
    simp only [f1, f2]
    ring
  have hf1_eq : f1 = f2 + (x1 - x2) := by
    simp only [f1, f2]
    ring
  have hspan_eq : Submodule.span (ZMod 7) {f | f ∈ S0} =
      Submodule.span (ZMod 7) {f | f ∈ S0'} := by
    apply le_antisymm
    · refine Submodule.span_le.mpr fun g hg ↦ ?_
      simp only [Set.mem_ofPred_eq, S0, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · rw [hf1_eq]
        exact add_mem (Submodule.subset_span (by simp [S0']))
          (Submodule.subset_span (by simp [S0']))
      · exact Submodule.subset_span (by simp [S0'])
    · refine Submodule.span_le.mpr fun g hg ↦ ?_
      simp only [Set.mem_ofPred_eq, S0', List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact Submodule.subset_span (by simp [S0])
      · rw [hf12]
        exact sub_mem (Submodule.subset_span (by simp [S0]))
          (Submodule.subset_span (by simp [S0]))
  have hv1_lin : LinearIndependent (ZMod 7) ![f1, f2] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hadd : ∀ p q : MvPolynomial (Fin 3) (ZMod 7), ∀ t,
        (p + q).coeff t = p.coeff t + q.coeff t := fun _ _ _ ↦ by simp
    have hcz : ∀ t, (0 : MvPolynomial (Fin 3) (ZMod 7)).coeff t = 0 := fun _ ↦ by simp
    have hcoeff1 := congrArg (fun p : MvPolynomial (Fin 3) (ZMod 7) ↦
      p.coeff (Finsupp.single (1 : Fin 3) 1)) hc
    have hcoeff2 := congrArg (fun p : MvPolynomial (Fin 3) (ZMod 7) ↦
      p.coeff (Finsupp.single (2 : Fin 3) 1)) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hadd,
      MvPolynomial.coeff_smul, smul_eq_mul, hcz, f1, f2, x0, x1, x2]
      at hcoeff1 hcoeff2
    have h1 : c 0 = 0 := by
      have h0sq1 : (MvPolynomial.X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) (ZMod 7)).coeff
          (Finsupp.single 1 1) = 0 := by
        rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
        exact ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 1)
      have hx21 : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) (ZMod 7)).coeff
          (Finsupp.single 1 1) = 0 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
        exact ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 1)
      simpa [h0sq1, hx21] using hcoeff1
    have h2 : c 1 = 0 := by
      have h0sq2 : (MvPolynomial.X (0 : Fin 3) ^ 2 : MvPolynomial (Fin 3) (ZMod 7)).coeff
          (Finsupp.single 2 1) = 0 := by
        rw [sq, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial]
        exact ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 2)
      have hx12 : (MvPolynomial.X (1 : Fin 3) : MvPolynomial (Fin 3) (ZMod 7)).coeff
          (Finsupp.single 2 1) = 0 := by
        rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
        exact ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 2)
      simpa [h0sq2, hx12] using hcoeff2
    fin_cases i
    · exact h1
    · exact h2
  have hrange0 : Set.range (![f1, f2] : Fin 2 → MvPolynomial (Fin 3) (ZMod 7)) =
      {f | f ∈ S0} := by
    ext g
    simp [S0, Matrix.range_cons, or_comm]
  have hfin0 : Module.finrank (ZMod 7) (Submodule.span (ZMod 7) {f | f ∈ S0}) = 2 := by
    rw [← hrange0, finrank_span_eq_card hv1_lin, Fintype.card_fin]
  have hadd : ∀ p q : MvPolynomial (Fin 3) (ZMod 7), ∀ t,
      (p + q).coeff t = p.coeff t + q.coeff t := fun _ _ _ ↦ by simp
  have hf1_deg : f1.totalDegree = 2 := by
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [sq]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [x0])
      · simp [x1]
    · have hm : (Finsupp.single (0 : Fin 3) 2).sum (fun _ e ↦ e) = 2 :=
        Finsupp.sum_single_index rfl
      refine hm ▸ MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ?_)
      dsimp only [f1, x0, x1]
      rw [sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, hadd,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ← Finsupp.single_add,
        ite_eq_left rfl, ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 0),
        one_mul, add_zero]
      decide
  have hf2_deg : f2.totalDegree = 2 := by
    apply le_antisymm
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · rw [sq]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by simp [x0])
      · simp [x2]
    · have hm : (Finsupp.single (0 : Fin 3) 2).sum (fun _ e ↦ e) = 2 :=
        Finsupp.sum_single_index rfl
      refine hm ▸ MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr ?_)
      dsimp only [f2, x0, x2]
      rw [sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, hadd,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ← Finsupp.single_add,
        ite_eq_left rfl, ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 0),
        one_mul, add_zero]
      decide
  have hech_span : Submodule.span (ZMod 7) {g | g ∈ echelonPolys m 2 S0} =
      Submodule.span (ZMod 7) {f | f ∈ S0} := by
    apply le_antisymm
    · rw [span_echelonPolys_eq]
      refine Submodule.span_le.mpr ?_
      rintro p ⟨f, hfS, t, _, hdeg, rfl⟩
      have hf_deg2 : f.totalDegree = 2 := by
        simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hfS
        rcases hfS with rfl | rfl <;> assumption
      have ht0 : t = 0 := by
        rw [← Finsupp.degree_eq_zero_iff]
        omega
      rw [ht0, MvPolynomial.monomial_zero', MvPolynomial.C_1, one_mul]
      exact Submodule.subset_span hfS
    · exact span_le_span_echelonPolys m 2 fun f hf ↦ by
        simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl <;> omega
  have hnaive_eq : Submodule.span (ZMod 7) {f | f ∈ naiveRepeatUntilDGB m 2 S0} =
      Submodule.span (ZMod 7) {f | f ∈ S0} := by
    rw [naiveRepeatUntilDGB, ite_eq_right (by rw [hech_span]; exact lt_irrefl _), hech_span]
  have hnot_mem : x0 * (x1 - x2) ∉ Submodule.span (ZMod 7) {f | f ∈ S0} := by
    intro hmem
    have hcoeff0 : ∀ g ∈ Submodule.span (ZMod 7) {f | f ∈ S0},
        g.coeff (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1) = 0 := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem u hu =>
        simp only [Set.mem_ofPred_eq, S0, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · dsimp only [f1, x0, x1]
          rw [sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, hadd,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
            ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 0),
            ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 0), add_zero]
        · dsimp only [f2, x0, x2]
          rw [sq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, hadd,
            MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
            ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 0),
            ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 0), add_zero]
      | zero => simp
      | add u v _ _ hu hv => simp [hu, hv]
      | smul a u _ hu => simp [hu]
    have h0 := hcoeff0 (x0 * (x1 - x2)) hmem
    have h1 : (x0 * (x1 - x2)).coeff
        (Finsupp.single (0 : Fin 3) 1 + Finsupp.single (1 : Fin 3) 1) = 1 := by
      dsimp only [x0, x1, x2]
      rw [mul_sub, MvPolynomial.coeff_sub, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl,
        ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 1), one_mul, sub_zero]
    rw [h1] at h0
    exact one_ne_zero h0
  have hx12_deg : (x1 - x2).totalDegree ≤ 2 := by
    have hsub : (x1 - x2).totalDegree ≤ max x1.totalDegree x2.totalDegree := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add x1 (-x2)).trans (max_le_max le_rfl ?_)
      simp [x2]
    exact hsub.trans (max_le (by simp [x1]) (by simp [x2]))
  have hS0'_deg : ∀ f ∈ S0', f.totalDegree ≤ 2 := by
    intro f hf
    simp only [S0', List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact hf2_deg.le
    · exact hx12_deg
  have hx0_mul_ech : x0 * (x1 - x2) ∈
      Submodule.span (ZMod 7) {g | g ∈ echelonPolys m 2 S0'} := by
    rw [span_echelonPolys_eq]
    refine Submodule.subset_span ⟨x1 - x2, by simp [S0'], Finsupp.single 0 1, ?_, ?_, ?_⟩
    · intro h0
      have h1 := congrArg (fun p : MvPolynomial (Fin 3) (ZMod 7) ↦
        p.coeff (Finsupp.single (1 : Fin 3) 1)) h0
      dsimp only [x1, x2] at h1
      rw [MvPolynomial.coeff_sub, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl,
        ite_eq_right (fun h ↦ by simpa using DFunLike.congr_fun h 1), sub_zero] at h1
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
      exact one_ne_zero h1
    · have h1_deg : (x1 - x2).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        refine (MvPolynomial.totalDegree_add x1 (-x2)).trans (max_le (by simp [x1]) ?_)
        simp [x2]
      have ht_deg : (Finsupp.single (0 : Fin 3) 1).degree = 1 := Finsupp.degree_single 0 1
      omega
    · simp [x0, MvPolynomial.X]
  have hx0_mul_naive' :
      x0 * (x1 - x2) ∈ Submodule.span (ZMod 7) {f | f ∈ naiveRepeatUntilDGB m 2 S0'} := by
    have hfin_lt : Module.finrank (ZMod 7) (Submodule.span (ZMod 7) {f | f ∈ S0'}) <
        Module.finrank (ZMod 7) (Submodule.span (ZMod 7) {g | g ∈ echelonPolys m 2 S0'}) := by
      have hle : Submodule.span (ZMod 7) {f | f ∈ S0'} ≤
          Submodule.span (ZMod 7) {g | g ∈ echelonPolys m 2 S0'} :=
        span_le_span_echelonPolys m 2 hS0'_deg
      have hne_span : Submodule.span (ZMod 7) {f | f ∈ S0'} ≠
          Submodule.span (ZMod 7) {g | g ∈ echelonPolys m 2 S0'} := by
        intro heq
        exact hnot_mem (hspan_eq ▸ (heq ▸ hx0_mul_ech))
      have hfin_ech : Module.Finite (ZMod 7)
          (Submodule.span (ZMod 7) {g | g ∈ echelonPolys m 2 S0'}) :=
        Module.Finite.span_of_finite (ZMod 7) (List.finite_toSet _)
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hle hne_span)
    rw [naiveRepeatUntilDGB, ite_eq_left hfin_lt]
    exact span_le_naiveRepeatUntilDGB m 2 (echelonPolys m 2 S0')
      (fun g hg ↦ totalDegree_le_of_mem_echelonPolys m 2 S0' hg) hx0_mul_ech
  have hx0_mul_dgb : x0 * (x1 - x2) ∈ dGroebnerSpan m 2 S0 := by
    have hm' := isGradedMonomialOrder_degRevLex (σ := Fin 3)
    have hS0_deg : ∀ f ∈ S0, f.totalDegree ≤ 2 := by
      intro f hf
      simp only [S0, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> omega
    rw [dGroebnerSpan_eq_of_span_eq hm' 2 hspan_eq hS0_deg hS0'_deg]
    have hx12_dgb : x1 - x2 ∈ dGroebnerSpan m 2 S0' :=
      mem_dGroebnerSpan_of_mem m 2 (by simp [S0']) hx12_deg
    have hx12_deg1 : (x1 - x2).totalDegree ≤ 1 := by
      rw [sub_eq_add_neg]
      refine (MvPolynomial.totalDegree_add x1 (-x2)).trans (max_le (by simp [x1]) ?_)
      simp [x2]
    exact mul_mem_dGroebnerSpan hm' 2 S0' hx12_dgb x0
      (Or.inr (Or.inr (by simp [x0]; omega)))
  exact ⟨hspan_eq, by rw [hnaive_eq, hfin0], by rw [hnaive_eq]; exact hnot_mem,
    hx0_mul_naive', hx0_mul_dgb⟩

private lemma eval_sudanPoly_eq_mod {F : Type*} [Field F] {n : ℕ} (a b : Fin n → F)
    {k t : ℕ} (pVal : Fin k → F) (lamVal : Fin t → F) (j u : ℕ) :
    MvPolynomial.eval (Sum.elim pVal lamVal) ((sudanPoly F a b k t j).coeff u) =
      ((reconstructedErrorLocator lamVal * lagrangeInterpPoly a b ^ j) %ₘ
        supportVanishingPoly a).coeff u := by
  let σ : Unknown k t → F := Sum.elim pVal lamVal
  have hmon : (supportVanishingPoly a).Monic := monic_supportVanishingPoly a
  have hcomp : (MvPolynomial.eval σ).comp
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F) = RingHom.id F := by
    ext c
    simp
  have hLam_map : (errorLocatorVarPoly F k t).map (MvPolynomial.eval σ) =
      reconstructedErrorLocator lamVal := by
    rw [errorLocatorVarPoly_def, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, reconstructedErrorLocator_def]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [σ]
  have hR_map : (((lagrangeInterpPoly a b) ^ j).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)).map (MvPolynomial.eval σ) =
      lagrangeInterpPoly a b ^ j := by
    rw [Polynomial.map_map, hcomp, Polynomial.map_id]
  have hG_map : ((supportVanishingPoly a).map
      (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F)).map (MvPolynomial.eval σ) =
      supportVanishingPoly a := by
    rw [Polynomial.map_map, hcomp, Polynomial.map_id]
  have hmap_mod := Polynomial.map_modByMonic (MvPolynomial.eval σ)
    (q := (supportVanishingPoly a).map (MvPolynomial.C : F →+* MvPolynomial (Unknown k t) F))
    (p := errorLocatorVarPoly F k t * ((lagrangeInterpPoly a b) ^ j).map MvPolynomial.C)
    (hmon.map _)
  rw [Polynomial.map_mul, hLam_map, hR_map, hG_map] at hmap_mod
  rw [sudanPoly_def, ← Polynomial.coeff_map, hmap_mod]

/-- On the `[7, 2]_7` Reed–Solomon code with evaluation support `a l = l`, zero message
polynomial, error support `E = {1, 2, 3}` of size `t = 3` (`sudanMaxPower 7 2 3 = 3 ≥ 2`), and
received word `b = ![0, 1, 1, 2, 0, 0, 0]`, the literal `naiveRepeatUntilDGB` loop at `D = 2`
terminates after one pass and misses `(sudanPoly (ZMod 7) a b 2 3 2).coeff 6` (`j = 2, u = 6`),
whereas `dGroebnerSpan m 2 (bilinearSystemList a b 2 3)` contains it. -/
theorem erratum_prop_sudan_naive_dgb :
    let a : Fin 7 → ZMod 7 := fun l ↦ ((l : ℕ) : ZMod 7)
    let P_ground : (ZMod 7)[X] := 0
    let E : Finset (Fin 7) := {1, 2, 3}
    let b : Fin 7 → ZMod 7 := ![0, 1, 1, 2, 0, 0, 0]
    let m : MonomialOrder (Unknown 2 3) := unknownDegRevLex 2 3
    Function.Injective a ∧
      P_ground ∈ Polynomial.degreeLT (ZMod 7) 2 ∧
      E.card = 3 ∧
      (∀ l ∉ E, b l = P_ground.eval (a l)) ∧
      (∀ l ∈ E, b l ≠ P_ground.eval (a l)) ∧
      2 ≤ sudanMaxPower 7 2 3 ∧
      (sudanPoly (ZMod 7) a b 2 3 2).coeff 6 ∉
        Submodule.span (ZMod 7)
          {f | f ∈ naiveRepeatUntilDGB m 2 (bilinearSystemList a b 2 3)} ∧
      (sudanPoly (ZMod 7) a b 2 3 2).coeff 6 ∈
        dGroebnerSpan m 2 (bilinearSystemList a b 2 3) := by
  intro a P_ground E b m
  have ha : Function.Injective a := by decide
  have hP : P_ground ∈ Polynomial.degreeLT (ZMod 7) 2 := zero_mem _
  have hE : E.card = 3 := by decide
  have hb_out : ∀ l ∉ E, b l = P_ground.eval (a l) := by
    simp only [P_ground, Polynomial.eval_zero]
    decide
  have hb_in : ∀ l ∈ E, b l ≠ P_ground.eval (a l) := by
    simp only [P_ground, Polynomial.eval_zero]
    decide
  have hq : 2 ≤ sudanMaxPower 7 2 3 := by decide
  have hm := isGradedMonomialOrder_unknownDegRevLex 2 3
  have hdgb : (sudanPoly (ZMod 7) a b 2 3 2).coeff 6 ∈
      dGroebnerSpan m 2 (bilinearSystemList a b 2 3) :=
    mem_dGroebnerSpan_two_coeff_sudanPoly ha b (by decide : 2 ≤ 2) hm
      (by decide : 1 ≤ 2) hq (by decide : 3 + (2 - 1) * 2 + 1 ≤ 6) (by decide : 6 ≤ 7 - 1)
  have hech_span : Submodule.span (ZMod 7)
      {g | g ∈ echelonPolys m 2 (bilinearSystemList a b 2 3)} =
      Submodule.span (ZMod 7) {f | f ∈ bilinearSystemList a b 2 3} := by
    apply le_antisymm
    · rw [span_echelonPolys_eq]
      refine Submodule.span_le.mpr ?_
      rintro p ⟨f, hfS, t, _, hdeg, rfl⟩
      obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b 2 3 f).mp hfS
      have hf2 := totalDegree_bilinearSystemEq_eq_two a b (by decide : 1 ≤ 2) (by decide : 1 ≤ 3) l
      have ht0 : t = 0 := by
        rw [← Finsupp.degree_eq_zero_iff]
        omega
      rw [ht0, MvPolynomial.monomial_zero', MvPolynomial.C_1, one_mul]
      exact Submodule.subset_span hfS
    · refine span_le_span_echelonPolys m 2 fun f hf ↦ ?_
      obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b 2 3 f).mp hf
      exact totalDegree_bilinearSystemEq_le a b 2 3 l
  have hnaive_span : Submodule.span (ZMod 7)
      {f | f ∈ naiveRepeatUntilDGB m 2 (bilinearSystemList a b 2 3)} =
      Submodule.span (ZMod 7) {f | f ∈ bilinearSystemList a b 2 3} := by
    rw [naiveRepeatUntilDGB_def, ite_eq_right (by rw [hech_span]; exact lt_irrefl _), hech_span]
  refine ⟨ha, hP, hE, hb_out, hb_in, hq, ?_, hdgb⟩
  rw [hnaive_span]
  intro hmem
  let pt1 : Unknown 2 3 → ZMod 7 := Sum.elim ![0, 0] ![1, 0, 0]
  let pt2 : Unknown 2 3 → ZMod 7 := Sum.elim ![0, 0] ![0, 1, 0]
  let pt3 : Unknown 2 3 → ZMod 7 := Sum.elim ![0, 0] ![0, 0, 1]
  let pt4 : Unknown 2 3 → ZMod 7 := Sum.elim ![1, 0] ![0, 1, 0]
  let pt5 : Unknown 2 3 → ZMod 7 := Sum.elim ![1, 0] ![0, 0, 0]
  let pt6 : Unknown 2 3 → ZMod 7 := Sum.elim ![1, 0] ![0, 0, 1]
  let pt7 : Unknown 2 3 → ZMod 7 := Sum.elim ![0, 1] ![0, 0, 0]
  let Φ : MvPolynomial (Unknown 2 3) (ZMod 7) → ZMod 7 := fun g ↦
    MvPolynomial.eval pt1 g +
      MvPolynomial.eval pt2 g +
      (5 : ZMod 7) * MvPolynomial.eval pt3 g +
      (5 : ZMod 7) * MvPolynomial.eval pt4 g +
      (6 : ZMod 7) * MvPolynomial.eval pt5 g +
      MvPolynomial.eval pt6 g +
      (2 : ZMod 7) * MvPolynomial.eval pt7 g
  have hΦ_bilin : ∀ l : Fin 7, Φ (bilinearSystemEq a b 2 3 l) = 0 := by
    have hev : ∀ (pV : Fin 2 → ZMod 7) (lamV : Fin 3 → ZMod 7) (l : Fin 7),
        MvPolynomial.eval (Sum.elim pV lamV) (bilinearSystemEq a b 2 3 l) =
          (pV 0 + pV 1 * a l - b l) *
            (a l ^ 3 + lamV 0 + lamV 1 * a l + lamV 2 * a l ^ 2) := by
      intro pV lamV l
      let σ : Unknown 2 3 → ZMod 7 := Sum.elim pV lamV
      rw [bilinearSystemEq_eq_eval, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_C]
      change MvPolynomial.eval σ
        ((messagePoly (ZMod 7) 2 3).eval (MvPolynomial.C (a l)) *
          (errorLocatorVarPoly (ZMod 7) 2 3).eval (MvPolynomial.C (a l)) -
          MvPolynomial.C (b l) *
            (errorLocatorVarPoly (ZMod 7) 2 3).eval (MvPolynomial.C (a l))) = _
      rw [map_sub, map_mul, map_mul, MvPolynomial.eval_C, messagePoly_def,
        errorLocatorVarPoly_def, Polynomial.eval_finsetSum, Polynomial.eval_add,
        Polynomial.eval_X_pow, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_monomial, map_add, map_mul, map_pow,
        MvPolynomial.eval_X, MvPolynomial.eval_C, σ, Sum.elim_inl, Sum.elim_inr,
        Fin.sum_univ_two, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
        pow_zero, pow_one, mul_one]
      ring
    intro l
    dsimp only [Φ, pt1, pt2, pt3, pt4, pt5, pt6, pt7]
    rw [hev, hev, hev, hev, hev, hev, hev]
    fin_cases l <;> decide
  have hΦ_span : ∀ g ∈ Submodule.span (ZMod 7) {f | f ∈ bilinearSystemList a b 2 3}, Φ g = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b 2 3 f).mp hf
      exact hΦ_bilin l
    | zero => simp [Φ]
    | add u v _ _ hu hv =>
      dsimp only [Φ] at hu hv ⊢
      simp only [map_add]
      linear_combination hu + hv
    | smul c u _ hu =>
      dsimp only [Φ] at hu ⊢
      simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
      linear_combination c * hu
  have hΦ_zero := hΦ_span _ hmem
  have hΦ_sudan : Φ ((sudanPoly (ZMod 7) a b 2 3 2).coeff 6) = 1 := by
    dsimp only [Φ, pt1, pt2, pt3, pt4, pt5, pt6, pt7]
    simp_rw [eval_sudanPoly_eq_mod]
    let R := lagrangeInterpPoly a b
    let G := supportVanishingPoly a
    have hG : G.Monic := monic_supportVanishingPoly a
    let L_tot : (ZMod 7)[X] :=
      reconstructedErrorLocator (![1, 0, 0] : Fin 3 → ZMod 7) +
      reconstructedErrorLocator (![0, 1, 0] : Fin 3 → ZMod 7) +
      Polynomial.C (5 : ZMod 7) * reconstructedErrorLocator (![0, 0, 1] : Fin 3 → ZMod 7) +
      Polynomial.C (5 : ZMod 7) * reconstructedErrorLocator (![0, 1, 0] : Fin 3 → ZMod 7) +
      Polynomial.C (6 : ZMod 7) * reconstructedErrorLocator (![0, 0, 0] : Fin 3 → ZMod 7) +
      reconstructedErrorLocator (![0, 0, 1] : Fin 3 → ZMod 7) +
      Polynomial.C (2 : ZMod 7) * reconstructedErrorLocator (![0, 0, 0] : Fin 3 → ZMod 7)
    have hlin_mod :
        ((reconstructedErrorLocator (![1, 0, 0] : Fin 3 → ZMod 7) * R ^ 2) %ₘ G).coeff 6 +
        ((reconstructedErrorLocator (![0, 1, 0] : Fin 3 → ZMod 7) * R ^ 2) %ₘ G).coeff 6 +
        (5 : ZMod 7) *
          ((reconstructedErrorLocator (![0, 0, 1] : Fin 3 → ZMod 7) * R ^ 2) %ₘ G).coeff 6 +
        (5 : ZMod 7) *
          ((reconstructedErrorLocator (![0, 1, 0] : Fin 3 → ZMod 7) * R ^ 2) %ₘ G).coeff 6 +
        (6 : ZMod 7) *
          ((reconstructedErrorLocator (![0, 0, 0] : Fin 3 → ZMod 7) * R ^ 2) %ₘ G).coeff 6 +
        ((reconstructedErrorLocator (![0, 0, 1] : Fin 3 → ZMod 7) * R ^ 2) %ₘ G).coeff 6 +
        (2 : ZMod 7) *
          ((reconstructedErrorLocator (![0, 0, 0] : Fin 3 → ZMod 7) * R ^ 2) %ₘ G).coeff 6 =
        ((L_tot * R ^ 2) %ₘ G).coeff 6 := by
      have hsmul : ∀ (c : ZMod 7) (Q : (ZMod 7)[X]),
          c * (Q %ₘ G).coeff 6 = ((Polynomial.C c * Q) %ₘ G).coeff 6 := by
        intro c Q
        rw [← Polynomial.smul_eq_C_mul, Polynomial.smul_modByMonic, Polynomial.smul_eq_C_mul,
          Polynomial.coeff_C_mul]
      simp_rw [hsmul, ← Polynomial.coeff_add, ← Polynomial.add_modByMonic]
      refine congrArg (fun Q : (ZMod 7)[X] ↦ (Q %ₘ G).coeff 6) ?_
      dsimp only [L_tot]
      ring
    rw [hlin_mod]
    let rem_tot : (ZMod 7)[X] :=
      Polynomial.C 3 * Polynomial.X + Polynomial.C 5 * Polynomial.X ^ 2 +
        Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C 4 * Polynomial.X ^ 4 +
        Polynomial.C 3 * Polynomial.X ^ 5 + Polynomial.X ^ 6
    have hrem_deg : rem_tot.degree < (7 : WithBot ℕ) := by
      dsimp only [rem_tot]
      compute_degree!
    have hmod_deg : ((L_tot * R ^ 2) %ₘ G).degree < (7 : WithBot ℕ) :=
      (Polynomial.degree_modByMonic_lt _ hG).trans_eq
        (by rw [degree_supportVanishingPoly, Fintype.card_fin]; rfl)
    have hrem_eq : (L_tot * R ^ 2) %ₘ G = rem_tot := by
      refine sub_eq_zero.mp
        (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ ha.injOn ?_ ?_)
      · rw [Finset.card_univ, Fintype.card_fin]
        exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt hmod_deg hrem_deg)
      · intro l _
        have hdiv := congrArg (Polynomial.eval (a l))
          (Polynomial.modByMonic_add_div (L_tot * R ^ 2) G)
        rw [Polynomial.eval_add, Polynomial.eval_mul, eval_supportVanishingPoly_at,
          zero_mul, add_zero] at hdiv
        rw [Polynomial.eval_sub, hdiv, Polynomial.eval_mul, Polynomial.eval_pow,
          eval_lagrangeInterpPoly ha b l]
        dsimp only [L_tot, rem_tot]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X, eval_reconstructedErrorLocator,
          Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
        fin_cases l <;> decide
    rw [hrem_eq]
    dsimp only [rem_tot]
    simp
  rw [hΦ_sudan] at hΦ_zero
  exact one_ne_zero hΦ_zero

/-- Over `ZMod 7` on the `[6, 2]_7` Reed–Solomon code with evaluation support `a l = l`, message
polynomial `P(X) = 2 + 3X`, single error position `E = {1}`, and error value `e₁ = 1 ≠ 0`, the
divisibility identity `Λ_E (P - R) = Ω G` holds while `(groundErrorEvaluator a b E).eval (a 1) ≠
-(b 1 - P.eval (a 1))`. -/
theorem erratum_eq_interpolation :
    let a : Fin 6 → ZMod 7 := fun l ↦ (l : ZMod 7)
    let P_ground : (ZMod 7)[X] := Polynomial.C 2 + Polynomial.C 3 * Polynomial.X
    let E : Finset (Fin 6) := {1}
    let b : Fin 6 → ZMod 7 :=
      fun l ↦ if l ∈ E then P_ground.eval (a l) + 1 else P_ground.eval (a l)
    let i : Fin 6 := 1
    Function.Injective a ∧
      P_ground ∈ Polynomial.degreeLT (ZMod 7) 2 ∧
      E.card + 2 ≤ 6 ∧
      (∀ l ∉ E, b l = P_ground.eval (a l)) ∧
      i ∈ E ∧
      b i - P_ground.eval (a i) ≠ 0 ∧
      groundErrorLocator a E * (P_ground - lagrangeInterpPoly a b) =
        groundErrorEvaluator a b E * supportVanishingPoly a ∧
      (groundErrorEvaluator a b E).eval (a i) ≠ -(b i - P_ground.eval (a i)) := by
  intro a P_ground E b i
  have ha : Function.Injective a := by decide
  have hP : P_ground ∈ Polynomial.degreeLT (ZMod 7) 2 := by
    rw [Polynomial.mem_degreeLT]
    dsimp [P_ground]
    compute_degree!
  have hEk : E.card + 2 ≤ 6 := by decide
  have hb_out : ∀ l ∉ E, b l = P_ground.eval (a l) := by
    intro l hl
    simp [b, hl]
  have hi : i ∈ E := by decide
  have herr_ne : b i - P_ground.eval (a i) ≠ 0 := by
    have hval : b i - P_ground.eval (a i) = 1 := by
      simp [b, hi]
    rw [hval]
    exact one_ne_zero
  have hkey := groundErrorEvaluator_mul_supportVanishingPoly ha b hP hEk hb_out
  have hmul := eval_groundErrorEvaluator_mul_prod ha b hkey i
  have hnot_eq : (groundErrorEvaluator a b E).eval (a i) ≠ -(b i - P_ground.eval (a i)) := by
    intro heq
    rw [heq] at hmul
    have herr_eq : b i - P_ground.eval (a i) = 1 := by simp [b, hi]
    rw [herr_eq] at hmul
    have hprod_ne : (-1 : ZMod 7) * ∏ j ∈ Finset.univ \ E, (a i - a j) ≠ -1 := by decide
    exact hprod_ne hmul
  exact ⟨ha, hP, hEk, hb_out, hi, herr_ne, hkey, hnot_eq⟩

/-- Over `ZMod 7` on the `[4, 2]_7` Reed–Solomon code with message polynomial `P(X) = 1 + 2X`
and `t = 1` nonzero error at `E = {1}` (`e₁ = 3`), both
`chiPoly (ZMod 7) a b 2 1 0 0 ≠ (Λ R + Ω G)^0` and
`¬ coeffInIdeal (χ(0, 0) χ(1, 0) - χ(1, 0)) (dGroebnerSpan m 2 (bilinearSystemList a b 2 1))`
hold. -/
theorem erratum_lem_chiss_and_th_main_zero :
    let a : Fin 4 → ZMod 7 := fun l ↦ (l : ZMod 7)
    let P_ground : (ZMod 7)[X] := Polynomial.C 1 + Polynomial.C 2 * Polynomial.X
    let E : Finset (Fin 4) := {1}
    let b : Fin 4 → ZMod 7 :=
      fun l ↦ if l ∈ E then P_ground.eval (a l) + 3 else P_ground.eval (a l)
    let m : MonomialOrder (Unknown 2 1) := unknownDegRevLex 2 1
    Function.Injective a ∧
      P_ground ∈ Polynomial.degreeLT (ZMod 7) 2 ∧
      E.card = 1 ∧
      chiPoly (ZMod 7) a b 2 1 0 0 ≠
        (errorLocatorVarPoly (ZMod 7) 2 1 * (lagrangeInterpPoly a b).map MvPolynomial.C +
          symbolicErrorEvaluator (ZMod 7) a b 2 1 * (supportVanishingPoly a).map MvPolynomial.C) ^
            0 ∧
      ¬ coeffInIdeal
          (chiPoly (ZMod 7) a b 2 1 0 0 * chiPoly (ZMod 7) a b 2 1 1 0 -
            chiPoly (ZMod 7) a b 2 1 (0 + 1) (0 + 0))
          (dGroebnerSpan m (0 + 1 + 1) (bilinearSystemList a b 2 1)) := by
  intro a P_ground E b m
  have ha : Function.Injective a := by decide
  have hP : P_ground ∈ Polynomial.degreeLT (ZMod 7) 2 := by
    rw [Polynomial.mem_degreeLT]
    dsimp [P_ground]
    compute_degree!
  have hE : E.card = 1 := by decide
  have hb_out : ∀ l ∉ E, b l = P_ground.eval (a l) := by
    intro l hl
    simp [b, hl]
  have h00 : chiPoly (ZMod 7) a b 2 1 0 0 = 0 := by
    rw [chiPoly_def, ite_eq_right (lt_irrefl 0), Finset.range_zero, Finset.sum_empty,
      Polynomial.zero_modByMonic]
  have h10 : chiPoly (ZMod 7) a b 2 1 1 0 = errorLocatorVarPoly (ZMod 7) 2 1 := by
    rw [chiPoly_def, ite_eq_left (by decide : 0 < 1), Finset.range_one, Finset.sum_singleton]
    simp
  refine ⟨ha, hP, hE, ?_, ?_⟩
  · rw [h00, pow_zero]
    exact zero_ne_one
  · intro hmem
    have hcoeff := hmem 1
    rw [h00, zero_mul, zero_add, zero_sub, h10, Polynomial.coeff_neg,
      coeff_errorLocatorVarPoly, ite_eq_left rfl] at hcoeff
    have h1_mem : (1 : MvPolynomial (Unknown 2 1) (ZMod 7)) ∈
        dGroebnerSpan m 2 (bilinearSystemList a b 2 1) := by
      simpa using neg_mem hcoeff
    let sol : Unknown 2 1 → ZMod 7 :=
      Sum.elim (fun i : Fin 2 ↦ P_ground.coeff i)
        (fun j : Fin 1 ↦ (groundErrorLocator a E).coeff j)
    have heval0 : ∀ g ∈ dGroebnerSpan m 2 (bilinearSystemList a b 2 1),
        MvPolynomial.eval sol g = 0 := by
      have hgen0 : ∀ f ∈ bilinearSystemList a b 2 1,
          MvPolynomial.eval sol f = 0 := by
        intro f hf
        obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b 2 1 f).mp hf
        exact eval_bilinearSystemEq_eq_zero_of_poly hP hE hb_out l
      have hech0 : ∀ {S : List (MvPolynomial (Unknown 2 1) (ZMod 7))},
          (∀ f ∈ S, MvPolynomial.eval sol f = 0) →
          ∀ g ∈ echelonPolys m 2 S, MvPolynomial.eval sol g = 0 := by
        intro S hS g hg
        have hspan0 : ∀ p ∈ Submodule.span (ZMod 7) {q | q ∈ echelonPolys m 2 S},
            MvPolynomial.eval sol p = 0 := by
          rw [span_echelonPolys_eq]
          intro p hp
          induction hp using Submodule.span_induction with
          | mem q hq =>
            rcases hq with ⟨f, hfS, t', _, _, rfl⟩
            rw [map_mul, hS f hfS, mul_zero]
          | zero => simp
          | add u v _ _ hu hv => simp [hu, hv]
          | smul c u _ hu => simp [hu]
        exact hspan0 g (Submodule.subset_span hg)
      have hloop0 : ∀ {S : List (MvPolynomial (Unknown 2 1) (ZMod 7))},
          (∀ f ∈ S, MvPolynomial.eval sol f = 0) →
          ∀ g ∈ dGroebnerBasisLoop m 2 S, MvPolynomial.eval sol g = 0 := by
        intro S
        induction S using dGroebnerBasisLoop.induct m 2 with
        | case1 S' next hlt ih =>
          intro hS' g hg
          rw [dGroebnerBasisLoop_def, ite_eq_left hlt] at hg
          exact ih (hech0 hS') g hg
        | case2 S' next hnot =>
          intro hS' g hg
          rw [dGroebnerBasisLoop_def, ite_eq_right hnot] at hg
          exact hS' g hg
      intro g hg
      have hbasis0 := hloop0 (hech0 hgen0)
      change g ∈ Submodule.span (ZMod 7)
        {q | q ∈ dGroebnerBasis m 2 (bilinearSystemList a b 2 1)} at hg
      induction hg using Submodule.span_induction with
      | mem q hq => exact hbasis0 q hq
      | zero => simp
      | add u v _ _ hu hv => simp [hu, hv]
      | smul c u _ hu => simp [hu]
    have h10' := heval0 1 h1_mem
    simp at h10'

end ErrataCounterexamples

end Papers.arxiv_2102_02544
