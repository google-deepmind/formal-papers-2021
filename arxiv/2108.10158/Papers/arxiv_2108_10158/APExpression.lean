module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pavle Saksida, "Nonlinear Fourier transform
   and probability distributions", arXiv:2108.10158 (v1), https://arxiv.org/abs/2108.10158.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2108_10158.GeneralPartitions
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Differential Operator `\mathcal{D}_d` and Proposition 1

This module formalizes the differential operator `\mathcal{D}_d` and Proposition 1
(`main.tex:299–320`, `main.tex:1027–1058`) of Pavle Saksida's *Nonlinear Fourier transform and
probability distributions* (`arXiv:2108.10158v1`), recovering `AP_N(l, d)` from the `(0, 0)`-entry
of the scaled inverse discrete Fourier transform of `D^d \mathcal{G}_N[\vec{u}](n) J^{-d}`
evaluated at `\vec{u} = 0`.

## Main declarations

* `Papers.arxiv_2108_10158.iteratedPDeriv`, `diffOpD`: iterated partial derivatives and the
  operator `\mathcal{D}_d` summing over `[0, d]^N` on `MvPolynomial (Fin N) ℝ`.
* `Papers.arxiv_2108_10158.iteratedPDeriv_multinomialMonomial_eq_ite`,
  `iteratedPDeriv_multinomialMonomial_eval_zero`,
  `iteratedPDeriv_multinomialMonomial_eval_zero_general`: monomial orthogonality on the `L^1`-sphere
  and over the full box `[0, d]^N` when evaluated at `0`.
* `Papers.arxiv_2108_10158.coordPDeriv`, `iteratedCoordPDeriv`, `diffOpDFun`: coordinate
  partial derivatives and `\mathcal{D}_d` acting directly on functions `(Fin N → ℝ) → ℝ`.
* `Papers.arxiv_2108_10158.AP_eq_diffOpD_invDftDirDerivG`: Proposition 1
  recovering `AP_N(l, d)` without auxiliary polynomial binders.
-/

public section

namespace Papers.arxiv_2108_10158

open Complex Matrix

/-- Iterated partial derivative `∂^{k_0}_{u_0} ⋯ ∂^{k_{N-1}}_{u_{N-1}} P` on
`MvPolynomial (Fin N) ℝ`. -/
noncomputable def iteratedPDeriv {N : ℕ} (k : Fin N → ℕ) (P : MvPolynomial (Fin N) ℝ) :
    MvPolynomial (Fin N) ℝ :=
  (List.finRange N).foldl (fun Q j ↦ (MvPolynomial.pderiv j)^[k j] Q) P

private lemma pderiv_iterate_add {N : ℕ} (j : Fin N) (r : ℕ) (P Q : MvPolynomial (Fin N) ℝ) :
    ((MvPolynomial.pderiv j)^[r]) (P + Q) =
      ((MvPolynomial.pderiv j)^[r]) P + ((MvPolynomial.pderiv j)^[r]) Q := by
  induction r generalizing P Q with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply, map_add]
    exact ih _ _

private lemma pderiv_iterate_zero {N : ℕ} (j : Fin N) (r : ℕ) :
    ((MvPolynomial.pderiv j)^[r]) (0 : MvPolynomial (Fin N) ℝ) = 0 := by
  induction r with
  | zero => simp
  | succ r ih => simp [Function.iterate_succ_apply, ih]

private lemma foldl_pderiv_add {N : ℕ} (k : Fin N → ℕ) (L : List (Fin N))
    (P Q : MvPolynomial (Fin N) ℝ) :
    L.foldl (fun R j ↦ (MvPolynomial.pderiv j)^[k j] R) (P + Q) =
      L.foldl (fun R j ↦ (MvPolynomial.pderiv j)^[k j] R) P +
        L.foldl (fun R j ↦ (MvPolynomial.pderiv j)^[k j] R) Q := by
  induction L generalizing P Q with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, pderiv_iterate_add]
    exact ih _ _

private lemma foldl_pderiv_zero {N : ℕ} (k : Fin N → ℕ) (L : List (Fin N)) :
    L.foldl (fun R j ↦ (MvPolynomial.pderiv j)^[k j] R) (0 : MvPolynomial (Fin N) ℝ) = 0 := by
  induction L with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, pderiv_iterate_zero]
    exact ih

/-- `iteratedPDeriv k` is additive. -/
theorem iteratedPDeriv_add {N : ℕ} (k : Fin N → ℕ) (P Q : MvPolynomial (Fin N) ℝ) :
    iteratedPDeriv k (P + Q) = iteratedPDeriv k P + iteratedPDeriv k Q :=
  foldl_pderiv_add k (List.finRange N) P Q

/-- `iteratedPDeriv k` maps `0` to `0`. -/
theorem iteratedPDeriv_zero {N : ℕ} (k : Fin N → ℕ) :
    iteratedPDeriv k 0 = 0 :=
  foldl_pderiv_zero k (List.finRange N)

private lemma pderiv_iterate_monomial {N : ℕ} (j : Fin N) (r : ℕ) (m : Fin N →₀ ℕ) (c : ℝ) :
    ((MvPolynomial.pderiv j)^[r]) (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m - Finsupp.single j r) (c * ((m j).descFactorial r : ℝ)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, MvPolynomial.pderiv_monomial, tsub_tsub,
      ← Finsupp.single_add]
    simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_same, Nat.descFactorial_succ,
      Nat.cast_mul]
    congr 1
    ring

private lemma foldl_pderiv_monomial {N : ℕ} (k : Fin N → ℕ) (m : Fin N →₀ ℕ) (c : ℝ)
    (L : List (Fin N)) (hL : L.Nodup) :
    L.foldl (fun Q j ↦ (MvPolynomial.pderiv j)^[k j] Q) (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m - (L.map fun j ↦ Finsupp.single j (k j)).sum)
        (c * (L.map fun j ↦ ((m j).descFactorial (k j) : ℝ)).prod) := by
  induction L generalizing m c with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at hL
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, List.prod_cons]
    rw [pderiv_iterate_monomial, ih _ _ hL.2, tsub_tsub, add_comm]
    congr 1
    rw [mul_assoc]
    congr 1
    have hmap : (js.map fun i ↦ (((m - Finsupp.single j (k j)) i).descFactorial (k i) : ℝ)) =
        js.map fun i ↦ ((m i).descFactorial (k i) : ℝ) := by
      refine List.map_congr_left fun i hi ↦ ?_
      have hij : i ≠ j := fun h ↦ hL.1 (h ▸ hi)
      simp [Finsupp.single_eq_of_ne hij]
    rw [hmap]

private lemma list_sum_single_apply {N : ℕ} (k : Fin N → ℕ) (L : List (Fin N)) (hL : L.Nodup)
    (i : Fin N) :
    (L.map fun j ↦ Finsupp.single j (k j)).sum i = if i ∈ L then k i else 0 := by
  induction L with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons, Finsupp.coe_add, Pi.add_apply, List.mem_cons]
    rw [ih hL.2]
    by_cases hij : i = j
    · subst hij
      simp [hL.1]
    · simp [hij, Finsupp.single_eq_of_ne hij]

/-- Exact action of `iteratedPDeriv k` on a monomial `MvPolynomial.monomial m c`. -/
theorem iteratedPDeriv_monomial {N : ℕ} (k : Fin N → ℕ) (m : Fin N →₀ ℕ) (c : ℝ) :
    iteratedPDeriv k (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (m - Finsupp.equivFunOnFinite.symm k)
        (c * ∏ j : Fin N, ((m j).descFactorial (k j) : ℝ)) := by
  rw [iteratedPDeriv, foldl_pderiv_monomial k m c (List.finRange N) (List.nodup_finRange N)]
  have hsum : ((List.finRange N).map fun j ↦ Finsupp.single j (k j)).sum =
      Finsupp.equivFunOnFinite.symm k := by
    ext j
    rw [list_sum_single_apply k (List.finRange N) (List.nodup_finRange N) j]
    simp
  have hprod : ((List.finRange N).map fun j ↦ ((m j).descFactorial (k j) : ℝ)).prod =
      ∏ j : Fin N, ((m j).descFactorial (k j) : ℝ) := by
    rw [← Fin.prod_univ_def]
  rw [hsum, hprod]

/-- Monomial orthogonality for multinomial basis monomials of degree `d`: for `k_a, k_b ∈ S^d_1`,
`iteratedPDeriv k_a (X^{k_b} * multinomial k_b) = d! * δ_{k_a, k_b}`. -/
theorem iteratedPDeriv_multinomialMonomial_eq_ite {N d : ℕ}
    {k_a k_b : Fin N → ℕ}
    (ha : k_a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d)
    (hb : k_b ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d) :
    iteratedPDeriv k_a
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k_b)
        (Nat.multinomial (Finset.univ : Finset (Fin N)) k_b : ℝ)) =
      if k_a = k_b then MvPolynomial.C (Nat.factorial d : ℝ) else 0 := by
  rw [iteratedPDeriv_monomial]
  have hsum_a : ∑ j : Fin N, k_a j = d := by simpa [Finset.mem_piAntidiag] using ha
  have hsum_b : ∑ j : Fin N, k_b j = d := by simpa [Finset.mem_piAntidiag] using hb
  split_ifs with heq
  · subst heq
    have hsub : Finsupp.equivFunOnFinite.symm k_a - Finsupp.equivFunOnFinite.symm k_a = 0 :=
      tsub_self _
    rw [hsub, ← MvPolynomial.C_apply]
    congr 1
    have hspec : (∏ j : Fin N, Nat.factorial (k_a j)) *
        Nat.multinomial (Finset.univ : Finset (Fin N)) k_a = Nat.factorial d := by
      rw [Nat.multinomial_spec, hsum_a]
    have hspec_real : (Nat.multinomial (Finset.univ : Finset (Fin N)) k_a : ℝ) *
        ∏ j : Fin N, ((k_a j).descFactorial (k_a j) : ℝ) = (Nat.factorial d : ℝ) := by
      simp_rw [Nat.descFactorial_self]
      exact_mod_cast (mul_comm (Nat.multinomial Finset.univ k_a) _).trans hspec
    exact hspec_real
  · have hex : ∃ j : Fin N, k_b j < k_a j := by
      by_contra hall
      push Not at hall
      have hle_eq : k_a = k_b := by
        ext j
        have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)), k_a i ≤ k_b i := fun i _ ↦ hall i
        exact le_antisymm (hall j) (Finset.sum_eq_sum_iff_of_le h1 |>.mp
          (hsum_a.trans hsum_b.symm) j (Finset.mem_univ j)).ge
      exact heq hle_eq
    obtain ⟨j₀, hj₀⟩ := hex
    have hzero : ∏ j : Fin N,
        (((Finsupp.equivFunOnFinite.symm k_b) j).descFactorial (k_a j) : ℝ) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj₀]
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hzero
    simp [hzero]

/-- Evaluating `iteratedPDeriv k_a` on the multinomial monomial `k_b` at `0` yields
`d! * δ_{k_a, k_b}` for any multi-index `k_a : Fin N → ℕ` (including `‖k_a‖_1 < d` and
`‖k_a‖_1 > d`, `main.tex:1039–1051`). -/
theorem iteratedPDeriv_multinomialMonomial_eval_zero_general {N d : ℕ}
    (k_a : Fin N → ℕ) {k_b : Fin N → ℕ}
    (hb : k_b ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d) :
    MvPolynomial.eval (0 : Fin N → ℝ)
      (iteratedPDeriv k_a
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k_b)
          (Nat.multinomial (Finset.univ : Finset (Fin N)) k_b : ℝ))) =
      if k_a = k_b then (Nat.factorial d : ℝ) else 0 := by
  split_ifs with heq
  · subst heq
    rw [iteratedPDeriv_multinomialMonomial_eq_ite hb hb]
    simp
  · rw [iteratedPDeriv_monomial]
    by_cases hle : ∀ j : Fin N, k_a j ≤ k_b j
    · obtain ⟨j₀, hj₀⟩ : ∃ j : Fin N, k_a j < k_b j := by
        by_contra hall
        push Not at hall
        exact heq (funext fun j ↦ le_antisymm (hle j) (hall j))
      rw [MvPolynomial.eval_monomial]
      have hsupp : j₀ ∈ (Finsupp.equivFunOnFinite.symm k_b -
          Finsupp.equivFunOnFinite.symm k_a).support := by
        simp only [Finsupp.mem_support_iff, Finsupp.coe_tsub, Pi.sub_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        exact Nat.sub_ne_zero_of_lt hj₀
      have hprod0 : (Finsupp.equivFunOnFinite.symm k_b - Finsupp.equivFunOnFinite.symm k_a).prod
          (fun n e ↦ (0 : Fin N → ℝ) n ^ e) = 0 := by
        refine Finset.prod_eq_zero hsupp ?_
        simp only [Pi.zero_apply, Finsupp.coe_tsub, Pi.sub_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply]
        exact zero_pow (Nat.sub_ne_zero_of_lt hj₀)
      rw [hprod0, mul_zero]
    · push Not at hle
      obtain ⟨j₀, hj₀⟩ := hle
      have hzero : ∏ j : Fin N,
          (((Finsupp.equivFunOnFinite.symm k_b) j).descFactorial (k_a j) : ℝ) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        simp [Nat.descFactorial_eq_zero_iff_lt.mpr hj₀]
      simp only [Finsupp.equivFunOnFinite_symm_apply_apply] at hzero
      simp [hzero]

/-- Evaluating `iteratedPDeriv k_a` on the multinomial monomial `k_b` at `0` yields
`d! * δ_{k_a, k_b}`. -/
theorem iteratedPDeriv_multinomialMonomial_eval_zero {N d : ℕ}
    {k_a k_b : Fin N → ℕ}
    (ha : k_a ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d)
    (hb : k_b ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d) :
    MvPolynomial.eval (0 : Fin N → ℝ)
      (iteratedPDeriv k_a
        (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k_b)
          (Nat.multinomial (Finset.univ : Finset (Fin N)) k_b : ℝ))) =
      if k_a = k_b then (Nat.factorial d : ℝ) else 0 := by
  rw [iteratedPDeriv_multinomialMonomial_eq_ite ha hb]
  split_ifs <;> simp

/-- Differential operator `\mathcal{D}_d` summing iterated partial derivatives over multi-indices
`k ∈ [0, d]^N` and evaluating at `0` (`main.tex:314–315`). -/
noncomputable def diffOpD (N d : ℕ) (P : MvPolynomial (Fin N) ℝ) : ℝ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc 0 d),
    MvPolynomial.eval (0 : Fin N → ℝ) (iteratedPDeriv k P)

/-- Generating polynomial `∑_{k ∈ S^d_1, alt(k) = l} P_{N, d}(\vec{u}, \vec{k})` in
`MvPolynomial (Fin N) ℝ`. -/
noncomputable def multinomialAltPoly (N d l : ℕ) : MvPolynomial (Fin N) ℝ :=
  ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter (fun k ↦ alt k = l),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k)
      (Nat.multinomial (Finset.univ : Finset (Fin N)) k : ℝ)

theorem eval_multinomialAltPoly (N d l : ℕ) (u : Fin N → ℝ) :
    MvPolynomial.eval u (multinomialAltPoly N d l) =
      ∑ k ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter (fun k ↦ alt k = l),
        multinomialTerm u k := by
  simp [multinomialAltPoly, map_sum, MvPolynomial.eval_monomial, multinomialTerm_apply,
    Finsupp.prod_fintype]

private lemma iteratedPDeriv_sum {N : ℕ} {ι : Type*} (s : Finset ι) (k : Fin N → ℕ)
    (f : ι → MvPolynomial (Fin N) ℝ) :
    iteratedPDeriv k (∑ i ∈ s, f i) = ∑ i ∈ s, iteratedPDeriv k (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iteratedPDeriv_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, iteratedPDeriv_add, ih]

/-- Applying `\mathcal{D}_d` to `multinomialAltPoly N d l` yields `d! * AP_N(l, d)`. -/
theorem diffOpD_multinomialAltPoly (N d l : ℕ) :
    diffOpD N d (multinomialAltPoly N d l) = (Nat.factorial d : ℝ) * (AP N l d : ℝ) := by
  simp only [diffOpD, multinomialAltPoly, iteratedPDeriv_sum, map_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ k_b ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin N)) d).filter
      (fun k ↦ alt k = l),
      (∑ k_a ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc 0 d),
        MvPolynomial.eval (0 : Fin N → ℝ)
          (iteratedPDeriv k_a
            (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k_b)
              (Nat.multinomial (Finset.univ : Finset (Fin N)) k_b : ℝ)))) =
      (Nat.factorial d : ℝ) := by
    intro k_b hkb
    have hkb_mem : k_b ∈ Finset.piAntidiag (Finset.univ : Finset (Fin N)) d :=
      (Finset.mem_filter.mp hkb).1
    have hkb_box : k_b ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc 0 d) := by
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_Icc]
      have hsum_b : ∑ i : Fin N, k_b i = d := by simpa [Finset.mem_piAntidiag] using hkb_mem
      exact ⟨Nat.zero_le _, hsum_b ▸ Finset.single_le_sum (fun i _ ↦ Nat.zero_le (k_b i))
        (Finset.mem_univ j)⟩
    rw [Finset.sum_congr rfl fun k_a _ ↦
          iteratedPDeriv_multinomialMonomial_eval_zero_general k_a hkb_mem,
      Finset.sum_ite_eq' _ k_b, ite_eq_left_iff.mpr fun h ↦ absurd hkb_box h]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul,
    card_piAntidiag_filter_alt_eq_AP, mul_comm]

/-- First coordinate partial derivative `∂f / ∂u_j` of a real function `f : (Fin N → ℝ) → ℝ`. -/
noncomputable def coordPDeriv {N : ℕ} (j : Fin N) (f : (Fin N → ℝ) → ℝ)
    (u : Fin N → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ f (Function.update u j t)) (u j)

/-- Iterated coordinate partial derivative `∂^{k_0}_{u_0} ⋯ ∂^{k_{N-1}}_{u_{N-1}} f`
on `(Fin N → ℝ) → ℝ`. -/
noncomputable def iteratedCoordPDeriv {N : ℕ} (k : Fin N → ℕ)
    (f : (Fin N → ℝ) → ℝ) : (Fin N → ℝ) → ℝ :=
  (List.finRange N).foldl (fun g j ↦ (coordPDeriv j)^[k j] g) f

/-- Differential operator `\mathcal{D}_d` acting directly on functions `f : (Fin N → ℝ) → ℝ`
by summing iterated coordinate partial derivatives over `k ∈ [0, d]^N` evaluated at `0`
(`main.tex:314–315`). -/
noncomputable def diffOpDFun (N d : ℕ) (f : (Fin N → ℝ) → ℝ) : ℝ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin N ↦ Finset.Icc 0 d),
    iteratedCoordPDeriv k f 0

private lemma hasDerivAt_eval_update {N : ℕ} (j : Fin N) (u : Fin N → ℝ) (t : ℝ) :
    ∀ (P : MvPolynomial (Fin N) ℝ),
      HasDerivAt (fun s : ℝ ↦ MvPolynomial.eval (Function.update u j s) P)
        (MvPolynomial.eval (Function.update u j t) (MvPolynomial.pderiv j P)) t := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [hasDerivAt_const]
  | add P Q ihP ihQ =>
    simp only [map_add]
    exact ihP.add ihQ
  | mul_X P i ihP =>
    have hxi : HasDerivAt (fun s : ℝ ↦ Function.update u j s i)
        (if i = j then 1 else 0) t := by
      by_cases hij : i = j
      · subst hij
        have hid : (fun s : ℝ ↦ Function.update u i s i) = id := by
          ext s; simp
        rw [hid]
        simpa using hasDerivAt_id t
      · simpa [hij] using hasDerivAt_const t (u i)
    have hmul := ihP.fun_mul hxi
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, Pi.single_apply] at hmul ⊢
    by_cases hij : i = j
    · subst hij
      simpa [mul_comm] using hmul
    · simpa [hij, mul_comm] using hmul

private lemma coordPDeriv_eval_mvPolynomial {N : ℕ} (j : Fin N) (P : MvPolynomial (Fin N) ℝ) :
    coordPDeriv j (fun u : Fin N → ℝ ↦ MvPolynomial.eval u P) =
      fun u : Fin N → ℝ ↦ MvPolynomial.eval u (MvPolynomial.pderiv j P) := by
  ext u
  have hd := (hasDerivAt_eval_update j u (u j) P).deriv
  simpa [coordPDeriv] using hd

private lemma coordPDeriv_iterate_eval_mvPolynomial {N : ℕ} (j : Fin N) (r : ℕ)
    (P : MvPolynomial (Fin N) ℝ) :
    ((coordPDeriv j)^[r]) (fun u : Fin N → ℝ ↦ MvPolynomial.eval u P) =
      fun u : Fin N → ℝ ↦ MvPolynomial.eval u (((MvPolynomial.pderiv j)^[r]) P) := by
  induction r generalizing P with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply, coordPDeriv_eval_mvPolynomial]
    exact ih _

private lemma foldl_coordPDeriv_eval_mvPolynomial {N : ℕ} (k : Fin N → ℕ) (L : List (Fin N))
    (P : MvPolynomial (Fin N) ℝ) :
    L.foldl (fun g j ↦ (coordPDeriv j)^[k j] g) (fun u : Fin N → ℝ ↦ MvPolynomial.eval u P) =
      fun u : Fin N → ℝ ↦
        MvPolynomial.eval u (L.foldl (fun Q j ↦ (MvPolynomial.pderiv j)^[k j] Q) P) := by
  induction L generalizing P with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, coordPDeriv_iterate_eval_mvPolynomial]
    exact ih _

/-- On any multivariate polynomial `P : MvPolynomial (Fin N) ℝ`, `diffOpDFun` agrees with
`diffOpD`. -/
theorem diffOpDFun_eval_mvPolynomial (N d : ℕ) (P : MvPolynomial (Fin N) ℝ) :
    diffOpDFun N d (fun u : Fin N → ℝ ↦ MvPolynomial.eval u P) = diffOpD N d P := by
  simp only [diffOpDFun, diffOpD, iteratedCoordPDeriv, iteratedPDeriv,
    foldl_coordPDeriv_eval_mvPolynomial]

/-- Proposition 1 (`main.tex:299–320`): applying `(1 / d!) \mathcal{D}_d` directly to the
`(0, 0)` entry of the scaled inverse discrete Fourier transform of
`D^d \mathcal{G}_N[\vec{u}](n) J^{-d}` recovers `AP_N(l, d)`. -/
theorem AP_eq_diffOpD_invDftDirDerivG {N : ℕ} (d : ℕ) (hd : 1 ≤ d) (l : Fin N) :
    (1 / (Nat.factorial d : ℝ)) *
      diffOpDFun N d (fun u : Fin N → ℝ ↦
        (((N : ℂ) ^ (d - 1) •
          (∑ n : Fin N,
            E_delta N (2 * (l : ℝ) - (N : ℝ)) (n : ℝ) *
              dirDerivG N d u n * J_inv_pow d)) 0 0).re) =
      (AP N (l : ℕ) d : ℝ) := by
  have hfun : (fun u : Fin N → ℝ ↦
      (((N : ℂ) ^ (d - 1) •
        (∑ n : Fin N,
          E_delta N (2 * (l : ℝ) - (N : ℝ)) (n : ℝ) *
            dirDerivG N d u n * J_inv_pow d)) 0 0).re) =
      fun u : Fin N → ℝ ↦ MvPolynomial.eval u (multinomialAltPoly N d (l : ℕ)) := by
    ext u
    rw [inv_dft_dirDerivG d hd u l, eval_multinomialAltPoly, Complex.ofReal_re]
  rw [hfun, diffOpDFun_eval_mvPolynomial, diffOpD_multinomialAltPoly]
  have hd_pos : (Nat.factorial d : ℝ) ≠ 0 := by positivity
  field_simp

end Papers.arxiv_2108_10158
