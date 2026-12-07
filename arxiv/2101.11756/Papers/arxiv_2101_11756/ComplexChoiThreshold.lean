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

public import Papers.arxiv_2101_11756.ComplexSphereDesign
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic

/-!
# Complex $d^2$ Equiangularity Threshold and Choi Matrix Decomposition Lemmas

Formalization of Proposition 2 (`main.tex:91-100`), Scott's weighted $2$-design $d^2$ lower
bound and equality characterization, the symmetric-square ETF property of tight projective
$2$-designs, and Lemmas 7, 8, and 9 (`main.tex:241-336`) from
Sections 1 and 2 of Iverson–King–Mixon, *A note on tight projective $2$-designs*
(`arXiv:2101.11756v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2101_11756.symProjMatrix_two_apply`,
  `Papers.arxiv_2101_11756.weightedTwoDesign_matrix_expansion`,
  `Papers.arxiv_2101_11756.weightedTwoDesign_bound_and_tight`:
  explicit entry formula for $\Pi_d^{(2)}$, partial-trace matrix expansion, and Scott's $d^2$
  bound (`d^2 ≤ n`, with equality forcing $w_k = 1/n$ and equiangular overlap $1/(d+1)$).
- `Papers.arxiv_2101_11756.prop_d_sq_threshold_part_a`,
  `Papers.arxiv_2101_11756.prop_d_sq_threshold_part_b`,
  `Papers.arxiv_2101_11756.prop_d_sq_threshold`,
  `Papers.arxiv_2101_11756.prop_d_sq_threshold_projective`:
  Proposition 2 on both unit-vector tuples and `Finset (ℙ ℂ (CSpace d))`,
  plus `tightTwoDesign_symSquare_etf` and `counterexample_collinear_unit_vectors_gt_d_sq`.
- `Papers.arxiv_2101_11756.lem_ebr_of_T_comp`,
  `Papers.arxiv_2101_11756.choiMatrix_quadForm`,
  `Papers.arxiv_2101_11756.lem_decomp_vs_choi`,
  `Papers.arxiv_2101_11756.lem_choi_of_T_comp_depolarizingZ`:
  transposition invariance $\mathrm{ebr}(\Phi) = \mathrm{ebr}(T \circ \Phi)$, Choi quadratic-form
  identity, rank-$1$ Kraus vs. Choi decomposition equivalence, and
  $C_{T \circ \mathfrak{Z}_d} = \frac{2}{d+1} \Pi_d^{(2)}$.

## Source correspondence

- `main.tex` (`arXiv:2101.11756v2`):
  - Section 1 (`L85-L120`, Proposition 2 `L91-L100`).
  - Section 2 (`L195`, Lemma 7 `L241-L265`, Equation (2) `L270-L276`,
    Lemma 8 `L278-L313`, Lemma 9 `L315-L336`).

## Formalization Notes

In Section 1 (`L85-L100`), lifting Proposition 1.1 of Bannai–Hoggar (1985) from projective space
$\mathbb{P}(\mathbb{C}^d)$ to $S(\mathbb{C}^d)$ via the literal off-diagonal angle-set cardinality
$|\{|\langle x_k, x_\ell \rangle|^2 : k \neq \ell\}| = 1$ requires distinct projective lines
($|\langle x_k, x_\ell \rangle|^2 < 1$ for $k \neq \ell$, matching the $a^2 \neq b$ condition in
Proposition 13 at `L450`): distinct phase-shifted multiples of a single unit vector in
$S(\mathbb{C}^d)$ satisfy $|\{|\langle x_k, x_\ell \rangle|^2 : k \neq \ell\}| = |\{1\}| = 1$ for
arbitrarily large $n > d^2$ (`counterexample_collinear_unit_vectors_gt_d_sq`). See
`README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_11756

open scoped BigOperators Matrix Projectivization

/-! ### Explicit `t = 2` Symmetric Projection Formula and Weighted 2-Design Matrix Expansion -/

/-- Explicit entry formula for $\Pi_d^{(2)}$ at $2$-tuples `![i, a]` and `![j, b]`. -/
theorem symProjMatrix_two_apply {d : ℕ} (i a j b : Fin d) :
    symProjMatrix d 2 ![i, a] ![j, b] =
      (2⁻¹ : ℂ) * ((if i = j ∧ a = b then 1 else 0) + (if a = j ∧ i = b then 1 else 0)) := by
  rw [symProjMatrix_def, tensorOpMatrix_apply, symProjComplex_eq_symmetrizeTensor,
    symmetrizeTensor_apply]
  have hfac : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num
  rw [hfac]
  congr 1
  let e : Fin 2 ≃ Equiv.Perm (Fin 2) :=
    { toFun := fun r ↦ if r = 0 then 1 else Equiv.swap 0 1
      invFun := fun σ ↦ σ 0
      left_inv := fun r ↦ by fin_cases r <;> decide
      right_inv := fun σ ↦ by
        ext x
        rcases Fin.exists_fin_two.mp ⟨σ 0, rfl⟩ with h0 | h0 <;>
          rcases Fin.exists_fin_two.mp ⟨σ 1, rfl⟩ with h1 | h1
        · exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
        · fin_cases x <;> simp [h0, h1]
        · fin_cases x <;> simp [h0, h1]
        · exfalso; exact absurd (σ.injective (h0.trans h1.symm)) (by decide) }
  rw [← e.sum_comp, Fin.sum_univ_two]
  have h1 : tensorBasisVec d 2 ![j, b] (![i, a] ∘ e 0) =
      if i = j ∧ a = b then 1 else 0 := by
    rw [tensorBasisVec_apply]
    have hiff : (![i, a] ∘ (1 : Equiv.Perm (Fin 2)) = ![j, b]) ↔ (i = j ∧ a = b) := by
      refine ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
      ext r; fin_cases r <;> simp [h₁, h₂]
    change (if ![i, a] ∘ (1 : Equiv.Perm (Fin 2)) = ![j, b] then (1 : ℂ) else 0) = _
    simp only [hiff]
  have h2 : tensorBasisVec d 2 ![j, b] (![i, a] ∘ e 1) =
      if a = j ∧ i = b then 1 else 0 := by
    rw [tensorBasisVec_apply]
    have hiff : (![i, a] ∘ Equiv.swap 0 1 = ![j, b]) ↔ (a = j ∧ i = b) := by
      refine ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩,
        fun ⟨h₁, h₂⟩ ↦ ?_⟩
      ext r; fin_cases r <;> simp [h₁, h₂]
    change (if ![i, a] ∘ Equiv.swap 0 1 = ![j, b] then (1 : ℂ) else 0) = _
    simp only [hiff]
  rw [h1, h2]

/-- Rank-one projector matrix $x x^* \in \mathbb{C}^{d \times d}$ of a vector $x \in \mathbb{C}^d$.
-/
def vectorProjMatrix {d : ℕ} (x : CSpace d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun i j ↦ x i * star (x j)

theorem vectorProjMatrix_def {d : ℕ} (x : CSpace d) :
    vectorProjMatrix x = Matrix.of fun i j ↦ x i * star (x j) := by rfl

@[simp, grind =]
theorem vectorProjMatrix_apply {d : ℕ} (x : CSpace d) (i j : Fin d) :
    vectorProjMatrix x i j = x i * star (x j) := by rfl

private theorem trace_vectorProjMatrix_of_norm_eq_one {d : ℕ} {x : CSpace d} (hx : ‖x‖ = 1) :
    (vectorProjMatrix x).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have h1 : (∑ i : Fin d, vectorProjMatrix x i i) =
      ((∑ i : Fin d, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [vectorProjMatrix_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, ← EuclideanSpace.norm_sq_eq, hx, one_pow, Complex.ofReal_one]

private theorem trace_mul_vectorProjMatrix {d : ℕ} (x y : CSpace d) :
    (vectorProjMatrix x * vectorProjMatrix y).trace =
      ((‖inner ℂ x y‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_cSpace_eq_sum, Complex.sq_norm, Complex.normSq_eq_conj_mul_self,
    ← Complex.star_def]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vectorProjMatrix_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Matrix reconstruction identity for any weighted complex projective $2$-design ($0 < d$):
every $A \in \mathbb{C}^{d \times d}$ expands in the rank-$1$ projectors $x_k x_k^*$ as
$A = \sum_k w_k (d(d+1) \mathrm{tr}((x_k x_k^*) A) - d \mathrm{tr}(A)) x_k x_k^*$. -/
theorem weightedTwoDesign_matrix_expansion {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} {w : Fin n → ℝ}
    (hw : IsWeightedComplexProjectiveTDesign x w 2) (A : Matrix (Fin d) (Fin d) ℂ) :
    A = ∑ k : Fin n,
      ((w k : ℂ) * ((d : ℂ) * ((d : ℂ) + 1) * (vectorProjMatrix (x k) * A).trace -
        (d : ℂ) * A.trace)) • vectorProjMatrix (x k) := by
  obtain ⟨hx, _, _, hdes⟩ := hw
  have hchoose : (Nat.choose (d + 1) 2 : ℂ) * 2 = (d : ℂ) * ((d : ℂ) + 1) := by
    have hnat : Nat.choose (d + 1) 2 * 2 = (d + 1) * d :=
      Nat.choose_two_right (d + 1) ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self (d + 1)).two_dvd
    have hcast : ((Nat.choose (d + 1) 2 : ℂ) * 2) = (((d + 1) * d : ℕ) : ℂ) := by
      exact_mod_cast hnat
    rw [hcast]; push_cast; ring
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hd1_ne : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast (by omega : d + 1 ≠ 0)
  have hch_inv : ((Nat.choose (d + 2 - 1) 2 : ℂ)⁻¹) * (2⁻¹ : ℂ) =
      (((d : ℂ) * ((d : ℂ) + 1))⁻¹) := by
    have hsub : d + 2 - 1 = d + 1 := by omega
    rw [hsub, ← mul_inv, hchoose]
  have hentry : ∀ i a j b : Fin d,
      (∑ k : Fin n, (w k : ℂ) * vectorProjMatrix (x k) i j * vectorProjMatrix (x k) a b) =
        (((d : ℂ) * ((d : ℂ) + 1))⁻¹) *
          ((if i = j ∧ a = b then 1 else 0) + (if a = j ∧ i = b then 1 else 0)) := by
    intro i a j b
    have hmat := congrFun (congrFun (congrArg tensorOpMatrix hdes) ![i, a]) ![j, b]
    rw [tensorOpMatrix_sum, tensorOpMatrix_smul] at hmat
    simp only [Matrix.sum_apply, tensorOpMatrix_smul, Matrix.smul_apply, smul_eq_mul,
      tensorOpMatrix_rankOneProj, tensorPower_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_mul', ← symProjMatrix_def, symProjMatrix_two_apply] at hmat
    have hlhs : (∑ k : Fin n, (w k : ℂ) *
          (x k i * x k a * (star (x k j) * star (x k b)))) =
        ∑ k : Fin n, (w k : ℂ) * vectorProjMatrix (x k) i j * vectorProjMatrix (x k) a b :=
      Finset.sum_congr rfl fun k _ ↦ by simp only [vectorProjMatrix_apply]; ring
    rw [← hlhs, hmat, ← mul_assoc, hch_inv]
  have hpt : ∀ B : Matrix (Fin d) (Fin d) ℂ,
      (∑ k : Fin n, ((w k : ℂ) * (vectorProjMatrix (x k) * B).trace) • vectorProjMatrix (x k)) =
        (((d : ℂ) * ((d : ℂ) + 1))⁻¹) • (B + B.trace • (1 : Matrix (Fin d) (Fin d) ℂ)) := by
    intro B
    ext i j
    have hsum :
        (∑ a : Fin d, ∑ b : Fin d,
          (∑ k : Fin n, (w k : ℂ) * vectorProjMatrix (x k) i j *
            vectorProjMatrix (x k) a b) * B b a) =
        ∑ a : Fin d, ∑ b : Fin d,
          (((d : ℂ) * ((d : ℂ) + 1))⁻¹ *
            ((if i = j ∧ a = b then 1 else 0) + (if a = j ∧ i = b then 1 else 0))) * B b a :=
      Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        congrArg (· * B b a) (hentry i a j b)
    have hlhs : (∑ a : Fin d, ∑ b : Fin d,
          (∑ k : Fin n, (w k : ℂ) * vectorProjMatrix (x k) i j *
            vectorProjMatrix (x k) a b) * B b a) =
        (∑ k : Fin n, ((w k : ℂ) * (vectorProjMatrix (x k) * B).trace) •
          vectorProjMatrix (x k)) i j := by
      simp_rw [Finset.sum_mul]
      have hsw : (∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin n,
            (w k : ℂ) * vectorProjMatrix (x k) i j * vectorProjMatrix (x k) a b * B b a) =
          ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d,
            (w k : ℂ) * vectorProjMatrix (x k) i j * vectorProjMatrix (x k) a b * B b a := by
        calc
          (∑ a : Fin d, ∑ b : Fin d, ∑ k : Fin n,
              (w k : ℂ) * vectorProjMatrix (x k) i j * vectorProjMatrix (x k) a b * B b a)
              = ∑ a : Fin d, ∑ k : Fin n, ∑ b : Fin d,
                  (w k : ℂ) * vectorProjMatrix (x k) i j * vectorProjMatrix (x k) a b * B b a :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ k : Fin n, ∑ a : Fin d, ∑ b : Fin d,
                (w k : ℂ) * vectorProjMatrix (x k) i j * vectorProjMatrix (x k) a b * B b a :=
                Finset.sum_comm
      rw [hsw]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
        Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    have hrhs : (∑ a : Fin d, ∑ b : Fin d,
          (((d : ℂ) * ((d : ℂ) + 1))⁻¹ *
            ((if i = j ∧ a = b then 1 else 0) + (if a = j ∧ i = b then 1 else 0))) * B b a) =
        ((((d : ℂ) * ((d : ℂ) + 1))⁻¹) •
          (B + B.trace • (1 : Matrix (Fin d) (Fin d) ℂ))) i j := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      congr 1
      simp_rw [add_mul, Finset.sum_add_distrib]
      have hs1 : (∑ a : Fin d, ∑ b : Fin d, (if i = j ∧ a = b then (1 : ℂ) else 0) * B b a) =
          B.trace * (if i = j then 1 else 0) := by
        by_cases hij : i = j
        · subst hij; simp [Matrix.trace]
        · simp [hij]
      have hs2 : (∑ a : Fin d, ∑ b : Fin d, (if a = j ∧ i = b then (1 : ℂ) else 0) * B b a) =
          B i j := by
        have ha : ∀ a : Fin d,
            (∑ b : Fin d, (if a = j ∧ i = b then (1 : ℂ) else 0) * B b a) =
              if a = j then B i a else 0 := fun a ↦ by
          by_cases haj : a = j
          · subst haj; simp
          · simp [haj]
        simp_rw [ha]; simp
      rw [hs1, hs2, add_comm]
    rw [← hlhs, hsum, hrhs]
  have h1 := hpt 1
  simp only [mul_one, trace_vectorProjMatrix_of_norm_eq_one (hx _), Matrix.trace_one,
    Fintype.card_fin] at h1
  have hid : (1 : Matrix (Fin d) (Fin d) ℂ) =
      (d : ℂ) • ∑ k : Fin n, (w k : ℂ) • vectorProjMatrix (x k) := by
    have h1' : (∑ k : Fin n, (w k : ℂ) • vectorProjMatrix (x k)) =
        ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [h1, show (1 : Matrix (Fin d) (Fin d) ℂ) + (d : ℂ) • 1 = ((d : ℂ) + 1) • 1 by
        ext i j; simp [add_comm, add_mul], smul_smul]
      congr 1
      field_simp [hd_ne, hd1_ne]
    rw [h1', smul_smul, mul_inv_cancel₀ hd_ne, one_smul]
  have hA : A + A.trace • (1 : Matrix (Fin d) (Fin d) ℂ) =
      ((d : ℂ) * ((d : ℂ) + 1)) •
        ∑ k : Fin n, ((w k : ℂ) * (vectorProjMatrix (x k) * A).trace) •
          vectorProjMatrix (x k) := by
    rw [hpt A, smul_smul, mul_inv_cancel₀ (mul_ne_zero hd_ne hd1_ne), one_smul]
  conv_lhs => rw [eq_sub_iff_add_eq.mpr hA, hid]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Every weighted complex projective $2$-design in $\mathbb{C}^d$ ($0 < d$) satisfies
$d^2 \le n$; moreover, when $n = d^2$, all weights equal $1/n$, all off-diagonal squared inner
products equal $1/(d+1)$, and $x$ is a tight unweighted complex projective $2$-design. -/
theorem weightedTwoDesign_bound_and_tight {d n : ℕ} (hd : 0 < d)
    {x : Fin n → CSpace d} {w : Fin n → ℝ}
    (hw : IsWeightedComplexProjectiveTDesign x w 2) :
    d ^ 2 ≤ n ∧
      (n = d ^ 2 →
        (∀ k, w k = (n : ℝ)⁻¹) ∧
          Projectivization.IsComplexEquiangularConfiguration d n (1 / ((d : ℝ) + 1)) x ∧
          IsTightComplexProjectiveTwoDesign x) := by
  classical
  let P : Fin n → Matrix (Fin d) (Fin d) ℂ := fun k ↦ vectorProjMatrix (x k)
  have hspan : (⊤ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) ≤
      Submodule.span ℂ (Set.range P) := by
    intro A _
    rw [weightedTwoDesign_matrix_expansion hd hw A]
    refine Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hfr : Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) = d ^ 2 := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  have hle : d ^ 2 ≤ n := by
    have h1 : Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) ≤
        Module.finrank ℂ (Submodule.span ℂ (Set.range P)) := by
      rw [← finrank_top ℂ (Matrix (Fin d) (Fin d) ℂ)]
      exact Submodule.finrank_mono hspan
    have hrange : Set.range P = (Finset.univ.image P : Set (Matrix (Fin d) (Fin d) ℂ)) := by
      ext M; simp
    have h2 : Module.finrank ℂ (Submodule.span ℂ (Set.range P)) ≤ n := by
      rw [hrange]
      exact (finrank_span_finset_le_card (Finset.univ.image P)).trans
        ((Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := P)).trans
          (by rw [Finset.card_univ, Fintype.card_fin]))
    omega
  refine ⟨hle, fun hnd ↦ ?_⟩
  have hcard_eq : Fintype.card (Fin n) = Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    rw [Fintype.card_fin, hfr, hnd]
  have hli : LinearIndependent ℂ P :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard_eq
  have hcoeff : ∀ k ℓ : Fin n,
      (w k : ℂ) * ((d : ℂ) * ((d : ℂ) + 1) * ((‖inner ℂ (x k) (x ℓ)‖ ^ 2 : ℝ) : ℂ) -
        (d : ℂ)) = if k = ℓ then 1 else 0 := by
    intro k ℓ
    have hexp := weightedTwoDesign_matrix_expansion hd hw (P ℓ)
    simp only [P, trace_mul_vectorProjMatrix,
      trace_vectorProjMatrix_of_norm_eq_one (hw.1 ℓ), mul_one] at hexp
    have htriv : vectorProjMatrix (x ℓ) =
        ∑ k' : Fin n, (if k' = ℓ then (1 : ℂ) else 0) • vectorProjMatrix (x k') := by simp
    have hdiff : ∑ k' : Fin n,
        (((w k' : ℂ) * ((d : ℂ) * ((d : ℂ) + 1) * ((‖inner ℂ (x k') (x ℓ)‖ ^ 2 : ℝ) : ℂ) -
          (d : ℂ))) - (if k' = ℓ then 1 else 0)) • P k' = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      dsimp [P]
      rw [← hexp, ← htriv, sub_self]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff k)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hwk : ∀ ℓ : Fin n, w ℓ = (n : ℝ)⁻¹ := by
    intro ℓ
    have hdiag := hcoeff ℓ ℓ
    have hite : (if ℓ = ℓ then (1 : ℂ) else 0) = 1 := by simp
    have hnorm1 : ‖inner ℂ (x ℓ) (x ℓ)‖ = 1 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [hw.1 ℓ]
    rw [hite, hnorm1, one_pow, Complex.ofReal_one, mul_one] at hdiag
    have hreal : w ℓ * (d : ℝ) ^ 2 = 1 := by
      have hcast : ((w ℓ * (d : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by push_cast; linear_combination hdiag
      exact_mod_cast hcast
    rw [hnd]; push_cast
    exact eq_inv_of_mul_eq_one_left hreal
  have heq_cfg : Projectivization.IsComplexEquiangularConfiguration d n (1 / ((d : ℝ) + 1)) x := by
    refine ⟨hw.1, fun k ℓ hkℓ ↦ ?_⟩
    have hoff := hcoeff k ℓ
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hkℓ h)] at hoff
    have hwk_ne : (w k : ℂ) ≠ 0 := by
      rw [hwk k, hnd]; exact_mod_cast (inv_ne_zero (pow_ne_zero 2 hd_pos.ne'))
    have hzero := (mul_eq_zero.mp hoff).resolve_left hwk_ne
    have hreal : (d : ℝ) * ((d : ℝ) + 1) * ‖inner ℂ (x k) (x ℓ)‖ ^ 2 - (d : ℝ) = 0 := by
      have hcast : (((d : ℝ) * ((d : ℝ) + 1) * ‖inner ℂ (x k) (x ℓ)‖ ^ 2 - (d : ℝ) : ℝ) : ℂ) =
          0 := by simpa using hzero
      exact_mod_cast hcast
    rw [eq_div_iff (by positivity : (d : ℝ) + 1 ≠ 0)]
    nlinarith
  have htight : IsTightComplexProjectiveTwoDesign x := by
    refine ⟨⟨by rw [hnd]; positivity, hw.1, ?_⟩, hnd⟩
    have hdes := hw.2.2.2
    simp_rw [hwk, Complex.ofReal_inv, Complex.ofReal_natCast, ← Finset.smul_sum] at hdes
    exact hdes
  exact ⟨hwk, heq_cfg, htight⟩

/-! ### Proposition 2: $d^2$ Threshold for Projective $2$-Designs and Equiangularity -/

theorem inv_choose_add_one_two (d : ℕ) :
    (Nat.choose (d + 2 - 1) 2 : ℝ)⁻¹ = 2 / ((d : ℝ) * ((d : ℝ) + 1)) := by
  have hsub : d + 2 - 1 = d + 1 := by omega
  have hnat : Nat.choose (d + 1) 2 * 2 = (d + 1) * d :=
    Nat.choose_two_right (d + 1) ▸ Nat.div_mul_cancel (Nat.even_mul_pred_self (d + 1)).two_dvd
  have hcast : (Nat.choose (d + 1) 2 : ℝ) * 2 = ((d : ℝ) + 1) * (d : ℝ) := by
    exact_mod_cast hnat
  have hch : (Nat.choose (d + 2 - 1) 2 : ℝ) = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
    rw [hsub]; linarith
  rw [hch, inv_div]

/-- Bridge identifying `IsComplexProjectiveTDesign x 2` with
`Projectivization.IsComplexProjectiveTwoDesign d n x`. -/
theorem isComplexProjectiveTDesign_two_iff {d n : ℕ} (x : Fin n → CSpace d) :
    IsComplexProjectiveTDesign x 2 ↔
      Projectivization.IsComplexProjectiveTwoDesign d n x := by
  refine ⟨fun ⟨hn, hx, hb⟩ ↦ ?_, fun ⟨hn, _, hx, hc⟩ ↦ ⟨hn, hx, ?_⟩⟩
  · have hd : 0 < d := pos_of_norm_eq_one (hx ⟨0, hn⟩)
    have hc := (prop_proj2design_b_iff_c hn hx 2).mp hb
    rw [inv_choose_add_one_two] at hc
    exact ⟨hn, hd, hx, by simpa [one_div] using hc⟩
  · refine (prop_proj2design_b_iff_c hn hx 2).mpr ?_
    rw [inv_choose_add_one_two]
    simpa [one_div] using hc

/-- Every complex projective $2$-design $x \colon \mathrm{Fin}\, n \to \mathbb{C}^d$ satisfies
$d^2 \le n$, with equality $n = d^2$ if and only if $x$ is equiangular. -/
theorem prop_d_sq_threshold_part_a {d n : ℕ} {x : Fin n → CSpace d}
    (hx : IsComplexProjectiveTDesign x 2) :
    d ^ 2 ≤ n ∧ (n = d ^ 2 ↔ IsComplexEquiangularVectors x) := by
  have hd : 0 < d := pos_of_norm_eq_one (hx.2.1 ⟨0, hx.1⟩)
  have hwt := weightedTwoDesign_bound_and_tight hd hx.toWeighted
  refine ⟨hwt.1, ⟨fun hnd ↦ ?_, fun ⟨c, hc, heq⟩ ↦ ?_⟩⟩
  · refine ⟨1 / ((d : ℝ) + 1), ?_, (hwt.2 hnd).2.1⟩
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    exact (div_lt_one (by positivity)).mpr (by linarith)
  · exact le_antisymm (heq.card_le_sq_of_lt_one hc) hwt.1

/-- For $0 < d$, every equiangular unit-vector family $x \colon \mathrm{Fin}\, n \to \mathbb{C}^d$
satisfies $n \le d^2$, with equality $n = d^2$ if and only if $x$ is a complex projective
$2$-design. -/
theorem prop_d_sq_threshold_part_b {d n : ℕ} (hd : 0 < d) {x : Fin n → CSpace d}
    (hx : IsComplexEquiangularVectors x) :
    n ≤ d ^ 2 ∧ (n = d ^ 2 ↔ IsComplexProjectiveTDesign x 2) := by
  obtain ⟨c, hc, heq⟩ := hx
  have hle : n ≤ d ^ 2 := heq.card_le_sq_of_lt_one hc
  refine ⟨hle, ⟨fun hnd ↦ ?_, fun hdes ↦ le_antisymm hle (prop_d_sq_threshold_part_a hdes).1⟩⟩
  subst hnd
  rw [isComplexProjectiveTDesign_two_iff]
  rcases eq_or_ne d 1 with rfl | hd1
  · refine ⟨by decide, by decide, heq.norm_eq_one, ?_⟩
    simp [inner_self_eq_norm_sq_to_K, heq.norm_eq_one 0]
    norm_num
  · have hd2 : 2 ≤ d := by omega
    exact heq.isComplexProjectiveTwoDesign_of_eq_one_div_add_one hd
      (heq.eq_one_div_add_one_of_lt_one hd2 hc)

/-- Combined $d^2$ cardinality threshold and equality characterization for complex projective
$2$-designs and equiangular unit-vector families in $\mathbb{C}^d$ ($0 < d$). -/
theorem prop_d_sq_threshold {d n : ℕ} (hd : 0 < d) (x : Fin n → CSpace d) :
    (IsComplexProjectiveTDesign x 2 →
        d ^ 2 ≤ n ∧ (n = d ^ 2 ↔ IsComplexEquiangularVectors x)) ∧
      (IsComplexEquiangularVectors x →
        n ≤ d ^ 2 ∧ (n = d ^ 2 ↔ IsComplexProjectiveTDesign x 2)) :=
  ⟨prop_d_sq_threshold_part_a, prop_d_sq_threshold_part_b hd⟩

/-- For any nonempty finite subset $S$ of $\mathbb{P}(\mathbb{C}^d)$, projective $2$-designs satisfy
$d^2 \le |S|$ with equality if and only if $S$ is equiangular, and equiangular subsets satisfy
$|S| \le d^2$ with equality if and only if $S$ is a projective $2$-design. -/
theorem prop_d_sq_threshold_projective {d : ℕ}
    (S : Finset (Projectivization ℂ (CSpace d))) (hS : S.Nonempty) :
    (Projectivization.IsProjectiveTwoDesign S →
        d ^ 2 ≤ S.card ∧ (S.card = d ^ 2 ↔ Projectivization.IsEquiangular S)) ∧
      (Projectivization.IsEquiangular S →
        S.card ≤ d ^ 2 ∧ (S.card = d ^ 2 ↔ Projectivization.IsProjectiveTwoDesign S)) := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  let x : Fin S.card → CSpace d := fun k ↦ (e k).1.unitRep
  have hx_norm : ∀ k, ‖x k‖ = 1 := fun k ↦ (e k).1.norm_unitRep
  have hd : 0 < d := pos_of_norm_eq_one (hx_norm ⟨0, Finset.card_pos.mpr hS⟩)
  have hcos_eq : ∀ k ℓ : Fin S.card,
      Projectivization.fubiniStudyCos (e k).1 (e ℓ).1 = ‖inner ℂ (x k) (x ℓ)‖ :=
    fun k ℓ ↦ (e k).1.fubiniStudyCos_eq_norm_inner_unitRep (e ℓ).1
  have hsum_eq : (∑ k : Fin S.card, ∑ ℓ : Fin S.card, ‖inner ℂ (x k) (x ℓ)‖ ^ 4) =
      ∑ p ∈ S, ∑ q ∈ S, Projectivization.fubiniStudyCos p q ^ 4 := by
    rw [← Finset.sum_coe_sort S,
      ← e.sum_comp (fun p : S ↦ ∑ q ∈ S, Projectivization.fubiniStudyCos p.1 q ^ 4)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_coe_sort S,
      ← e.sum_comp (fun q : S ↦ Projectivization.fubiniStudyCos (e k).1 q.1 ^ 4)]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hcos_eq]
  have hdes_iff : Projectivization.IsProjectiveTwoDesign S ↔ IsComplexProjectiveTDesign x 2 := by
    rw [isComplexProjectiveTDesign_two_iff, Projectivization.isProjectiveTwoDesign_iff,
      Projectivization.isComplexProjectiveTwoDesign_def]
    refine ⟨fun ⟨hne, _, hsum⟩ ↦ ⟨Finset.card_pos.mpr hne, hd, hx_norm, ?_⟩,
      fun ⟨_, _, _, hsum⟩ ↦ ⟨hS, hd, ?_⟩⟩
    · rw [hsum_eq]; exact hsum
    · rw [← hsum_eq]; exact hsum
  have heq_iff : Projectivization.IsEquiangular S ↔ IsComplexEquiangularVectors x := by
    refine ⟨fun ⟨α, hα⟩ ↦ ?_, fun ⟨c, hc, hcfg⟩ ↦ ?_⟩
    · by_cases hcard : 1 < S.card
      · have hIco := hα.mem_Ico_of_one_lt_card hcard
        refine ⟨α ^ 2, by nlinarith [hIco.1, hIco.2], hx_norm, fun k ℓ hkℓ ↦ ?_⟩
        have hne_line : (e k).1 ≠ (e ℓ).1 := fun h ↦ hkℓ (e.injective (Subtype.ext h))
        rw [← hcos_eq, Projectivization.isEquiangularWith_iff.mp hα _ (e k).2 _ (e ℓ).2 hne_line]
      · refine ⟨0, zero_lt_one, hx_norm, fun k ℓ hkℓ ↦ False.elim (hkℓ ?_)⟩
        have hle1 : S.card ≤ 1 := by omega
        exact Fin.ext (by omega)
    · by_cases hcard : 1 < S.card
      · have hc0 : 0 ≤ c := hcfg.c_nonneg_of_one_lt hcard
        refine ⟨Real.sqrt c, Projectivization.isEquiangularWith_iff.mpr fun p hp q hq hpq ↦ ?_⟩
        let k := e.symm ⟨p, hp⟩
        let ℓ := e.symm ⟨q, hq⟩
        have hk : (e k).1 = p := congrArg Subtype.val (e.apply_symm_apply ⟨p, hp⟩)
        have hℓ : (e ℓ).1 = q := congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
        have hkℓ : k ≠ ℓ := fun h ↦ hpq (by rw [← hk, ← hℓ, h])
        have hsq : Projectivization.fubiniStudyCos p q ^ 2 = c := by
          rw [← hk, ← hℓ, hcos_eq, hcfg.norm_inner_sq_eq_of_ne hkℓ]
        rw [← Real.sqrt_sq (Projectivization.fubiniStudyCos_nonneg p q), hsq]
      · refine ⟨0, Projectivization.isEquiangularWith_iff.mpr fun p hp q hq hpq ↦ ?_⟩
        have hle1 : S.card ≤ 1 := by omega
        have heq_pq : (⟨p, hp⟩ : S) = ⟨q, hq⟩ :=
          e.symm.injective (Fin.ext (by omega))
        exact False.elim (hpq (congrArg Subtype.val heq_pq))
  rw [hdes_iff, heq_iff]
  exact prop_d_sq_threshold hd x

/-- Bridge between `IsComplexEquiangularVectors` and the literal off-diagonal angle-set
cardinality condition $|\{|\langle x_k, x_\ell \rangle|^2 : k \neq \ell\}| = 1$ for $2 \le n$
distinct projective lines. -/
theorem isComplexEquiangularVectors_iff_ncard_angleSet_eq_one {d n : ℕ} (hn : 2 ≤ n)
    {x : Fin n → CSpace d} (hx : ∀ k, ‖x k‖ = 1)
    (hdistinct : ∀ k ℓ : Fin n, k ≠ ℓ → ‖inner ℂ (x k) (x ℓ)‖ < 1) :
    IsComplexEquiangularVectors x ↔
      ({r : ℝ | ∃ k ℓ : Fin n, k ≠ ℓ ∧ ‖inner ℂ (x k) (x ℓ)‖ ^ 2 = r}).ncard = 1 := by
  let k₀ : Fin n := ⟨0, by omega⟩
  let ℓ₀ : Fin n := ⟨1, by omega⟩
  have hkℓ₀ : k₀ ≠ ℓ₀ := fun h ↦ by simpa [k₀, ℓ₀] using congrArg Fin.val h
  rw [Set.ncard_eq_one]
  refine ⟨fun ⟨c, _, heq⟩ ↦ ⟨c, ?_⟩, fun ⟨c, hset⟩ ↦ ?_⟩
  · ext r
    refine ⟨fun ⟨k, ℓ, hkℓ, hr⟩ ↦ hr.symm.trans (heq.norm_inner_sq_eq_of_ne hkℓ),
      fun hr ↦ ⟨k₀, ℓ₀, hkℓ₀, (heq.norm_inner_sq_eq_of_ne hkℓ₀).trans hr.symm⟩⟩
  · have hc0 : ‖inner ℂ (x k₀) (x ℓ₀)‖ ^ 2 = c := by
      have hmem : ‖inner ℂ (x k₀) (x ℓ₀)‖ ^ 2 ∈
          {r : ℝ | ∃ k ℓ : Fin n, k ≠ ℓ ∧ ‖inner ℂ (x k) (x ℓ)‖ ^ 2 = r} := ⟨k₀, ℓ₀, hkℓ₀, rfl⟩
      rwa [hset, Set.mem_singleton_iff] at hmem
    have hc_lt : c < 1 := by
      nlinarith [hdistinct k₀ ℓ₀ hkℓ₀, norm_nonneg (inner ℂ (x k₀) (x ℓ₀))]
    refine ⟨c, hc_lt, hx, fun k ℓ hkℓ ↦ ?_⟩
    have hmem : ‖inner ℂ (x k) (x ℓ)‖ ^ 2 ∈
        {r : ℝ | ∃ k' ℓ' : Fin n, k' ≠ ℓ' ∧ ‖inner ℂ (x k') (x ℓ')‖ ^ 2 = r} := ⟨k, ℓ, hkℓ, rfl⟩
    rwa [hset, Set.mem_singleton_iff] at hmem

/-- If $\{x_k\}_{k \in [n]}$ is a tight complex projective $2$-design for $\mathbb{C}^d$, then
$n = d^2$ and $\{x_k^{\otimes 2}\}_{k \in [n]}$ is an equiangular unit-norm tight frame with
off-diagonal squared overlap $1/(d+1)^2$ for the symmetric subspace
$(\mathbb{C}^d)^{\otimes 2}_{\mathrm{sym}}$. -/
theorem tightTwoDesign_symSquare_etf {d n : ℕ} {x : Fin n → CSpace d}
    (hx : IsTightComplexProjectiveTwoDesign x) :
    n = d ^ 2 ∧
      (∀ k, tensorPower (x k) 2 ∈ symTensorSubspace d 2 ∧ ‖tensorPower (x k) 2‖ = 1) ∧
      ((n : ℂ)⁻¹) • ∑ k : Fin n, rankOneProj (tensorPower (x k) 2) =
        ((Nat.choose (d + 1) 2 : ℂ)⁻¹) • symProjComplex d 2 ∧
      ∀ k ℓ : Fin n, k ≠ ℓ →
        ‖inner ℂ (tensorPower (x k) 2) (tensorPower (x ℓ) 2)‖ ^ 2 =
          1 / ((d : ℝ) + 1) ^ 2 := by
  have hd_pos : 0 < d := pos_of_norm_eq_one (hx.1.2.1 ⟨0, hx.1.1⟩)
  have hwt := (weightedTwoDesign_bound_and_tight hd_pos hx.1.toWeighted).2 hx.2
  refine ⟨hx.2, fun k ↦ ⟨tensorPower_mem_symTensorSubspace (x k) 2,
    norm_tensorPower_eq_one (hx.1.2.1 k) 2⟩, ?_, fun k ℓ hkℓ ↦ ?_⟩
  · simpa using hx.1.2.2
  · rw [inner_tensorPower, norm_pow, ← pow_mul, mul_comm 2 2, pow_mul,
      hwt.2.1.norm_inner_sq_eq_of_ne hkℓ, one_div, inv_pow, one_div]

/-- There exist five pairwise distinct unit vectors $x_k \in \mathbb{C}^2$ whose off-diagonal
squared-overlap set $\{|\langle x_k, x_\ell \rangle|^2 : k \neq \ell\}$ has cardinality $1$ while
$5 > 2^2$, showing that the upper bound $n \le d^2$ fails on $S(\mathbb{C}^d)$ without the
projective-distinctness condition $|\langle x_k, x_\ell \rangle| < 1$ for $k \neq \ell$. -/
theorem counterexample_collinear_unit_vectors_gt_d_sq :
    ∃ x : Fin 5 → CSpace 2,
      Function.Injective x ∧
      (∀ k : Fin 5, ‖x k‖ = 1) ∧
      ({r : ℝ | ∃ k ℓ : Fin 5, k ≠ ℓ ∧ ‖inner ℂ (x k) (x ℓ)‖ ^ 2 = r}).ncard = 1 ∧
      ¬ (5 ≤ 2 ^ 2) := by
  let ζ : Fin 5 → ℂ := fun k ↦
    Complex.exp ((2 * Real.pi * (k.val : ℝ) / 5 : ℝ) * Complex.I)
  let x : Fin 5 → CSpace 2 := fun k ↦ WithLp.toLp 2 ![ζ k, 0]
  have hζ_norm : ∀ k : Fin 5, ‖ζ k‖ = 1 := fun k ↦ Complex.norm_exp_ofReal_mul_I _
  refine ⟨x, ?_, ?_, ?_, by decide⟩
  · intro k ℓ h
    have h0 : ζ k = ζ ℓ := congrFun (congrArg WithLp.ofLp h) 0
    rw [Complex.exp_eq_exp_iff_exists_int] at h0
    obtain ⟨m, hm⟩ := h0
    have him := congrArg (fun z : ℂ ↦ (z * (-Complex.I)).re) hm
    simp only [add_mul, mul_assoc, Complex.I_mul_I, neg_neg, mul_neg, mul_one] at him
    have hreal : 2 * (Real.pi * (k.val : ℝ)) / 5 =
        (m : ℝ) * (2 * Real.pi) + 2 * (Real.pi * (ℓ.val : ℝ)) / 5 := by
      simpa [mul_assoc] using him
    have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
    have hdiv : ((k.val : ℝ) - (ℓ.val : ℝ)) = 5 * (m : ℝ) := by
      apply mul_left_cancel₀ hpi_ne
      linarith
    have hint : ((k.val : ℤ) - (ℓ.val : ℤ)) = 5 * m := by exact_mod_cast hdiv
    have hk5 := k.isLt
    have hℓ5 := ℓ.isLt
    exact Fin.ext (by omega)
  · intro k
    have hsq : ‖x k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x, hζ_norm k]
    nlinarith [norm_nonneg (x k)]
  · rw [Set.ncard_eq_one]
    refine ⟨1, ?_⟩
    ext r
    refine ⟨fun ⟨k, ℓ, _, hr⟩ ↦ ?_, fun hr ↦ ⟨0, 1, by decide, ?_⟩⟩
    · rw [← hr, inner_cSpace_eq_sum, Fin.sum_univ_two]
      simp [x, hζ_norm]
    · rw [Set.mem_singleton_iff.mp hr, inner_cSpace_eq_sum, Fin.sum_univ_two]
      simp [x, hζ_norm]

/-! ### Section 2 Lemmas (Lemmas 7, 8, and 9): Rank-1 Outer Products, Transposition, and Choi -/

/-- Unconjugated outer-product matrix $a b^\top \in \mathbb{C}^{m \times d}$ with $(i,j)$ entry
$a_i b_j$. -/
def vecOuter {m d : ℕ} (a : CSpace m) (b : CSpace d) : Matrix (Fin m) (Fin d) ℂ :=
  Matrix.of fun i j ↦ a i * b j

theorem vecOuter_def {m d : ℕ} (a : CSpace m) (b : CSpace d) :
    vecOuter a b = Matrix.of fun i j ↦ a i * b j := by rfl

@[simp, grind =]
theorem vecOuter_apply {m d : ℕ} (a : CSpace m) (b : CSpace d) (i : Fin m) (j : Fin d) :
    vecOuter a b i j = a i * b j := by rfl

/-- Coordinatewise complex conjugation $\overline{x} \in \mathbb{C}^d$ of $x \in \mathbb{C}^d$. -/
def conjVec {d : ℕ} (x : CSpace d) : CSpace d :=
  WithLp.toLp 2 fun i ↦ star (x i)

theorem conjVec_def {d : ℕ} (x : CSpace d) :
    conjVec x = WithLp.toLp 2 fun i ↦ star (x i) := by rfl

@[simp, grind =]
theorem conjVec_apply {d : ℕ} (x : CSpace d) (i : Fin d) :
    conjVec x i = star (x i) := by rfl

@[simp]
theorem conjVec_conjVec {d : ℕ} (x : CSpace d) : conjVec (conjVec x) = x := by
  ext i; simp

@[simp]
theorem norm_conjVec {d : ℕ} (x : CSpace d) : ‖conjVec x‖ = ‖x‖ := by
  have hsq : ‖conjVec x‖ ^ 2 = ‖x‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg (conjVec x), norm_nonneg x]

@[simp]
theorem conjVec_eq_zero_iff {d : ℕ} {x : CSpace d} : conjVec x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext i; simp⟩
  rw [← conjVec_conjVec x, h]; ext i; simp

/-- Flattened Kronecker tensor product $b \otimes a \in \mathbb{C}^{d \times m}$ indexed by
`Fin d × Fin m`. -/
def kronVec {d m : ℕ} (b : CSpace d) (a : CSpace m) : Fin d × Fin m → ℂ :=
  fun p ↦ b p.1 * a p.2

theorem kronVec_def {d m : ℕ} (b : CSpace d) (a : CSpace m) :
    kronVec b a = fun p ↦ b p.1 * a p.2 := by rfl

@[simp, grind =]
theorem kronVec_apply {d m : ℕ} (b : CSpace d) (a : CSpace m) (p : Fin d × Fin m) :
    kronVec b a p = b p.1 * a p.2 := by rfl

/-- Characterization of rank-$1$ complex matrices as nonzero outer products $a b^\top$. -/
theorem rank_eq_one_iff_exists_vecOuter {m d : ℕ} (M : Matrix (Fin m) (Fin d) ℂ) :
    M.rank = 1 ↔ ∃ (a : CSpace m) (b : CSpace d), a ≠ 0 ∧ b ≠ 0 ∧ M = vecOuter a b := by
  rw [Matrix.rank_eq_finrank_span_cols]
  refine ⟨fun h1 ↦ ?_, fun ⟨a, b, ha, hb, hM⟩ ↦ ?_⟩
  · obtain ⟨⟨v, _⟩, hv_ne, hv_span⟩ := finrank_eq_one_iff'.mp h1
    have hv : v ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext h0)
    let a : CSpace m := WithLp.toLp 2 v
    have ha : a ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
    have hcol : ∀ j : Fin d, ∃ c : ℂ, c • v = M.col j := fun j ↦ by
      obtain ⟨c, hc⟩ := hv_span ⟨M.col j, Submodule.subset_span ⟨j, rfl⟩⟩
      exact ⟨c, congrArg Subtype.val hc⟩
    choose c hc using hcol
    let b : CSpace d := WithLp.toLp 2 c
    have hM : M = vecOuter a b := by
      ext i j
      simpa [a, b, vecOuter_apply, mul_comm] using (congrFun (hc j) i).symm
    have hb : b ≠ 0 := by
      intro hb0
      have hM0 : M = 0 := by rw [hM, hb0]; ext i j; simp
      subst hM0
      have h0 : Module.finrank ℂ (Submodule.span ℂ (Set.range (0 : Matrix (Fin m) (Fin d) ℂ).col)) =
          0 := by rw [← Matrix.rank_eq_finrank_span_cols, Matrix.rank_zero]
      omega
    exact ⟨a, b, ha, hb, hM⟩
  · subst hM
    have hb' : ∃ j₀ : Fin d, b j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hb (by ext j; exact hall j)
    obtain ⟨j₀, hj₀⟩ := hb'
    have hva : WithLp.ofLp a ≠ 0 := fun h0 ↦ ha (by ext i; exact congrFun h0 i)
    have hspan_eq : Submodule.span ℂ (Set.range (vecOuter a b).col) =
        Submodule.span ℂ {WithLp.ofLp a} := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        have hcol_eq : (vecOuter a b).col j = b j • WithLp.ofLp a := by
          ext i; simp [Matrix.col_apply, vecOuter_apply, mul_comm]
        rw [hcol_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · rw [Submodule.span_singleton_le_iff_mem]
        have hcol_j₀ : WithLp.ofLp a = (b j₀)⁻¹ • (vecOuter a b).col j₀ := by
          ext i
          simp [Matrix.col_apply, vecOuter_apply, mul_comm (a i) (b j₀), inv_mul_cancel_left₀ hj₀]
        rw [hcol_j₀]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j₀, rfl⟩)
    rw [hspan_eq, finrank_span_singleton hva]

private theorem transpose_vecOuter_sandwich {m d : ℕ} (x : CSpace m) (y : CSpace d)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    (vecOuter x y * X * (vecOuter x y)ᴴ)ᵀ =
      vecOuter (conjVec x) y * X * (vecOuter (conjVec x) y)ᴴ := by
  ext i₁ i₂
  simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    vecOuter_apply, conjVec_apply, star_mul', star_star, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

private theorem conjTranspose_mul_vecOuter_conjVec {m d : ℕ} (x : CSpace m) (y : CSpace d) :
    (vecOuter (conjVec x) y)ᴴ * vecOuter (conjVec x) y =
      (vecOuter x y)ᴴ * vecOuter x y := by
  ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter_apply, conjVec_apply,
    star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- A linear map $\Phi \colon \mathbb{C}^{d \times d} \to \mathbb{C}^{m \times m}$ decomposes as
$\Phi(X) = \sum_{k \in [n]} (x_k y_k^\top) X (x_k y_k^\top)^*$ for all $X$ if and only if
$(T \circ \Phi)(X) = \sum_{k \in [n]} (\overline{x_k} y_k^\top) X (\overline{x_k} y_k^\top)^*$
for all $X$. -/
theorem lem_ebr_of_T_comp_iff {d m n : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (x : Fin n → CSpace m) (y : Fin n → CSpace d) :
    (∀ X, Φ X = ∑ k : Fin n, vecOuter (x k) (y k) * X * (vecOuter (x k) (y k))ᴴ) ↔
      (∀ X, (transposeOp m ∘ₗ Φ) X =
        ∑ k : Fin n, vecOuter (conjVec (x k)) (y k) * X *
          (vecOuter (conjVec (x k)) (y k))ᴴ) := by
  refine ⟨fun h X ↦ ?_, fun h X ↦ ?_⟩
  · simp only [LinearMap.comp_apply, transposeOp_apply, h X, Matrix.transpose_sum,
      transpose_vecOuter_sandwich]
  · have hX := congrArg Matrix.transpose (h X)
    simp only [LinearMap.comp_apply, transposeOp_apply, Matrix.transpose_transpose,
      Matrix.transpose_sum, transpose_vecOuter_sandwich, conjVec_conjVec] at hX
    exact hX

/-- Size-$n$ entanglement breaking decompositions are preserved by post-composing with $T$. -/
theorem exists_entanglementBreakingDecomp_transposeOp_comp_iff {d m n : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    (∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ, IsEntanglementBreakingDecomp Φ R) ↔
      (∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ,
        IsEntanglementBreakingDecomp (transposeOp m ∘ₗ Φ) R) := by
  have hfwd : ∀ Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      (∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ, IsEntanglementBreakingDecomp Ψ R) →
        (∃ R : Fin n → Matrix (Fin m) (Fin d) ℂ,
          IsEntanglementBreakingDecomp (transposeOp m ∘ₗ Ψ) R) := by
    rintro Ψ ⟨R, hΨ, hsum, hrank⟩
    have hex : ∀ k : Fin n, ∃ (a : CSpace m) (b : CSpace d),
        a ≠ 0 ∧ b ≠ 0 ∧ R k = vecOuter a b := fun k ↦
      (rank_eq_one_iff_exists_vecOuter (R k)).mp (hrank k)
    choose a b ha hb hR using hex
    refine ⟨fun k ↦ vecOuter (conjVec (a k)) (b k), ?_, ?_, ?_⟩
    · exact (lem_ebr_of_T_comp_iff Ψ a b).mp fun X ↦ by simpa [hR] using hΨ X
    · simpa [conjTranspose_mul_vecOuter_conjVec, ← hR] using hsum
    · exact fun k ↦ (rank_eq_one_iff_exists_vecOuter _).mpr
        ⟨conjVec (a k), b k, conjVec_eq_zero_iff.not.mpr (ha k), hb k, rfl⟩
  refine ⟨hfwd Φ, fun h ↦ ?_⟩
  have h2 := hfwd (transposeOp m ∘ₗ Φ) h
  have hcomp : transposeOp m ∘ₗ (transposeOp m ∘ₗ Φ) = Φ := by ext X i j; simp
  rwa [hcomp] at h2

/-- `Φ` is entanglement breaking iff `transposeOp m ∘ₗ Φ` is entanglement breaking. -/
theorem isEntanglementBreaking_transposeOp_comp_iff {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    IsEntanglementBreaking (transposeOp m ∘ₗ Φ) ↔ IsEntanglementBreaking Φ :=
  exists_congr fun _ ↦ (exists_entanglementBreakingDecomp_transposeOp_comp_iff Φ).symm

/-- Post-composing a complex-linear matrix map $\Phi \colon \mathbb{C}^{d \times d} \to
\mathbb{C}^{m \times m}$ with matrix transposition preserves its entanglement breaking rank:
$\mathrm{ebr}(\Phi) = \mathrm{ebr}(T \circ \Phi)$. -/
theorem lem_ebr_of_T_comp {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) :
    ebr Φ = ebr (transposeOp m ∘ₗ Φ) := by
  rw [ebr_def, ebr_def]; congr 1; ext n
  exact exists_entanglementBreakingDecomp_transposeOp_comp_iff Φ

private theorem matrix_eq_sum_smul_single {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) :
    X = ∑ i : Fin d, ∑ j : Fin d, X i j • Matrix.single i j (1 : ℂ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ext i' j'; simp [Matrix.single]

/-- Bilinear quadratic-form identity for the Choi matrix of a linear map
$\Phi \colon \mathbb{C}^{d \times d} \to \mathbb{C}^{m \times m}$:
$(w \otimes x)^\top C_\Phi (y \otimes z) = x^\top \Phi(w y^\top) z$. -/
theorem choiMatrix_quadForm {d m : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (w y : CSpace d) (x z : CSpace m) :
    kronVec w x ⬝ᵥ (choiMatrix Φ).mulVec (kronVec y z) =
      WithLp.ofLp x ⬝ᵥ (Φ (vecOuter w y)).mulVec (WithLp.ofLp z) := by
  rw [matrix_eq_sum_smul_single (vecOuter w y), map_sum]
  simp_rw [map_sum, map_smul, vecOuter_apply]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, kronVec_apply, choiMatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (∑ i : Fin d, ∑ j : Fin d, ∑ s : Fin m,
        w i * x r * (Φ (Matrix.single i j 1) r s * (y j * z s))) =
      ∑ s : Fin m, ∑ i : Fin d, ∑ j : Fin d,
        w i * x r * (Φ (Matrix.single i j 1) r s * (y j * z s)) := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm) Finset.sum_comm
  rw [h1]
  refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ by ring

/-- For any linear map $\Phi \colon \mathbb{C}^{d \times d} \to \mathbb{C}^{m \times m}$ and
families $a \colon \mathrm{Fin}\, n \to \mathbb{C}^m$, $b \colon \mathrm{Fin}\, n \to
\mathbb{C}^d$, the identity $\Phi(X) = \sum_{k \in [n]} (a_k b_k^\top) X (a_k b_k^\top)^*$ holds
for all $X$ if and only if $C_\Phi = \sum_{k \in [n]} (b_k \otimes a_k)(b_k \otimes a_k)^*$. -/
theorem lem_decomp_vs_choi {d m n : ℕ}
    (Φ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (a : Fin n → CSpace m) (b : Fin n → CSpace d) :
    (∀ X, Φ X = ∑ k : Fin n, vecOuter (a k) (b k) * X * (vecOuter (a k) (b k))ᴴ) ↔
      choiMatrix Φ = ∑ k : Fin n, Matrix.of fun p q ↦
        kronVec (b k) (a k) p * star (kronVec (b k) (a k) q) := by
  let Ψ : Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ :=
    { toFun := fun Y ↦ ∑ k : Fin n, vecOuter (a k) (b k) * Y * (vecOuter (a k) (b k))ᴴ
      map_add' := fun Y₁ Y₂ ↦ by simp_rw [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun c Y ↦ by
        ext r s
        simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul,
          RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j₂ _ ↦ by ring }
  have hchoi_Ψ : choiMatrix Ψ = ∑ k : Fin n, Matrix.of fun p q ↦
      kronVec (b k) (a k) p * star (kronVec (b k) (a k) q) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    simp only [choiMatrix_apply, Ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
      Matrix.of_apply, kronVec_apply, star_mul']
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (vecOuter (a k) (b k) * Matrix.single i j (1 : ℂ) * (vecOuter (a k) (b k))ᴴ) r s =
        b k i * a k r * (star (b k j) * star (a k s)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecOuter_apply, star_mul']
      have hinner : ∀ j₂ : Fin d,
          (∑ j₁ : Fin d, a k r * b k j₁ * Matrix.single i j (1 : ℂ) j₁ j₂) =
            if j₂ = j then a k r * b k i else 0 := by
        intro j₂
        by_cases hj₂ : j₂ = j
        · subst hj₂
          rw [Finset.sum_eq_single i]
          · simp
          · intro j₁ _ hj₁; simp [hj₁.symm]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        · simp only [hj₂, ↓reduceIte]
          apply Finset.sum_eq_zero
          intro j₁ _
          simp [Ne.symm hj₂]
      simp_rw [hinner, ite_mul, zero_mul]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    exact hmul
  rw [← hchoi_Ψ]
  refine ⟨fun h ↦ ?_, fun h X ↦ ?_⟩
  · ext ⟨i, r⟩ ⟨j, s⟩
    exact congrFun (congrFun (h (Matrix.single i j (1 : ℂ))) r) s
  · change Φ X = Ψ X
    rw [matrix_eq_sum_smul_single X, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul]; congr 1; ext r s
    exact congrFun (congrFun h (i, r)) (j, s)

/-- Canonical equivalence identifying `(Fin 2 → Fin d)` with `Fin d × Fin d`. -/
def finTwoProdEquiv {d : ℕ} : (Fin 2 → Fin d) ≃ Fin d × Fin d where
  toFun f := (f 0, f 1)
  invFun p := ![p.1, p.2]
  left_inv f := by ext r; fin_cases r <;> rfl
  right_inv p := by cases p; rfl

@[simp, grind =]
theorem finTwoProdEquiv_apply {d : ℕ} (f : Fin 2 → Fin d) :
    finTwoProdEquiv f = (f 0, f 1) := by rfl

@[simp, grind =]
theorem finTwoProdEquiv_symm_apply {d : ℕ} (p : Fin d × Fin d) :
    finTwoProdEquiv.symm p = ![p.1, p.2] := by rfl

/-- The Choi matrix of the transposed depolarizing channel $T \circ \mathfrak{Z}_d$ equals
$\frac{2}{d+1} \Pi_d^{(2)}$, indexed along `finTwoProdEquiv`. -/
theorem lem_choi_of_T_comp_depolarizingZ (d : ℕ) :
    choiMatrix (transposeOp d ∘ₗ depolarizingZ d) =
      (((2 : ℂ) / ((d : ℂ) + 1)) •
        (symProjMatrix d 2).submatrix finTwoProdEquiv.symm finTwoProdEquiv.symm) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiMatrix_apply, LinearMap.comp_apply, transposeOp_apply, Matrix.transpose_apply,
    depolarizingZ_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.submatrix_apply, finTwoProdEquiv_symm_apply, symProjMatrix_two_apply, smul_eq_mul]
  have hsingle_ba : Matrix.single i j (1 : ℂ) b a = if i = b ∧ j = a then 1 else 0 := by
    simp [Matrix.single]
  have hsingle_tr : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · simp only [hij, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hik : i = k
      · subst hik; simp [Ne.symm hij]
      · simp [hik]
  rw [hsingle_ba, hsingle_tr]
  have hd1 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  have hbool : (if i = b ∧ j = a then (1 : ℂ) else 0) +
        (if i = j then (1 : ℂ) else 0) * (if b = a then 1 else 0) =
      (if i = j ∧ a = b then (1 : ℂ) else 0) + (if a = j ∧ i = b then 1 else 0) := by
    have hmul_ite : (if i = j then (1 : ℂ) else 0) * (if b = a then (1 : ℂ) else 0) =
        if i = j ∧ a = b then 1 else 0 := by
      by_cases hij : i = j <;> by_cases hab : a = b <;> simp [hij, hab, eq_comm]
    have hswap_ite : (if i = b ∧ j = a then (1 : ℂ) else 0) =
        if a = j ∧ i = b then 1 else 0 :=
      if_congr ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩⟩ rfl rfl
    rw [hmul_ite, hswap_ite, add_comm]
  rw [hbool]
  field_simp [hd1]

end Papers.arxiv_2101_11756
