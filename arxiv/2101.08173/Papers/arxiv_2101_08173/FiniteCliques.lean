module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira and Mykhaylo Tyomkyn,
"Quasirandom Graphs and the Pantograph Equation", arXiv:2101.08173 (v2),
https://arxiv.org/abs/2101.08173. Original paper copyright (c) 2021 Asaf Shapira and
Mykhaylo Tyomkyn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.Pantograph.DeformedExp
public import PaperLib.Analysis.ODE.Pantograph.TruncatedDeformedExp
public import PaperLib.Combinatorics.BlockDesign.GroupDivisible
public import Papers.arxiv_2101_08173.Forcing

import PaperLib.Analysis.ODE.Pantograph.PantographIVP
import PaperLib.Analysis.Polynomial.KurtzRealRoots

/-!
# Finite Clique Families Are Not Forcing

This module formalizes Section 1 and Section 3.1 of Shapira and Tyomkyn (*Quasirandom Graphs and
the Pantograph Equation*, `arXiv:2101.08173v2`) under standard Lean axioms: uniqueness of
solutions to the autonomous and pantograph initial-value problems via Mahler's deformed exponential,
Kurtz's real-root criterion (``) and sharpness of the constant `4`, labeled
clique counts in complete multipartite graphs, and the proof that no finite family of cliques
`𝓚_k = {K₂, …, K_k}` (`k ≥ 2`) is forcing (``), together with the appearance of
non-real roots of the truncated deformed exponential when `p > 1 / 2`.

## Main declarations

- `Papers.arxiv_2101_08173.autonomous_ode_unique_solution`,
  `Papers.arxiv_2101_08173.pantograph_ode_unique_solution`,
  `Papers.arxiv_2101_08173.realDeformedExp_one_eq_exp`: global uniqueness of differentiable
  solutions to `y'(x) = p y(x), y(0) = 1` and `y'(x) = y(p x), y(0) = 1` (`0 < p ≤ 1`), and
  specialization `f₁(x) = e^x`.
- `Papers.arxiv_2101_08173.kurtz_real_distinct_roots`,
  `Papers.arxiv_2101_08173.kurtz_constant_four_best_possible`: Kurtz's `4`-log-concavity
  criterion for distinct real negative roots and degree-`2` sharpness of the constant `4`.
- `Papers.arxiv_2101_08173.isIndepSet_fiber_completeMultipartite`,
  `Papers.arxiv_2101_08173.labelledCopyCount_completeMultipartite_top`: fiber independence and
  exact labeled `K_j` copy counts for `SimpleGraph.completeMultipartite` via elementary symmetric
  sums of part sizes.
- `Papers.arxiv_2101_08173.cliqueFamilyUpTo`,
  `Papers.arxiv_2101_08173.natCard_edgeSet_top_fin`,
  `Papers.arxiv_2101_08173.pantographPartOf`,
  `Papers.arxiv_2101_08173.pantographFiniteGraph`: the finite clique family `𝓚_k = {K₂, …, K_k}`
  and the deterministic complete `k`-partite witness graph `G_{k, p}(n)` on `Fin n` constructed from
  the reciprocal roots of the truncated deformed exponential `f_{p, k}`.
- `Papers.arxiv_2101_08173.pantographFiniteGraph_hasAsymptoticLabelledCopyCount`,
  `Papers.arxiv_2101_08173.tendsto_labelledCopyCount_pantographFiniteGraph`,
  `Papers.arxiv_2101_08173.pantographFiniteGraph_exists_indepSet_three_quarters`,
  `Papers.arxiv_2101_08173.pantographFiniteGraph_exists_indepSet_half`,
  `Papers.arxiv_2101_08173.exists_seq_clique_counts_and_indepSet_half`,
  `Papers.arxiv_2101_08173.not_isForcingAt_cliqueFamilyUpTo`,
  `Papers.arxiv_2101_08173.not_isForcing_cliqueFamilyUpTo`: asymptotic `K_j` copy counts,
  linear-sized independent sets, and non-forcing of `𝓚_k` for all `k ≥ 2`.
- `Papers.arxiv_2101_08173.exists_imaginary_root_truncDeformedExp_of_half_lt`: existence of a
  complex root with nonzero imaginary part of `f_{p, k}` when `k ≥ 2` and `p > 1 / 2`.

## Source correspondence

- Section 1 (`The pantograph equation and its solution`, `main.tex`,
  `arXiv:2101.08173v2`, lines 58–78):
  - Autonomous linear initial-value problem `y'(x) = p y(x), y(0) = 1` (lines 60–63):
    `autonomous_ode_unique_solution`.
  - Pantograph initial-value problem `y'(x) = y(p x), y(0) = 1` (`0 < p ≤ 1`) and
    `` with `f₁(x) = e^x` (lines 64–74): `pantograph_ode_unique_solution`,
    `realDeformedExp_one_eq_exp`.
- Section 2 (`Quasirandom graphs and forcing families`, `main.tex`, lines 89–90 and 166–169):
  - Complete `k`-partite graphs (Footnote 1, lines 89–90): `SimpleGraph.completeMultipartite` and
    `isIndepSet_fiber_completeMultipartite`.
  - `` (Theorem 2, lines 166–169): `cliqueFamilyUpTo`, `cliqueFamilyUpTo_def`,
    `mem_cliqueFamilyUpTo_iff`, `natCard_edgeSet_top_fin`,
    `exists_seq_clique_counts_and_indepSet_half`, `not_isForcingAt_cliqueFamilyUpTo`,
    `not_isForcing_cliqueFamilyUpTo`.
- Section 3.1 (`The finite case`, `main.tex`, lines 182–250):
  - Complete `k`-partite labeled clique counts (lines 192–198):
    `labelledCopyCount_completeMultipartite_top`.
  - `` (Proposition 3 and Footnote 4, lines 208–210):
    `kurtz_real_distinct_roots`, `kurtz_constant_four_best_possible`.
  - Truncated deformed exponential construction of `G_{k, p}(n)`
    (``–``, lines 185–249): `pantographPartOf`,
    `pantographFiniteGraph`, `pantographFiniteGraph_def`, `pantographFiniteGraph_adj`,
    `card_part_pantographFiniteGraph_sub_lt_one`,
    `pantographFiniteGraph_hasAsymptoticLabelledCopyCount`,
    `tendsto_labelledCopyCount_pantographFiniteGraph`,
    `pantographFiniteGraph_exists_indepSet_three_quarters`,
    `pantographFiniteGraph_exists_indepSet_half`.
  - Non-real roots of `f_{p, k}` for `p > 1 / 2` (line 250):
    `exists_imaginary_root_truncDeformedExp_of_half_lt`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter PaperLib Polynomial
open scoped Finset Topology

namespace Papers.arxiv_2101_08173

/-! ### 1. Autonomous and pantograph initial-value problems -/

section PantographODE

/-- For any `p : ℝ`, a differentiable function `y : ℝ → ℝ` satisfies `deriv y x = p * y x` for all
`x : ℝ` and `y 0 = 1` if and only if `y = fun x ↦ Real.exp (p * x)`. -/
theorem autonomous_ode_unique_solution (p : ℝ) {y : ℝ → ℝ} :
    (Differentiable ℝ y ∧ (∀ x : ℝ, deriv y x = p * y x) ∧ y 0 = 1) ↔
      y = fun x ↦ Real.exp (p * x) :=
  Pantograph.autonomous_ivp_real_iff p

/-- For `0 < p ≤ 1`, a differentiable function `y : ℝ → ℝ` satisfies the pantograph equation
`deriv y x = y (p * x)` for all `x : ℝ` and `y 0 = 1` if and only if `y` equals Mahler's deformed
exponential `Pantograph.realDeformedExp p`. -/
theorem pantograph_ode_unique_solution {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) {y : ℝ → ℝ} :
    (Differentiable ℝ y ∧ (∀ x : ℝ, deriv y x = y (p * x)) ∧ y 0 = 1) ↔
      y = Pantograph.realDeformedExp p :=
  Pantograph.pantograph_ivp_real_iff (abs_le.mpr ⟨by linarith, hp1⟩)

/-- At `p = 1`, Mahler's real deformed exponential coincides with `Real.exp`. -/
theorem realDeformedExp_one_eq_exp (x : ℝ) : Pantograph.realDeformedExp 1 x = Real.exp x :=
  Pantograph.realDeformedExp_one_left x

end PantographODE

/-! ### 2. Kurtz's real-root criterion and sharpness of the constant `4` -/

section KurtzCriterion

/-- **Kurtz's Real-Root Criterion:** if `b : ℕ → ℝ` satisfies `0 < b i` for all `i ≤ n` and
`4 * b (i - 1) * b (i + 1) < b i ^ 2` for all `1 ≤ i ≤ n - 1`, then the real polynomial
`P(X) = ∑_{i=0}^n b_i X^i` has exact degree `n`, splits completely over `ℝ`, is separable, and has
`n` distinct real roots, all strictly negative. -/
theorem kurtz_real_distinct_roots {n : ℕ} {b : ℕ → ℝ} (hb_pos : ∀ i ≤ n, 0 < b i)
    (hb_kurtz : ∀ i, 1 ≤ i → i ≤ n - 1 → 4 * b (i - 1) * b (i + 1) < b i ^ 2) :
    let P : ℝ[X] := ∑ i ∈ Finset.range (n + 1), C (b i) * X ^ i
    P.natDegree = n ∧ P.Splits ∧ P.Separable ∧ P.roots.Nodup ∧ P.roots.card = n ∧
      ∀ r ∈ P.roots, r < 0 := by
  have h := Polynomial.kurtz_sum_range hb_pos fun i hi1 hin ↦ hb_kurtz i hi1 (by omega)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- **Sharpness of the constant `4` in Kurtz's criterion for `n = 2`:**
1. The quadratic `1 + 2 X + X^2` has positive coefficients and satisfies `b₁² = 4 b₀ b₂`, yet `-1`
   is a double root so its roots are not distinct (`¬ P.roots.Nodup`, `¬ P.Separable`).
2. For every `ε > 0`, the quadratic `1 + 2 X + (1 + ε) X^2` has positive coefficients and satisfies
   `b₁² = (4 / (1 + ε)) b₀ b₂`, yet it is strictly positive on `ℝ`, has no real roots
   (`P.roots = 0`), and does not split over `ℝ`. -/
theorem kurtz_constant_four_best_possible :
    (let P : ℝ[X] := 1 + 2 * X + X ^ 2;
      (∀ i ≤ 2, 0 < P.coeff i) ∧
        P.coeff 1 ^ 2 = 4 * P.coeff 0 * P.coeff 2 ∧
        P.rootMultiplicity (-1) = 2 ∧
        ¬ P.roots.Nodup ∧
        ¬ P.Separable) ∧
    (∀ ε : ℝ, 0 < ε →
      let P : ℝ[X] := 1 + 2 * X + C (1 + ε) * X ^ 2;
      (∀ i ≤ 2, 0 < P.coeff i) ∧
        P.coeff 1 ^ 2 = 4 / (1 + ε) * P.coeff 0 * P.coeff 2 ∧
        (∀ x : ℝ, 0 < P.eval x) ∧
        P.roots = 0 ∧
        ¬ P.Splits) := by
  refine ⟨Polynomial.kurtz_sharp_eq_four, fun ε hε ↦ ?_⟩
  obtain ⟨hpos, hrel, heval, hsp⟩ := Polynomial.kurtz_sharp_lt_four hε
  set P : ℝ[X] := 1 + 2 * X + C (1 + ε) * X ^ 2
  have hne : P ≠ 0 := fun h0 ↦ by
    have h0pos := heval 0
    rw [h0, eval_zero] at h0pos
    linarith
  have hroots : P.roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun r hr ↦ by
    have hroot : P.eval r = 0 := (mem_roots hne).mp hr
    linarith [heval r]
  exact ⟨hpos, hrel, heval, hroots, hsp⟩

end KurtzCriterion

/-! ### 3. Complete multipartite graphs via partition maps and labeled clique counts -/

section CompleteMultipartiteCounts

/-- Every fiber `{v : V | partOf v = i}` is an independent set in
`SimpleGraph.completeMultipartite partOf`. -/
theorem isIndepSet_fiber_completeMultipartite {V κ : Type*} (partOf : V → κ) (i : κ) :
    (SimpleGraph.completeMultipartite partOf).IsIndepSet {v : V | partOf v = i} := by
  intro u hu v hv _ hadj
  exact (SimpleGraph.completeMultipartite_adj partOf u v).mp hadj (hu.trans hv.symm)

private lemma card_embedding_with_image_eq {j k : ℕ} {A : Finset (Fin k)}
    (hA : A ∈ (Finset.univ : Finset (Fin k)).powersetCard j) :
    #{e : Fin j ↪ Fin k | Finset.univ.map e = A} = j.factorial := by
  rw [← Fintype.card_subtype]
  let equivBij : {e : Fin j ↪ Fin k // Finset.univ.map e = A} ≃ (Fin j ≃ A) :=
    { toFun := fun e ↦
        Equiv.ofBijective
          (fun r ↦ ⟨e.1 r, (Finset.ext_iff.mp e.2 (e.1 r)).mp
            (Finset.mem_map_of_mem e.1 (Finset.mem_univ r))⟩)
          ⟨fun r₁ r₂ h ↦ e.1.injective (congrArg Subtype.val h), fun y ↦ by
            obtain ⟨r, -, hr⟩ := Finset.mem_map.mp ((Finset.ext_iff.mp e.2 y.1).mpr y.2)
            exact ⟨r, Subtype.ext hr⟩⟩
      invFun := fun π ↦
        ⟨⟨fun r ↦ (π r).1, fun r₁ r₂ h ↦ π.injective (Subtype.ext h)⟩,
          Finset.ext fun x ↦
            ⟨fun hx ↦ by
              obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp hx
              exact (π r).2,
             fun hx ↦ Finset.mem_map.mpr
              ⟨π.symm ⟨x, hx⟩, Finset.mem_univ _,
                congrArg Subtype.val (π.apply_symm_apply ⟨x, hx⟩)⟩⟩⟩
      left_inv := fun _ ↦ Subtype.ext (DFunLike.ext _ _ fun _ ↦ rfl)
      right_inv := fun _ ↦ Equiv.ext fun _ ↦ rfl }
  have hcardA : Fintype.card (Fin j) = Fintype.card A := by
    rw [Fintype.card_fin, Fintype.card_coe, (Finset.mem_powersetCard.mp hA).2]
  rw [Fintype.card_congr equivBij, Fintype.card_equiv (Fintype.equivOfCardEq hcardA),
    Fintype.card_fin]

/-- **Exact labeled clique count in a complete `k`-partite graph:** for any finite vertex type `V`,
part map `partOf : V → Fin k`, and `j : ℕ`, the number of labeled copies of `K_j` in
`SimpleGraph.completeMultipartite partOf` equals `j!` times the `j`-th elementary symmetric sum of
the part cardinalities `|V_i| = #{v : V | partOf v = i}`. -/
theorem labelledCopyCount_completeMultipartite_top {V : Type*} [Fintype V] {k : ℕ}
    (partOf : V → Fin k) (j : ℕ) :
    (SimpleGraph.completeMultipartite partOf).labelledCopyCount (⊤ : SimpleGraph (Fin j)) =
      j.factorial * ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
        ∏ i ∈ A, (Finset.univ.filter fun v : V ↦ partOf v = i).card := by
  set fiberCard : Fin k → ℕ := fun i ↦ (Finset.univ.filter fun v : V ↦ partOf v = i).card
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount,
    SimpleGraph.card_injective_top_hom, SimpleGraph.card_hom_eq_card_adjPreservingMaps]
  have hadj_iff : ∀ φ : Fin j → V,
      (∀ a b : Fin j, (⊤ : SimpleGraph (Fin j)).Adj a b →
        (SimpleGraph.completeMultipartite partOf).Adj (φ a) (φ b)) ↔
        Function.Injective (partOf ∘ φ) := fun φ ↦ by
    simp only [SimpleGraph.top_adj, SimpleGraph.completeMultipartite_adj]
    exact ⟨fun h a b heq ↦ by_contra fun hne ↦ h a b hne heq,
      fun hinj a b hne heq ↦ hne (hinj heq)⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hadj_iff)]
  let proj : {φ : Fin j → V // Function.Injective (partOf ∘ φ)} → (Fin j ↪ Fin k) :=
    fun φ ↦ ⟨partOf ∘ φ.1, φ.2⟩
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv proj), Nat.card_sigma]
  have hfib_card : ∀ e : Fin j ↪ Fin k,
      Nat.card {φ : {φ : Fin j → V // Function.Injective (partOf ∘ φ)} // proj φ = e} =
        ∏ i ∈ Finset.univ.map e, fiberCard i := fun e ↦ by
    let fibEquiv :
        {φ : {φ : Fin j → V // Function.Injective (partOf ∘ φ)} // proj φ = e} ≃
          ∀ r : Fin j, {v : V // partOf v = e r} :=
      { toFun := fun φ r ↦ ⟨φ.1.1 r, congrArg (fun g : Fin j ↪ Fin k ↦ g r) φ.2⟩
        invFun := fun ψ ↦
          ⟨⟨fun r ↦ (ψ r).1, by
              have heq : partOf ∘ (fun r ↦ (ψ r).1) = e := funext fun r ↦ (ψ r).2
              rw [heq]
              exact e.injective⟩,
            DFunLike.ext _ _ fun r ↦ (ψ r).2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ funext fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr fibEquiv, Nat.card_pi]
    have hsub : ∀ r : Fin j, Nat.card {v : V // partOf v = e r} = fiberCard (e r) := fun r ↦ by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp_rw [hsub]
    exact (Finset.prod_map Finset.univ e fiberCard).symm
  simp_rw [hfib_card]
  have hmaps : ∀ e ∈ (Finset.univ : Finset (Fin j ↪ Fin k)),
      Finset.univ.map e ∈ (Finset.univ : Finset (Fin k)).powersetCard j := fun e _ ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hconst : (∑ e ∈ Finset.univ.filter (fun e : Fin j ↪ Fin k ↦ Finset.univ.map e = A),
        ∏ i ∈ Finset.univ.map e, fiberCard i) =
      #{e : Fin j ↪ Fin k | Finset.univ.map e = A} * ∏ i ∈ A, fiberCard i := by
    calc
      (∑ e ∈ Finset.univ.filter (fun e : Fin j ↪ Fin k ↦ Finset.univ.map e = A),
          ∏ i ∈ Finset.univ.map e, fiberCard i)
          = ∑ _ ∈ Finset.univ.filter (fun e : Fin j ↪ Fin k ↦ Finset.univ.map e = A),
              ∏ i ∈ A, fiberCard i :=
            Finset.sum_congr rfl fun e he ↦ by rw [(Finset.mem_filter.mp he).2]
      _ = #{e : Fin j ↪ Fin k | Finset.univ.map e = A} * ∏ i ∈ A, fiberCard i := by
            rw [Finset.sum_const, smul_eq_mul]
  rw [hconst, card_embedding_with_image_eq hA]

end CompleteMultipartiteCounts

/-! ### 4. Finite clique families and the pantograph multipartite graph `G_{k, p}(n)` -/

section CliqueFamilyDef

/-- The finite family `𝓚_k = {K₂, …, K_k}` of complete graphs on `2` through `k` vertices. -/
def cliqueFamilyUpTo (k : ℕ) : Set FinSimpleGraph :=
  (fun j : ℕ ↦ (⟨j, ⊤⟩ : FinSimpleGraph)) '' Set.Icc 2 k

/-- Defining equation of `cliqueFamilyUpTo`. -/
theorem cliqueFamilyUpTo_def (k : ℕ) :
    cliqueFamilyUpTo k = (fun j : ℕ ↦ (⟨j, ⊤⟩ : FinSimpleGraph)) '' Set.Icc 2 k := by
  rfl

@[simp, grind =]
theorem mem_cliqueFamilyUpTo_iff {k : ℕ} {F : FinSimpleGraph} :
    F ∈ cliqueFamilyUpTo k ↔ ∃ j ∈ Set.Icc 2 k, (⟨j, ⊤⟩ : FinSimpleGraph) = F := by
  rfl

/-- The complete graph `K_j` on `Fin j` has `j.choose 2` edges. -/
theorem natCard_edgeSet_top_fin (j : ℕ) :
    Nat.card (⊤ : SimpleGraph (Fin j)).edgeSet = j.choose 2 := by
  rw [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

end CliqueFamilyDef

section PantographFiniteGraph

private def pantographPartialSum (k : ℕ) (p : ℝ) (hk : 2 ≤ k) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    (m : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ i.val < m),
    Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 i

private def pantographThreshold (k : ℕ) (p : ℝ) (hk : 2 ≤ k) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    (n m : ℕ) : ℕ :=
  ⌈pantographPartialSum k p hk hp0 hp4 m * (n : ℝ)⌉₊

private lemma pantographPartialSum_nonneg {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (m : ℕ) : 0 ≤ pantographPartialSum k p hk hp0 hp4 m :=
  Finset.sum_nonneg fun i _ ↦ (Pantograph.truncDeformedExpReciprocals_pos p k hk hp0 hp4 i).le

private lemma pantographPartialSum_zero {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) : pantographPartialSum k p hk hp0 hp4 0 = 0 := by
  simp [pantographPartialSum]

private lemma pantographPartialSum_self {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) : pantographPartialSum k p hk hp0 hp4 k = 1 := by
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.val < k) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  rw [pantographPartialSum, hfilt]
  exact Pantograph.sum_truncDeformedExpReciprocals p k hk hp0 hp4

private lemma pantographPartialSum_one {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) :
    pantographPartialSum k p hk hp0 hp4 1 =
      Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 ⟨0, by omega⟩ := by
  have hfilt : Finset.univ.filter (fun i : Fin k ↦ i.val < 1) = {⟨0, by omega⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [pantographPartialSum, hfilt, Finset.sum_singleton]

private lemma pantographPartialSum_mono {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    pantographPartialSum k p hk hp0 hp4 m₁ ≤ pantographPartialSum k p hk hp0 hp4 m₂ := by
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦
    (Pantograph.truncDeformedExpReciprocals_pos p k hk hp0 hp4 i).le
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  omega

private lemma pantographPartialSum_succ {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (i : Fin k) :
    pantographPartialSum k p hk hp0 hp4 (i.val + 1) =
      pantographPartialSum k p hk hp0 hp4 i.val +
        Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 i := by
  have hfilt : Finset.univ.filter (fun x : Fin k ↦ x.val < i.val + 1) =
      insert i (Finset.univ.filter (fun x : Fin k ↦ x.val < i.val)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnot : i ∉ Finset.univ.filter (fun x : Fin k ↦ x.val < i.val) := by simp
  rw [pantographPartialSum, pantographPartialSum, hfilt, Finset.sum_insert hnot, add_comm]

private lemma pantographThreshold_zero {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (n : ℕ) : pantographThreshold k p hk hp0 hp4 n 0 = 0 := by
  rw [pantographThreshold, pantographPartialSum_zero, zero_mul, Nat.ceil_zero]

private lemma pantographThreshold_self {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (n : ℕ) : pantographThreshold k p hk hp0 hp4 n k = n := by
  rw [pantographThreshold, pantographPartialSum_self, one_mul, Nat.ceil_natCast]

private lemma pantographThreshold_mono {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (n : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    pantographThreshold k p hk hp0 hp4 n m₁ ≤ pantographThreshold k p hk hp0 hp4 n m₂ :=
  Nat.ceil_mono (mul_le_mul_of_nonneg_right
    (pantographPartialSum_mono hk hp0 hp4 hm) (Nat.cast_nonneg n))

private lemma exists_pantographThreshold_interval {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) {n : ℕ} (v : Fin n) :
    ∃ i : Fin k, pantographThreshold k p hk hp0 hp4 n i.val ≤ v.val ∧
      v.val < pantographThreshold k p hk hp0 hp4 n (i.val + 1) := by
  classical
  have hTk : v.val < pantographThreshold k p hk hp0 hp4 n k := by
    rw [pantographThreshold_self hk hp0 hp4 n]
    exact v.isLt
  have hex : ∃ m : ℕ, v.val < pantographThreshold k p hk hp0 hp4 n m := ⟨k, hTk⟩
  let m : ℕ := Nat.find hex
  have hm_spec : v.val < pantographThreshold k p hk hp0 hp4 n m := Nat.find_spec hex
  have hm_le : m ≤ k := Nat.find_min' hex hTk
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
    rw [hm0, pantographThreshold_zero hk hp0 hp4 n] at hm_spec
    exact Nat.not_lt_zero v.val hm_spec
  have hm1_lt : m - 1 < Nat.find hex := Nat.sub_lt hm_pos Nat.zero_lt_one
  refine ⟨⟨m - 1, by omega⟩, not_lt.mp (Nat.find_min hex hm1_lt), ?_⟩
  simpa [Nat.sub_add_cancel hm_pos] using hm_spec

/-- The deterministic partition map `Fin n → Fin k` assigning each vertex `v : Fin n` to the unique
interval `[T_i, T_{i + 1})` determined by the cumulative reciprocal roots of
`Pantograph.truncDeformedExp p k` (`k ≥ 2`, `0 < p ≤ 1 / 4`). -/
def pantographPartOf (k : ℕ) (p : ℝ) (hk : 2 ≤ k) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) (n : ℕ)
    (v : Fin n) : Fin k :=
  Classical.choose (exists_pantographThreshold_interval hk hp0 hp4 v)

private lemma pantographPartOf_spec {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    {n : ℕ} (v : Fin n) :
    pantographThreshold k p hk hp0 hp4 n (pantographPartOf k p hk hp0 hp4 n v).val ≤ v.val ∧
      v.val <
        pantographThreshold k p hk hp0 hp4 n ((pantographPartOf k p hk hp0 hp4 n v).val + 1) :=
  Classical.choose_spec (exists_pantographThreshold_interval hk hp0 hp4 v)

private lemma pantographPartOf_eq_iff {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    {n : ℕ} (v : Fin n) (i : Fin k) :
    pantographPartOf k p hk hp0 hp4 n v = i ↔
      pantographThreshold k p hk hp0 hp4 n i.val ≤ v.val ∧
        v.val < pantographThreshold k p hk hp0 hp4 n (i.val + 1) := by
  refine ⟨fun h ↦ h ▸ pantographPartOf_spec hk hp0 hp4 v, fun ⟨hi1, hi2⟩ ↦ ?_⟩
  obtain ⟨hj1, hj2⟩ := pantographPartOf_spec hk hp0 hp4 v
  set j := pantographPartOf k p hk hp0 hp4 n v
  apply Fin.ext
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := pantographThreshold_mono hk hp0 hp4 n (m₁ := j.val + 1) (m₂ := i.val) (by omega)
    omega
  · have hle := pantographThreshold_mono hk hp0 hp4 n (m₁ := i.val + 1) (m₂ := j.val) (by omega)
    omega

private lemma card_part_pantographPartOf {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (n : ℕ) (i : Fin k) :
    (Finset.univ.filter fun v : Fin n ↦ pantographPartOf k p hk hp0 hp4 n v = i).card =
      pantographThreshold k p hk hp0 hp4 n (i.val + 1) -
        pantographThreshold k p hk hp0 hp4 n i.val := by
  set a := pantographThreshold k p hk hp0 hp4 n i.val
  set b := pantographThreshold k p hk hp0 hp4 n (i.val + 1)
  have hbn : b ≤ n := by
    calc
      b ≤ pantographThreshold k p hk hp0 hp4 n k :=
        pantographThreshold_mono hk hp0 hp4 n (by omega)
      _ = n := pantographThreshold_self hk hp0 hp4 n
  have hfilt : (Finset.univ.filter fun v : Fin n ↦ pantographPartOf k p hk hp0 hp4 n v = i) =
      Finset.univ.filter fun v : Fin n ↦ a ≤ v.val ∧ v.val < b :=
    Finset.filter_congr fun v _ ↦ pantographPartOf_eq_iff hk hp0 hp4 v i
  rw [hfilt, ← Nat.card_Ico a b]
  symm
  refine Finset.card_bij (fun (x : ℕ) (hx : x ∈ Finset.Ico a b) ↦
      (⟨x, lt_of_lt_of_le (Finset.mem_Ico.mp hx).2 hbn⟩ : Fin n))
    (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Ico.mp hx⟩)
    (fun x₁ _ x₂ _ h ↦ congrArg Fin.val h)
    (fun v hv ↦ ⟨v.val, Finset.mem_Ico.mpr (Finset.mem_filter.mp hv).2, Fin.ext rfl⟩)

/-- **The Shapira–Tyomkyn finite multipartite witness graph `G_{k, p}(n)`:** the deterministic
complete `k`-partite graph on `Fin n` induced by `pantographPartOf k p hk hp0 hp4 n`. -/
def pantographFiniteGraph (k : ℕ) (p : ℝ) (hk : 2 ≤ k) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.completeMultipartite (pantographPartOf k p hk hp0 hp4 n)

/-- Defining equation of `pantographFiniteGraph` as `SimpleGraph.completeMultipartite` of
`pantographPartOf`. -/
theorem pantographFiniteGraph_def (k : ℕ) (p : ℝ) (hk : 2 ≤ k) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    (n : ℕ) :
    pantographFiniteGraph k p hk hp0 hp4 n =
      SimpleGraph.completeMultipartite (pantographPartOf k p hk hp0 hp4 n) := by
  rfl

@[simp, grind =]
theorem pantographFiniteGraph_adj {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p) (hp4 : p ≤ 1 / 4)
    {n : ℕ} (u v : Fin n) :
    (pantographFiniteGraph k p hk hp0 hp4 n).Adj u v ↔
      pantographPartOf k p hk hp0 hp4 n u ≠ pantographPartOf k p hk hp0 hp4 n v := by
  rw [pantographFiniteGraph_def, SimpleGraph.completeMultipartite_adj]

/-- Every part `V_i = {v : Fin n | pantographPartOf k p hk hp0 hp4 n v = i}` has cardinality
within `1` of `c_i * n`, where `c_i` is the `i`-th reciprocal root of `f_{p, k}`. -/
theorem card_part_pantographFiniteGraph_sub_lt_one {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) (n : ℕ) (i : Fin k) :
    |((Finset.univ.filter fun v : Fin n ↦ pantographPartOf k p hk hp0 hp4 n v = i).card : ℝ) -
        Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 i * (n : ℝ)| < 1 := by
  rw [card_part_pantographPartOf hk hp0 hp4 n i]
  have hmono : pantographThreshold k p hk hp0 hp4 n i.val ≤
      pantographThreshold k p hk hp0 hp4 n (i.val + 1) :=
    pantographThreshold_mono hk hp0 hp4 n (Nat.le_succ i.val)
  rw [Nat.cast_sub hmono]
  set S₀ := pantographPartialSum k p hk hp0 hp4 i.val
  set S₁ := pantographPartialSum k p hk hp0 hp4 (i.val + 1)
  have hS₀_nonneg : 0 ≤ S₀ * (n : ℝ) :=
    mul_nonneg (pantographPartialSum_nonneg hk hp0 hp4 i.val) (Nat.cast_nonneg n)
  have hS₁_nonneg : 0 ≤ S₁ * (n : ℝ) :=
    mul_nonneg (pantographPartialSum_nonneg hk hp0 hp4 (i.val + 1)) (Nat.cast_nonneg n)
  have h0_lo : S₀ * (n : ℝ) ≤ (pantographThreshold k p hk hp0 hp4 n i.val : ℝ) :=
    Nat.le_ceil _
  have h0_hi : (pantographThreshold k p hk hp0 hp4 n i.val : ℝ) < S₀ * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one hS₀_nonneg
  have h1_lo : S₁ * (n : ℝ) ≤ (pantographThreshold k p hk hp0 hp4 n (i.val + 1) : ℝ) :=
    Nat.le_ceil _
  have h1_hi : (pantographThreshold k p hk hp0 hp4 n (i.val + 1) : ℝ) < S₁ * (n : ℝ) + 1 :=
    Nat.ceil_lt_add_one hS₁_nonneg
  have hdiff : (S₁ - S₀) * (n : ℝ) =
      Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 i * (n : ℝ) := by
    dsimp only [S₀, S₁]
    rw [pantographPartialSum_succ hk hp0 hp4 i, add_sub_cancel_left]
  rw [abs_lt]
  constructor <;> linarith

/-- Along any vertex-count sequence `n : ℕ → ℕ` tending to `∞`, the normalized labeled copy count
of `K_j` (`j ≤ k`) in `pantographFiniteGraph k p hk hp0 hp4 (n r)` converges to
`p ^ j.choose 2`. -/
theorem tendsto_labelledCopyCount_pantographFiniteGraph {k : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {j : ℕ}
    (hj : j ≤ k) :
    Tendsto
      (fun r ↦ (((pantographFiniteGraph k p hk hp0 hp4 (n r)).labelledCopyCount
        (⊤ : SimpleGraph (Fin j)) : ℝ) / (n r : ℝ) ^ j))
      atTop (𝓝 (p ^ j.choose 2)) := by
  set c := Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4
  set partCard : ℕ → Fin k → ℕ := fun m i ↦
    (Finset.univ.filter fun v : Fin m ↦ pantographPartOf k p hk hp0 hp4 m v = i).card
  have hpart_lim : ∀ i : Fin k,
      Tendsto (fun r ↦ (partCard (n r) i : ℝ) / (n r : ℝ)) atTop (𝓝 (c i)) := fun i ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hinv : Tendsto (fun r ↦ (1 : ℝ) / (n r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv
    filter_upwards [hn.eventually_gt_atTop 0] with r hr
    have hnr_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.mpr hr
    have hsub : (partCard (n r) i : ℝ) / (n r : ℝ) - c i =
        ((partCard (n r) i : ℝ) - c i * (n r : ℝ)) / (n r : ℝ) := by
      field_simp [hnr_pos.ne']
    rw [Real.norm_eq_abs, hsub, abs_div, abs_of_pos hnr_pos]
    exact div_le_div_of_nonneg_right
      (card_part_pantographFiniteGraph_sub_lt_one hk hp0 hp4 (n r) i).le hnr_pos.le
  have hsum_lim :
      Tendsto
        (fun r ↦ (j.factorial : ℝ) *
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j,
            ∏ i ∈ A, ((partCard (n r) i : ℝ) / (n r : ℝ)))
        atTop
        (𝓝 ((j.factorial : ℝ) *
          ∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ A, c i)) :=
    (tendsto_finsetSum _ fun A _ ↦
      tendsto_finsetProd A fun i _ ↦ hpart_lim i).const_mul (j.factorial : ℝ)
  have hval : (j.factorial : ℝ) *
      (∑ A ∈ (Finset.univ : Finset (Fin k)).powersetCard j, ∏ i ∈ A, c i) = p ^ j.choose 2 := by
    rw [Pantograph.sum_powersetCard_truncDeformedExpReciprocals p k hk hp0 hp4 hj,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
  rw [hval] at hsum_lim
  refine hsum_lim.congr fun r ↦ ?_
  rw [pantographFiniteGraph_def, labelledCopyCount_completeMultipartite_top]
  push_cast
  rw [mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hcardA : A.card = j := (Finset.mem_powersetCard.mp hA).2
  have hpow : (∏ _ ∈ A, (n r : ℝ)) = (n r : ℝ) ^ j := by
    rw [Finset.prod_const, hcardA]
  rw [Finset.prod_div_distrib, hpow]

/-- Along any vertex-count sequence `n : ℕ → ℕ` tending to `∞`, the witness sequence
`fun r ↦ pantographFiniteGraph k p hk hp0 hp4 (n r)` has asymptotic labeled copy count
`(1 + o(1)) p ^ j.choose 2 (n r) ^ j` for every `K_j` with `j ≤ k`. -/
theorem pantographFiniteGraph_hasAsymptoticLabelledCopyCount {k : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) {j : ℕ}
    (hj : j ≤ k) :
    HasAsymptoticLabelledCopyCount p
      (fun r ↦ pantographFiniteGraph k p hk hp0 hp4 (n r)) (⊤ : SimpleGraph (Fin j)) := by
  rw [hasAsymptoticLabelledCopyCount_iff, natCard_edgeSet_top_fin]
  simpa only [Fintype.card_fin] using
    tendsto_labelledCopyCount_pantographFiniteGraph hk hp0 hp4 hn hj

/-- For every `k ≥ 2`, `0 < p ≤ 1 / 4`, and `n : ℕ`, `pantographFiniteGraph k p hk hp0 hp4 n`
contains an independent set of size at least `(3 / 4) * n`. -/
theorem pantographFiniteGraph_exists_indepSet_three_quarters {k : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) (n : ℕ) :
    ∃ S : Finset (Fin n),
      (pantographFiniteGraph k p hk hp0 hp4 n).IsIndepSet (S : Set (Fin n)) ∧
        (3 / 4 : ℝ) * (n : ℝ) ≤ (S.card : ℝ) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let S : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n ↦ pantographPartOf k p hk hp0 hp4 n v = i₀
  refine ⟨S, ?_, ?_⟩
  · refine (isIndepSet_fiber_completeMultipartite
      (pantographPartOf k p hk hp0 hp4 n) i₀).mono fun v hv ↦ ?_
    exact (Finset.mem_filter.mp hv).2
  · have hcard : S.card =
        ⌈Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 i₀ * (n : ℝ)⌉₊ := by
      dsimp only [S]
      rw [card_part_pantographPartOf hk hp0 hp4 n i₀, pantographThreshold_zero hk hp0 hp4 n,
        Nat.sub_zero, Nat.zero_add, pantographThreshold, pantographPartialSum_one hk hp0 hp4]
    rw [hcard]
    have hc0 : (3 / 4 : ℝ) ≤ Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 i₀ :=
      Pantograph.three_quarters_le_truncDeformedExpReciprocals_zero p k hk hp0 hp4
    calc
      (3 / 4 : ℝ) * (n : ℝ)
          ≤ Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 i₀ * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hc0 (Nat.cast_nonneg n)
      _ ≤ (⌈Pantograph.truncDeformedExpReciprocals p k hk hp0 hp4 i₀ * (n : ℝ)⌉₊ : ℝ) :=
            Nat.le_ceil _

/-- For every `k ≥ 2`, `0 < p ≤ 1 / 4`, and `n : ℕ`, `pantographFiniteGraph k p hk hp0 hp4 n`
contains an independent set of size at least `n / 2`. -/
theorem pantographFiniteGraph_exists_indepSet_half {k : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) (n : ℕ) :
    ∃ S : Finset (Fin n),
      (pantographFiniteGraph k p hk hp0 hp4 n).IsIndepSet (S : Set (Fin n)) ∧
        (n : ℝ) / 2 ≤ (S.card : ℝ) := by
  obtain ⟨S, hS_ind, hS_card⟩ :=
    pantographFiniteGraph_exists_indepSet_three_quarters hk hp0 hp4 n
  refine ⟨S, hS_ind, ?_⟩
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- For every `k ≥ 2` and `0 < p ≤ 1 / 4`, there exists a sequence of graphs `G n` on `Fin n`
having `(1 + o(1)) p ^ j.choose 2 n ^ j` labeled copies of `K_j` for all `j ∈ {2, …, k}` while
containing an independent set of size at least `n / 2` for every `n : ℕ`. -/
theorem exists_seq_clique_counts_and_indepSet_half {k : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (hp0 : 0 < p) (hp4 : p ≤ 1 / 4) :
    ∃ G : ∀ n : ℕ, SimpleGraph (Fin n),
      (∀ j ∈ Set.Icc 2 k,
        HasAsymptoticLabelledCopyCount p G (⊤ : SimpleGraph (Fin j)) ∧
          Tendsto (fun n : ℕ ↦ ((G n).labelledCopyCount (⊤ : SimpleGraph (Fin j)) : ℝ) /
            (n : ℝ) ^ j) atTop (𝓝 (p ^ j.choose 2))) ∧
      ∀ n : ℕ, ∃ S : Finset (Fin n),
        (G n).IsIndepSet (S : Set (Fin n)) ∧ (n : ℝ) / 2 ≤ (S.card : ℝ) :=
  ⟨pantographFiniteGraph k p hk hp0 hp4,
    fun _ hj ↦
      ⟨pantographFiniteGraph_hasAsymptoticLabelledCopyCount hk hp0 hp4 tendsto_id hj.2,
        tendsto_labelledCopyCount_pantographFiniteGraph hk hp0 hp4 tendsto_id hj.2⟩,
    pantographFiniteGraph_exists_indepSet_half hk hp0 hp4⟩

/-- For every `k ≥ 2` and `0 < p ≤ 1 / 4`, the finite clique family `cliqueFamilyUpTo k` is not
forcing at density `p`. -/
theorem not_isForcingAt_cliqueFamilyUpTo {k : ℕ} {p : ℝ} (hk : 2 ≤ k) (hp0 : 0 < p)
    (hp4 : p ≤ 1 / 4) : ¬ IsForcingAt p (cliqueFamilyUpTo k) := fun hforc ↦ by
  let G : ∀ n : ℕ, SimpleGraph (Fin n) := pantographFiniteGraph k p hk hp0 hp4
  have hcopies : ∀ F ∈ cliqueFamilyUpTo k, HasAsymptoticLabelledCopyCount p G F.2 := by
    intro F hF
    rcases mem_cliqueFamilyUpTo_iff.mp hF with ⟨j, hj, rfl⟩
    exact pantographFiniteGraph_hasAsymptoticLabelledCopyCount hk hp0 hp4 tendsto_id hj.2
  have hqr : IsPQuasirandomSeq p G := isForcingAt_iff.mp hforc tendsto_id G hcopies
  have hind : ∃ᶠ n in atTop, ∃ S : Finset (Fin n),
      (G n).IsIndepSet (S : Set (Fin n)) ∧
        (1 / 2 : ℝ) * (Fintype.card (Fin n) : ℝ) ≤ (S.card : ℝ) := by
    refine Filter.Eventually.frequently (Eventually.of_forall fun n ↦ ?_)
    obtain ⟨S, hS_ind, hS_card⟩ := pantographFiniteGraph_exists_indepSet_half hk hp0 hp4 n
    refine ⟨S, hS_ind, ?_⟩
    rw [Fintype.card_fin]
    linarith
  exact not_isPQuasirandomSeq_of_frequently_indepSet hp0 (by linarith) (by norm_num) hind hqr

/-- **No finite set of cliques is forcing:** for every `k ≥ 2`, the finite clique family
`𝓚_k = {K₂, …, K_k}` (`cliqueFamilyUpTo k`) is not forcing. -/
theorem not_isForcing_cliqueFamilyUpTo {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsForcing (cliqueFamilyUpTo k) := fun h ↦
  not_isForcingAt_cliqueFamilyUpTo hk (p := 1 / 4) (by norm_num) le_rfl
    (isForcing_iff.mp h (1 / 4) (by norm_num) (by norm_num))

end PantographFiniteGraph

/-! ### 5. Non-real roots of `f_{p, k}` when `p > 1 / 2` -/

section ImaginaryRoots

/-- For `k ≥ 2` and `p > 1 / 2`, the truncated deformed exponential polynomial
`Pantograph.truncDeformedExp p k` has a complex root with nonzero imaginary part. -/
theorem exists_imaginary_root_truncDeformedExp_of_half_lt {k : ℕ} {p : ℝ} (hk : 2 ≤ k)
    (hp : 1 / 2 < p) :
    ∃ z : ℂ, z.im ≠ 0 ∧ Polynomial.aeval z (Pantograph.truncDeformedExp p k) = 0 :=
  Pantograph.exists_complex_root_im_ne_zero_truncDeformedExp_of_half_lt hk hp

end ImaginaryRoots

end Papers.arxiv_2101_08173
