module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "A sandwich in thin Lie
   algebras", arXiv:2102.12662 (v2), https://arxiv.org/abs/2102.12662 (Proc. Edinb. Math. Soc.,
   II. Ser. 65 (2022), 136-145). Original paper copyright (c) 2021 Sandro Mattarei, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Sandwich.Basic
public import Papers.arxiv_2102_12662.ThinLieAlgebra

/-!
# Sandwich Elements in Thin Lie Algebras

Formalization of the main sandwich theorem and supporting maximal-class, centralizer, and
minimal-degree lemmas from Sections 1 and 2 of Sandro Mattarei, *A sandwich in thin Lie algebras*
(`arXiv:2102.12662v2` / `arXiv:2102.12662`, `Sandwiches.tex`).

## Main declarations

- **Maximal-class graded Lie algebras**: `IsMaximalClassGradedLieAlgebra`,
  `isMaximalClassGradedLieAlgebra_def`, `IsMaximalClassGradedLieAlgebra.finrank_eq_one`,
  `IsMaximalClassGradedLieAlgebra.lie_succ_eq_zero_and_adSquareZero_comp`,
  `IsMaximalClassGradedLieAlgebra.isAdSquareZero_of_span_gradedCentralizer`, and
  `IsMaximalClassGradedLieAlgebra.isSandwich_of_two_ne_zero`.
- **Characteristic two**: `IsThinLieAlgebra.isAdSquareZero_of_char_two`,
  `IsThinLieAlgebra.isAdSquareZero_of_charP_two`, and
  `IsThinLieAlgebra.forall_lie_lie_eq_zero_of_char_two`.
- **Centralizer propagation and diamonds**:
  `IsThinLieAlgebra.isAdSquareZero_comp_of_cent_prev`,
  `IsThinLieAlgebra.exists_mem_gradedCentralizer_succ`,
  `IsThinLieAlgebra.exists_mem_centralized_or_succ`,
  `IsThinLieAlgebra.finrank_pred_eq_one_of_isDiamond`,
  `IsThinLieAlgebra.not_isDiamond_succ_of_finrank_three_eq_one`, and
  `IsThinLieAlgebra.two_le_sub_of_isDiamond`.
- **Minimal failing degree and distance-two diamonds**:
  `IsThinLieAlgebra.two_lt_of_not_isAdSquareZero_comp`,
  `IsThinLieAlgebra.isDiamond_of_not_isAdSquareZero_comp`,
  `IsThinLieAlgebra.exists_lie_lie_ne_zero_of_isDiamond_add_two`,
  `IsThinLieAlgebra.not_isAdSquareZero_of_isDiamond_add_two`,
  `IsThinLieAlgebra.exists_isLeast_not_isAdSquareZero_comp`, and
  `IsThinLieAlgebra.finrank_pred_two_three_of_minimal`.
- **Odd / characteristic $\ne 2$ and main sandwich theorem**:
  `IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero`,
  `IsThinLieAlgebra.isSandwich_of_two_ne_zero`,
  `IsThinLieAlgebra.isAdSquareZero_of_odd_ringChar`,
  `IsThinLieAlgebra.isSandwich_of_odd_ringChar`,
  `IsThinLieAlgebra.exists_isAdSquareZero_of_secondDiamond_gt_five`,
  `IsThinLieAlgebra.exists_sandwich_of_secondDiamond_gt_five`, and
  `IsThinLieAlgebra.exists_isSandwich_of_secondDiamond_gt_five`.

## Source correspondence

- Sections 1 and 2 (`Sandwiches.tex`, lines 129,
  192–197): `IsMaximalClassGradedLieAlgebra`,
  `IsMaximalClassGradedLieAlgebra.isAdSquareZero_of_span_gradedCentralizer`,
  `IsMaximalClassGradedLieAlgebra.isSandwich_of_two_ne_zero`.
- Theorem 2 (`Sandwiches.tex`):
  `IsThinLieAlgebra.isAdSquareZero_of_char_two`,
  `IsThinLieAlgebra.isAdSquareZero_of_charP_two`,
  `IsThinLieAlgebra.forall_lie_lie_eq_zero_of_char_two`.
- Lemma 3 (`Sandwiches.tex`):
  `IsThinLieAlgebra.isAdSquareZero_comp_of_cent_prev`.
- Corollary 4 (`Sandwiches.tex`):
  `IsThinLieAlgebra.exists_mem_gradedCentralizer_succ`,
  `IsThinLieAlgebra.exists_mem_centralized_or_succ`.
- Corollary 5 (`Sandwiches.tex`):
  `IsThinLieAlgebra.finrank_pred_eq_one_of_isDiamond`,
  `IsThinLieAlgebra.not_isDiamond_succ_of_finrank_three_eq_one`,
  `IsThinLieAlgebra.two_le_sub_of_isDiamond`.
- Lemma 7 (`Sandwiches.tex`):
  `IsThinLieAlgebra.two_lt_of_not_isAdSquareZero_comp`,
  `IsThinLieAlgebra.isDiamond_of_not_isAdSquareZero_comp`.
- Distance-two diamonds remark (`Sandwiches.tex`, lines 325–330):
  `IsThinLieAlgebra.exists_lie_lie_ne_zero_of_isDiamond_add_two`,
  `IsThinLieAlgebra.not_isAdSquareZero_of_isDiamond_add_two`.
- Lemma 10 (`Sandwiches.tex`):
  `IsThinLieAlgebra.exists_isLeast_not_isAdSquareZero_comp`,
  `IsThinLieAlgebra.finrank_pred_two_three_of_minimal`.
- Theorem 11 (`Sandwiches.tex`):
  `IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero`,
  `IsThinLieAlgebra.isSandwich_of_two_ne_zero`,
  `IsThinLieAlgebra.isAdSquareZero_of_odd_ringChar`,
  `IsThinLieAlgebra.isSandwich_of_odd_ringChar`.
- Theorem 1 (`Sandwiches.tex`):
  `IsThinLieAlgebra.exists_isAdSquareZero_of_secondDiamond_gt_five`,
  `IsThinLieAlgebra.exists_sandwich_of_secondDiamond_gt_five`,
  `IsThinLieAlgebra.exists_isSandwich_of_secondDiamond_gt_five`.
-/

public section

namespace Papers.arxiv_2102_12662

open LieAlgebra

section Helpers

private lemma iteratedComm_zero_left {L : Type*} [LieRing L] (x : L) (k : ℕ) :
    iteratedComm (0 : L) x k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iteratedComm_succ, ih, zero_lie]

private lemma span_lie_eq_succ_of_lie_eq_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    {x y z : L} (hx : x ∈ ℒ 1) (hspan1 : Submodule.span F ({x, y} : Set L) = ℒ 1)
    {m : ℕ} (hm : 1 ≤ m) (hz : z ∈ ℒ m) (hz0 : z ≠ 0) (hzy : ⁅z, y⁆ = 0) :
    Submodule.span F {⁅z, x⁆} = ℒ (m + 1) ∧ ⁅z, x⁆ ≠ 0 ∧ Module.finrank F (ℒ (m + 1)) = 1 := by
  have hcov : bracketRightSubmodule F L z (ℒ 1) = ℒ (m + 1) :=
    HasCoveringProperty.covering m hm z hz hz0
  have hmem : ⁅z, x⁆ ∈ ℒ (m + 1) := SetLike.GradedBracket.bracket_mem hz hx
  have hspan_eq : Submodule.span F {⁅z, x⁆} = ℒ (m + 1) := by
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)) fun v hv ↦ ?_
    rw [← hcov, mem_bracketRightSubmodule_left_iff] at hv
    obtain ⟨w, hw1, rfl⟩ := hv
    rw [← hspan1, Submodule.mem_span_pair] at hw1
    obtain ⟨a, b, rfl⟩ := hw1
    rw [lie_add, lie_smul, lie_smul, hzy, smul_zero, add_zero]
    exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
  have hne : ⁅z, x⁆ ≠ 0 := by
    intro h0
    have hbot : ℒ (m + 1) = ⊥ := by
      rw [← hspan_eq, h0, Submodule.span_zero_singleton]
    exact IsThinCoveringLieAlgebra.ne_bot_of_pos ℒ (by omega : 1 ≤ m + 1) hbot
  have hdim : Module.finrank F (ℒ (m + 1)) = 1 := by
    rw [← hspan_eq, finrank_span_singleton hne]
  exact ⟨hspan_eq, hne, hdim⟩

private lemma eq_zero_of_lie_basis_eq_zero {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    {x y : L} (hspan1 : Submodule.span F ({x, y} : Set L) = ℒ 1)
    {m : ℕ} (hm : 1 ≤ m) {z : L} (hz : z ∈ ℒ m) (hzx : ⁅z, x⁆ = 0) (hzy : ⁅z, y⁆ = 0) :
    z = 0 := by
  by_contra hz0
  have hcov : bracketRightSubmodule F L z (ℒ 1) = ℒ (m + 1) :=
    HasCoveringProperty.covering m hm z hz hz0
  have hbot : ℒ (m + 1) = ⊥ := by
    rw [← hcov, eq_bot_iff]
    intro v hv
    rw [mem_bracketRightSubmodule_left_iff] at hv
    obtain ⟨w, hw1, rfl⟩ := hv
    rw [← hspan1, Submodule.mem_span_pair] at hw1
    obtain ⟨a, b, rfl⟩ := hw1
    rw [lie_add, lie_smul, lie_smul, hzx, hzy, smul_zero, smul_zero, add_zero]
    exact Submodule.zero_mem ⊥
  exact IsThinCoveringLieAlgebra.ne_bot_of_pos ℒ (by omega : 1 ≤ m + 1) hbot

private lemma exists_lie_ne_zero_of_finrank_eq_two {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    {x y : L} (hx : x ∈ ℒ 1) (hspan1 : Submodule.span F ({x, y} : Set L) = ℒ 1)
    {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank F (ℒ m) = 2) :
    ∃ w ∈ ℒ m, ⁅w, y⁆ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨z, hz, hz0⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ hm
  have hdim_succ : Module.finrank F (ℒ (m + 1)) = 1 :=
    (span_lie_eq_succ_of_lie_eq_zero hx hspan1 hm hz hz0 (hnone z hz)).2.2
  let φ : ℒ m →ₗ[F] ℒ (m + 1) :=
    { toFun := fun w ↦ ⟨⁅w.1, x⁆, SetLike.GradedBracket.bracket_mem w.2 hx⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (add_lie w₁.1 w₂.1 x)
      map_smul' := fun c w ↦ Subtype.ext (smul_lie c w.1 x) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hwx : ⁅w.1, x⁆ = 0 := congrArg Subtype.val hw
    exact Subtype.ext (eq_zero_of_lie_basis_eq_zero hspan1 hm w.2 hwx (hnone w.1 w.2))
  have : FiniteDimensional F (ℒ m) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ m
  have : FiniteDimensional F (ℒ (m + 1)) :=
    IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ (m + 1)
  have hle : Module.finrank F (ℒ m) ≤ Module.finrank F (ℒ (m + 1)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  omega

private lemma mem_one_and_lie_basis_of_span {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ]
    {y : L} (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    y ≠ 0 ∧ y ∈ gradedCentralizer F L ℒ 1 2 ∧ y ∈ ℒ 1 ∧
      ∃ x ∈ ℒ 1, Submodule.span F ({x, y} : Set L) = ℒ 1 ∧
        ⁅⁅x, y⁆, y⁆ = 0 ∧ ⁅x, y⁆ ≠ 0 := by
  obtain ⟨hy0, hy⟩ := IsThinCoveringLieAlgebra.mem_gradedCentralizer_of_span_eq ℒ h3 hspan
  have hy1 : y ∈ ℒ 1 := gradedCentralizer_le F L ℒ 1 2 hy
  obtain ⟨x, hx1, hspan1, -, hxyy, hxy0, -⟩ :=
    IsThinCoveringLieAlgebra.exists_basis_of_span_gradedCentralizer ℒ hy0 hy
  exact ⟨hy0, hy, hy1, x, hx1, hspan1, hxyy, hxy0⟩

end Helpers

section MaximalClass

/-- An infinite-dimensional graded Lie algebra of maximal class: a `IsThinCoveringLieAlgebra` with
no diamonds past degree $1$ ($\dim L_k = 1$ for every $k > 1$). -/
class IsMaximalClassGradedLieAlgebra (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] : Prop extends
    IsThinCoveringLieAlgebra F L ℒ where
  /-- No homogeneous component beyond degree $1$ is a diamond. -/
  not_isDiamond : ∀ k : ℕ, 1 < k → ¬ IsDiamond F L ℒ k

/-- Characterization of `IsMaximalClassGradedLieAlgebra` among `IsThinCoveringLieAlgebra`s. -/
theorem isMaximalClassGradedLieAlgebra_def (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ] [IsThinCoveringLieAlgebra F L ℒ] :
    IsMaximalClassGradedLieAlgebra F L ℒ ↔ ∀ k : ℕ, 1 < k → ¬ IsDiamond F L ℒ k :=
  ⟨fun h ↦ h.not_isDiamond, fun h ↦ { not_isDiamond := h }⟩

/-- Every homogeneous component $L_k$ ($k > 1$) of an infinite-dimensional graded Lie algebra of
maximal class has dimension $1$. -/
theorem IsMaximalClassGradedLieAlgebra.finrank_eq_one {F L : Type*} [Field F] [LieRing L]
    [LieAlgebra F L] (ℒ : ℕ → Submodule F L) [GradedLieAlgebra ℒ]
    [IsMaximalClassGradedLieAlgebra F L ℒ] {k : ℕ} (hk : 1 < k) :
    Module.finrank F (ℒ k) = 1 := by
  rcases IsThinCoveringLieAlgebra.finrank_eq_one_or_two ℒ (by omega : 1 ≤ k) with h1 | h2
  · exact h1
  · exact absurd (isDiamond_iff.mpr h2) (IsMaximalClassGradedLieAlgebra.not_isDiamond k hk)

/-- In an infinite-dimensional graded Lie algebra of maximal class with $C_{L_1}(L_2) = F y$, if
$\llbracket L_{i-1}, y \rrbracket = 0$ and $\llbracket L_i, y \rrbracket \ne 0$, then
$\llbracket L_{i+1}, y \rrbracket = 0$ and
$\llbracket \llbracket L_i, y \rrbracket, y \rrbracket = 0$. -/
theorem IsMaximalClassGradedLieAlgebra.lie_succ_eq_zero_and_adSquareZero_comp {F L : Type*}
    [Field F] [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsMaximalClassGradedLieAlgebra F L ℒ] {y : L}
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {i : ℕ} (hprev : ∀ u ∈ ℒ (i - 1), ⁅u, y⁆ = 0)
    (hLiy : bracketRightSubmodule F L y (ℒ i) ≠ ⊥) :
    (∀ w ∈ ℒ (i + 1), ⁅w, y⁆ = 0) ∧ (∀ v ∈ ℒ i, ⁅⁅v, y⁆, y⁆ = 0) := by
  have h3 : Module.finrank F (ℒ 3) = 1 :=
    IsMaximalClassGradedLieAlgebra.finrank_eq_one ℒ (by decide : 1 < 3)
  obtain ⟨-, hy, hy1, x, hx1, hspan1, hxyy, hxy0⟩ := mem_one_and_lie_basis_of_span h3 hspan
  rcases i with _ | _ | k
  · rw [IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), bracketRightSubmodule_bot] at hLiy
    exact absurd rfl hLiy
  · have h2_cent : ∀ w ∈ ℒ 2, ⁅w, y⁆ = 0 := fun w hw ↦ by
      rw [← lie_skew, (mem_gradedCentralizer_iff.mp hy).2 w hw, neg_zero]
    refine ⟨h2_cent, fun v hv ↦ ?_⟩
    rw [← hspan1, Submodule.mem_span_pair] at hv
    obtain ⟨a, b, rfl⟩ := hv
    rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero, smul_lie, hxyy, smul_zero]
  · obtain ⟨u, hu_mem, hu0⟩ :=
      IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ (by omega : 1 ≤ k + 1)
    have huy : ⁅u, y⁆ = 0 := hprev u hu_mem
    obtain ⟨hspan_i, -, -⟩ :=
      span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ k + 1) hu_mem hu0 huy
    have hux_mem : ⁅u, x⁆ ∈ ℒ (k + 2) := SetLike.GradedBracket.bracket_mem hu_mem hx1
    have huxyy : ⁅⁅⁅u, x⁆, y⁆, y⁆ = 0 := by
      have hid := lie_lie_right_double_sub u x y
      rw [hxyy, lie_zero, huy, zero_lie, zero_lie, zero_lie, nsmul_zero, sub_zero, add_zero] at hid
      exact hid.symm
    have hsq : ∀ v ∈ ℒ (k + 2), ⁅⁅v, y⁆, y⁆ = 0 := fun v hv ↦ by
      rw [← hspan_i, Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [smul_lie, smul_lie, huxyy, smul_zero]
    have huxy0 : ⁅⁅u, x⁆, y⁆ ≠ 0 := by
      intro h0
      apply hLiy
      rw [eq_bot_iff]
      intro z hz
      obtain ⟨v, hv, rfl⟩ := mem_bracketRightSubmodule_iff.mp hz
      rw [← hspan_i, Submodule.mem_span_singleton] at hv
      obtain ⟨c, rfl⟩ := hv
      rw [smul_lie, h0, smul_zero]
      exact Submodule.zero_mem ⊥
    have huxy_mem : ⁅⁅u, x⁆, y⁆ ∈ ℒ (k + 3) := SetLike.GradedBracket.bracket_mem hux_mem hy1
    have : FiniteDimensional F (ℒ (k + 3)) :=
      IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ (k + 3)
    have hdim_succ : Module.finrank F (ℒ (k + 3)) = 1 :=
      IsMaximalClassGradedLieAlgebra.finrank_eq_one ℒ (by omega : 1 < k + 3)
    have hspan_succ : Submodule.span F {⁅⁅u, x⁆, y⁆} = ℒ (k + 3) :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huxy_mem))
        (by rw [finrank_span_singleton huxy0, hdim_succ])
    have hsucc_cent : ∀ w ∈ ℒ (k + 3), ⁅w, y⁆ = 0 := fun w hw ↦ by
      rw [← hspan_succ, Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [smul_lie, huxyy, smul_zero]
    exact ⟨hsucc_cent, hsq⟩

/-- In an infinite-dimensional graded Lie algebra of maximal class, any generator $y$ of
$C_{L_1}(L_2)$ satisfies $(\mathrm{ad}\, y)^2 = 0$. -/
theorem IsMaximalClassGradedLieAlgebra.isAdSquareZero_of_span_gradedCentralizer {F L : Type*}
    [Field F] [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsMaximalClassGradedLieAlgebra F L ℒ] {y : L}
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    IsAdSquareZero F L y := by
  classical
  have h3 : Module.finrank F (ℒ 3) = 1 :=
    IsMaximalClassGradedLieAlgebra.finrank_eq_one ℒ (by decide : 1 < 3)
  obtain ⟨-, hy, -, x, -, hspan1, hxyy, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  have hcomp : ∀ n : ℕ, (∀ v ∈ ℒ n, ⁅v, y⁆ = 0) ∨
      ((∀ u ∈ ℒ (n - 1), ⁅u, y⁆ = 0) ∧ (∀ v ∈ ℒ n, ⁅⁅v, y⁆, y⁆ = 0)) := by
    intro n
    induction n with
    | zero =>
      refine Or.inl fun v hv ↦ ?_
      rw [IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), Submodule.mem_bot] at hv
      rw [hv, zero_lie]
    | succ m ih =>
      rcases ih with hm_zero | ⟨hm_prev, -⟩
      · by_cases hbot : bracketRightSubmodule F L y (ℒ (m + 1)) = ⊥
        · refine Or.inl fun v hv ↦ ?_
          have hmem : ⁅v, y⁆ ∈ bracketRightSubmodule F L y (ℒ (m + 1)) :=
            lie_mem_bracketRightSubmodule hv
          rwa [hbot, Submodule.mem_bot] at hmem
        · have hstep := IsMaximalClassGradedLieAlgebra.lie_succ_eq_zero_and_adSquareZero_comp
            (i := m + 1) hspan (by simpa using hm_zero) hbot
          exact Or.inr ⟨hm_zero, hstep.2⟩
      · by_cases hbot : bracketRightSubmodule F L y (ℒ m) = ⊥
        · have hm_zero : ∀ v ∈ ℒ m, ⁅v, y⁆ = 0 := fun v hv ↦ by
            have hmem : ⁅v, y⁆ ∈ bracketRightSubmodule F L y (ℒ m) :=
              lie_mem_bracketRightSubmodule hv
            rwa [hbot, Submodule.mem_bot] at hmem
          by_cases hbot_succ : bracketRightSubmodule F L y (ℒ (m + 1)) = ⊥
          · refine Or.inl fun v hv ↦ ?_
            have hmem : ⁅v, y⁆ ∈ bracketRightSubmodule F L y (ℒ (m + 1)) :=
              lie_mem_bracketRightSubmodule hv
            rwa [hbot_succ, Submodule.mem_bot] at hmem
          · have hstep := IsMaximalClassGradedLieAlgebra.lie_succ_eq_zero_and_adSquareZero_comp
              (i := m + 1) hspan (by simpa using hm_zero) hbot_succ
            exact Or.inr ⟨hm_zero, hstep.2⟩
        · exact Or.inl
            (IsMaximalClassGradedLieAlgebra.lie_succ_eq_zero_and_adSquareZero_comp
              (i := m) hspan hm_prev hbot).1
  rw [isAdSquareZero_iff_forall_lie_lie_right]
  intro z
  rw [← DirectSum.sum_support_decompose ℒ z, sum_lie, sum_lie]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rcases hcomp n with hn0 | ⟨-, hnsq⟩
  · rw [hn0 _ (DirectSum.decompose ℒ z n).2, zero_lie]
  · exact hnsq _ (DirectSum.decompose ℒ z n).2

/-- Over a field with $(2 : F) \ne 0$, any generator $y$ of $C_{L_1}(L_2)$ in an
infinite-dimensional graded Lie algebra of maximal class is a sandwich element. -/
theorem IsMaximalClassGradedLieAlgebra.isSandwich_of_two_ne_zero {F L : Type*}
    [Field F] [LieRing L] [LieAlgebra F L] {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]
    [IsMaximalClassGradedLieAlgebra F L ℒ] (h2 : (2 : F) ≠ 0) {y : L}
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    IsSandwich F L y := by
  have h3 : Module.finrank F (ℒ 3) = 1 :=
    IsMaximalClassGradedLieAlgebra.finrank_eq_one ℒ (by decide : 1 < 3)
  obtain ⟨hy0, -⟩ := IsThinCoveringLieAlgebra.mem_gradedCentralizer_of_span_eq ℒ h3 hspan
  exact (isSandwich_iff_ne_zero_and_isAdSquareZero h2 y).mpr
    ⟨hy0, IsMaximalClassGradedLieAlgebra.isAdSquareZero_of_span_gradedCentralizer hspan⟩

end MaximalClass

section SandwichTheory

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
  {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] [IsThinLieAlgebra F L ℒ]

/-- **Characteristic-two sandwich theorem**: in a thin Lie algebra over a field of characteristic
two with $\dim L_3 = 1$, a generator $y$ of $C_{L_1}(L_2)$ satisfies $(\mathrm{ad}\, y)^2 = 0$. -/
theorem IsThinLieAlgebra.isAdSquareZero_of_char_two {y : L} (h2 : (2 : F) = 0)
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    IsAdSquareZero F L y := by
  obtain ⟨-, -, -, x, -, hspan1, hxyy, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  have hchar : ∀ z : L, (2 : ℕ) • z = 0 := fun z ↦ by
    rw [← Nat.cast_smul_eq_nsmul F 2 z, Nat.cast_ofNat, h2, zero_smul]
  have hspan_top : LieSubalgebra.lieSpan F L (ℒ 1 : Set L) = ⊤ :=
    IsThinCoveringLieAlgebra.lieSpan_one
  refine isAdSquareZero_of_lieSpan_eq_top hchar hspan_top ?_
  intro w hw
  rw [SetLike.mem_coe, ← hspan1, Submodule.mem_span_pair] at hw
  obtain ⟨a, b, rfl⟩ := hw
  rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero, smul_lie, hxyy, smul_zero]

/-- Specialization of `IsThinLieAlgebra.isAdSquareZero_of_char_two` using `[CharP F 2]`. -/
theorem IsThinLieAlgebra.isAdSquareZero_of_charP_two [CharP F 2] {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    IsAdSquareZero F L y :=
  IsThinLieAlgebra.isAdSquareZero_of_char_two (CharP.cast_eq_zero F 2) h3 hspan

/-- Explicit bracket form of `IsThinLieAlgebra.isAdSquareZero_of_char_two`:
$\llbracket \llbracket z, y \rrbracket, y \rrbracket = 0$ for all $z \in L$. -/
theorem IsThinLieAlgebra.forall_lie_lie_eq_zero_of_char_two {y : L} (h2 : (2 : F) = 0)
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    ∀ z : L, ⁅⁅z, y⁆, y⁆ = 0 :=
  isAdSquareZero_iff_forall_lie_lie_right.mp
    (IsThinLieAlgebra.isAdSquareZero_of_char_two h2 h3 hspan)

/-- If $\dim L_3 = 1$, $y$ spans $C_{L_1}(L_2)$, $\llbracket L_i, y \rrbracket \ne 0$ for $i \ge 1$,
and $L_{i-1}$ contains a nonzero element centralized by $y$, then
$\llbracket \llbracket L_i, y \rrbracket, y \rrbracket = 0$ and $\dim L_i = \dim L_{i+2} = 1$. -/
theorem IsThinLieAlgebra.isAdSquareZero_comp_of_cent_prev {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {i : ℕ} (hLiy : bracketRightSubmodule F L y (ℒ i) ≠ ⊥)
    (hu : ∃ u ∈ ℒ (i - 1), u ≠ 0 ∧ ⁅u, y⁆ = 0) :
    (∀ w ∈ ℒ i, ⁅⁅w, y⁆, y⁆ = 0) ∧
      Module.finrank F (ℒ i) = 1 ∧ Module.finrank F (ℒ (i + 2)) = 1 := by
  obtain ⟨-, -, hy1, x, hx1, hspan1, hxyy, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  obtain ⟨u, hu_mem, hu0, huy⟩ := hu
  have hi2 : 2 ≤ i := by
    rcases i with _ | _ | k
    · rw [IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), bracketRightSubmodule_bot] at hLiy
      exact absurd rfl hLiy
    · rw [Nat.sub_self, IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), Submodule.mem_bot] at hu_mem
      exact absurd hu_mem hu0
    · omega
  have hi1 : (i - 1) + 1 = i := by omega
  obtain ⟨hspan_i, hux0, hdim_i⟩ :=
    span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ i - 1) hu_mem hu0 huy
  rw [hi1] at hspan_i hdim_i
  have hux_mem : ⁅u, x⁆ ∈ ℒ i := by
    rw [← hi1]
    exact SetLike.GradedBracket.bracket_mem hu_mem hx1
  have huxyy : ⁅⁅⁅u, x⁆, y⁆, y⁆ = 0 := by
    have hid := lie_lie_right_double_sub u x y
    rw [hxyy, lie_zero, huy, zero_lie, zero_lie, zero_lie, nsmul_zero, sub_zero, add_zero] at hid
    exact hid.symm
  have hsq : ∀ w ∈ ℒ i, ⁅⁅w, y⁆, y⁆ = 0 := by
    intro w hw
    rw [← hspan_i, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [smul_lie, smul_lie, huxyy, smul_zero]
  have huxy0 : ⁅⁅u, x⁆, y⁆ ≠ 0 := by
    intro h0
    apply hLiy
    rw [eq_bot_iff]
    intro v hv
    rw [mem_bracketRightSubmodule_iff] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rw [← hspan_i, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [smul_lie, h0, smul_zero]
    exact Submodule.zero_mem ⊥
  have huxy_mem : ⁅⁅u, x⁆, y⁆ ∈ ℒ (i + 1) :=
    SetLike.GradedBracket.bracket_mem hux_mem hy1
  have hdim_i2 : Module.finrank F (ℒ (i + 2)) = 1 :=
    (span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ i + 1) huxy_mem huxy0 huxyy).2.2
  exact ⟨hsq, hdim_i, hdim_i2⟩

/-- If $\dim L_3 = 1$, $y$ spans $C_{L_1}(L_2)$, $L_{i-1}$ contains a nonzero element centralized
by $y$, and $L_i$ contains none, then $L_{i+1}$ contains a nonzero element centralized by $y$. -/
theorem IsThinLieAlgebra.exists_mem_gradedCentralizer_succ {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {i : ℕ} (hprev : ∃ u ∈ ℒ (i - 1), u ≠ 0 ∧ ⁅u, y⁆ = 0)
    (hcurr : ∀ v ∈ ℒ i, v ≠ 0 → ⁅v, y⁆ ≠ 0) :
    ∃ w ∈ ℒ (i + 1), w ≠ 0 ∧ ⁅w, y⁆ = 0 := by
  have hi : 1 ≤ i := by
    obtain ⟨u, hu, hu0, -⟩ := hprev
    rcases i with _ | i
    · rw [Nat.zero_sub, IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), Submodule.mem_bot] at hu
      exact absurd hu hu0
    · omega
  obtain ⟨-, -, hy1, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  obtain ⟨v, hv, hv0⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ hi
  have hvy0 : ⁅v, y⁆ ≠ 0 := hcurr v hv hv0
  have hLiy : bracketRightSubmodule F L y (ℒ i) ≠ ⊥ := by
    intro hbot
    have hmem : ⁅v, y⁆ ∈ bracketRightSubmodule F L y (ℒ i) := lie_mem_bracketRightSubmodule hv
    rw [hbot, Submodule.mem_bot] at hmem
    exact hvy0 hmem
  have hsq := (IsThinLieAlgebra.isAdSquareZero_comp_of_cent_prev h3 hspan hLiy hprev).1
  exact ⟨⁅v, y⁆, SetLike.GradedBracket.bracket_mem hv hy1, hvy0, hsq v hv⟩

/-- When $\dim L_3 = 1$ and $y$ spans $C_{L_1}(L_2)$, at least one of any two consecutive
homogeneous components $L_i, L_{i+1}$ ($i \ge 1$) contains a nonzero element centralized by $y$. -/
theorem IsThinLieAlgebra.exists_mem_centralized_or_succ {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {i : ℕ} (hi : 1 ≤ i) :
    (∃ u ∈ ℒ i, u ≠ 0 ∧ ⁅u, y⁆ = 0) ∨ (∃ v ∈ ℒ (i + 1), v ≠ 0 ∧ ⁅v, y⁆ = 0) := by
  obtain ⟨hy0, -, hy1, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  induction i with
  | zero => exact absurd hi (by omega)
  | succ k ih =>
    rcases k with _ | k
    · exact Or.inl ⟨y, hy1, hy0, lie_self y⟩
    · have hk1 : 1 ≤ k + 1 := by omega
      rcases ih hk1 with hprev | hcurr
      · by_cases hcur : ∃ v ∈ ℒ (k + 2), v ≠ 0 ∧ ⁅v, y⁆ = 0
        · exact Or.inl hcur
        · push Not at hcur
          exact Or.inr
            (IsThinLieAlgebra.exists_mem_gradedCentralizer_succ h3 hspan hprev hcur)
      · exact Or.inl hcurr

/-- If $\dim L_3 = 1$, $y$ spans $C_{L_1}(L_2)$, and $L_j$ ($j > 1$) is a diamond, then
$\dim L_{j-1} = 1$, $\llbracket \llbracket L_{j-1}, y \rrbracket, y \rrbracket = 0$, and $L_j$
contains a nonzero element centralized by $y$. -/
theorem IsThinLieAlgebra.finrank_pred_eq_one_of_isDiamond {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {j : ℕ} (hj : 1 < j) (hd : IsDiamond F L ℒ j) :
    Module.finrank F (ℒ (j - 1)) = 1 ∧
      (∀ w ∈ ℒ (j - 1), ⁅⁅w, y⁆, y⁆ = 0) ∧
      (∃ z ∈ ℒ j, z ≠ 0 ∧ ⁅z, y⁆ = 0) := by
  obtain ⟨-, -, hy1, x, hx1, hspan1, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  have hj2 : j ≠ 2 := by
    intro hj2
    subst hj2
    have h2 : Module.finrank F (ℒ 2) = 1 := IsThinCoveringLieAlgebra.finrank_two_eq_one ℒ
    rw [isDiamond_iff] at hd
    omega
  have hj3 : 3 ≤ j := by omega
  have hno_prev : ∀ z ∈ ℒ (j - 1), z ≠ 0 → ⁅z, y⁆ ≠ 0 := by
    intro z hz hz0 hzy
    have hdim_j : Module.finrank F (ℒ j) = 1 := by
      have hsub : (j - 1) + 1 = j := by omega
      rw [← hsub]
      exact (span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ j - 1) hz hz0 hzy).2.2
    rw [isDiamond_iff] at hd
    omega
  have hprev2 : ∃ u ∈ ℒ (j - 2), u ≠ 0 ∧ ⁅u, y⁆ = 0 := by
    rcases IsThinLieAlgebra.exists_mem_centralized_or_succ h3 hspan (by omega : 1 ≤ j - 2) with
      hu | hv
    · exact hu
    · have hsub : (j - 2) + 1 = j - 1 := by omega
      rw [hsub] at hv
      obtain ⟨z, hz, hz0, hzy⟩ := hv
      exact absurd hzy (hno_prev z hz hz0)
  obtain ⟨v, hv, hv0⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ (by omega : 1 ≤ j - 1)
  have hvy0 : ⁅v, y⁆ ≠ 0 := hno_prev v hv hv0
  have hLiy : bracketRightSubmodule F L y (ℒ (j - 1)) ≠ ⊥ := by
    intro hbot
    have hmem : ⁅v, y⁆ ∈ bracketRightSubmodule F L y (ℒ (j - 1)) :=
      lie_mem_bracketRightSubmodule hv
    rw [hbot, Submodule.mem_bot] at hmem
    exact hvy0 hmem
  have hprev2' : ∃ u ∈ ℒ ((j - 1) - 1), u ≠ 0 ∧ ⁅u, y⁆ = 0 := by
    simpa [Nat.sub_sub] using hprev2
  obtain ⟨hsq, hdim_prev, -⟩ := IsThinLieAlgebra.isAdSquareZero_comp_of_cent_prev
    h3 hspan hLiy hprev2'
  have hvy_mem : ⁅v, y⁆ ∈ ℒ j := by
    have hsub : (j - 1) + 1 = j := by omega
    rw [← hsub]
    exact SetLike.GradedBracket.bracket_mem hv hy1
  exact ⟨hdim_prev, hsq, ⟨⁅v, y⁆, hvy_mem, hvy0, hsq v hv⟩⟩

/-- If $\dim L_3 = 1$, no two consecutive homogeneous components $L_j, L_{j+1}$ can both be
diamonds. -/
theorem IsThinLieAlgebra.not_isDiamond_succ_of_finrank_three_eq_one
    (h3 : Module.finrank F (ℒ 3) = 1) {j : ℕ} (hd : IsDiamond F L ℒ j) :
    ¬ IsDiamond F L ℒ (j + 1) := by
  intro hd_succ
  have hj : 1 ≤ j := by
    rcases j with _ | j
    · rw [isDiamond_iff, IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), finrank_bot] at hd
      omega
    · omega
  rcases Nat.eq_or_lt_of_le hj with rfl | hj1
  · have h2 : Module.finrank F (ℒ 2) = 1 := IsThinCoveringLieAlgebra.finrank_two_eq_one ℒ
    rw [isDiamond_iff, show (1 + 1 : ℕ) = 2 by rfl] at hd_succ
    omega
  · obtain ⟨y, -, -, hspan⟩ := IsThinCoveringLieAlgebra.exists_span_gradedCentralizer_one_two ℒ h3
    have hdim_j : Module.finrank F (ℒ j) = 1 := by
      have hsub : (j + 1) - 1 = j := by omega
      rw [← hsub]
      exact (IsThinLieAlgebra.finrank_pred_eq_one_of_isDiamond h3 hspan (by omega : 1 < j + 1)
        hd_succ).1
    rw [isDiamond_iff] at hd
    omega

/-- In a thin Lie algebra with $\dim L_3 = 1$, the distance $j' - j$ between any two diamonds
$L_j, L_{j'}$ with $j < j'$ is at least $2$. -/
theorem IsThinLieAlgebra.two_le_sub_of_isDiamond (h3 : Module.finrank F (ℒ 3) = 1)
    {j j' : ℕ} (hlt : j < j') (hd : IsDiamond F L ℒ j) (hd' : IsDiamond F L ℒ j') :
    2 ≤ j' - j := by
  by_contra hlt2
  have heq : j' = j + 1 := by omega
  subst heq
  exact IsThinLieAlgebra.not_isDiamond_succ_of_finrank_three_eq_one h3 hd hd'

/-- Any degree $j$ with $\llbracket \llbracket L_j, y \rrbracket, y \rrbracket \ne 0$ (when
$\dim L_3 = 1$ and $y$ spans $C_{L_1}(L_2)$) satisfies $2 < j$. -/
theorem IsThinLieAlgebra.two_lt_of_not_isAdSquareZero_comp {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {j : ℕ} (hj : ∃ w ∈ ℒ j, ⁅⁅w, y⁆, y⁆ ≠ 0) :
    2 < j := by
  obtain ⟨-, hy, -, x, -, hspan1, hxyy, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  obtain ⟨w, hw, hwy⟩ := hj
  by_contra hle
  have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj_cases with rfl | rfl | rfl
  · rw [IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), Submodule.mem_bot] at hw
    rw [hw, zero_lie, zero_lie] at hwy
    exact hwy rfl
  · rw [← hspan1, Submodule.mem_span_pair] at hw
    obtain ⟨a, b, rfl⟩ := hw
    rw [add_lie, smul_lie, smul_lie, lie_self, smul_zero, add_zero, smul_lie, hxyy, smul_zero]
      at hwy
    exact hwy rfl
  · have h0 : ⁅y, w⁆ = 0 := (mem_gradedCentralizer_iff.mp hy).2 w hw
    have hwy0 : ⁅w, y⁆ = 0 := by rw [← lie_skew, h0, neg_zero]
    rw [hwy0, zero_lie] at hwy
    exact hwy rfl

/-- If $\dim L_3 = 1$, $y$ spans $C_{L_1}(L_2)$, and
$\llbracket \llbracket L_j, y \rrbracket, y \rrbracket \ne 0$, then $L_j$ is a diamond. -/
theorem IsThinLieAlgebra.isDiamond_of_not_isAdSquareZero_comp {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {j : ℕ} (hj : ∃ w ∈ ℒ j, ⁅⁅w, y⁆, y⁆ ≠ 0) :
    IsDiamond F L ℒ j := by
  have hj2 : 2 < j := IsThinLieAlgebra.two_lt_of_not_isAdSquareZero_comp h3 hspan hj
  obtain ⟨w, hw, hwy⟩ := hj
  have hwy0 : ⁅w, y⁆ ≠ 0 := fun h ↦ hwy (by rw [h, zero_lie])
  have hLjy : bracketRightSubmodule F L y (ℒ j) ≠ ⊥ := by
    intro hbot
    have hmem : ⁅w, y⁆ ∈ bracketRightSubmodule F L y (ℒ j) := lie_mem_bracketRightSubmodule hw
    rw [hbot, Submodule.mem_bot] at hmem
    exact hwy0 hmem
  have hno_prev : ∀ u ∈ ℒ (j - 1), u ≠ 0 → ⁅u, y⁆ ≠ 0 := by
    intro u hu hu0 huy
    have hsq := (IsThinLieAlgebra.isAdSquareZero_comp_of_cent_prev h3 hspan
      hLjy ⟨u, hu, hu0, huy⟩).1
    exact hwy (hsq w hw)
  have hj_cent : ∃ z ∈ ℒ j, z ≠ 0 ∧ ⁅z, y⁆ = 0 := by
    rcases IsThinLieAlgebra.exists_mem_centralized_or_succ h3 hspan (by omega : 1 ≤ j - 1) with
      hprev | hsucc
    · obtain ⟨u, hu, hu0, huy⟩ := hprev
      exact absurd huy (hno_prev u hu hu0)
    · have hsub : (j - 1) + 1 = j := by omega
      rwa [hsub] at hsucc
  obtain ⟨z, hz, hz0, hzy⟩ := hj_cent
  rw [isDiamond_iff]
  have : FiniteDimensional F (ℒ j) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ j
  rcases IsThinCoveringLieAlgebra.finrank_eq_one_or_two ℒ (by omega : 1 ≤ j) with h1 | h2
  · have hspan_z : Submodule.span F {z} = ℒ j :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz))
        (by rw [finrank_span_singleton hz0, h1])
    rw [← hspan_z, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [smul_lie, hzy, smul_zero] at hwy0
    exact absurd rfl hwy0
  · exact h2

/-- If $\dim L_3 = 1$, $y$ spans $C_{L_1}(L_2)$, and both $L_j$ and $L_{j+2}$ are diamonds, then
$\llbracket \llbracket L_j, y \rrbracket, y \rrbracket \ne 0$. -/
theorem IsThinLieAlgebra.exists_lie_lie_ne_zero_of_isDiamond_add_two {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {j : ℕ} (hd1 : IsDiamond F L ℒ j) (hd2 : IsDiamond F L ℒ (j + 2)) :
    ∃ w ∈ ℒ j, ⁅⁅w, y⁆, y⁆ ≠ 0 := by
  obtain ⟨-, -, hy1, x, hx1, hspan1, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [isDiamond_iff, IsPosGradedLieAlgebra.zero_eq_bot (ℒ := ℒ), finrank_bot] at hd1
    omega
  have hj1 : j ≠ 1 := by
    rintro rfl
    rw [isDiamond_iff, show (1 + 2 : ℕ) = 3 by rfl] at hd2
    omega
  obtain ⟨w, hw, hwy⟩ :=
    exists_lie_ne_zero_of_finrank_eq_two hx1 hspan1 (by omega : 1 ≤ j) (isDiamond_iff.mp hd1)
  refine ⟨w, hw, fun hwyy ↦ ?_⟩
  have hwy_mem : ⁅w, y⁆ ∈ ℒ (j + 1) := SetLike.GradedBracket.bracket_mem hw hy1
  have hdim_j2 : Module.finrank F (ℒ (j + 2)) = 1 :=
    (span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ j + 1) hwy_mem hwy hwyy).2.2
  rw [isDiamond_iff] at hd2
  omega

/-- If $\dim L_3 = 1$, $y$ spans $C_{L_1}(L_2)$, and $L$ has two diamonds at distance two, then
$(\mathrm{ad}\, y)^2 \ne 0$. -/
theorem IsThinLieAlgebra.not_isAdSquareZero_of_isDiamond_add_two {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {j : ℕ} (hd1 : IsDiamond F L ℒ j) (hd2 : IsDiamond F L ℒ (j + 2)) :
    ¬ IsAdSquareZero F L y := by
  intro had
  obtain ⟨w, -, hne⟩ :=
    IsThinLieAlgebra.exists_lie_lie_ne_zero_of_isDiamond_add_two h3 hspan hd1 hd2
  exact hne (isAdSquareZero_iff_forall_lie_lie_right.mp had w)

end SandwichTheory

section GradedLeast

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]

/-- If $(\mathrm{ad}\, y)^2 \ne 0$, then there exists a least degree $j$ such that
$\llbracket \llbracket L_j, y \rrbracket, y \rrbracket \ne 0$. -/
theorem IsThinLieAlgebra.exists_isLeast_not_isAdSquareZero_comp (ℒ : ℕ → Submodule F L)
    [GradedLieAlgebra ℒ] {y : L} (hy : ¬ IsAdSquareZero F L y) :
    ∃ j : ℕ, IsLeast {j : ℕ | ∃ w ∈ ℒ j, ⁅⁅w, y⁆, y⁆ ≠ 0} j := by
  classical
  have hex : ∃ j : ℕ, ∃ w ∈ ℒ j, ⁅⁅w, y⁆, y⁆ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hy
    rw [isAdSquareZero_iff_forall_lie_lie_right]
    intro z
    rw [← DirectSum.sum_support_decompose ℒ z, sum_lie, sum_lie]
    exact Finset.sum_eq_zero fun i _ ↦ hnone i (DirectSum.decompose ℒ z i : L)
      (DirectSum.decompose ℒ z i).2
  exact ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ Nat.find_min' hex hm⟩

end GradedLeast

section SandwichTheory

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
  {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ] [IsThinLieAlgebra F L ℒ]

/-- If $\dim L_3 = 1$, $y$ spans $C_{L_1}(L_2)$, and $j$ is minimal such that
$\llbracket \llbracket L_j, y \rrbracket, y \rrbracket \ne 0$, then $j > 3$, and $L_{j-2}$ and
$L_{j-3}$ are one-dimensional and centralized by $y$. -/
theorem IsThinLieAlgebra.finrank_pred_two_three_of_minimal {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    {j : ℕ} (hmin : IsLeast {j : ℕ | ∃ w ∈ ℒ j, ⁅⁅w, y⁆, y⁆ ≠ 0} j) :
    3 < j ∧ Module.finrank F (ℒ (j - 2)) = 1 ∧ (∀ w ∈ ℒ (j - 2), ⁅w, y⁆ = 0) ∧
      Module.finrank F (ℒ (j - 3)) = 1 ∧ (∀ w ∈ ℒ (j - 3), ⁅w, y⁆ = 0) := by
  obtain ⟨-, -, hy1, x, hx1, hspan1, hxyy, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  have hj2 : 2 < j := IsThinLieAlgebra.two_lt_of_not_isAdSquareZero_comp h3 hspan hmin.1
  have hdj : IsDiamond F L ℒ j :=
    IsThinLieAlgebra.isDiamond_of_not_isAdSquareZero_comp h3 hspan hmin.1
  have hj3 : 3 < j := by
    by_contra hle
    have hj_eq : j = 3 := by omega
    subst hj_eq
    rw [isDiamond_iff] at hdj
    omega
  have hnot2 : (2 : F) ≠ 0 := by
    intro h2
    obtain ⟨w, -, hne⟩ := hmin.1
    exact hne (IsThinLieAlgebra.forall_lie_lie_eq_zero_of_char_two h2 h3 hspan w)
  have hno_prev : ∀ z ∈ ℒ (j - 1), z ≠ 0 → ⁅z, y⁆ ≠ 0 := by
    intro z hz hz0 hzy
    have hdim_j : Module.finrank F (ℒ j) = 1 := by
      have hsub : (j - 1) + 1 = j := by omega
      rw [← hsub]
      exact (span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ j - 1) hz hz0 hzy).2.2
    rw [isDiamond_iff] at hdj
    omega
  have hcent3 : ∀ t ∈ ℒ (j - 3), ⁅t, y⁆ = 0 := by
    intro t ht
    have htty : ⁅⁅t, y⁆, y⁆ = 0 := by
      by_contra hne
      have hle : j ≤ j - 3 := hmin.2 ⟨t, ht, hne⟩
      omega
    have htx_mem : ⁅t, x⁆ ∈ ℒ (j - 2) := by
      have hsub : (j - 3) + 1 = j - 2 := by omega
      rw [← hsub]
      exact SetLike.GradedBracket.bracket_mem ht hx1
    have htxyy : ⁅⁅⁅t, x⁆, y⁆, y⁆ = 0 := by
      by_contra hne
      have hle : j ≤ j - 2 := hmin.2 ⟨⁅t, x⁆, htx_mem, hne⟩
      omega
    have h2tyxy : (2 : ℕ) • ⁅⁅⁅t, y⁆, x⁆, y⁆ = 0 := by
      have hid := lie_lie_right_double_sub t x y
      rw [hxyy, lie_zero, htxyy, htty, zero_lie, zero_sub, add_zero] at hid
      exact neg_eq_zero.mp hid.symm
    have htyxy : ⁅⁅⁅t, y⁆, x⁆, y⁆ = 0 := by
      rw [← Nat.cast_smul_eq_nsmul F 2, Nat.cast_ofNat] at h2tyxy
      exact (smul_eq_zero.mp h2tyxy).resolve_left hnot2
    have htyx_mem : ⁅⁅t, y⁆, x⁆ ∈ ℒ (j - 1) := by
      have hsub : (j - 3) + 1 + 1 = j - 1 := by omega
      rw [← hsub]
      exact SetLike.GradedBracket.bracket_mem (SetLike.GradedBracket.bracket_mem ht hy1) hx1
    have htyx : ⁅⁅t, y⁆, x⁆ = 0 := by
      by_contra hne
      exact hno_prev _ htyx_mem hne htyxy
    have hty_mem : ⁅t, y⁆ ∈ ℒ (j - 2) := by
      have hsub : (j - 3) + 1 = j - 2 := by omega
      rw [← hsub]
      exact SetLike.GradedBracket.bracket_mem ht hy1
    exact eq_zero_of_lie_basis_eq_zero hspan1 (by omega : 1 ≤ j - 2) hty_mem htyx htty
  have hdim3 : Module.finrank F (ℒ (j - 3)) = 1 := by
    rcases IsThinCoveringLieAlgebra.finrank_eq_one_or_two ℒ (by omega : 1 ≤ j - 3) with h1 | h2
    · exact h1
    · obtain ⟨w, hw, hwy⟩ :=
        exists_lie_ne_zero_of_finrank_eq_two hx1 hspan1 (by omega : 1 ≤ j - 3) h2
      exact absurd (hcent3 w hw) hwy
  obtain ⟨t₀, ht₀, ht₀_ne⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ (by omega : 1 ≤ j - 3)
  have hdim2 : Module.finrank F (ℒ (j - 2)) = 1 := by
    have hsub : (j - 3) + 1 = j - 2 := by omega
    rw [← hsub]
    exact (span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ j - 3) ht₀ ht₀_ne
      (hcent3 t₀ ht₀)).2.2
  have hcent2_ex : ∃ z ∈ ℒ (j - 2), z ≠ 0 ∧ ⁅z, y⁆ = 0 := by
    rcases IsThinLieAlgebra.exists_mem_centralized_or_succ h3 hspan (by omega : 1 ≤ j - 2) with
      hz | hw
    · exact hz
    · have hsub : (j - 2) + 1 = j - 1 := by omega
      rw [hsub] at hw
      obtain ⟨z, hz, hz0, hzy⟩ := hw
      exact absurd hzy (hno_prev z hz hz0)
  have hcent2 : ∀ w ∈ ℒ (j - 2), ⁅w, y⁆ = 0 := by
    have : FiniteDimensional F (ℒ (j - 2)) :=
      IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ (j - 2)
    obtain ⟨z, hz, hz0, hzy⟩ := hcent2_ex
    have hspan_z : Submodule.span F {z} = ℒ (j - 2) :=
      Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz))
        (by rw [finrank_span_singleton hz0, hdim2])
    intro w hw
    rw [← hspan_z, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    rw [smul_lie, hzy, smul_zero]
  exact ⟨hj3, hdim2, hcent2, hdim3, hcent3⟩

/-- **Characteristic-$\ne 2$ sandwich theorem**: in a thin Lie algebra over a field with
$(2 : F) \ne 0$ and $\dim L_3 = \dim L_5 = 1$, a generator $y$ of $C_{L_1}(L_2)$ satisfies
$(\mathrm{ad}\, y)^2 = 0$. -/
theorem IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero {y : L} (h2 : (2 : F) ≠ 0)
    (h3 : Module.finrank F (ℒ 3) = 1) (h5 : Module.finrank F (ℒ 5) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    IsAdSquareZero F L y := by
  obtain ⟨-, -, hy1, x, hx1, hspan1, hxyy, -⟩ := mem_one_and_lie_basis_of_span h3 hspan
  have hyx_mem2 : ⁅y, x⁆ ∈ ℒ 2 := SetLike.GradedBracket.bracket_mem hy1 hx1
  have hyxy : ⁅⁅y, x⁆, y⁆ = 0 := by
    rw [← lie_skew y x, neg_lie, hxyy, neg_zero]
  have hyxx_mem3 : iteratedComm y x 2 ∈ ℒ 3 := by
    rw [iteratedComm_two]
    exact SetLike.GradedBracket.bracket_mem hyx_mem2 hx1
  have hyxxy : ⁅iteratedComm y x 2, y⁆ = 0 := by
    have h0 : ⁅⁅y, x⁆, ⁅y, x⁆⁆ = 0 := lie_self ⁅y, x⁆
    have hleib : ⁅⁅y, x⁆, ⁅y, x⁆⁆ = ⁅⁅⁅y, x⁆, y⁆, x⁆ + ⁅y, ⁅⁅y, x⁆, x⁆⁆ :=
      leibniz_lie ⁅y, x⁆ y x
    rw [h0, hyxy, zero_lie, zero_add] at hleib
    rw [iteratedComm_two, ← lie_skew ⁅⁅y, x⁆, x⁆ y, ← hleib, neg_zero]
  have hyxxx_mem4 : iteratedComm y x 3 ∈ ℒ 4 := by
    rw [iteratedComm_succ]
    exact SetLike.GradedBracket.bracket_mem hyxx_mem3 hx1
  have hyxxxy : ⁅iteratedComm y x 3, y⁆ = 0 := by
    by_contra hyxxxy0
    have hyxxxy_mem5 : ⁅iteratedComm y x 3, y⁆ ∈ ℒ 5 :=
      SetLike.GradedBracket.bracket_mem hyxxx_mem4 hy1
    have : FiniteDimensional F (ℒ 5) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 5
    have hspan5 : Submodule.span F {⁅iteratedComm y x 3, y⁆} = ℒ 5 :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hyxxxy_mem5))
        (by rw [finrank_span_singleton hyxxxy0, h5])
    have hyxxxyy : ⁅⁅iteratedComm y x 3, y⁆, y⁆ = 0 := by
      have hid := lie_lie_right_double_sub (iteratedComm y x 2) x y
      rw [hxyy, lie_zero, hyxxy, zero_lie, zero_lie, nsmul_zero, sub_zero, zero_lie, add_zero]
        at hid
      rw [iteratedComm_succ]
      exact hid.symm
    have h5_cent : ∀ w ∈ ℒ 5, ⁅w, y⁆ = 0 := by
      intro w hw
      rw [← hspan5, Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [smul_lie, hyxxxyy, smul_zero]
    have hyxxxx_mem5 : iteratedComm y x 4 ∈ ℒ 5 := by
      rw [iteratedComm_succ]
      exact SetLike.GradedBracket.bracket_mem hyxxx_mem4 hx1
    have hL : ⁅y, iteratedComm y x 4⁆ = 0 := by
      rw [← lie_skew, h5_cent _ hyxxxx_mem5, neg_zero]
    have hid := lie_iteratedComm_four y y x
    simp only [hL, lie_self, iteratedComm_zero_left, hyxy, hyxxy, h5_cent _ hyxxxx_mem5,
      nsmul_zero, sub_zero, add_zero, zero_sub] at hid
    have h4eq : (4 : ℕ) • ⁅⁅iteratedComm y x 3, y⁆, x⁆ = 0 := neg_eq_zero.mp hid.symm
    rw [← Nat.cast_smul_eq_nsmul F 4, Nat.cast_ofNat] at h4eq
    have h4ne : (4 : F) ≠ 0 := by
      rw [show (4 : F) = 2 * 2 by ring]
      exact mul_ne_zero h2 h2
    have hyxxxyx0 : ⁅⁅iteratedComm y x 3, y⁆, x⁆ = 0 := (smul_eq_zero.mp h4eq).resolve_left h4ne
    have hne : ⁅⁅iteratedComm y x 3, y⁆, x⁆ ≠ 0 :=
      (span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by decide : 1 ≤ 5) hyxxxy_mem5 hyxxxy0
        hyxxxyy).2.1
    exact hne hyxxxyx0
  by_contra hnot
  obtain ⟨j, hmin⟩ := IsThinLieAlgebra.exists_isLeast_not_isAdSquareZero_comp ℒ hnot
  obtain ⟨hj3, -, hcent2, -, hcent3⟩ :=
    IsThinLieAlgebra.finrank_pred_two_three_of_minimal h3 hspan hmin
  have hdj : IsDiamond F L ℒ j :=
    IsThinLieAlgebra.isDiamond_of_not_isAdSquareZero_comp h3 hspan hmin.1
  have hvyy_all := (IsThinLieAlgebra.finrank_pred_eq_one_of_isDiamond h3 hspan
    (by omega : 1 < j) hdj).2.1
  obtain ⟨t, ht, ht0⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ (by omega : 1 ≤ j - 3)
  have hty : ⁅t, y⁆ = 0 := hcent3 t ht
  have htx_mem : ⁅t, x⁆ ∈ ℒ (j - 2) := by
    have hsub : (j - 3) + 1 = j - 2 := by omega
    rw [← hsub]
    exact SetLike.GradedBracket.bracket_mem ht hx1
  have htxy : ⁅⁅t, x⁆, y⁆ = 0 := hcent2 ⁅t, x⁆ htx_mem
  let v : L := iteratedComm t x 2
  have hv_mem : v ∈ ℒ (j - 1) := by
    have hsub : (j - 2) + 1 = j - 1 := by omega
    rw [← hsub]
    exact SetLike.GradedBracket.bracket_mem htx_mem hx1
  have hv0 : v ≠ 0 := by
    have htx0 : ⁅t, x⁆ ≠ 0 :=
      (span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ j - 3) ht ht0 hty).2.1
    exact (span_lie_eq_succ_of_lie_eq_zero hx1 hspan1 (by omega : 1 ≤ j - 2) htx_mem htx0 htxy).2.1
  have hvyy : ⁅⁅v, y⁆, y⁆ = 0 := hvyy_all v hv_mem
  have heq2 : ⁅⁅⁅v, x⁆, y⁆, y⁆ = (2 : ℕ) • ⁅⁅⁅v, y⁆, x⁆, y⁆ := by
    have hid := lie_lie_right_double_sub v x y
    rw [hxyy, lie_zero, hvyy, zero_lie, add_zero] at hid
    exact eq_of_sub_eq_zero hid.symm
  have heq3 : ⁅⁅⁅v, x⁆, y⁆, y⁆ = (3 : ℕ) • ⁅⁅⁅v, y⁆, x⁆, y⁆ := by
    have h0 : ⁅t, ⁅iteratedComm y x 3, y⁆⁆ = 0 := by rw [hyxxxy, lie_zero]
    have hleib : ⁅t, ⁅iteratedComm y x 3, y⁆⁆ =
        ⁅⁅t, iteratedComm y x 3⁆, y⁆ + ⁅iteratedComm y x 3, ⁅t, y⁆⁆ :=
      leibniz_lie t (iteratedComm y x 3) y
    rw [h0, hty, lie_zero, add_zero] at hleib
    have hid := lie_iteratedComm_three t y x
    simp only [hty, iteratedComm_zero_left, htxy, nsmul_zero, sub_zero, zero_add] at hid
    change ⁅t, iteratedComm y x 3⁆ = (3 : ℕ) • ⁅⁅v, y⁆, x⁆ - ⁅⁅v, x⁆, y⁆ at hid
    have hcomm : ⁅(3 : ℕ) • ⁅⁅v, y⁆, x⁆ - ⁅⁅v, x⁆, y⁆, y⁆ = 0 := by
      rw [← hid, ← hleib]
    rw [sub_lie, nsmul_lie] at hcomm
    exact (eq_of_sub_eq_zero hcomm).symm
  have hvyxy : ⁅⁅⁅v, y⁆, x⁆, y⁆ = 0 := by
    calc
      ⁅⁅⁅v, y⁆, x⁆, y⁆ = (3 : ℕ) • ⁅⁅⁅v, y⁆, x⁆, y⁆ - (2 : ℕ) • ⁅⁅⁅v, y⁆, x⁆, y⁆ := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, add_nsmul, one_nsmul, add_sub_cancel_left]
      _ = 0 := by rw [← heq3, ← heq2, sub_self]
  have hvxyy : ⁅⁅⁅v, x⁆, y⁆, y⁆ = 0 := by rw [heq2, hvyxy, nsmul_zero]
  have hvyyy : ⁅⁅⁅v, y⁆, y⁆, y⁆ = 0 := by rw [hvyy, zero_lie]
  have hcov : bracketRightSubmodule F L v (ℒ 1) = ℒ j := by
    have hsub : (j - 1) + 1 = j := by omega
    rw [← hsub]
    exact HasCoveringProperty.covering (j - 1) (by omega : 1 ≤ j - 1) v hv_mem hv0
  have hj_zero : ∀ w ∈ ℒ j, ⁅⁅w, y⁆, y⁆ = 0 := by
    intro w hw
    rw [← hcov, mem_bracketRightSubmodule_left_iff] at hw
    obtain ⟨u, hu1, rfl⟩ := hw
    rw [← hspan1, Submodule.mem_span_pair] at hu1
    obtain ⟨a, b, rfl⟩ := hu1
    rw [lie_add, lie_smul, lie_smul, add_lie, smul_lie, smul_lie, add_lie, smul_lie, smul_lie,
      hvxyy, hvyyy, smul_zero, smul_zero, add_zero]
  obtain ⟨w, hw, hne⟩ := hmin.1
  exact hne (hj_zero w hw)

/-- Under the hypotheses of `IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero`, the generator $y$
of $C_{L_1}(L_2)$ is a sandwich element of $L$. -/
theorem IsThinLieAlgebra.isSandwich_of_two_ne_zero {y : L} (h2 : (2 : F) ≠ 0)
    (h3 : Module.finrank F (ℒ 3) = 1) (h5 : Module.finrank F (ℒ 5) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    IsSandwich F L y := by
  obtain ⟨hy0, -⟩ := IsThinCoveringLieAlgebra.mem_gradedCentralizer_of_span_eq ℒ h3 hspan
  exact (isSandwich_iff_ne_zero_and_isAdSquareZero h2 y).mpr
    ⟨hy0, IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero h2 h3 h5 hspan⟩

private lemma two_ne_zero_of_odd_ringChar (hchar : Odd (ringChar F)) : (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by simpa using h2)
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd Nat.zero_lt_two hdvd
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · have hcases : ringChar F = 0 ∨ ringChar F = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0, zero_dvd_iff] at hdvd
      exact absurd hdvd (by decide)
    · exact absurd h1 CharP.ringChar_ne_one
  · obtain ⟨k, hk⟩ := hchar
    omega

/-- Specialization of `IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero` to fields of odd
characteristic `Odd (ringChar F)`. -/
theorem IsThinLieAlgebra.isAdSquareZero_of_odd_ringChar (hchar : Odd (ringChar F)) {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1) (h5 : Module.finrank F (ℒ 5) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    IsAdSquareZero F L y :=
  IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero (two_ne_zero_of_odd_ringChar hchar) h3 h5 hspan

/-- Specialization of `IsThinLieAlgebra.isSandwich_of_two_ne_zero` to fields of odd
characteristic `Odd (ringChar F)`. -/
theorem IsThinLieAlgebra.isSandwich_of_odd_ringChar (hchar : Odd (ringChar F)) {y : L}
    (h3 : Module.finrank F (ℒ 3) = 1) (h5 : Module.finrank F (ℒ 5) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2) :
    IsSandwich F L y :=
  IsThinLieAlgebra.isSandwich_of_two_ne_zero (two_ne_zero_of_odd_ringChar hchar) h3 h5 hspan

/-- **Main theorem (square-zero adjoint version)**: if a thin Lie algebra $L$ has second diamond
$L_k$ with $k > 5$, then there exists a nonzero $y \in L_1$ with $(\mathrm{ad}\, y)^2 = 0$. -/
theorem IsThinLieAlgebra.exists_isAdSquareZero_of_secondDiamond_gt_five {k : ℕ}
    (hk : IsSecondDiamond F L ℒ k) (hk5 : 5 < k) :
    ∃ y ∈ ℒ 1, y ≠ 0 ∧ IsAdSquareZero F L y := by
  have h3 : Module.finrank F (ℒ 3) = 1 :=
    IsSecondDiamond.finrank_eq_one hk (by decide : 1 < 3) (by omega : 3 < k)
  have h5 : Module.finrank F (ℒ 5) = 1 :=
    IsSecondDiamond.finrank_eq_one hk (by decide : 1 < 5) (by omega : 5 < k)
  obtain ⟨y, hy, hy0, hspan⟩ := IsThinCoveringLieAlgebra.exists_span_gradedCentralizer_one_two ℒ h3
  have hy1 : y ∈ ℒ 1 := gradedCentralizer_le F L ℒ 1 2 hy
  by_cases h2 : (2 : F) = 0
  · exact ⟨y, hy1, hy0, IsThinLieAlgebra.isAdSquareZero_of_char_two h2 h3 hspan⟩
  · exact ⟨y, hy1, hy0, IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero h2 h3 h5 hspan⟩

/-- **Main theorem**: if a thin Lie algebra $L$ has second diamond $L_k$ with $k > 5$, then there
exists a nonzero element $y \in L_1$ such that
$\llbracket \llbracket L, y \rrbracket, y \rrbracket = 0$. -/
theorem IsThinLieAlgebra.exists_sandwich_of_secondDiamond_gt_five {k : ℕ}
    (hk : IsSecondDiamond F L ℒ k) (hk5 : 5 < k) :
    ∃ y ∈ ℒ 1, y ≠ 0 ∧ ∀ z : L, ⁅⁅z, y⁆, y⁆ = 0 := by
  obtain ⟨y, hy1, hy0, had⟩ :=
    IsThinLieAlgebra.exists_isAdSquareZero_of_secondDiamond_gt_five hk hk5
  exact ⟨y, hy1, hy0, isAdSquareZero_iff_forall_lie_lie_right.mp had⟩

/-- Over a field with $(2 : F) \ne 0$, if a thin Lie algebra $L$ has second diamond $L_k$ with
$k > 5$, then $L_1$ contains a sandwich element of $L$. -/
theorem IsThinLieAlgebra.exists_isSandwich_of_secondDiamond_gt_five (h2 : (2 : F) ≠ 0) {k : ℕ}
    (hk : IsSecondDiamond F L ℒ k) (hk5 : 5 < k) :
    ∃ y ∈ ℒ 1, IsSandwich F L y := by
  obtain ⟨y, hy1, hy0, had⟩ :=
    IsThinLieAlgebra.exists_isAdSquareZero_of_secondDiamond_gt_five hk hk5
  exact ⟨y, hy1, (isSandwich_iff_ne_zero_and_isAdSquareZero h2 y).mpr ⟨hy0, had⟩⟩

end SandwichTheory

end Papers.arxiv_2102_12662
