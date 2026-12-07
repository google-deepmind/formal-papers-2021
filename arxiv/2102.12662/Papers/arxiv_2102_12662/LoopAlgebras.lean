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

public import PaperLib.Algebra.Lie.Sandwich.Classical
public import PaperLib.Algebra.Lie.Sandwich.CyclicLoop
public import Papers.arxiv_2102_12662.SandwichTheory

/-!
# Thin Cyclic Loop Algebras, Classical Non-Realizability, and Diamond Remarks

Formalization of Section 3 and the structural diamond remarks (Remarks 8, 9, and 12) from Sandro
Mattarei, *A sandwich in thin Lie algebras* (`arXiv:2102.12662v2` / `arXiv:2102.12662`,
`Sandwiches.tex`).

## Main declarations

- **Diamond exclusion and distance-two obstructions**:
  `IsThinCoveringLieAlgebra.finrank_eq_one_and_succ_of_lie_cent_eq_zero`,
  `IsThinCoveringLieAlgebra.not_isDiamond_and_succ_of_lie_cent_eq_zero`,
  `IsThinCoveringLieAlgebra.not_isDiamond_seven_eight_of_lie_seven_eq_zero`,
  `IsThinLieAlgebra.nine_le_of_isDiamond_gt_five_of_lie_seven_eq_zero`,
  `IsThinLieAlgebra.exists_lie_lie_ne_zero_of_diamonds_mod_six`,
  `IsThinLieAlgebra.not_isAdSquareZero_of_diamonds_mod_six`, and
  `IsThinLieAlgebra.exists_lie_lie_ne_zero_five_and_seven`.
- **Sandwich descent in thin cyclic loop algebras**:
  `CyclicLoop.exists_isAdSquareZero_of_finrank_three_eq_one_char_two`,
  `CyclicLoop.exists_isAdSquareZero_of_finrank_three_five_eq_one`,
  `CyclicLoop.exists_isSandwich_of_finrank_three_five_eq_one`,
  `CyclicLoop.exists_isAdSquareZero_of_secondDiamond_gt_five`, and
  `CyclicLoop.exists_isSandwich_of_secondDiamond_gt_five`.
- **Classical non-realizability for second diamond `> 5` and degree-`1` obstruction**:
  `CyclicLoop.not_isAdSquareZero_grade_one_of_lieEquiv_psl`,
  `CyclicLoop.not_isAdSquareZero_grade_one_of_lieEquiv_sl`,
  `CyclicLoop.not_isAdSquareZero_grade_one_of_lieEquiv_sp`,
  `CyclicLoop.not_isAdSquareZero_grade_one_of_lieEquiv_so'`,
  `CyclicLoop.not_isAdSquareZero_grade_one_of_lieEquiv_so`,
  `CyclicLoop.not_isAdSquareZero_grade_one_of_lieEquiv_typeD`,
  `CyclicLoop.not_isAdSquareZero_grade_one_of_lieEquiv_typeB`,
  `CyclicLoop.isEmpty_lieEquiv_psl_of_secondDiamond_gt_five`,
  `CyclicLoop.isEmpty_lieEquiv_sl_of_secondDiamond_gt_five`,
  `CyclicLoop.isEmpty_lieEquiv_sp_of_secondDiamond_gt_five`,
  `CyclicLoop.isEmpty_lieEquiv_so'_of_secondDiamond_gt_five`,
  `CyclicLoop.isEmpty_lieEquiv_so_of_secondDiamond_gt_five`,
  `CyclicLoop.isEmpty_lieEquiv_typeD_of_secondDiamond_gt_five`,
  `CyclicLoop.isEmpty_lieEquiv_typeB_of_secondDiamond_gt_five`, and the corresponding
  `secondDiamond_le_five_of_lieEquiv_*` upper bounds.

## Source correspondence

- Remark 8 (`Sandwiches.tex`, lines 342–343):
  `IsThinLieAlgebra.exists_lie_lie_ne_zero_of_diamonds_mod_six`,
  `IsThinLieAlgebra.not_isAdSquareZero_of_diamonds_mod_six`.
- Remark 9 (`Sandwiches.tex`, lines 358–359):
  `IsThinLieAlgebra.exists_lie_lie_ne_zero_five_and_seven`.
- Remark 12 (`Sandwiches.tex`, line 454):
  `IsThinCoveringLieAlgebra.finrank_eq_one_and_succ_of_lie_cent_eq_zero`,
  `IsThinCoveringLieAlgebra.not_isDiamond_and_succ_of_lie_cent_eq_zero`,
  `IsThinCoveringLieAlgebra.not_isDiamond_seven_eight_of_lie_seven_eq_zero`,
  `IsThinLieAlgebra.nine_le_of_isDiamond_gt_five_of_lie_seven_eq_zero`.
- Section 3 (`Sandwiches.tex`, lines 473–494):
  `CyclicLoop.exists_isAdSquareZero_of_secondDiamond_gt_five`,
  `CyclicLoop.exists_isSandwich_of_secondDiamond_gt_five`,
  `CyclicLoop.not_isAdSquareZero_grade_one_of_lieEquiv_*`,
  `CyclicLoop.isEmpty_lieEquiv_*_of_secondDiamond_gt_five`,
  `CyclicLoop.secondDiamond_le_five_of_lieEquiv_*`.
-/

@[expose] public section

namespace Papers.arxiv_2102_12662

open LieAlgebra PaperLib

section DiamondRemarks

variable {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
  {ℒ : ℕ → Submodule F L} [GradedLieAlgebra ℒ]

private lemma exists_pair_span_one_of_mem_ne_zero [IsThinCoveringLieAlgebra F L ℒ]
    {y : L} (hy1 : y ∈ ℒ 1) (hy0 : y ≠ 0) :
    ∃ x ∈ ℒ 1, Submodule.span F ({x, y} : Set L) = ℒ 1 := by
  have : FiniteDimensional F (ℒ 1) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ 1
  have hlt : Submodule.span F {y} < ℒ 1 := by
    refine lt_of_le_of_ne (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy1)) ?_
    intro heq
    have hdim := congrArg (fun S : Submodule F L ↦ Module.finrank F S) heq
    rw [finrank_span_singleton hy0, IsThinCoveringLieAlgebra.finrank_one] at hdim
    omega
  obtain ⟨x, hx1, hx_not_mem⟩ := IsConcreteLE.exists_of_lt hlt
  have hli : LinearIndependent F ![x, y] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have hx_eq : x = (-(c 0)⁻¹ * c 1) • y := by
        have hsum : c 0 • x = -(c 1 • y) := eq_neg_of_add_eq_zero_left hc
        calc
          x = (c 0)⁻¹ • (c 0 • x) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (c 0)⁻¹ • (-(c 1 • y)) := by rw [hsum]
          _ = (-(c 0)⁻¹ * c 1) • y := by
            rw [smul_neg, smul_smul, neg_mul, neg_smul]
      exact hx_not_mem (hx_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span rfl))
    have hc1 : c 1 = 0 := by
      rw [hc0, zero_smul, zero_add, smul_eq_zero] at hc
      exact hc.resolve_right hy0
    fin_cases i <;> assumption
  have hrange_eq : Set.range ![x, y] = ({x, y} : Set L) := by
    ext z
    simp [or_comm]
  refine ⟨x, hx1, Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (Set.insert_subset hx1 (Set.singleton_subset_iff.mpr hy1))) ?_⟩
  rw [← hrange_eq, finrank_span_eq_card hli, Fintype.card_fin,
    IsThinCoveringLieAlgebra.finrank_one]

/-- In a `IsThinCoveringLieAlgebra`, if a nonzero element $y \in L_1$ centralizes $L_m$
($m \ge 1$), then both $L_m$ and $L_{m+1}$ have dimension $1$. -/
theorem IsThinCoveringLieAlgebra.finrank_eq_one_and_succ_of_lie_cent_eq_zero
    [IsThinCoveringLieAlgebra F L ℒ] {m : ℕ} (hm : 1 ≤ m) {y : L} (hy1 : y ∈ ℒ 1) (hy0 : y ≠ 0)
    (hcent : ∀ w ∈ ℒ m, ⁅w, y⁆ = 0) :
    Module.finrank F (ℒ m) = 1 ∧ Module.finrank F (ℒ (m + 1)) = 1 := by
  obtain ⟨x, hx1, hspan1⟩ := exists_pair_span_one_of_mem_ne_zero hy1 hy0
  obtain ⟨z, hz, hz0⟩ := IsThinCoveringLieAlgebra.exists_ne_zero_mem ℒ hm
  have hcov : bracketRightSubmodule F L z (ℒ 1) = ℒ (m + 1) :=
    HasCoveringProperty.covering m hm z hz hz0
  have hzx_mem : ⁅z, x⁆ ∈ ℒ (m + 1) := SetLike.GradedBracket.bracket_mem hz hx1
  have hspan_succ : Submodule.span F {⁅z, x⁆} = ℒ (m + 1) := by
    refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hzx_mem))
      fun v hv ↦ ?_
    rw [← hcov, mem_bracketRightSubmodule_left_iff] at hv
    obtain ⟨w, hw1, rfl⟩ := hv
    rw [← hspan1, Submodule.mem_span_pair] at hw1
    obtain ⟨a, b, rfl⟩ := hw1
    rw [lie_add, lie_smul, lie_smul, hcent z hz, smul_zero, add_zero]
    exact Submodule.smul_mem _ a (Submodule.subset_span rfl)
  have hzx0 : ⁅z, x⁆ ≠ 0 := by
    intro h0
    have hbot : ℒ (m + 1) = ⊥ := by rw [← hspan_succ, h0, Submodule.span_zero_singleton]
    exact IsThinCoveringLieAlgebra.ne_bot_of_pos ℒ (by omega : 1 ≤ m + 1) hbot
  have hdim_succ : Module.finrank F (ℒ (m + 1)) = 1 := by
    rw [← hspan_succ, finrank_span_singleton hzx0]
  let φ : ℒ m →ₗ[F] ℒ (m + 1) :=
    { toFun := fun w ↦ ⟨⁅w.1, x⁆, SetLike.GradedBracket.bracket_mem w.2 hx1⟩
      map_add' := fun w₁ w₂ ↦ Subtype.ext (add_lie w₁.1 w₂.1 x)
      map_smul' := fun c w ↦ Subtype.ext (smul_lie c w.1 x) }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hwx : ⁅w.1, x⁆ = 0 := congrArg Subtype.val hw
    apply Subtype.ext
    by_contra hw0
    have hcov_w : bracketRightSubmodule F L w.1 (ℒ 1) = ℒ (m + 1) :=
      HasCoveringProperty.covering m hm w.1 w.2 hw0
    have hbot : ℒ (m + 1) = ⊥ := by
      rw [← hcov_w, eq_bot_iff]
      intro v hv
      rw [mem_bracketRightSubmodule_left_iff] at hv
      obtain ⟨u, hu1, rfl⟩ := hv
      rw [← hspan1, Submodule.mem_span_pair] at hu1
      obtain ⟨a, b, rfl⟩ := hu1
      rw [lie_add, lie_smul, lie_smul, hwx, hcent w.1 w.2, smul_zero, smul_zero, add_zero]
      exact Submodule.zero_mem ⊥
    exact IsThinCoveringLieAlgebra.ne_bot_of_pos ℒ (by omega : 1 ≤ m + 1) hbot
  have : FiniteDimensional F (ℒ m) := IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ m
  have : FiniteDimensional F (ℒ (m + 1)) :=
    IsThinCoveringLieAlgebra.finiteDimensional_comp ℒ (m + 1)
  have hle : Module.finrank F (ℒ m) ≤ Module.finrank F (ℒ (m + 1)) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have hpos : 0 < Module.finrank F (ℒ m) := IsThinCoveringLieAlgebra.finrank_pos ℒ hm
  exact ⟨by omega, hdim_succ⟩

/-- In a `IsThinCoveringLieAlgebra`, if a nonzero element $y \in L_1$ satisfies $[L_m, y] = 0$
($m \ge 1$), then neither $L_m$ nor $L_{m+1}$ is a diamond. -/
theorem IsThinCoveringLieAlgebra.not_isDiamond_and_succ_of_lie_cent_eq_zero
    [IsThinCoveringLieAlgebra F L ℒ] {m : ℕ} (hm : 1 ≤ m) {y : L} (hy1 : y ∈ ℒ 1) (hy0 : y ≠ 0)
    (hcent : ∀ w ∈ ℒ m, ⁅w, y⁆ = 0) :
    ¬ IsDiamond F L ℒ m ∧ ¬ IsDiamond F L ℒ (m + 1) := by
  obtain ⟨hm1, hm2⟩ :=
    IsThinCoveringLieAlgebra.finrank_eq_one_and_succ_of_lie_cent_eq_zero hm hy1 hy0 hcent
  rw [isDiamond_iff, isDiamond_iff]
  omega

/-- Specialization of `not_isDiamond_and_succ_of_lie_cent_eq_zero` to $m = 7$: if $[L_7, y] = 0$
for a nonzero $y \in L_1$, then neither $L_7$ nor $L_8$ is a diamond. -/
theorem IsThinCoveringLieAlgebra.not_isDiamond_seven_eight_of_lie_seven_eq_zero
    [IsThinCoveringLieAlgebra F L ℒ] {y : L} (hy1 : y ∈ ℒ 1) (hy0 : y ≠ 0)
    (hcent : ∀ w ∈ ℒ 7, ⁅w, y⁆ = 0) :
    ¬ IsDiamond F L ℒ 7 ∧ ¬ IsDiamond F L ℒ 8 :=
  IsThinCoveringLieAlgebra.not_isDiamond_and_succ_of_lie_cent_eq_zero (by decide : 1 ≤ 7)
    hy1 hy0 hcent

/-- If $L$ is a thin Lie algebra with $\dim L_3 = 1$, $\dim L_5 = 2$, and $[L_7, y] = 0$ for a
nonzero $y \in L_1$, then no diamond past $L_5$ occurs earlier than $L_9$. -/
theorem IsThinLieAlgebra.nine_le_of_isDiamond_gt_five_of_lie_seven_eq_zero
    [IsThinLieAlgebra F L ℒ] (h3 : Module.finrank F (ℒ 3) = 1)
    (hd5 : IsDiamond F L ℒ 5) {y : L} (hy1 : y ∈ ℒ 1) (hy0 : y ≠ 0)
    (hcent : ∀ w ∈ ℒ 7, ⁅w, y⁆ = 0) {d : ℕ} (hd5lt : 5 < d) (hdd : IsDiamond F L ℒ d) :
    9 ≤ d := by
  have hnot6 : ¬ IsDiamond F L ℒ 6 :=
    IsThinLieAlgebra.not_isDiamond_succ_of_finrank_three_eq_one h3 hd5
  obtain ⟨hnot7, hnot8⟩ :=
    IsThinCoveringLieAlgebra.not_isDiamond_seven_eight_of_lie_seven_eq_zero hy1 hy0 hcent
  by_contra hlt
  have hcases : d = 6 ∨ d = 7 ∨ d = 8 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hnot6 hdd
  · exact hnot7 hdd
  · exact hnot8 hdd

/-- If a thin Lie algebra $L$ with $\dim L_3 = 1$ and $C_{L_1}(L_2) = F y$ has a diamond in every
positive degree congruent to $\pm 1 \pmod{6}$, then $\llbracket \llbracket L_{i-1}, y \rrbracket,
y \rrbracket \ne 0$ for every positive multiple $i$ of $6$. -/
theorem IsThinLieAlgebra.exists_lie_lie_ne_zero_of_diamonds_mod_six [IsThinLieAlgebra F L ℒ]
    {y : L} (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    (hdiam : ∀ m : ℕ, 1 ≤ m → (m % 6 = 1 ∨ m % 6 = 5) → IsDiamond F L ℒ m)
    {i : ℕ} (hi : 1 ≤ i) (hi6 : 6 ∣ i) :
    ∃ w ∈ ℒ (i - 1), ⁅⁅w, y⁆, y⁆ ≠ 0 := by
  obtain ⟨k, rfl⟩ := hi6
  have hk : 1 ≤ k := by omega
  have hd1 : IsDiamond F L ℒ (6 * k - 1) :=
    hdiam (6 * k - 1) (by omega) (Or.inr (by omega))
  have hd2 : IsDiamond F L ℒ ((6 * k - 1) + 2) :=
    hdiam ((6 * k - 1) + 2) (by omega) (Or.inl (by omega))
  exact IsThinLieAlgebra.exists_lie_lie_ne_zero_of_isDiamond_add_two h3 hspan hd1 hd2

/-- If a thin Lie algebra $L$ with $\dim L_3 = 1$ and $C_{L_1}(L_2) = F y$ has a diamond in every
positive degree congruent to $\pm 1 \pmod{6}$, then $(\mathrm{ad}\, y)^2 \ne 0$. -/
theorem IsThinLieAlgebra.not_isAdSquareZero_of_diamonds_mod_six [IsThinLieAlgebra F L ℒ]
    {y : L} (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    (hdiam : ∀ m : ℕ, 1 ≤ m → (m % 6 = 1 ∨ m % 6 = 5) → IsDiamond F L ℒ m) :
    ¬ IsAdSquareZero F L y := by
  intro had
  obtain ⟨w, -, hne⟩ :=
    IsThinLieAlgebra.exists_lie_lie_ne_zero_of_diamonds_mod_six h3 hspan hdiam
      (by decide : 1 ≤ 6) dvd_rfl
  exact hne (isAdSquareZero_iff_forall_lie_lie_right.mp had w)

/-- If a thin Lie algebra $L$ with $\dim L_3 = 1$ and $C_{L_1}(L_2) = F y$ has diamonds in degrees
$5$, $7$, and $9$, then both $\llbracket \llbracket L_5, y \rrbracket, y \rrbracket \ne 0$ and
$\llbracket \llbracket L_7, y \rrbracket, y \rrbracket \ne 0$. -/
theorem IsThinLieAlgebra.exists_lie_lie_ne_zero_five_and_seven [IsThinLieAlgebra F L ℒ]
    {y : L} (h3 : Module.finrank F (ℒ 3) = 1)
    (hspan : Submodule.span F {y} = gradedCentralizer F L ℒ 1 2)
    (hd5 : IsDiamond F L ℒ 5) (hd7 : IsDiamond F L ℒ 7) (hd9 : IsDiamond F L ℒ 9) :
    (∃ w ∈ ℒ 5, ⁅⁅w, y⁆, y⁆ ≠ 0) ∧ (∃ w ∈ ℒ 7, ⁅⁅w, y⁆, y⁆ ≠ 0) :=
  ⟨IsThinLieAlgebra.exists_lie_lie_ne_zero_of_isDiamond_add_two h3 hspan hd5 hd7,
    IsThinLieAlgebra.exists_lie_lie_ne_zero_of_isDiamond_add_two h3 hspan hd7 hd9⟩

end DiamondRemarks

namespace CyclicLoop

open CyclicLoopAlgebra

section SandwichDescent

variable {F : Type*} {N : ℕ} [NeZero N] {S : Type*} [Field F] [LieRing S] [LieAlgebra F S]
  {𝒮 : ZMod N → Submodule F S} [GradedLieAlgebra 𝒮]

private lemma adSquareZero_of_grade_one
    {y : CyclicLoopAlgebra F N S 𝒮}
    (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0)
    (had : IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y) :
    ∃ c ∈ 𝒮 (1 : ZMod N), c ≠ 0 ∧ IsAdSquareZero F S c := by
  obtain ⟨c, rfl⟩ := exists_modeOne_of_mem_grade_one hy1
  have hc0 : c.1 ≠ 0 := fun h0 ↦ hy0 (modeOne_eq_zero_iff.mpr (Subtype.ext h0))
  exact ⟨c.1, c.2, hc0, (isAdSquareZero_modeOne_iff c).mp had⟩

/-- In characteristic $2$, if `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with
$\dim L_3 = 1$, then `𝒮 1` contains a nonzero square-zero adjoint element of `S`. -/
theorem exists_isAdSquareZero_of_finrank_three_eq_one_char_two
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    (h2 : (2 : F) = 0)
    (h3 : Module.finrank F (grade F N S 𝒮 3) = 1) :
    ∃ c ∈ 𝒮 (1 : ZMod N), c ≠ 0 ∧ IsAdSquareZero F S c := by
  obtain ⟨y, hy, hy0, hspan⟩ :=
    IsThinCoveringLieAlgebra.exists_span_gradedCentralizer_one_two (grade F N S 𝒮) h3
  have hy1 : y ∈ grade F N S 𝒮 1 := gradedCentralizer_le F (CyclicLoopAlgebra F N S 𝒮)
    (grade F N S 𝒮) 1 2 hy
  exact adSquareZero_of_grade_one hy1 hy0
    (IsThinLieAlgebra.isAdSquareZero_of_char_two h2 h3 hspan)

/-- When `(2 : F) ≠ 0`, if `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with
$\dim L_3 = \dim L_5 = 1$, then `𝒮 1` contains a nonzero square-zero adjoint element of `S`. -/
theorem exists_isAdSquareZero_of_finrank_three_five_eq_one
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    (h2 : (2 : F) ≠ 0)
    (h3 : Module.finrank F (grade F N S 𝒮 3) = 1)
    (h5 : Module.finrank F (grade F N S 𝒮 5) = 1) :
    ∃ c ∈ 𝒮 (1 : ZMod N), c ≠ 0 ∧ IsAdSquareZero F S c := by
  obtain ⟨y, hy, hy0, hspan⟩ :=
    IsThinCoveringLieAlgebra.exists_span_gradedCentralizer_one_two (grade F N S 𝒮) h3
  have hy1 : y ∈ grade F N S 𝒮 1 := gradedCentralizer_le F (CyclicLoopAlgebra F N S 𝒮)
    (grade F N S 𝒮) 1 2 hy
  exact adSquareZero_of_grade_one hy1 hy0
    (IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero h2 h3 h5 hspan)

/-- When `(2 : F) ≠ 0`, if `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with
$\dim L_3 = \dim L_5 = 1$, then `𝒮 1` contains a sandwich element of `S`. -/
theorem exists_isSandwich_of_finrank_three_five_eq_one
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    (h2 : (2 : F) ≠ 0)
    (h3 : Module.finrank F (grade F N S 𝒮 3) = 1)
    (h5 : Module.finrank F (grade F N S 𝒮 5) = 1) :
    ∃ c ∈ 𝒮 (1 : ZMod N), IsSandwich F S c := by
  obtain ⟨c, hc1, hc0, had⟩ :=
    exists_isAdSquareZero_of_finrank_three_five_eq_one (N := N) (S := S) (𝒮 := 𝒮) h2 h3 h5
  exact ⟨c, hc1, (isSandwich_iff_ne_zero_and_isAdSquareZero h2 c).mpr ⟨hc0, had⟩⟩

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with second diamond $L_k$ ($k > 5$),
then `𝒮 1` contains a nonzero element with square-zero adjoint action in `S`. -/
theorem exists_isAdSquareZero_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    ∃ c ∈ 𝒮 (1 : ZMod N), c ≠ 0 ∧ IsAdSquareZero F S c := by
  obtain ⟨y, hy1, hy0, had⟩ :=
    IsThinLieAlgebra.exists_isAdSquareZero_of_secondDiamond_gt_five hk hk5
  exact adSquareZero_of_grade_one hy1 hy0 had

/-- Over a field with `(2 : F) ≠ 0`, if `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with
second diamond $L_k$ ($k > 5$), then `𝒮 1` contains a sandwich element of `S`. -/
theorem exists_isSandwich_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    (h2 : (2 : F) ≠ 0) {k : ℕ}
    (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) (hk5 : 5 < k) :
    ∃ c ∈ 𝒮 (1 : ZMod N), IsSandwich F S c := by
  obtain ⟨c, hc1, hc0, had⟩ :=
    exists_isAdSquareZero_of_secondDiamond_gt_five (N := N) (S := S) (𝒮 := 𝒮) hk hk5
  exact ⟨c, hc1, (isSandwich_iff_ne_zero_and_isAdSquareZero h2 c).mpr ⟨hc0, had⟩⟩

end SandwichDescent

section ClassicalNonRealizability

variable {F : Type*} {N : ℕ} [NeZero N] {S : Type*} [Field F] [LieRing S] [LieAlgebra F S]
  {𝒮 : ZMod N → Submodule F S} [GradedLieAlgebra 𝒮]

private lemma not_isAdSquareZero_grade_one_of_equiv {C : Type*} [LieRing C] [LieAlgebra F C]
    (e : S ≃ₗ⁅F⁆ C) (hC : ∀ z : C, z ≠ 0 → ¬ IsAdSquareZero F C z)
    {y : CyclicLoopAlgebra F N S 𝒮} (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y :=
  not_isAdSquareZero_grade_one_of_forall (fun c _ hc0 had ↦
    hC (e c) (fun h0 ↦ hc0 (e.injective (h0.trans (map_zero e).symm)))
      ((LieEquiv.isAdSquareZero_iff e c).mpr had)) hy1 hy0

private lemma isEmpty_lieEquiv_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {C : Type*} [LieRing C] [LieAlgebra F C]
    (hC : ∀ z : C, z ≠ 0 → ¬ IsAdSquareZero F C z)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    IsEmpty (S ≃ₗ⁅F⁆ C) :=
  ⟨fun e ↦ by
    obtain ⟨c, -, hc0, had⟩ :=
      exists_isAdSquareZero_of_secondDiamond_gt_five (N := N) (S := S) (𝒮 := 𝒮) hk hk5
    exact hC (e c) (fun h0 ↦ hc0 (e.injective (h0.trans (map_zero e).symm)))
      ((LieEquiv.isAdSquareZero_iff e c).mpr had)⟩

private lemma secondDiamond_le_five_of_lieEquiv
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {C : Type*} [LieRing C] [LieAlgebra F C]
    (e : S ≃ₗ⁅F⁆ C) (hC : ∀ z : C, z ≠ 0 → ¬ IsAdSquareZero F C z)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) :
    k ≤ 5 := by
  by_contra hgt
  exact (isEmpty_lieEquiv_of_secondDiamond_gt_five (N := N) (S := S) (𝒮 := 𝒮) hC hk
    (by omega)).false e

/-- If `S ≃ₗ⁅F⁆ psl n F` and `(2 : F) ≠ 0`, then `CyclicLoopAlgebra F N S 𝒮` has no nonzero
square-zero adjoint element in degree `1`. -/
theorem not_isAdSquareZero_grade_one_of_lieEquiv_psl {n : Type*} [DecidableEq n] [Fintype n]
    (h2 : (2 : F) ≠ 0) (e : S ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.psl n F)
    {y : CyclicLoopAlgebra F N S 𝒮} (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y :=
  not_isAdSquareZero_grade_one_of_equiv e
    (fun _ hz ↦ LieAlgebra.SpecialLinear.not_isAdSquareZero_psl h2 hz) hy1 hy0

/-- If `S ≃ₗ⁅F⁆ sl n F` with `(2 : F) ≠ 0` and `(Fintype.card n : F) ≠ 0`, then
`CyclicLoopAlgebra F N S 𝒮` has no nonzero square-zero adjoint element in degree `1`. -/
theorem not_isAdSquareZero_grade_one_of_lieEquiv_sl {n : Type*} [DecidableEq n] [Fintype n]
    (h2 : (2 : F) ≠ 0) (hn : (Fintype.card n : F) ≠ 0)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl n F)
    {y : CyclicLoopAlgebra F N S 𝒮} (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y :=
  not_isAdSquareZero_grade_one_of_equiv e
    (fun _ hz ↦ LieAlgebra.SpecialLinear.not_isAdSquareZero_sl h2 hn hz) hy1 hy0

/-- If `S ≃ₗ⁅F⁆ sp l F` and `(2 : F) ≠ 0`, then `CyclicLoopAlgebra F N S 𝒮` has no nonzero
square-zero adjoint element in degree `1`. -/
theorem not_isAdSquareZero_grade_one_of_lieEquiv_sp {l : Type*} [DecidableEq l] [Fintype l]
    (h2 : (2 : F) ≠ 0) (e : S ≃ₗ⁅F⁆ LieAlgebra.Symplectic.sp l F)
    {y : CyclicLoopAlgebra F N S 𝒮} (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y :=
  not_isAdSquareZero_grade_one_of_equiv e
    (fun _ hz ↦ LieAlgebra.Symplectic.not_isAdSquareZero_sp h2 hz) hy1 hy0

/-- If `S ≃ₗ⁅F⁆ so' p q F` with `(2 : F) ≠ 0` and `Fintype.card p + Fintype.card q ≠ 2`, then
`CyclicLoopAlgebra F N S 𝒮` has no nonzero square-zero adjoint element in degree `1`. -/
theorem not_isAdSquareZero_grade_one_of_lieEquiv_so' {p q : Type*} [DecidableEq p] [DecidableEq q]
    [Fintype p] [Fintype q] (h2 : (2 : F) ≠ 0) (hpq : Fintype.card p + Fintype.card q ≠ 2)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.so' p q F)
    {y : CyclicLoopAlgebra F N S 𝒮} (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y :=
  not_isAdSquareZero_grade_one_of_equiv e
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_so' h2 hpq hz) hy1 hy0

/-- If `S ≃ₗ⁅F⁆ so n F` with `(2 : F) ≠ 0` and `Fintype.card n ≠ 2`, then
`CyclicLoopAlgebra F N S 𝒮` has no nonzero square-zero adjoint element in degree `1`. -/
theorem not_isAdSquareZero_grade_one_of_lieEquiv_so {n : Type*} [DecidableEq n] [Fintype n]
    (h2 : (2 : F) ≠ 0) (hn : Fintype.card n ≠ 2) (e : S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.so n F)
    {y : CyclicLoopAlgebra F N S 𝒮} (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y :=
  not_isAdSquareZero_grade_one_of_equiv e
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_so h2 hn hz) hy1 hy0

/-- If `S ≃ₗ⁅F⁆ typeD l F` with `(2 : F) ≠ 0` and `Fintype.card l ≠ 1`, then
`CyclicLoopAlgebra F N S 𝒮` has no nonzero square-zero adjoint element in degree `1`. -/
theorem not_isAdSquareZero_grade_one_of_lieEquiv_typeD {l : Type*} [DecidableEq l] [Fintype l]
    (h2 : (2 : F) ≠ 0) (hl : Fintype.card l ≠ 1)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.typeD l F)
    {y : CyclicLoopAlgebra F N S 𝒮} (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y :=
  not_isAdSquareZero_grade_one_of_equiv e
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_typeD h2 hl hz) hy1 hy0

/-- If `S ≃ₗ⁅F⁆ typeB l F` and `(2 : F) ≠ 0`, then `CyclicLoopAlgebra F N S 𝒮` has no nonzero
square-zero adjoint element in degree `1`. -/
theorem not_isAdSquareZero_grade_one_of_lieEquiv_typeB {l : Type*} [DecidableEq l] [Fintype l]
    (h2 : (2 : F) ≠ 0) (e : S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.typeB l F)
    {y : CyclicLoopAlgebra F N S 𝒮} (hy1 : y ∈ grade F N S 𝒮 1) (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (CyclicLoopAlgebra F N S 𝒮) y :=
  not_isAdSquareZero_grade_one_of_equiv e
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_typeB h2 hz) hy1 hy0

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with second diamond $L_k$ ($k > 5$)
over a field with `(2 : F) ≠ 0`, then `S` cannot be isomorphic to `psl n F`. -/
theorem isEmpty_lieEquiv_psl_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {n : Type*} [DecidableEq n] [Fintype n] (h2 : (2 : F) ≠ 0)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    IsEmpty (S ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.psl n F) :=
  isEmpty_lieEquiv_of_secondDiamond_gt_five
    (fun _ hz ↦ LieAlgebra.SpecialLinear.not_isAdSquareZero_psl h2 hz) hk hk5

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with second diamond $L_k$ ($k > 5$)
over a field with `(2 : F) ≠ 0`, then `S` cannot be isomorphic to `sl n F` when
`(Fintype.card n : F) ≠ 0`. -/
theorem isEmpty_lieEquiv_sl_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {n : Type*} [DecidableEq n] [Fintype n] (h2 : (2 : F) ≠ 0) (hn : (Fintype.card n : F) ≠ 0)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    IsEmpty (S ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl n F) :=
  isEmpty_lieEquiv_of_secondDiamond_gt_five
    (fun _ hz ↦ LieAlgebra.SpecialLinear.not_isAdSquareZero_sl h2 hn hz) hk hk5

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with second diamond $L_k$ ($k > 5$)
over a field with `(2 : F) ≠ 0`, then `S` cannot be isomorphic to `sp l F`. -/
theorem isEmpty_lieEquiv_sp_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {l : Type*} [DecidableEq l] [Fintype l] (h2 : (2 : F) ≠ 0)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    IsEmpty (S ≃ₗ⁅F⁆ LieAlgebra.Symplectic.sp l F) :=
  isEmpty_lieEquiv_of_secondDiamond_gt_five
    (fun _ hz ↦ LieAlgebra.Symplectic.not_isAdSquareZero_sp h2 hz) hk hk5

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with second diamond $L_k$ ($k > 5$)
over a field with `(2 : F) ≠ 0`, then `S` cannot be isomorphic to `so' p q F` when
`Fintype.card p + Fintype.card q ≠ 2`. -/
theorem isEmpty_lieEquiv_so'_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {p q : Type*} [DecidableEq p] [DecidableEq q] [Fintype p] [Fintype q]
    (h2 : (2 : F) ≠ 0) (hpq : Fintype.card p + Fintype.card q ≠ 2)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    IsEmpty (S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.so' p q F) :=
  isEmpty_lieEquiv_of_secondDiamond_gt_five
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_so' h2 hpq hz) hk hk5

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with second diamond $L_k$ ($k > 5$)
over a field with `(2 : F) ≠ 0`, then `S` cannot be isomorphic to `so n F` when
`Fintype.card n ≠ 2`. -/
theorem isEmpty_lieEquiv_so_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {n : Type*} [DecidableEq n] [Fintype n] (h2 : (2 : F) ≠ 0) (hn : Fintype.card n ≠ 2)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    IsEmpty (S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.so n F) :=
  isEmpty_lieEquiv_of_secondDiamond_gt_five
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_so h2 hn hz) hk hk5

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with second diamond $L_k$ ($k > 5$)
over a field with `(2 : F) ≠ 0`, then `S` cannot be isomorphic to `typeD l F` when
`Fintype.card l ≠ 1`. -/
theorem isEmpty_lieEquiv_typeD_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {l : Type*} [DecidableEq l] [Fintype l] (h2 : (2 : F) ≠ 0) (hl : Fintype.card l ≠ 1)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    IsEmpty (S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.typeD l F) :=
  isEmpty_lieEquiv_of_secondDiamond_gt_five
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_typeD h2 hl hz) hk hk5

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with second diamond $L_k$ ($k > 5$)
over a field with `(2 : F) ≠ 0`, then `S` cannot be isomorphic to `typeB l F`. -/
theorem isEmpty_lieEquiv_typeB_of_secondDiamond_gt_five
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {l : Type*} [DecidableEq l] [Fintype l] (h2 : (2 : F) ≠ 0)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k)
    (hk5 : 5 < k) :
    IsEmpty (S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.typeB l F) :=
  isEmpty_lieEquiv_of_secondDiamond_gt_five
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_typeB h2 hz) hk hk5

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with `S ≃ₗ⁅F⁆ psl n F` and
`(2 : F) ≠ 0`, then its second diamond occurs in degree `k ≤ 5`. -/
theorem secondDiamond_le_five_of_lieEquiv_psl
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {n : Type*} [DecidableEq n] [Fintype n] (h2 : (2 : F) ≠ 0)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.psl n F)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) :
    k ≤ 5 :=
  secondDiamond_le_five_of_lieEquiv e
    (fun _ hz ↦ LieAlgebra.SpecialLinear.not_isAdSquareZero_psl h2 hz) hk

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with `S ≃ₗ⁅F⁆ sl n F`, `(2 : F) ≠ 0`,
and `(Fintype.card n : F) ≠ 0`, then its second diamond occurs in degree `k ≤ 5`. -/
theorem secondDiamond_le_five_of_lieEquiv_sl
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {n : Type*} [DecidableEq n] [Fintype n] (h2 : (2 : F) ≠ 0) (hn : (Fintype.card n : F) ≠ 0)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.SpecialLinear.sl n F)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) :
    k ≤ 5 :=
  secondDiamond_le_five_of_lieEquiv e
    (fun _ hz ↦ LieAlgebra.SpecialLinear.not_isAdSquareZero_sl h2 hn hz) hk

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with `S ≃ₗ⁅F⁆ sp l F` and
`(2 : F) ≠ 0`, then its second diamond occurs in degree `k ≤ 5`. -/
theorem secondDiamond_le_five_of_lieEquiv_sp
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {l : Type*} [DecidableEq l] [Fintype l] (h2 : (2 : F) ≠ 0)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.Symplectic.sp l F)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) :
    k ≤ 5 :=
  secondDiamond_le_five_of_lieEquiv e
    (fun _ hz ↦ LieAlgebra.Symplectic.not_isAdSquareZero_sp h2 hz) hk

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with `S ≃ₗ⁅F⁆ so' p q F`, `(2 : F) ≠ 0`,
and `Fintype.card p + Fintype.card q ≠ 2`, then its second diamond occurs in degree `k ≤ 5`. -/
theorem secondDiamond_le_five_of_lieEquiv_so'
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {p q : Type*} [DecidableEq p] [DecidableEq q] [Fintype p] [Fintype q]
    (h2 : (2 : F) ≠ 0) (hpq : Fintype.card p + Fintype.card q ≠ 2)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.so' p q F)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) :
    k ≤ 5 :=
  secondDiamond_le_five_of_lieEquiv e
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_so' h2 hpq hz) hk

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with `S ≃ₗ⁅F⁆ so n F`, `(2 : F) ≠ 0`,
and `Fintype.card n ≠ 2`, then its second diamond occurs in degree `k ≤ 5`. -/
theorem secondDiamond_le_five_of_lieEquiv_so
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {n : Type*} [DecidableEq n] [Fintype n] (h2 : (2 : F) ≠ 0) (hn : Fintype.card n ≠ 2)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.so n F)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) :
    k ≤ 5 :=
  secondDiamond_le_five_of_lieEquiv e
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_so h2 hn hz) hk

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with `S ≃ₗ⁅F⁆ typeD l F`, `(2 : F) ≠ 0`,
and `Fintype.card l ≠ 1`, then its second diamond occurs in degree `k ≤ 5`. -/
theorem secondDiamond_le_five_of_lieEquiv_typeD
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {l : Type*} [DecidableEq l] [Fintype l] (h2 : (2 : F) ≠ 0) (hl : Fintype.card l ≠ 1)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.typeD l F)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) :
    k ≤ 5 :=
  secondDiamond_le_five_of_lieEquiv e
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_typeD h2 hl hz) hk

/-- If `CyclicLoopAlgebra F N S 𝒮` is a thin Lie algebra with `S ≃ₗ⁅F⁆ typeB l F` and
`(2 : F) ≠ 0`, then its second diamond occurs in degree `k ≤ 5`. -/
theorem secondDiamond_le_five_of_lieEquiv_typeB
    [IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮)]
    {l : Type*} [DecidableEq l] [Fintype l] (h2 : (2 : F) ≠ 0)
    (e : S ≃ₗ⁅F⁆ LieAlgebra.Orthogonal.typeB l F)
    {k : ℕ} (hk : IsSecondDiamond F (CyclicLoopAlgebra F N S 𝒮) (grade F N S 𝒮) k) :
    k ≤ 5 :=
  secondDiamond_le_five_of_lieEquiv e
    (fun _ hz ↦ LieAlgebra.Orthogonal.not_isAdSquareZero_typeB h2 hz) hk

end ClassicalNonRealizability

end CyclicLoop

end Papers.arxiv_2102_12662
