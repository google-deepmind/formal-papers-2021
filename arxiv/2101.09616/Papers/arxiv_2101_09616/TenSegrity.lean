module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajay B. Harish, Vijay Nandurdikar, Shubham
   Deshpande, Stephanie Andress, "Mathematics of stable tensegrity structures",
   arXiv:2101.09616, https://arxiv.org/abs/2101.09616, DOI: https://doi.org/10.46298/jtcam.7337.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09616.NineSegrity

/-!
# Three-Dimensional Stability Comparison of the 9-Segrity and Stabilized 10-Segrity

This module formalizes the full 18-degree-of-freedom three-dimensional mechanics of the three-rod
unit-cylinder 9-segrity (`arXiv:2101.09616v4`), its exact positive self-stress equilibrium angle
classification $\theta = 7\pi/6$ ($210^\circ$), its swinging infinitesimal flex and the
impossibility of achieving linearization stability by adding any tenth cable (or three
opposite-chirality lateral cables), the instability of the literal printed $z = +1/2$ coordinate
table, and the unconstrained and fixed-base first-order rigidity of the stabilized $z = -1/2$
three-rod, ten-string tensegrity ("10-segrity") under standard Lean axioms.

## Main declarations

* **Rigid-body pinning on three non-collinear points**:
  - `Papers.arxiv_2101_09616.eq_zero_of_isInfinitesimalRigidMotion_of_not_collinear`,
    `Papers.arxiv_2101_09616.eq_zero_of_mem_trivialFlexSubmodule_of_fixed_triple`: any
    infinitesimal rigid motion of $\mathbb{R}^3$ vanishing at three non-collinear points vanishes
    identically on $\mathbb{R}^3$.
* **Full 3D mechanics and equilibrium angle classification of the 9-segrity**:
  - `Papers.arxiv_2101_09616.nineSegrity_not_isLinearizationStable`,
    `Papers.arxiv_2101_09616.nineSegrity_exists_nontrivial_admissible_displacement`: failure of
    linearization stability and existence of a non-trivial admissible displacement at every
    $(\theta, h)$.
  - `Papers.arxiv_2101_09616.nineSegrityTwistLiftFlex`,
    `Papers.arxiv_2101_09616.nineSegrityRadialSqueezeFlex`: explicit 18-DOF twist-lift and radial
    squeeze velocity fields fixing the base triangle, together with exact `edgeCovector` formulas
    across all rods, base/top triangles, green lateral cables, and blue lateral pairs.
  - `Papers.arxiv_2101_09616.nineSegrity_hasPositiveStringSelfStress_iff_Ico`,
    `Papers.arxiv_2101_09616.nineSegrity_staticEquilibrium_at_seven_pi_div_six`: for $h \ne 0$
    and $\theta \in [0, 2\pi)$, the 9-segrity admits a positive string self-stress if and only if
    $\theta = 7\pi/6$, where compressed rods with $\rho = (-3, -3, -3)$ balance stretched base/top
    ($\sqrt{3}$) and lateral ($3$) cables in static equilibrium.
* **Swinging mode at $\theta = 7\pi/6$ and impossibility of 10th-cable stabilization**:
  - `Papers.arxiv_2101_09616.nineSegritySwingingFlex`,
    `Papers.arxiv_2101_09616.nineSegritySwingingFlex_annihilates_all`: explicit non-trivial
    fixed-base swinging flex at $\theta = 7\pi/6$ annihilating all 3 rod and 9 string covectors.
  - `Papers.arxiv_2101_09616.nineSegrityPlusCable`,
    `Papers.arxiv_2101_09616.nineSegrity_add_tenth_cable_admits_fixedBase_flex`,
    `Papers.arxiv_2101_09616.nineSegrity_add_tenth_cable_not_isLinearizationStable`,
    `Papers.arxiv_2101_09616.nineSegrity_add_tenth_cable_zero_tension_or_rank_deficient`,
    `Papers.arxiv_2101_09616.nineSegrityPlusThreeBluePairs`,
    `Papers.arxiv_2101_09616.nineSegrity_add_three_blue_cables_slackens_and_unstable`: adding any
    single tenth cable (or all three opposite-chirality blue cables) still admits a non-trivial
    fixed-base admissible flex, fails `IsLinearizationStable`, and forces the tenth cable to have
    zero tension whenever full constraint rank holds.
* **Literal printed $z = +1/2$ disproof and stabilized $z = -1/2$ 10-segrity rigidity**:
  - `Papers.arxiv_2101_09616.printedTenSegrityConfig`,
    `Papers.arxiv_2101_09616.printedTenSegrityQ1DownFlex`,
    `Papers.arxiv_2101_09616.printedTenSegrity_not_hasPositiveStringSelfStress`,
    `Papers.arxiv_2101_09616.printedTenSegrity_not_isLinearizationStable`: the literal printed
    coordinates with $p_1 = (0, -2, 1/2)$ and $q_1 = (0, 2, 1/2)$ are injective, non-collinear, and
    have rod lengths equal to $4$, yet admit a strict cable-slackening downward motion of $q_1$.
  - `Papers.arxiv_2101_09616.sqDist_threeRodTenString_rod`,
    `Papers.arxiv_2101_09616.edgeModulus_threeRodTenString_rod`,
    `Papers.arxiv_2101_09616.threeRodTenString_isAdmissibleDisplacement_iff`,
    `Papers.arxiv_2101_09616.not_collinear_threeRodTenString_rodEnd0`,
    `Papers.arxiv_2101_09616.threeRodTenString_fixedBase_admissible_iff_eq_zero`: exact 4-unit
    rod lengths, reduction of all unconstrained admissible displacements to the 6 rigid-body modes,
    and complete elimination of non-zero admissible displacements when one end of each rod is fixed.

## Source correspondence

* Section 6.1--6.2 (`Section6/section6.tex`, L36--109, Figs. 11--13):
  `nineSegrity_not_isLinearizationStable`, `nineSegrity_exists_nontrivial_admissible_displacement`,
  `nineSegrityTwistLiftFlex`, `nineSegrityRadialSqueezeFlex`,
  `nineSegrity_hasPositiveStringSelfStress_iff_Ico`,
  `nineSegrity_staticEquilibrium_at_seven_pi_div_six`, `nineSegritySwingingFlex`,
  `nineSegrityPlusCable`, `nineSegrity_add_tenth_cable_admits_fixedBase_flex`,
  `nineSegrity_add_tenth_cable_not_isLinearizationStable`,
  `nineSegrity_add_tenth_cable_zero_tension_or_rank_deficient`, `nineSegrityPlusThreeBluePairs`,
  `nineSegrity_add_three_blue_cables_slackens_and_unstable`.
* Section 6.3 (`Section6/section6.tex`, L110--324, Figs. 14--19, Eqs. (53)--(54)):
  `printedTenSegrityConfig`, `printedTenSegrityQ1DownFlex`,
  `printedTenSegrity_not_hasPositiveStringSelfStress`,
  `printedTenSegrity_not_isLinearizationStable`, `sqDist_threeRodTenString_rod`,
  `edgeModulus_threeRodTenString_rod`, `threeRodTenString_isAdmissibleDisplacement_iff`,
  `not_collinear_threeRodTenString_rodEnd0`, `threeRodTenString_fixedBase_admissible_iff_eq_zero`.

## Formalization Notes

* **Sign typo in rod-1 $z$-coordinates of the 10-segrity table (`Section6/section6.tex` L121, L129,
  `arXiv:2101.09616v4`)**: The coordinate display lists $p_1 = (0, -2, 0.5)$ and
  $q_1 = (0, 2, 0.5)$ (together with a decimal-point typo `(-2,0.5.0)` for `(-2, 0.5, 0)` in $q_2$
  on L130). Under $z = +1/2$ on rod 1 (`printedTenSegrityConfig`), all six vertices are distinct
  and non-collinear and all three rods have length $4$, but moving $q_1$ vertically downward
  (`printedTenSegrityQ1DownFlex`) preserves all rod lengths to first order while strictly
  decreasing the three incident string lengths (`-5/2`, `-1/2`, `-1/2`), refuting both positive
  string self-stress and linearization stability (`printedTenSegrity_not_isLinearizationStable`).
  Reflecting the common $z$-coordinate of rod 1 to $z = -1/2$ (`threeRodTenStringConfig`, matching
  the chiral cyclic symmetry of the depicted model) preserves all three 4-unit rod lengths and
  achieves full linearization stability and fixed-base rigidity.
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2101_09616

/-! ### Rigid-body pinning on three non-collinear points in $\mathbb{R}^3$ -/

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨_ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma crossVec3_eq_zero_imp_collinear {x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 3)}
    (hcross :
      (x₁ 1 - x₀ 1) * (x₂ 2 - x₀ 2) - (x₁ 2 - x₀ 2) * (x₂ 1 - x₀ 1) = 0 ∧
      (x₁ 2 - x₀ 2) * (x₂ 0 - x₀ 0) - (x₁ 0 - x₀ 0) * (x₂ 2 - x₀ 2) = 0 ∧
      (x₁ 0 - x₀ 0) * (x₂ 1 - x₀ 1) - (x₁ 1 - x₀ 1) * (x₂ 0 - x₀ 0) = 0) :
    Collinear ℝ ({x₀, x₁, x₂} : Set (EuclideanSpace ℝ (Fin 3))) := by
  let u : EuclideanSpace ℝ (Fin 3) := x₁ - x₀
  let w : EuclideanSpace ℝ (Fin 3) := x₂ - x₀
  by_cases hu : u = 0
  · have hx₁ : x₁ = x₀ := sub_eq_zero.mp hu
    rw [hx₁, Set.insert_idem]
    exact collinear_pair ℝ x₀ x₂
  · let s : ℝ := u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2
    have hs_pos : 0 < s := by
      by_contra hle
      apply hu
      ext c
      rcases fin3_cases c with rfl | rfl | rfl <;>
        · simp only [PiLp.zero_apply]
          nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    let d : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2
    have hlag : s * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - d ^ 2 = 0 := by
      have hc0 : u 1 * w 2 - u 2 * w 1 = 0 := hcross.1
      have hc1 : u 2 * w 0 - u 0 * w 2 = 0 := hcross.2.1
      have hc2 : u 0 * w 1 - u 1 * w 0 = 0 := hcross.2.2
      calc s * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - d ^ 2
          = (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 +
              (u 0 * w 1 - u 1 * w 0) ^ 2 := by dsimp only [s, d]; ring
        _ = 0 := by rw [hc0, hc1, hc2]; ring
    have hdiff_sq : (s * w 0 - d * u 0) ^ 2 + (s * w 1 - d * u 1) ^ 2 +
        (s * w 2 - d * u 2) ^ 2 = 0 := by
      calc (s * w 0 - d * u 0) ^ 2 + (s * w 1 - d * u 1) ^ 2 + (s * w 2 - d * u 2) ^ 2
          = s * (s * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) - d ^ 2) := by dsimp only [s, d]; ring
        _ = 0 := by rw [hlag, mul_zero]
    obtain ⟨hab, hc0⟩ :=
      (add_eq_zero_iff_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)).mp hdiff_sq
    obtain ⟨ha0, hb0⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hab
    have hcoord : ∀ c : Fin 3, s * w c = d * u c := fun c ↦ by
      rcases fin3_cases c with rfl | rfl | rfl
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha0)
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hb0)
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hc0)
    let t : ℝ := d / s
    have hw_eq : t • (x₁ -ᵥ x₀) +ᵥ x₀ = x₂ := by
      have hs_ne : s ≠ 0 := hs_pos.ne'
      ext c
      simp only [vsub_eq_sub, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hwc : w c = t * u c := by
        dsimp only [t]
        rw [div_mul_eq_mul_div, eq_div_iff hs_ne, mul_comm, hcoord c]
      have hsubw : w c = x₂ c - x₀ c := rfl
      have hsubu : u c = x₁ c - x₀ c := rfl
      linarith
    have hmem : x₂ ∈ line[ℝ, x₀, x₁] := by
      rw [← hw_eq]
      exact vadd_left_mem_affineSpan_pair.mpr ⟨t, rfl⟩
    have hset : ({x₀, x₁, x₂} : Set (EuclideanSpace ℝ (Fin 3))) = {x₂, x₀, x₁} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact collinear_insert_of_mem_affineSpan_pair hmem

private lemma eq_zero_of_inner_orth_noncollinear {u w z : EuclideanSpace ℝ (Fin 3)}
    (hn_ne : (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 +
      (u 0 * w 1 - u 1 * w 0) ^ 2 ≠ 0)
    (hu : ⟪u, z⟫_ℝ = 0) (hw : ⟪w, z⟫_ℝ = 0)
    (hn : ⟪(!₂[u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0] :
      EuclideanSpace ℝ (Fin 3)), z⟫_ℝ = 0) :
    z = 0 := by
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hu hw hn
  let n0 := u 1 * w 2 - u 2 * w 1
  let n1 := u 2 * w 0 - u 0 * w 2
  let n2 := u 0 * w 1 - u 1 * w 0
  have hprod : (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) = 0 := by
    have hc0 : n1 * z 2 - n2 * z 1 = 0 := by
      dsimp only [n1, n2]; linear_combination w 0 * hu - u 0 * hw
    have hc1 : n2 * z 0 - n0 * z 2 = 0 := by
      dsimp only [n2, n0]; linear_combination w 1 * hu - u 1 * hw
    have hc2 : n0 * z 1 - n1 * z 0 = 0 := by
      dsimp only [n0, n1]; linear_combination w 2 * hu - u 2 * hw
    have hdot : n0 * z 0 + n1 * z 1 + n2 * z 2 = 0 := by dsimp only [n0, n1, n2]; linarith [hn]
    calc (n0 ^ 2 + n1 ^ 2 + n2 ^ 2) * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)
        = (n0 * z 0 + n1 * z 1 + n2 * z 2) ^ 2 + (n1 * z 2 - n2 * z 1) ^ 2 +
            (n2 * z 0 - n0 * z 2) ^ 2 + (n0 * z 1 - n1 * z 0) ^ 2 := by ring
      _ = 0 := by rw [hdot, hc0, hc1, hc2]; ring
  have hz_sq : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 = 0 := (mul_eq_zero.mp hprod).resolve_left hn_ne
  ext c
  rcases fin3_cases c with rfl | rfl | rfl <;>
    · simp only [PiLp.zero_apply]
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]

/-- Any infinitesimal rigid motion $v \colon \mathbb{R}^3 \to \mathbb{R}^3$ that vanishes at three
non-collinear points $x_0, x_1, x_2 \in \mathbb{R}^3$ is identically zero on $\mathbb{R}^3$. -/
theorem eq_zero_of_isInfinitesimalRigidMotion_of_not_collinear
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hv : EuclideanGeometry.IsInfinitesimalRigidMotion v)
    {x₀ x₁ x₂ : EuclideanSpace ℝ (Fin 3)}
    (hcol : ¬ Collinear ℝ ({x₀, x₁, x₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (h0 : v x₀ = 0) (h1 : v x₁ = 0) (h2 : v x₂ = 0) :
    v = 0 := by
  obtain ⟨A, hA, b, hAb⟩ :=
    EuclideanGeometry.isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const.mp hv
  let u : EuclideanSpace ℝ (Fin 3) := x₁ - x₀
  let w : EuclideanSpace ℝ (Fin 3) := x₂ - x₀
  have hAu : A u = 0 := by
    dsimp only [u]
    rw [map_sub]
    have e0 := (hAb x₀).symm.trans h0
    have e1 := (hAb x₁).symm.trans h1
    calc A x₁ - A x₀ = (A x₁ + b) - (A x₀ + b) := by abel
      _ = 0 - 0 := by rw [e1, e0]
      _ = 0 := sub_self 0
  have hAw : A w = 0 := by
    dsimp only [w]
    rw [map_sub]
    have e0 := (hAb x₀).symm.trans h0
    have e2 := (hAb x₂).symm.trans h2
    calc A x₂ - A x₀ = (A x₂ + b) - (A x₀ + b) := by abel
      _ = 0 - 0 := by rw [e2, e0]
      _ = 0 := sub_self 0
  have hn_ne : (u 1 * w 2 - u 2 * w 1) ^ 2 + (u 2 * w 0 - u 0 * w 2) ^ 2 +
      (u 0 * w 1 - u 1 * w 0) ^ 2 ≠ 0 := by
    intro hzero
    refine hcol (crossVec3_eq_zero_imp_collinear ⟨?_, ?_, ?_⟩)
    · change u 1 * w 2 - u 2 * w 1 = 0
      nlinarith [sq_nonneg (u 1 * w 2 - u 2 * w 1), sq_nonneg (u 2 * w 0 - u 0 * w 2),
        sq_nonneg (u 0 * w 1 - u 1 * w 0)]
    · change u 2 * w 0 - u 0 * w 2 = 0
      nlinarith [sq_nonneg (u 1 * w 2 - u 2 * w 1), sq_nonneg (u 2 * w 0 - u 0 * w 2),
        sq_nonneg (u 0 * w 1 - u 1 * w 0)]
    · change u 0 * w 1 - u 1 * w 0 = 0
      nlinarith [sq_nonneg (u 1 * w 2 - u 2 * w 1), sq_nonneg (u 2 * w 0 - u 0 * w 2),
        sq_nonneg (u 0 * w 1 - u 1 * w 0)]
  let nvec : EuclideanSpace ℝ (Fin 3) :=
    !₂[u 1 * w 2 - u 2 * w 1, u 2 * w 0 - u 0 * w 2, u 0 * w 1 - u 1 * w 0]
  have hAn : A nvec = 0 := by
    refine eq_zero_of_inner_orth_noncollinear hn_ne ?_ ?_ ?_
    · have h := hA u nvec; rw [hAu, inner_zero_left, zero_add] at h; exact h
    · have h := hA w nvec; rw [hAw, inner_zero_left, zero_add] at h; exact h
    · rw [real_inner_comm]; exact hA.inner_self_eq_zero nvec
  have hAx : ∀ x : EuclideanSpace ℝ (Fin 3), A x = 0 := fun x ↦ by
    refine eq_zero_of_inner_orth_noncollinear hn_ne ?_ ?_ ?_
    · have h := hA u x; rw [hAu, inner_zero_left, zero_add] at h; exact h
    · have h := hA w x; rw [hAw, inner_zero_left, zero_add] at h; exact h
    · have h := hA nvec x; rw [hAn, inner_zero_left, zero_add] at h; exact h
  have hb0 : b = 0 := by
    have e0 := (hAb x₀).symm.trans h0
    rwa [hAx x₀, zero_add] at e0
  ext x c
  rw [hAb x, hAx x, hb0, add_zero]
  rfl

/-- Any trivial rigid-body flex $\delta\mathbf{p} \in T_p$ of a configuration
$p \colon \iota \to \mathbb{R}^3$ that vanishes at three vertices $i_0, i_1, i_2$ with
non-collinear positions $p(i_0), p(i_1), p(i_2)$ is identically zero. -/
theorem eq_zero_of_mem_trivialFlexSubmodule_of_fixed_triple {ι : Type*}
    {p : ι → EuclideanSpace ℝ (Fin 3)}
    {δp : ι → EuclideanSpace ℝ (Fin 3)}
    (hδ : δp ∈ EuclideanGeometry.trivialFlexSubmodule p)
    {i₀ i₁ i₂ : ι}
    (hcol : ¬ Collinear ℝ ({p i₀, p i₁, p i₂} : Set (EuclideanSpace ℝ (Fin 3))))
    (h0 : δp i₀ = 0) (h1 : δp i₁ = 0) (h2 : δp i₂ = 0) :
    δp = 0 := by
  rw [EuclideanGeometry.mem_trivialFlexSubmodule_iff] at hδ
  obtain ⟨v, hv, rfl⟩ := hδ
  have hv0 : v = 0 := eq_zero_of_isInfinitesimalRigidMotion_of_not_collinear hv hcol h0 h1 h2
  ext i c
  simp [hv0]

/-! ### Part 1: Full 18-DOF 3D mechanics and equilibrium angle classification of the 9-segrity -/

private lemma rodEnd0_vals :
    rodEnd0 (0 : Fin 3) = 0 ∧ rodEnd0 (1 : Fin 3) = 2 ∧ rodEnd0 (2 : Fin 3) = 4 :=
  ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩

private lemma rodEnd1_vals :
    rodEnd1 (0 : Fin 3) = 1 ∧ rodEnd1 (1 : Fin 3) = 3 ∧ rodEnd1 (2 : Fin 3) = 5 :=
  ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩

private lemma not_collinear_nineSegrityBase_triple :
    ¬ Collinear ℝ
      ({nineSegrityBase 0, nineSegrityBase 1, nineSegrityBase 2} :
        Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert (nineSegrityBase 0) _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv (nineSegrityBase 1) (by simp)
  obtain ⟨r₂, hr₂⟩ := hv (nineSegrityBase 2) (by simp)
  have h1x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₁
  have h1y := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hr₁
  have h2x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₂
  have h2y := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hr₂
  simp only [nineSegrityBase_zero, nineSegrityBase_one, nineSegrityBase_two, vadd_eq_add,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h1x h1y h2x h2y
  have hv0_ne : v 0 ≠ 0 := by intro hv0; rw [hv0] at h1x; norm_num at h1x
  have hr_eq : r₁ = r₂ := mul_right_cancel₀ hv0_ne (by linarith)
  rw [hr_eq] at h1y
  linarith [show (0 : ℝ) < Real.sqrt 3 from Real.sqrt_pos.mpr (by norm_num)]

/-- The three-rod, nine-string unit-cylinder configuration fails `IsLinearizationStable` for every
twist angle $\theta$ and height $h$, since $\sigma = 9 < 10 = 5(3 - 1)$. -/
theorem nineSegrity_not_isLinearizationStable (θ h : ℝ) :
    ¬ IsLinearizationStable (n := 3) (σ := 9) (nineSegrityConfig θ h) nineSegrityPairs := by
  intro hs
  have hle := five_mul_pred_le_strings_of_isLinearizationStable hs
  omega

/-- Every three-rod, nine-string unit-cylinder configuration `(nineSegrityConfig θ h,
nineSegrityPairs)` admits a non-trivial admissible displacement outside the 6-dimensional
rigid-body motion space `EuclideanGeometry.trivialFlexSubmodule`. -/
theorem nineSegrity_exists_nontrivial_admissible_displacement (θ h : ℝ) :
    ∃ δp : Fin 6 → EuclideanSpace ℝ (Fin 3),
      δp ∉ EuclideanGeometry.trivialFlexSubmodule (nineSegrityConfig θ h) ∧
        IsAdmissibleDisplacement (n := 3) (σ := 9) (nineSegrityConfig θ h)
          nineSegrityPairs δp := by
  by_contra hnone
  have hall : ∀ δp : Fin (2 * 3) → EuclideanSpace ℝ (Fin 3),
      IsAdmissibleDisplacement (n := 3) (σ := 9) (nineSegrityConfig θ h) nineSegrityPairs δp →
      δp ∈ EuclideanGeometry.trivialFlexSubmodule (nineSegrityConfig θ h) := by
    intro δp hδ
    by_contra hnot
    exact hnone ⟨δp, hnot, hδ⟩
  exact nineSegrity_not_isLinearizationStable θ h
    ((forall_mem_trivialFlexSubmodule_iff_isLinearizationStable (n := 3) (σ := 9)
      (not_collinear_nineSegrityConfig θ h)).mp hall)

/-- Infinitesimal twist-and-lift velocity field on the 6 vertices of the 9-segrity, fixing the
three base endpoints $p_r \mapsto 0$ and moving each top endpoint $q_r$ tangentially by angular
rate `dθ` and vertically by rate `dh`. -/
noncomputable def nineSegrityTwistLiftFlex (θ dθ dh : ℝ) :
    Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![0, !₂[-dθ * nineSegrityTop θ 0 0 1, dθ * nineSegrityTop θ 0 0 0, dh],
    0, !₂[-dθ * nineSegrityTop θ 0 1 1, dθ * nineSegrityTop θ 0 1 0, dh],
    0, !₂[-dθ * nineSegrityTop θ 0 2 1, dθ * nineSegrityTop θ 0 2 0, dh]]

/-- Definitional unfolding of `nineSegrityTwistLiftFlex`. -/
theorem nineSegrityTwistLiftFlex_def (θ dθ dh : ℝ) :
    nineSegrityTwistLiftFlex θ dθ dh =
      ![0, !₂[-dθ * nineSegrityTop θ 0 0 1, dθ * nineSegrityTop θ 0 0 0, dh],
        0, !₂[-dθ * nineSegrityTop θ 0 1 1, dθ * nineSegrityTop θ 0 1 0, dh],
        0, !₂[-dθ * nineSegrityTop θ 0 2 1, dθ * nineSegrityTop θ 0 2 0, dh]] := rfl

/-- `nineSegrityTwistLiftFlex` fixes every base endpoint `rodEnd0 r`. -/
@[simp, grind =]
theorem nineSegrityTwistLiftFlex_rodEnd0 (θ dθ dh : ℝ) (r : Fin 3) :
    nineSegrityTwistLiftFlex θ dθ dh (rodEnd0 r) = 0 := by
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [rodEnd0_vals.1]; rfl
  · rw [rodEnd0_vals.2.1]; rfl
  · rw [rodEnd0_vals.2.2]; rfl

/-- Evaluation of `nineSegrityTwistLiftFlex` at top endpoint `rodEnd1 r`. -/
@[simp, grind =]
theorem nineSegrityTwistLiftFlex_rodEnd1 (θ dθ dh : ℝ) (r : Fin 3) :
    nineSegrityTwistLiftFlex θ dθ dh (rodEnd1 r) =
      !₂[-dθ * nineSegrityTop θ 0 r 1, dθ * nineSegrityTop θ 0 r 0, dh] := by
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [rodEnd1_vals.1]; rfl
  · rw [rodEnd1_vals.2.1]; rfl
  · rw [rodEnd1_vals.2.2]; rfl

private lemma fin6_cases (i : Fin 6) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 :=
  (by decide : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) i

private lemma fin9_cases (k : Fin 9) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 :=
  (by decide : ∀ j : Fin 9,
    j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) k

private noncomputable def baseCircleAngle : Fin 3 → ℝ :=
  ![0, 2 * Real.pi / 3, -2 * Real.pi / 3]

private noncomputable def topCircleAngle (θ : ℝ) : Fin 3 → ℝ :=
  ![θ, θ + 2 * Real.pi / 3, θ - 2 * Real.pi / 3]

private lemma nineSegrityBase_eq_circleAngle (r : Fin 3) :
    nineSegrityBase r = !₂[Real.cos (baseCircleAngle r), Real.sin (baseCircleAngle r), 0] := by
  rcases fin3_cases r with rfl | rfl | rfl
  · exact nineSegrityBase_zero_eq_trig
  · exact nineSegrityBase_one_eq_trig
  · exact nineSegrityBase_two_eq_trig

private lemma nineSegrityTop_eq_circleAngle (θ h : ℝ) (r : Fin 3) :
    nineSegrityTop θ h r = !₂[Real.cos (topCircleAngle θ r), Real.sin (topCircleAngle θ r), h] := by
  rcases fin3_cases r with rfl | rfl | rfl <;> rfl

private lemma edgeCovector_base_top_twistLift (θ h dθ dh : ℝ) (r₁ r₂ : Fin 3) :
    edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd0 r₁) (rodEnd1 r₂)
        (nineSegrityTwistLiftFlex θ dθ dh) =
      Real.sin (topCircleAngle θ r₂ - baseCircleAngle r₁) * dθ + h * dh := by
  rw [edgeCovector_apply, edgeVec_def, nineSegrityConfig_rodEnd1, nineSegrityConfig_rodEnd0,
    nineSegrityTwistLiftFlex_rodEnd1, nineSegrityTwistLiftFlex_rodEnd0, sub_zero,
    nineSegrityTop_eq_circleAngle θ h r₂, nineSegrityTop_eq_circleAngle θ 0 r₂,
    nineSegrityBase_eq_circleAngle r₁]
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Real.sin_sub]
  ring

/-- On every rod `(rodEnd0 r, rodEnd1 r)`, `nineSegrityTwistLiftFlex θ dθ dh` has first-order
squared-distance rate `Real.sin θ * dθ + h * dh`. -/
theorem edgeCovector_nineSegrity_rod_twistLiftFlex (θ h dθ dh : ℝ) (r : Fin 3) :
    edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd0 r) (rodEnd1 r)
        (nineSegrityTwistLiftFlex θ dθ dh) =
      Real.sin θ * dθ + h * dh := by
  rw [edgeCovector_base_top_twistLift]
  rcases fin3_cases r with rfl | rfl | rfl
  · simp [topCircleAngle, baseCircleAngle]
  · rw [show topCircleAngle θ 1 - baseCircleAngle 1 = θ by simp [topCircleAngle, baseCircleAngle]]
  · rw [show topCircleAngle θ 2 - baseCircleAngle 2 = θ by
      simp [topCircleAngle, baseCircleAngle]; ring]

/-- `nineSegrityTwistLiftFlex θ dθ dh` annihilates the `edgeCovector` of all three base triangle
cables `(0, 2)`, `(0, 4)`, `(2, 4)` and all three top triangle cables `(1, 3)`, `(1, 5)`,
`(3, 5)`. -/
theorem edgeCovector_nineSegrity_base_top_twistLiftFlex (θ h dθ dh : ℝ) :
    edgeCovector (n := 3) (nineSegrityConfig θ h) 0 2 (nineSegrityTwistLiftFlex θ dθ dh) = 0 ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 0 4 (nineSegrityTwistLiftFlex θ dθ dh) = 0 ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 2 4 (nineSegrityTwistLiftFlex θ dθ dh) = 0 ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 1 3 (nineSegrityTwistLiftFlex θ dθ dh) = 0 ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 1 5 (nineSegrityTwistLiftFlex θ dθ dh) = 0 ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 3 5 (nineSegrityTwistLiftFlex θ dθ dh) = 0 := by
  have hbase : ∀ r₁ r₂ : Fin 3,
      edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd0 r₁) (rodEnd0 r₂)
        (nineSegrityTwistLiftFlex θ dθ dh) = 0 := fun r₁ r₂ ↦ by
    rw [edgeCovector_apply, nineSegrityTwistLiftFlex_rodEnd0, nineSegrityTwistLiftFlex_rodEnd0,
      sub_self, inner_zero_right]
  have htop : ∀ r₁ r₂ : Fin 3,
      edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd1 r₁) (rodEnd1 r₂)
        (nineSegrityTwistLiftFlex θ dθ dh) = 0 := fun r₁ r₂ ↦ by
    rw [edgeCovector_apply, edgeVec_def, nineSegrityConfig_rodEnd1, nineSegrityConfig_rodEnd1,
      nineSegrityTwistLiftFlex_rodEnd1, nineSegrityTwistLiftFlex_rodEnd1,
      nineSegrityTop_eq_circleAngle θ h r₁, nineSegrityTop_eq_circleAngle θ h r₂,
      nineSegrityTop_eq_circleAngle θ 0 r₁, nineSegrityTop_eq_circleAngle θ 0 r₂]
    simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [rodEnd0_vals.1, rodEnd0_vals.2.1] using hbase 0 1
  · simpa only [rodEnd0_vals.1, rodEnd0_vals.2.2] using hbase 0 2
  · simpa only [rodEnd0_vals.2.1, rodEnd0_vals.2.2] using hbase 1 2
  · simpa only [rodEnd1_vals.1, rodEnd1_vals.2.1] using htop 0 1
  · simpa only [rodEnd1_vals.1, rodEnd1_vals.2.2] using htop 0 2
  · simpa only [rodEnd1_vals.2.1, rodEnd1_vals.2.2] using htop 1 2

/-- On all three lateral green cables `(0, 3)`, `(2, 5)`, and `(1, 4)` of `nineSegrityPairs`,
`nineSegrityTwistLiftFlex θ dθ dh` has `edgeCovector` equal to
`Real.sin (θ + 2 * Real.pi / 3) * dθ + h * dh`. -/
theorem edgeCovector_nineSegrity_green_twistLiftFlex (θ h dθ dh : ℝ) :
    edgeCovector (n := 3) (nineSegrityConfig θ h) 0 3 (nineSegrityTwistLiftFlex θ dθ dh) =
        Real.sin (θ + 2 * Real.pi / 3) * dθ + h * dh ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 2 5 (nineSegrityTwistLiftFlex θ dθ dh) =
        Real.sin (θ + 2 * Real.pi / 3) * dθ + h * dh ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 1 4 (nineSegrityTwistLiftFlex θ dθ dh) =
        Real.sin (θ + 2 * Real.pi / 3) * dθ + h * dh := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← rodEnd0_vals.1, ← rodEnd1_vals.2.1, edgeCovector_base_top_twistLift]
    simp [topCircleAngle, baseCircleAngle]
  · rw [← rodEnd0_vals.2.1, ← rodEnd1_vals.2.2, edgeCovector_base_top_twistLift,
      show topCircleAngle θ 2 - baseCircleAngle 1 = (θ + 2 * Real.pi / 3) - 2 * Real.pi by
        simp [topCircleAngle, baseCircleAngle]; ring,
      Real.sin_sub_two_pi]
  · rw [edgeCovector_swap, ← rodEnd0_vals.2.2, ← rodEnd1_vals.1, edgeCovector_base_top_twistLift,
      show topCircleAngle θ 0 - baseCircleAngle 2 = θ + 2 * Real.pi / 3 by
        simp [topCircleAngle, baseCircleAngle]; ring]

/-- Complete `edgeCovector` table of `nineSegrityTwistLiftFlex θ dθ dh` across all 9 cables of
`nineSegrityPairs`. -/
theorem edgeCovector_nineSegrityPairs_twistLiftFlex (θ h dθ dh : ℝ) (k : Fin 9) :
    edgeCovector (n := 3) (nineSegrityConfig θ h)
        (nineSegrityPairs k).1 (nineSegrityPairs k).2 (nineSegrityTwistLiftFlex θ dθ dh) =
      if k = 2 ∨ k = 4 ∨ k = 5 then Real.sin (θ + 2 * Real.pi / 3) * dθ + h * dh else 0 := by
  obtain ⟨hb02, hb04, hb24, ht13, ht15, ht35⟩ :=
    edgeCovector_nineSegrity_base_top_twistLiftFlex θ h dθ dh
  obtain ⟨hg03, hg25, hg14⟩ := edgeCovector_nineSegrity_green_twistLiftFlex θ h dθ dh
  rcases fin9_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa using hb02
  · simpa using hb04
  · simpa using hg03
  · simpa using hb24
  · simpa using hg25
  · simpa using hg14
  · simpa using ht13
  · simpa using ht15
  · simpa using ht35

/-- On all three opposite-chirality lateral blue endpoint pairs `(1, 2)`, `(3, 4)`, and `(0, 5)`,
`nineSegrityTwistLiftFlex θ dθ dh` has `edgeCovector` equal to
`Real.sin (θ - 2 * Real.pi / 3) * dθ + h * dh`. -/
theorem edgeCovector_nineSegrity_blue_twistLiftFlex (θ h dθ dh : ℝ) :
    edgeCovector (n := 3) (nineSegrityConfig θ h) 1 2 (nineSegrityTwistLiftFlex θ dθ dh) =
        Real.sin (θ - 2 * Real.pi / 3) * dθ + h * dh ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 3 4 (nineSegrityTwistLiftFlex θ dθ dh) =
        Real.sin (θ - 2 * Real.pi / 3) * dθ + h * dh ∧
      edgeCovector (n := 3) (nineSegrityConfig θ h) 0 5 (nineSegrityTwistLiftFlex θ dθ dh) =
        Real.sin (θ - 2 * Real.pi / 3) * dθ + h * dh := by
  refine ⟨?_, ?_, ?_⟩
  · rw [edgeCovector_swap, ← rodEnd0_vals.2.1, ← rodEnd1_vals.1, edgeCovector_base_top_twistLift]
    simp [topCircleAngle, baseCircleAngle, sub_eq_add_neg]
  · rw [edgeCovector_swap, ← rodEnd0_vals.2.2, ← rodEnd1_vals.2.1, edgeCovector_base_top_twistLift,
      show topCircleAngle θ 1 - baseCircleAngle 2 = (θ - 2 * Real.pi / 3) + 2 * Real.pi by
        simp [topCircleAngle, baseCircleAngle]; ring,
      Real.sin_add_two_pi]
  · rw [← rodEnd0_vals.1, ← rodEnd1_vals.2.2, edgeCovector_base_top_twistLift]
    simp [topCircleAngle, baseCircleAngle]

/-- Infinitesimal radial squeeze-and-lift velocity field on the 6 vertices of the 9-segrity,
fixing the three base endpoints $p_r \mapsto 0$ and moving each top endpoint $q_r$ radially
inward by `-h` times its horizontal position while lifting in $z$ by $1 - \cos\theta$. -/
noncomputable def nineSegrityRadialSqueezeFlex (θ h : ℝ) :
    Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![0, !₂[-h * nineSegrityTop θ 0 0 0, -h * nineSegrityTop θ 0 0 1, 1 - Real.cos θ],
    0, !₂[-h * nineSegrityTop θ 0 1 0, -h * nineSegrityTop θ 0 1 1, 1 - Real.cos θ],
    0, !₂[-h * nineSegrityTop θ 0 2 0, -h * nineSegrityTop θ 0 2 1, 1 - Real.cos θ]]

/-- Definitional unfolding of `nineSegrityRadialSqueezeFlex`. -/
theorem nineSegrityRadialSqueezeFlex_def (θ h : ℝ) :
    nineSegrityRadialSqueezeFlex θ h =
      ![0, !₂[-h * nineSegrityTop θ 0 0 0, -h * nineSegrityTop θ 0 0 1, 1 - Real.cos θ],
        0, !₂[-h * nineSegrityTop θ 0 1 0, -h * nineSegrityTop θ 0 1 1, 1 - Real.cos θ],
        0, !₂[-h * nineSegrityTop θ 0 2 0, -h * nineSegrityTop θ 0 2 1, 1 - Real.cos θ]] := rfl

/-- `nineSegrityRadialSqueezeFlex` fixes every base endpoint `rodEnd0 r`. -/
@[simp, grind =]
theorem nineSegrityRadialSqueezeFlex_rodEnd0 (θ h : ℝ) (r : Fin 3) :
    nineSegrityRadialSqueezeFlex θ h (rodEnd0 r) = 0 := by
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [rodEnd0_vals.1]; rfl
  · rw [rodEnd0_vals.2.1]; rfl
  · rw [rodEnd0_vals.2.2]; rfl

/-- Evaluation of `nineSegrityRadialSqueezeFlex` at top endpoint `rodEnd1 r`. -/
@[simp, grind =]
theorem nineSegrityRadialSqueezeFlex_rodEnd1 (θ h : ℝ) (r : Fin 3) :
    nineSegrityRadialSqueezeFlex θ h (rodEnd1 r) =
      !₂[-h * nineSegrityTop θ 0 r 0, -h * nineSegrityTop θ 0 r 1, 1 - Real.cos θ] := by
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [rodEnd1_vals.1]; rfl
  · rw [rodEnd1_vals.2.1]; rfl
  · rw [rodEnd1_vals.2.2]; rfl

private lemma edgeCovector_base_top_radialSqueeze (θ h : ℝ) (r₁ r₂ : Fin 3) :
    edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd0 r₁) (rodEnd1 r₂)
        (nineSegrityRadialSqueezeFlex θ h) =
      h * (Real.cos (topCircleAngle θ r₂ - baseCircleAngle r₁) - Real.cos θ) := by
  rw [edgeCovector_apply, edgeVec_def, nineSegrityConfig_rodEnd1, nineSegrityConfig_rodEnd0,
    nineSegrityRadialSqueezeFlex_rodEnd1, nineSegrityRadialSqueezeFlex_rodEnd0, sub_zero,
    nineSegrityTop_eq_circleAngle θ h r₂, nineSegrityTop_eq_circleAngle θ 0 r₂,
    nineSegrityBase_eq_circleAngle r₁]
  simp only [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [Real.cos_sub]
  linear_combination -h * Real.sin_sq_add_cos_sq (topCircleAngle θ r₂)

/-- `nineSegrityRadialSqueezeFlex θ h` annihilates all three rod covectors, annihilates all three
base cable covectors, evaluates to `-3 * h` on all three top cables, and evaluates to
`h * (Real.cos (θ + 2 * Real.pi / 3) - Real.cos θ)` on all three lateral green cables. -/
theorem edgeCovector_nineSegrity_radialSqueezeFlex (θ h : ℝ) :
    (∀ r : Fin 3,
      edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd0 r) (rodEnd1 r)
        (nineSegrityRadialSqueezeFlex θ h) = 0) ∧
    (∀ k : Fin 9,
      edgeCovector (n := 3) (nineSegrityConfig θ h)
          (nineSegrityPairs k).1 (nineSegrityPairs k).2 (nineSegrityRadialSqueezeFlex θ h) =
        if k = 2 ∨ k = 4 ∨ k = 5 then h * (Real.cos (θ + 2 * Real.pi / 3) - Real.cos θ)
        else if k = 6 ∨ k = 7 ∨ k = 8 then -3 * h else 0) := by
  have hrod : ∀ r : Fin 3,
      edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd0 r) (rodEnd1 r)
        (nineSegrityRadialSqueezeFlex θ h) = 0 := fun r ↦ by
    rw [edgeCovector_base_top_radialSqueeze]
    rcases fin3_cases r with rfl | rfl | rfl
    · simp [topCircleAngle, baseCircleAngle]
    · rw [show topCircleAngle θ 1 - baseCircleAngle 1 = θ by simp [topCircleAngle, baseCircleAngle],
        sub_self, mul_zero]
    · rw [show topCircleAngle θ 2 - baseCircleAngle 2 = θ by
        simp [topCircleAngle, baseCircleAngle]; ring,
        sub_self, mul_zero]
  have hbase : ∀ r₁ r₂ : Fin 3,
      edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd0 r₁) (rodEnd0 r₂)
        (nineSegrityRadialSqueezeFlex θ h) = 0 := fun r₁ r₂ ↦ by
    rw [edgeCovector_apply, nineSegrityRadialSqueezeFlex_rodEnd0,
      nineSegrityRadialSqueezeFlex_rodEnd0, sub_self, inner_zero_right]
  have htop : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
      edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd1 r₁) (rodEnd1 r₂)
        (nineSegrityRadialSqueezeFlex θ h) = -3 * h := fun r₁ r₂ hne ↦ by
    have hdiff : nineSegrityRadialSqueezeFlex θ h (rodEnd1 r₂) -
        nineSegrityRadialSqueezeFlex θ h (rodEnd1 r₁) =
          (-h) • (nineSegrityTop θ h r₂ - nineSegrityTop θ h r₁) := by
      rw [nineSegrityRadialSqueezeFlex_rodEnd1, nineSegrityRadialSqueezeFlex_rodEnd1,
        nineSegrityTop_eq_circleAngle θ h r₁, nineSegrityTop_eq_circleAngle θ h r₂,
        nineSegrityTop_eq_circleAngle θ 0 r₁, nineSegrityTop_eq_circleAngle θ 0 r₂]
      ext c
      rcases fin3_cases c with rfl | rfl | rfl <;> simp <;> ring
    rw [edgeCovector_apply, edgeVec_def, nineSegrityConfig_rodEnd1, nineSegrityConfig_rodEnd1,
      hdiff, real_inner_smul_right, real_inner_self_eq_norm_sq,
      sqDist_nineSegrityTop θ h hne.symm]
    ring
  refine ⟨hrod, fun k ↦ ?_⟩
  rcases fin9_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [← rodEnd0_vals.1, ← rodEnd0_vals.2.1] using hbase 0 1
  · simpa [← rodEnd0_vals.1, ← rodEnd0_vals.2.2] using hbase 0 2
  · simp only [nineSegrityPairs_two, true_or, ↓reduceIte]
    rw [← rodEnd0_vals.1, ← rodEnd1_vals.2.1, edgeCovector_base_top_radialSqueeze]
    simp [topCircleAngle, baseCircleAngle]
  · simpa [← rodEnd0_vals.2.1, ← rodEnd0_vals.2.2] using hbase 1 2
  · have hite : ((4 : Fin 9) = 2 ∨ (4 : Fin 9) = 4 ∨ (4 : Fin 9) = 5) := Or.inr (Or.inl rfl)
    rw [nineSegrityPairs_four, ite_eq_left_of_eq_true _ _ (eq_true hite),
      ← rodEnd0_vals.2.1, ← rodEnd1_vals.2.2, edgeCovector_base_top_radialSqueeze,
      show topCircleAngle θ 2 - baseCircleAngle 1 = (θ + 2 * Real.pi / 3) - 2 * Real.pi by
        simp [topCircleAngle, baseCircleAngle]; ring,
      Real.cos_sub_two_pi]
  · have hite : ((5 : Fin 9) = 2 ∨ (5 : Fin 9) = 4 ∨ (5 : Fin 9) = 5) := Or.inr (Or.inr rfl)
    rw [nineSegrityPairs_five, ite_eq_left_of_eq_true _ _ (eq_true hite),
      edgeCovector_swap, ← rodEnd0_vals.2.2, ← rodEnd1_vals.1,
      edgeCovector_base_top_radialSqueeze,
      show topCircleAngle θ 0 - baseCircleAngle 2 = θ + 2 * Real.pi / 3 by
        simp [topCircleAngle, baseCircleAngle]; ring]
  · simpa [← rodEnd1_vals.1, ← rodEnd1_vals.2.1] using htop 0 1 (by decide)
  · simpa [← rodEnd1_vals.1, ← rodEnd1_vals.2.2] using htop 0 2 (by decide)
  · simpa [← rodEnd1_vals.2.1, ← rodEnd1_vals.2.2] using htop 1 2 (by decide)

/-- Explicit 3-fold symmetric self-stress weights on the 9-segrity at $\theta = 7\pi/6$:
`Real.sqrt 3` on the 3 base and 3 top cables and `3` on the 3 lateral green cables. -/
noncomputable def nineSegritySelfStressStrings : Fin 9 → ℝ :=
  ![Real.sqrt 3, Real.sqrt 3, 3, Real.sqrt 3, 3, 3, Real.sqrt 3, Real.sqrt 3, Real.sqrt 3]

/-- Definitional unfolding of `nineSegritySelfStressStrings`. -/
theorem nineSegritySelfStressStrings_def :
    nineSegritySelfStressStrings =
      ![Real.sqrt 3, Real.sqrt 3, 3, Real.sqrt 3, 3, 3, Real.sqrt 3, Real.sqrt 3, Real.sqrt 3] :=
  rfl

/-- Every string weight in `nineSegritySelfStressStrings` is strictly positive. -/
theorem nineSegritySelfStressStrings_pos (k : Fin 9) :
    0 < nineSegritySelfStressStrings k := by
  have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rcases fin9_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · dsimp only [nineSegritySelfStressStrings, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      positivity

private theorem nineSegrity_explicit_selfStress_at_seven_pi_div_six (h : ℝ) :
    ∑ r : Fin 3,
        (![(-3 : ℝ), -3, -3] r) •
          edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h) (rodEnd0 r) (rodEnd1 r) +
      ∑ k : Fin 9,
        nineSegritySelfStressStrings k •
          edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h)
            (nineSegrityPairs k).1 (nineSegrityPairs k).2 = 0 := by
  have hp0 : nineSegrityConfig (7 * Real.pi / 6) h 0 = !₂[1, 0, 0] := rfl
  have hp1 : nineSegrityConfig (7 * Real.pi / 6) h 1 = !₂[-Real.sqrt 3 / 2, -1 / 2, h] := by
    rw [nineSegrityConfig_one,
      show 7 * Real.pi / 6 = Real.pi / 6 + Real.pi by ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_six, Real.sin_pi_div_six,
      neg_div, neg_div]
  have hp2 : nineSegrityConfig (7 * Real.pi / 6) h 2 = !₂[-1 / 2, Real.sqrt 3 / 2, 0] := rfl
  have hp3 : nineSegrityConfig (7 * Real.pi / 6) h 3 = !₂[Real.sqrt 3 / 2, -1 / 2, h] := by
    rw [nineSegrityConfig_three,
      show 7 * Real.pi / 6 + 2 * Real.pi / 3 = 2 * Real.pi - Real.pi / 6 by ring,
      Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_pi_div_six, Real.sin_pi_div_six,
      neg_div]
  have hp4 : nineSegrityConfig (7 * Real.pi / 6) h 4 = !₂[-1 / 2, -Real.sqrt 3 / 2, 0] := rfl
  have hp5 : nineSegrityConfig (7 * Real.pi / 6) h 5 = !₂[0, 1, h] := by
    rw [nineSegrityConfig_five,
      show 7 * Real.pi / 6 - 2 * Real.pi / 3 = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine LinearMap.ext fun δp ↦ ?_
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    LinearMap.zero_apply, Fin.sum_univ_three]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  change (-3) * edgeCovector (n := 3) _ 0 1 δp + (-3) * edgeCovector (n := 3) _ 2 3 δp +
      (-3) * edgeCovector (n := 3) _ 4 5 δp +
    (Real.sqrt 3 * edgeCovector (n := 3) _ 0 2 δp +
      (Real.sqrt 3 * edgeCovector (n := 3) _ 0 4 δp +
      (3 * edgeCovector (n := 3) _ 0 3 δp +
      (Real.sqrt 3 * edgeCovector (n := 3) _ 2 4 δp +
      (3 * edgeCovector (n := 3) _ 2 5 δp +
      (3 * edgeCovector (n := 3) _ 1 4 δp +
      (Real.sqrt 3 * edgeCovector (n := 3) _ 1 3 δp +
      (Real.sqrt 3 * edgeCovector (n := 3) _ 1 5 δp +
        Real.sqrt 3 * edgeCovector (n := 3) _ 3 5 δp)))))))) = 0
  simp only [edgeCovector_apply, edgeVec_def, hp0, hp1, hp2, hp3, hp4, hp5,
    PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination
    (-(3 / 2 : ℝ) * δp 1 0 + (3 / 2 : ℝ) * δp 2 1 +
      (3 / 2 : ℝ) * δp 3 0 - (3 / 2 : ℝ) * δp 4 1) * hsq3

/-- Exact equilibrium angle classification of the 3D 9-segrity on $[0, 2\pi)$: for every nonzero
height $h \ne 0$ and twist angle $\theta \in [0, 2\pi)$, `(nineSegrityConfig θ h, nineSegrityPairs)`
admits a strictly positive string self-stress (`HasPositiveStringSelfStress`) if and only if
$\theta = 7\pi/6$ ($210^\circ$). -/
theorem nineSegrity_hasPositiveStringSelfStress_iff_Ico {θ h : ℝ} (hh : h ≠ 0)
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    HasPositiveStringSelfStress (n := 3) (σ := 9) (nineSegrityConfig θ h) nineSegrityPairs ↔
      θ = 7 * Real.pi / 6 := by
  constructor
  · rintro ⟨ρ, a, ha_pos, hsum⟩
    have htwist := congrArg
      (fun φ : Module.Dual ℝ _ ↦ φ (nineSegrityTwistLiftFlex θ h (-Real.sin θ))) hsum
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at htwist
    have hrod0 : ∑ r : Fin 3, ρ r *
        edgeCovector (n := 3) (nineSegrityConfig θ h) (rodEnd0 r) (rodEnd1 r)
          (nineSegrityTwistLiftFlex θ h (-Real.sin θ)) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by
        rw [edgeCovector_nineSegrity_rod_twistLiftFlex]; ring
    rw [hrod0, zero_add] at htwist
    simp_rw [edgeCovector_nineSegrityPairs_twistLiftFlex θ h h (-Real.sin θ)] at htwist
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at htwist
    norm_num at htwist
    have ha_green_pos : 0 < a 2 + a 4 + a 5 := by
      linarith [ha_pos 2, ha_pos 4, ha_pos 5]
    have hsin_eq : 2 * Real.sin (θ + 2 * Real.pi / 3) = 2 * Real.sin θ := by
      have hprod : (a 2 + a 4 + a 5) * h *
          (Real.sin (θ + 2 * Real.pi / 3) - Real.sin θ) = 0 := by linarith [htwist]
      have h1 : (a 2 + a 4 + a 5) * h ≠ 0 := mul_ne_zero ha_green_pos.ne' hh
      have h2 := (mul_eq_zero.mp hprod).resolve_left h1
      linarith
    rcases (green_red_theta_deriv_eq_iff_Ico hθ).mp hsin_eq with hQ | hP
    · exfalso
      subst hQ
      obtain ⟨hrod_sq, hstr_sq⟩ := edgeCovector_nineSegrity_radialSqueezeFlex (Real.pi / 6) h
      have hsqueeze := congrArg
        (fun φ : Module.Dual ℝ _ ↦ φ (nineSegrityRadialSqueezeFlex (Real.pi / 6) h)) hsum
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] at hsqueeze
      have hrod_z : ∑ r : Fin 3, ρ r *
          edgeCovector (n := 3) (nineSegrityConfig (Real.pi / 6) h) (rodEnd0 r) (rodEnd1 r)
            (nineSegrityRadialSqueezeFlex (Real.pi / 6) h) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by rw [hrod_sq r, mul_zero]
      rw [hrod_z, zero_add] at hsqueeze
      simp_rw [hstr_sq] at hsqueeze
      have hcos5 : Real.cos (Real.pi / 6 + 2 * Real.pi / 3) - Real.cos (Real.pi / 6) =
          -Real.sqrt 3 := by
        rw [show Real.pi / 6 + 2 * Real.pi / 3 = Real.pi - Real.pi / 6 by ring,
          Real.cos_pi_sub, Real.cos_pi_div_six]; ring
      rw [hcos5] at hsqueeze
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hsqueeze
      norm_num at hsqueeze
      have hpos_sum : 0 < (a 2 + a 4 + a 5) * Real.sqrt 3 + 3 * (a 6 + a 7 + a 8) := by
        have hs3 : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have htop_pos : 0 < a 6 + a 7 + a 8 := by linarith [ha_pos 6, ha_pos 7, ha_pos 8]
        positivity
      have hmul0 : h * ((a 2 + a 4 + a 5) * Real.sqrt 3 + 3 * (a 6 + a 7 + a 8)) = 0 := by
        linarith [hsqueeze]
      exact hpos_sum.ne' ((mul_eq_zero.mp hmul0).resolve_left hh)
    · exact hP
  · rintro rfl
    exact ⟨![-3, -3, -3], nineSegritySelfStressStrings, nineSegritySelfStressStrings_pos,
      nineSegrity_explicit_selfStress_at_seven_pi_div_six h⟩

/-- Static equilibrium of the 9-segrity at $\theta = 7\pi/6$ for any nonzero height $h \ne 0$:
compressive rod forces $c_r = 3 m_{2r,2r+1} > 0$ (corresponding to rod self-stress scalars
$\rho_r = -3 < 0$) and symmetric positive string tensions $t_{i,j} = a_k m_{i,j} > 0$ satisfy
vertex force balance `IsInStaticEquilibrium`. -/
theorem nineSegrity_staticEquilibrium_at_seven_pi_div_six {h : ℝ} (hh : h ≠ 0) :
    (∀ r : Fin 3,
      0 < 3 * edgeModulus (n := 3)
        (nineSegrityConfig (7 * Real.pi / 6) h) (rodEnd0 r) (rodEnd1 r)) ∧
    ∃ t : Fin 6 → Fin 6 → ℝ, (∀ i j, t j i = t i j) ∧
      (∀ k : Fin 9, 0 < t (nineSegrityPairs k).1 (nineSegrityPairs k).2) ∧
      IsInStaticEquilibrium (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h) nineSegrityPairs
        (fun r ↦ 3 * edgeModulus (n := 3)
          (nineSegrityConfig (7 * Real.pi / 6) h) (rodEnd0 r) (rodEnd1 r))
        t := by
  let p : Fin (2 * 3) → EuclideanSpace ℝ (Fin 3) := nineSegrityConfig (7 * Real.pi / 6) h
  have hp_inj := nineSegrityConfig_injective_of_ne_zero (7 * Real.pi / 6) hh
  have hrod_pos : ∀ r : Fin 3, 0 < edgeModulus (n := 3) p (rodEnd0 r) (rodEnd1 r) := fun r ↦
    edgeModulus_pos_iff.mpr fun heq ↦ rodEnd0_ne_rodEnd1 r r (hp_inj heq)
  have hstr_pos : ∀ k : Fin 9,
      0 < edgeModulus (n := 3) p (nineSegrityPairs k).1 (nineSegrityPairs k).2 := fun k ↦
    edgeModulus_pos_iff.mpr fun heq ↦ (nineSegrityPairs_distinctRod k).ne (hp_inj heq)
  classical
  let t : Fin 6 → Fin 6 → ℝ := fun i j ↦
    ∑ k : Fin 9,
      if s(i, j) = s((nineSegrityPairs k).1, (nineSegrityPairs k).2) then
        nineSegritySelfStressStrings k *
          edgeModulus (n := 3) p (nineSegrityPairs k).1 (nineSegrityPairs k).2
      else 0
  have ht_sym : ∀ i j, t j i = t i j := fun i j ↦ by simp only [t, Sym2.eq_swap]
  have ht_val : ∀ k : Fin 9,
      t (nineSegrityPairs k).1 (nineSegrityPairs k).2 =
        nineSegritySelfStressStrings k *
          edgeModulus (n := 3) p (nineSegrityPairs k).1 (nineSegrityPairs k).2 := fun k ↦ by
    dsimp only [t]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'
      have hne : s((nineSegrityPairs k).1, (nineSegrityPairs k).2) ≠
          s((nineSegrityPairs k').1, (nineSegrityPairs k').2) :=
        fun heq ↦ hk' (nineSegrityPairs_sym2_injective heq).symm
      rw [ite_eq_right_of_eq_false _ _ (eq_false hne)]
    · intro habs; exact (habs (Finset.mem_univ k)).elim
  refine ⟨fun r ↦ mul_pos (by norm_num) (hrod_pos r), t, ht_sym, fun k ↦ ?_, ?_⟩
  · rw [ht_val k]
    exact mul_pos (nineSegritySelfStressStrings_pos k) (hstr_pos k)
  · rw [isInStaticEquilibrium_iff_selfStressCovector_eq_zero p nineSegrityPairs
      nineSegrityPairs_distinctRod nineSegrityPairs_sym2_injective _ t ht_sym]
    have hrod_dens : ∀ r : Fin 3,
        -rodForceDensity p (fun r ↦ 3 * edgeModulus (n := 3) p (rodEnd0 r) (rodEnd1 r)) r =
          ![(-3 : ℝ), -3, -3] r := fun r ↦ by
      rw [rodForceDensity_def, mul_div_cancel_right₀ _ (hrod_pos r).ne']
      rcases fin3_cases r with rfl | rfl | rfl <;> rfl
    have hstr_dens : ∀ k : Fin 9,
        stringForceDensity p t (nineSegrityPairs k).1 (nineSegrityPairs k).2 =
          nineSegritySelfStressStrings k := fun k ↦ by
      rw [stringForceDensity_def, ht_val k, mul_div_cancel_right₀ _ (hstr_pos k).ne']
    dsimp only [p] at hrod_dens hstr_dens ⊢
    simpa only [hrod_dens, hstr_dens] using nineSegrity_explicit_selfStress_at_seven_pi_div_six h

/-! ### Part 2: Swinging mode at $\theta = 7\pi/6$ and impossibility of 10th-cable stabilization -/

/-- The canonical first-order swinging flex of the 9-segrity at $\theta_P = 7\pi/6$ ($210^\circ$),
obtained by specializing `nineSegrityTwistLiftFlex` along the degenerate rod-green tangent direction
$(\delta\theta, \delta h) = (2h, 1)$ while keeping all three base vertices fixed. -/
noncomputable def nineSegritySwingingFlex (h : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  nineSegrityTwistLiftFlex (7 * Real.pi / 6) (2 * h) 1

/-- Definitional unfolding of `nineSegritySwingingFlex`. -/
theorem nineSegritySwingingFlex_def (h : ℝ) :
    nineSegritySwingingFlex h = nineSegrityTwistLiftFlex (7 * Real.pi / 6) (2 * h) 1 := rfl

/-- `nineSegritySwingingFlex` fixes every base endpoint `rodEnd0 r`. -/
@[simp, grind =]
theorem nineSegritySwingingFlex_rodEnd0 (h : ℝ) (r : Fin 3) :
    nineSegritySwingingFlex h (rodEnd0 r) = 0 :=
  nineSegrityTwistLiftFlex_rodEnd0 (7 * Real.pi / 6) (2 * h) 1 r

/-- Evaluation of `nineSegritySwingingFlex` at top endpoint `rodEnd1 r`. -/
@[simp, grind =]
theorem nineSegritySwingingFlex_rodEnd1 (h : ℝ) (r : Fin 3) :
    nineSegritySwingingFlex h (rodEnd1 r) =
      !₂[-(2 * h) * nineSegrityTop (7 * Real.pi / 6) 0 r 1,
        (2 * h) * nineSegrityTop (7 * Real.pi / 6) 0 r 0, 1] :=
  nineSegrityTwistLiftFlex_rodEnd1 (7 * Real.pi / 6) (2 * h) 1 r

/-- For every height $h \in \mathbb{R}$, `nineSegritySwingingFlex h` fixes all three base
endpoints, is nonzero, lies strictly outside `EuclideanGeometry.trivialFlexSubmodule`, and
annihilates all 3 rod covectors and all 9 string covectors of the $\theta = 7\pi/6$ 9-segrity. -/
theorem nineSegritySwingingFlex_annihilates_all (h : ℝ) :
    (∀ r : Fin 3, nineSegritySwingingFlex h (rodEnd0 r) = 0) ∧
    nineSegritySwingingFlex h ≠ 0 ∧
    nineSegritySwingingFlex h ∉
      EuclideanGeometry.trivialFlexSubmodule (nineSegrityConfig (7 * Real.pi / 6) h) ∧
    (∀ r : Fin 3,
      edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h) (rodEnd0 r) (rodEnd1 r)
        (nineSegritySwingingFlex h) = 0) ∧
    (∀ k : Fin 9,
      edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h)
        (nineSegrityPairs k).1 (nineSegrityPairs k).2 (nineSegritySwingingFlex h) = 0) := by
  have hne : nineSegritySwingingFlex h ≠ 0 := by
    intro hz
    have h12 := congrArg (fun f : Fin 6 → EuclideanSpace ℝ (Fin 3) ↦ f (rodEnd1 (0 : Fin 3)) 2) hz
    rw [nineSegritySwingingFlex_rodEnd1] at h12
    norm_num at h12
  have hnot_triv : nineSegritySwingingFlex h ∉
      EuclideanGeometry.trivialFlexSubmodule (nineSegrityConfig (7 * Real.pi / 6) h) := by
    intro hmem
    have hcol : ¬ Collinear ℝ
        ({nineSegrityConfig (7 * Real.pi / 6) h (rodEnd0 (0 : Fin 3)),
          nineSegrityConfig (7 * Real.pi / 6) h (rodEnd0 (1 : Fin 3)),
          nineSegrityConfig (7 * Real.pi / 6) h (rodEnd0 (2 : Fin 3))} :
          Set (EuclideanSpace ℝ (Fin 3))) := by
      simpa only [nineSegrityConfig_rodEnd0] using not_collinear_nineSegrityBase_triple
    exact hne (eq_zero_of_mem_trivialFlexSubmodule_of_fixed_triple hmem hcol
      (nineSegritySwingingFlex_rodEnd0 h 0)
      (nineSegritySwingingFlex_rodEnd0 h 1)
      (nineSegritySwingingFlex_rodEnd0 h 2))
  have hrod : ∀ r : Fin 3,
      edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h) (rodEnd0 r) (rodEnd1 r)
        (nineSegritySwingingFlex h) = 0 := fun r ↦ by
    rw [nineSegritySwingingFlex_def, edgeCovector_nineSegrity_rod_twistLiftFlex]
    linear_combination h * two_mul_sin_seven_pi_div_six
  have hstr : ∀ k : Fin 9,
      edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h)
        (nineSegrityPairs k).1 (nineSegrityPairs k).2 (nineSegritySwingingFlex h) = 0 := fun k ↦ by
    rw [nineSegritySwingingFlex_def, edgeCovector_nineSegrityPairs_twistLiftFlex]
    have hgreen0 : Real.sin (7 * Real.pi / 6 + 2 * Real.pi / 3) * (2 * h) + h * 1 = 0 := by
      linear_combination h * two_mul_sin_seven_pi_div_six_add_two_pi_div_three
    rw [hgreen0, ite_self]
  exact ⟨nineSegritySwingingFlex_rodEnd0 h, hne, hnot_triv, hrod, hstr⟩

/-- Ten-string family obtained by appending any tenth candidate cable `e₁₀` to
`nineSegrityPairs`. -/
def nineSegrityPlusCable (e₁₀ : Fin 6 × Fin 6) : Fin 10 → Fin 6 × Fin 6 :=
  Fin.snoc nineSegrityPairs e₁₀

/-- Definitional unfolding of `nineSegrityPlusCable`. -/
theorem nineSegrityPlusCable_def (e₁₀ : Fin 6 × Fin 6) :
    nineSegrityPlusCable e₁₀ = Fin.snoc nineSegrityPairs e₁₀ := rfl

/-- Evaluation of `nineSegrityPlusCable e₁₀` on the original nine cables `Fin.castSucc k`. -/
@[simp, grind =]
theorem nineSegrityPlusCable_castSucc (e₁₀ : Fin 6 × Fin 6) (k : Fin 9) :
    nineSegrityPlusCable e₁₀ (Fin.castSucc k) = nineSegrityPairs k := by
  rw [nineSegrityPlusCable_def]; simp

/-- Evaluation of `nineSegrityPlusCable e₁₀` on the tenth cable `Fin.last 9`. -/
@[simp, grind =]
theorem nineSegrityPlusCable_last (e₁₀ : Fin 6 × Fin 6) :
    nineSegrityPlusCable e₁₀ (Fin.last 9) = e₁₀ := rfl

/-- Adding any single tenth cable `e₁₀` to the $\theta = 7\pi/6$ 9-segrity still admits a
non-trivial fixed-base admissible displacement (either `nineSegritySwingingFlex h` or
`-nineSegritySwingingFlex h`). -/
theorem nineSegrity_add_tenth_cable_admits_fixedBase_flex (h : ℝ) (e₁₀ : Fin 6 × Fin 6) :
    ∃ δp : Fin 6 → EuclideanSpace ℝ (Fin 3),
      (δp = nineSegritySwingingFlex h ∨ δp = -nineSegritySwingingFlex h) ∧
      (∀ r : Fin 3, δp (rodEnd0 r) = 0) ∧
      δp ∉ EuclideanGeometry.trivialFlexSubmodule (nineSegrityConfig (7 * Real.pi / 6) h) ∧
      IsAdmissibleDisplacement (n := 3) (σ := 10)
        (nineSegrityConfig (7 * Real.pi / 6) h) (nineSegrityPlusCable e₁₀) δp := by
  obtain ⟨hfix, -, hnot_triv, hrod, hstr⟩ := nineSegritySwingingFlex_annihilates_all h
  let p : Fin (2 * 3) → EuclideanSpace ℝ (Fin 3) := nineSegrityConfig (7 * Real.pi / 6) h
  rcases le_or_gt (edgeCovector (n := 3) p e₁₀.1 e₁₀.2 (nineSegritySwingingFlex h)) 0 with hs | hs
  · refine ⟨nineSegritySwingingFlex h, Or.inl rfl, hfix, hnot_triv,
      isAdmissibleDisplacement_iff.mpr ⟨hrod, fun k ↦ ?_⟩⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simpa only [nineSegrityPlusCable_last] using hs
    · simpa only [nineSegrityPlusCable_castSucc] using le_of_eq (hstr j)
  · have hnot_neg : -nineSegritySwingingFlex h ∉
        EuclideanGeometry.trivialFlexSubmodule p := fun hmem ↦
      hnot_triv (neg_neg (nineSegritySwingingFlex h) ▸ Submodule.neg_mem _ hmem)
    refine ⟨-nineSegritySwingingFlex h, Or.inr rfl,
      fun r ↦ by simp [hfix r], hnot_neg,
      isAdmissibleDisplacement_iff.mpr ⟨fun r ↦ by rw [map_neg, hrod r, neg_zero], fun k ↦ ?_⟩⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simp only [nineSegrityPlusCable_last, map_neg]
      linarith
    · simp only [nineSegrityPlusCable_castSucc, map_neg, hstr j, neg_zero, le_refl]

/-- Adding any single tenth cable `e₁₀` to the $\theta = 7\pi/6$ 9-segrity never produces a
linearization-stable tensegrity. -/
theorem nineSegrity_add_tenth_cable_not_isLinearizationStable (h : ℝ) (e₁₀ : Fin 6 × Fin 6) :
    ¬ IsLinearizationStable (n := 3) (σ := 10)
      (nineSegrityConfig (7 * Real.pi / 6) h) (nineSegrityPlusCable e₁₀) := by
  intro hstab
  obtain ⟨δp, -, -, hnot_triv, hadm⟩ := nineSegrity_add_tenth_cable_admits_fixedBase_flex h e₁₀
  exact hnot_triv (mem_trivialFlexSubmodule_of_isLinearizationStable (n := 3) (σ := 10)
    (not_collinear_nineSegrityConfig (7 * Real.pi / 6) h) hstab hadm)

/-- Structural dichotomy for any tenth cable `e₁₀` added to the $\theta = 7\pi/6$ 9-segrity: either
the 10-cable system still fails `HasFullConstraintRank`, or in every self-stress `(ρ, a)` the
tenth cable necessarily carries zero tension (`a (Fin.last 9) = 0`). -/
theorem nineSegrity_add_tenth_cable_zero_tension_or_rank_deficient (h : ℝ)
    (e₁₀ : Fin 6 × Fin 6) :
    ¬ HasFullConstraintRank (n := 3) (σ := 10)
        (nineSegrityConfig (7 * Real.pi / 6) h) (nineSegrityPlusCable e₁₀) ∨
      ∀ (ρ : Fin 3 → ℝ) (a : Fin 10 → ℝ),
        ∑ r : Fin 3,
            ρ r • edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h)
              (rodEnd0 r) (rodEnd1 r) +
          ∑ k : Fin 10,
            a k • edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h)
              (nineSegrityPlusCable e₁₀ k).1 (nineSegrityPlusCable e₁₀ k).2 = 0 →
        a (Fin.last 9) = 0 := by
  let p : Fin (2 * 3) → EuclideanSpace ℝ (Fin 3) := nineSegrityConfig (7 * Real.pi / 6) h
  by_cases hrank : HasFullConstraintRank (n := 3) (σ := 10) p (nineSegrityPlusCable e₁₀)
  · right
    obtain ⟨-, -, hnot_triv, hrod, hstr⟩ := nineSegritySwingingFlex_annihilates_all h
    have he10_ne : edgeCovector (n := 3) p e₁₀.1 e₁₀.2 (nineSegritySwingingFlex h) ≠ 0 := by
      intro he0
      apply hnot_triv
      refine mem_trivialFlexSubmodule_of_hasFullConstraintRank (n := 3) (σ := 10)
        (not_collinear_nineSegrityConfig (7 * Real.pi / 6) h) hrank hrod fun k ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simpa only [nineSegrityPlusCable_last] using he0
      · simpa only [nineSegrityPlusCable_castSucc] using hstr j
    intro ρ a hself
    have heval := congrArg (fun φ : Module.Dual ℝ _ ↦ φ (nineSegritySwingingFlex h)) hself
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.zero_apply] at heval
    have hrod_sum : ∑ r : Fin 3, ρ r *
        edgeCovector (n := 3) p (rodEnd0 r) (rodEnd1 r) (nineSegritySwingingFlex h) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hrod r, mul_zero]
    rw [hrod_sum, zero_add, Fin.sum_univ_castSucc] at heval
    have hinit_sum : ∑ j : Fin 9, a (Fin.castSucc j) *
        edgeCovector (n := 3) p (nineSegrityPlusCable e₁₀ (Fin.castSucc j)).1
          (nineSegrityPlusCable e₁₀ (Fin.castSucc j)).2 (nineSegritySwingingFlex h) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [nineSegrityPlusCable_castSucc, hstr j, mul_zero]
    rw [hinit_sum, zero_add, nineSegrityPlusCable_last] at heval
    exact (mul_eq_zero.mp heval).resolve_right he10_ne
  · exact Or.inl hrank

/-- Twelve-cable endpoint family adjoining all three opposite-chirality lateral blue cables
`(1, 2)`, `(3, 4)`, and `(0, 5)` ($(q_0, p_1)$, $(q_1, p_2)$, $(p_0, q_2)$) to
`nineSegrityPairs`. -/
def nineSegrityPlusThreeBluePairs : Fin 12 → Fin 6 × Fin 6 :=
  ![(0, 2), (0, 4), (0, 3), (2, 4), (2, 5), (1, 4), (1, 3), (1, 5), (3, 5),
    (1, 2), (3, 4), (0, 5)]

/-- Definitional unfolding of `nineSegrityPlusThreeBluePairs`. -/
theorem nineSegrityPlusThreeBluePairs_def :
    nineSegrityPlusThreeBluePairs =
      ![(0, 2), (0, 4), (0, 3), (2, 4), (2, 5), (1, 4), (1, 3), (1, 5), (3, 5),
        (1, 2), (3, 4), (0, 5)] := rfl

/-- Every cable in `nineSegrityPlusThreeBluePairs` joins endpoints on distinct rods with `i < j`. -/
theorem nineSegrityPlusThreeBluePairs_distinctRod (k : Fin 12) :
    IsDistinctRodPair (n := 3) (nineSegrityPlusThreeBluePairs k) := by
  fin_cases k <;>
    simp [isDistinctRodPair_iff, nineSegrityPlusThreeBluePairs_def, Fin.ext_iff, val_rodOfVertex]

/-- The 12 unordered string pairs in `nineSegrityPlusThreeBluePairs` are pairwise distinct. -/
theorem nineSegrityPlusThreeBluePairs_sym2_injective :
    Function.Injective fun k : Fin 12 ↦
      s((nineSegrityPlusThreeBluePairs k).1, (nineSegrityPlusThreeBluePairs k).2) := by
  intro k₁ k₂ h
  fin_cases k₁ <;> fin_cases k₂ <;> simp [nineSegrityPlusThreeBluePairs_def] at h ⊢

private lemma fin12_cases (k : Fin 12) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 :=
  (by decide : ∀ j : Fin 12, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11) k

/-- Over-constraining the $\theta = 7\pi/6$ 9-segrity (`h > 0`) with all three opposite-chirality
blue lateral cables still fails to stabilize the structure at first order: the leftward tangent
swing `-nineSegritySwingingFlex h` ($\delta\theta = -2h < 0$) fixes the base, lies outside
`trivialFlexSubmodule`, keeps all 3 rods and all 9 original cables at zero first-order rate, and
strictly slackens all 3 blue cables at rate `-3 * h < 0`. -/
theorem nineSegrity_add_three_blue_cables_slackens_and_unstable {h : ℝ} (hh : 0 < h) :
    (∀ r : Fin 3, (-nineSegritySwingingFlex h) (rodEnd0 r) = 0) ∧
    -nineSegritySwingingFlex h ∉
      EuclideanGeometry.trivialFlexSubmodule (nineSegrityConfig (7 * Real.pi / 6) h) ∧
    edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h) 1 2
        (-nineSegritySwingingFlex h) = -3 * h ∧
    edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h) 3 4
        (-nineSegritySwingingFlex h) = -3 * h ∧
    edgeCovector (n := 3) (nineSegrityConfig (7 * Real.pi / 6) h) 0 5
        (-nineSegritySwingingFlex h) = -3 * h ∧
    -3 * h < 0 ∧
    IsAdmissibleDisplacement (n := 3) (σ := 12) (nineSegrityConfig (7 * Real.pi / 6) h)
      nineSegrityPlusThreeBluePairs (-nineSegritySwingingFlex h) ∧
    ¬ IsLinearizationStable (n := 3) (σ := 12) (nineSegrityConfig (7 * Real.pi / 6) h)
      nineSegrityPlusThreeBluePairs := by
  obtain ⟨hfix, -, hnot_triv, hrod, hstr⟩ := nineSegritySwingingFlex_annihilates_all h
  obtain ⟨hb12, hb34, hb05⟩ :=
    edgeCovector_nineSegrity_blue_twistLiftFlex (7 * Real.pi / 6) h (2 * h) 1
  have hblue_val : Real.sin (7 * Real.pi / 6 - 2 * Real.pi / 3) * (2 * h) + h * 1 = 3 * h := by
    rw [show 7 * Real.pi / 6 - 2 * Real.pi / 3 = Real.pi / 2 by ring, Real.sin_pi_div_two]; ring
  rw [← nineSegritySwingingFlex_def, hblue_val] at hb12 hb34 hb05
  have hnot_neg : -nineSegritySwingingFlex h ∉
      EuclideanGeometry.trivialFlexSubmodule (nineSegrityConfig (7 * Real.pi / 6) h) := fun hmem ↦
    hnot_triv (neg_neg (nineSegritySwingingFlex h) ▸ Submodule.neg_mem _ hmem)
  have hadm : IsAdmissibleDisplacement (n := 3) (σ := 12) (nineSegrityConfig (7 * Real.pi / 6) h)
      nineSegrityPlusThreeBluePairs (-nineSegritySwingingFlex h) := by
    rw [isAdmissibleDisplacement_iff]
    refine ⟨fun r ↦ by rw [map_neg, hrod r, neg_zero], fun k ↦ ?_⟩
    rcases fin12_cases k with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change edgeCovector (n := 3) _ (nineSegrityPairs 0).1 (nineSegrityPairs 0).2 _ ≤ 0
      rw [map_neg, hstr 0, neg_zero]
    · change edgeCovector (n := 3) _ (nineSegrityPairs 1).1 (nineSegrityPairs 1).2 _ ≤ 0
      rw [map_neg, hstr 1, neg_zero]
    · change edgeCovector (n := 3) _ (nineSegrityPairs 2).1 (nineSegrityPairs 2).2 _ ≤ 0
      rw [map_neg, hstr 2, neg_zero]
    · change edgeCovector (n := 3) _ (nineSegrityPairs 3).1 (nineSegrityPairs 3).2 _ ≤ 0
      rw [map_neg, hstr 3, neg_zero]
    · change edgeCovector (n := 3) _ (nineSegrityPairs 4).1 (nineSegrityPairs 4).2 _ ≤ 0
      rw [map_neg, hstr 4, neg_zero]
    · change edgeCovector (n := 3) _ (nineSegrityPairs 5).1 (nineSegrityPairs 5).2 _ ≤ 0
      rw [map_neg, hstr 5, neg_zero]
    · change edgeCovector (n := 3) _ (nineSegrityPairs 6).1 (nineSegrityPairs 6).2 _ ≤ 0
      rw [map_neg, hstr 6, neg_zero]
    · change edgeCovector (n := 3) _ (nineSegrityPairs 7).1 (nineSegrityPairs 7).2 _ ≤ 0
      rw [map_neg, hstr 7, neg_zero]
    · change edgeCovector (n := 3) _ (nineSegrityPairs 8).1 (nineSegrityPairs 8).2 _ ≤ 0
      rw [map_neg, hstr 8, neg_zero]
    · change edgeCovector (n := 3) _ 1 2 (-nineSegritySwingingFlex h) ≤ 0
      rw [map_neg, hb12]; linarith
    · change edgeCovector (n := 3) _ 3 4 (-nineSegritySwingingFlex h) ≤ 0
      rw [map_neg, hb34]; linarith
    · change edgeCovector (n := 3) _ 0 5 (-nineSegritySwingingFlex h) ≤ 0
      rw [map_neg, hb05]; linarith
  have hnot_stab : ¬ IsLinearizationStable (n := 3) (σ := 12)
      (nineSegrityConfig (7 * Real.pi / 6) h) nineSegrityPlusThreeBluePairs := fun hstab ↦
    hnot_neg (mem_trivialFlexSubmodule_of_isLinearizationStable (n := 3) (σ := 12)
      (not_collinear_nineSegrityConfig (7 * Real.pi / 6) h) hstab hadm)
  exact ⟨fun r ↦ by simp [hfix r], hnot_neg,
    by rw [map_neg, hb12, neg_mul],
    by rw [map_neg, hb34, neg_mul],
    by rw [map_neg, hb05, neg_mul],
    by linarith, hadm, hnot_stab⟩

/-! ### Part 3: Literal printed $z = +1/2$ disproof and stabilized $z = -1/2$ 10-segrity rigidity
-/

private lemma vec3_sub_norm_sq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ‖(!₂[x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) - !₂[x₂, y₂, z₂]‖ ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 + (z₁ - z₂) ^ 2 := by
  have hsub : (!₂[x₁, y₁, z₁] : EuclideanSpace ℝ (Fin 3)) - !₂[x₂, y₂, z₂] =
      !₂[x₁ - x₂, y₁ - y₂, z₁ - z₂] := by
    ext c; rcases fin3_cases c with rfl | rfl | rfl <;> rfl
  rw [hsub, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

/-- Six-vertex 3-rod configuration with the literal printed coordinates $p_0 = (1/2, 0, -2)$,
$q_0 = (1/2, 0, 2)$, $p_1 = (0, -2, 1/2)$, $q_1 = (0, 2, 1/2)$, $p_2 = (2, 1/2, 0)$, and
$q_2 = (-2, 1/2, 0)$ carrying $z = +1/2$ on rod 1. -/
noncomputable def printedTenSegrityConfig : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[(1 / 2 : ℝ), 0, -2], !₂[(1 / 2 : ℝ), 0, 2], !₂[0, -2, (1 / 2 : ℝ)],
    !₂[0, 2, (1 / 2 : ℝ)], !₂[2, (1 / 2 : ℝ), 0], !₂[-2, (1 / 2 : ℝ), 0]]

/-- Definitional unfolding of `printedTenSegrityConfig`. -/
theorem printedTenSegrityConfig_def :
    printedTenSegrityConfig =
      ![!₂[(1 / 2 : ℝ), 0, -2], !₂[(1 / 2 : ℝ), 0, 2], !₂[0, -2, (1 / 2 : ℝ)],
        !₂[0, 2, (1 / 2 : ℝ)], !₂[2, (1 / 2 : ℝ), 0], !₂[-2, (1 / 2 : ℝ), 0]] := rfl

/-- Evaluation of `printedTenSegrityConfig` at vertex `0` ($p_0$). -/
@[simp, grind =]
theorem printedTenSegrityConfig_zero : printedTenSegrityConfig 0 = !₂[(1 / 2 : ℝ), 0, -2] := rfl
/-- Evaluation of `printedTenSegrityConfig` at vertex `1` ($q_0$). -/
@[simp, grind =]
theorem printedTenSegrityConfig_one : printedTenSegrityConfig 1 = !₂[(1 / 2 : ℝ), 0, 2] := rfl
/-- Evaluation of `printedTenSegrityConfig` at vertex `2` ($p_1$). -/
@[simp, grind =]
theorem printedTenSegrityConfig_two : printedTenSegrityConfig 2 = !₂[0, -2, (1 / 2 : ℝ)] := rfl
/-- Evaluation of `printedTenSegrityConfig` at vertex `3` ($q_1$). -/
@[simp, grind =]
theorem printedTenSegrityConfig_three : printedTenSegrityConfig 3 = !₂[0, 2, (1 / 2 : ℝ)] := rfl
/-- Evaluation of `printedTenSegrityConfig` at vertex `4` ($p_2$). -/
@[simp, grind =]
theorem printedTenSegrityConfig_four : printedTenSegrityConfig 4 = !₂[2, (1 / 2 : ℝ), 0] := rfl
/-- Evaluation of `printedTenSegrityConfig` at vertex `5` ($q_2$). -/
@[simp, grind =]
theorem printedTenSegrityConfig_five : printedTenSegrityConfig 5 = !₂[-2, (1 / 2 : ℝ), 0] := rfl

/-- All six vertices of `printedTenSegrityConfig` are pairwise distinct. -/
theorem printedTenSegrityConfig_injective : Function.Injective printedTenSegrityConfig := by
  let key : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ 2 * u 0 + 6 * u 1 + 18 * u 2
  let codes : Fin 6 → ℤ := ![-35, 37, -3, 21, 7, -1]
  have hkey : ∀ i : Fin 6, key (printedTenSegrityConfig i) = (codes i : ℝ) := fun i ↦ by
    rcases fin6_cases i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · dsimp only [key, codes]; norm_num
  have hcodes : Function.Injective codes := by decide
  intro i j heq
  exact hcodes (Int.cast_injective (α := ℝ) (by rw [← hkey i, ← hkey j, heq]))

private lemma not_collinear_printedTenSegrity_rodEnd0_triple :
    ¬ Collinear ℝ
      ({printedTenSegrityConfig (rodEnd0 (0 : Fin 3)),
        printedTenSegrityConfig (rodEnd0 (1 : Fin 3)),
        printedTenSegrityConfig (rodEnd0 (2 : Fin 3))} : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro hcol
  rw [collinear_iff_of_mem
    (Set.mem_insert (printedTenSegrityConfig (rodEnd0 (0 : Fin 3))) _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv (printedTenSegrityConfig (rodEnd0 (1 : Fin 3))) (by simp)
  obtain ⟨r₂, hr₂⟩ := hv (printedTenSegrityConfig (rodEnd0 (2 : Fin 3))) (by simp)
  have h1x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₁
  have h1y := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hr₁
  have h2x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₂
  have h2y := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hr₂
  rw [rodEnd0_vals.1, rodEnd0_vals.2.1] at h1x h1y
  rw [rodEnd0_vals.1, rodEnd0_vals.2.2] at h2x h2y
  simp only [printedTenSegrityConfig_zero, printedTenSegrityConfig_two,
    printedTenSegrityConfig_four, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1x h1y h2x h2y
  nlinarith

/-- The 6 vertices of `printedTenSegrityConfig` are non-collinear in $\mathbb{R}^3$. -/
theorem not_collinear_printedTenSegrityConfig :
    ¬ Collinear ℝ (Set.range printedTenSegrityConfig) := by
  intro hcol
  refine not_collinear_printedTenSegrity_rodEnd0_triple (hcol.subset ?_)
  rintro _ (rfl | rfl | hp2)
  · exact Set.mem_range_self _
  · exact Set.mem_range_self _
  · rw [Set.mem_singleton_iff.mp hp2]
    exact Set.mem_range_self _

/-- Every rod of `printedTenSegrityConfig` has exact Euclidean length `4`. -/
theorem edgeModulus_printedTenSegrity_rod (r : Fin 3) :
    edgeModulus (n := 3) printedTenSegrityConfig (rodEnd0 r) (rodEnd1 r) = 4 := by
  have hsq : edgeModulus (n := 3) printedTenSegrityConfig (rodEnd0 r) (rodEnd1 r) ^ 2 = 4 ^ 2 := by
    rw [edgeModulus_def, edgeVec_def]
    rcases fin3_cases r with rfl | rfl | rfl
    · rw [rodEnd0_vals.1, rodEnd1_vals.1, printedTenSegrityConfig_zero,
        printedTenSegrityConfig_one, vec3_sub_norm_sq]; norm_num
    · rw [rodEnd0_vals.2.1, rodEnd1_vals.2.1, printedTenSegrityConfig_two,
        printedTenSegrityConfig_three, vec3_sub_norm_sq]; norm_num
    · rw [rodEnd0_vals.2.2, rodEnd1_vals.2.2, printedTenSegrityConfig_four,
        printedTenSegrityConfig_five, vec3_sub_norm_sq]; norm_num
  rw [← Real.sqrt_sq (edgeModulus_nonneg (n := 3) _ _ _), hsq, Real.sqrt_sq (by norm_num)]

/-- Single-vertex downward perturbation moving only vertex `3` ($q_1$) by `(0, 0, -1)`. -/
noncomputable def printedTenSegrityQ1DownFlex : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  Pi.single 3 !₂[(0 : ℝ), 0, -1]

/-- Definitional unfolding of `printedTenSegrityQ1DownFlex`. -/
theorem printedTenSegrityQ1DownFlex_def :
    printedTenSegrityQ1DownFlex = Pi.single 3 !₂[(0 : ℝ), 0, -1] := rfl

private lemma threeRodTenStringPairs_vals :
    threeRodTenStringPairs 0 = (0, 2) ∧ threeRodTenStringPairs 1 = (0, 3) ∧
    threeRodTenStringPairs 2 = (0, 4) ∧ threeRodTenStringPairs 3 = (1, 2) ∧
    threeRodTenStringPairs 4 = (1, 4) ∧ threeRodTenStringPairs 5 = (1, 5) ∧
    threeRodTenStringPairs 6 = (2, 4) ∧ threeRodTenStringPairs 7 = (2, 5) ∧
    threeRodTenStringPairs 8 = (3, 4) ∧ threeRodTenStringPairs 9 = (3, 5) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma fin10_cases (k : Fin 10) :
    k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 :=
  (by decide : ∀ j : Fin 10, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9) k

/-- On `printedTenSegrityConfig`, `printedTenSegrityQ1DownFlex` fixes all three `rodEnd0`
endpoints, lies outside `trivialFlexSubmodule`, annihilates all 3 rod covectors, strictly slackens
the 3 strings incident to $q_1$ (`-5/2`, `-1/2`, `-1/2`), and satisfies
`IsAdmissibleDisplacement`. -/
theorem printedTenSegrityQ1DownFlex_properties :
    (∀ r : Fin 3, printedTenSegrityQ1DownFlex (rodEnd0 r) = 0) ∧
    printedTenSegrityQ1DownFlex ∉ EuclideanGeometry.trivialFlexSubmodule printedTenSegrityConfig ∧
    (∀ r : Fin 3,
      edgeCovector (n := 3) printedTenSegrityConfig (rodEnd0 r) (rodEnd1 r)
        printedTenSegrityQ1DownFlex = 0) ∧
    edgeCovector (n := 3) printedTenSegrityConfig 0 3 printedTenSegrityQ1DownFlex = -5 / 2 ∧
    edgeCovector (n := 3) printedTenSegrityConfig 3 4 printedTenSegrityQ1DownFlex = -1 / 2 ∧
    edgeCovector (n := 3) printedTenSegrityConfig 3 5 printedTenSegrityQ1DownFlex = -1 / 2 ∧
    IsAdmissibleDisplacement (n := 3) (σ := 10) printedTenSegrityConfig threeRodTenStringPairs
      printedTenSegrityQ1DownFlex := by
  have hfix : ∀ r : Fin 3, printedTenSegrityQ1DownFlex (rodEnd0 r) = 0 := fun r ↦ by
    rw [printedTenSegrityQ1DownFlex_def]
    rcases fin3_cases r with rfl | rfl | rfl
    · rw [rodEnd0_vals.1]; exact Pi.single_eq_of_ne (by decide) _
    · rw [rodEnd0_vals.2.1]; exact Pi.single_eq_of_ne (by decide) _
    · rw [rodEnd0_vals.2.2]; exact Pi.single_eq_of_ne (by decide) _
  have hne : printedTenSegrityQ1DownFlex ≠ 0 := fun hz ↦ by
    have h32 := congrArg (fun f : Fin 6 → EuclideanSpace ℝ (Fin 3) ↦ f 3 2) hz
    rw [printedTenSegrityQ1DownFlex_def, Pi.single_eq_same] at h32
    norm_num at h32
  have hnot_triv : printedTenSegrityQ1DownFlex ∉
      EuclideanGeometry.trivialFlexSubmodule printedTenSegrityConfig := fun hmem ↦
    hne (eq_zero_of_mem_trivialFlexSubmodule_of_fixed_triple hmem
      not_collinear_printedTenSegrity_rodEnd0_triple (hfix 0) (hfix 1) (hfix 2))
  have hrod : ∀ r : Fin 3,
      edgeCovector (n := 3) printedTenSegrityConfig (rodEnd0 r) (rodEnd1 r)
        printedTenSegrityQ1DownFlex = 0 := fun r ↦ by
    rw [printedTenSegrityQ1DownFlex_def,
      edgeCovector_single (n := 3) printedTenSegrityConfig _ _ 3 _ (rodEnd0_ne_rodEnd1 r r)]
    rcases fin3_cases r with rfl | rfl | rfl
    · rw [rodEnd0_vals.1, rodEnd1_vals.1]; norm_num
    · rw [rodEnd0_vals.2.1, rodEnd1_vals.2.1]
      simp [edgeVec_def, PiLp.inner_apply, Fin.sum_univ_three]
    · rw [rodEnd0_vals.2.2, rodEnd1_vals.2.2]; norm_num
  have hs03 : edgeCovector (n := 3) printedTenSegrityConfig 0 3 printedTenSegrityQ1DownFlex =
      -5 / 2 := by
    rw [printedTenSegrityQ1DownFlex_def,
      edgeCovector_single (n := 3) printedTenSegrityConfig 0 3 3 _ (by decide)]
    simp [edgeVec_def, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hs34 : edgeCovector (n := 3) printedTenSegrityConfig 3 4 printedTenSegrityQ1DownFlex =
      -1 / 2 := by
    rw [printedTenSegrityQ1DownFlex_def,
      edgeCovector_single (n := 3) printedTenSegrityConfig 3 4 3 _ (by decide)]
    simp [edgeVec_def, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hs35 : edgeCovector (n := 3) printedTenSegrityConfig 3 5 printedTenSegrityQ1DownFlex =
      -1 / 2 := by
    rw [printedTenSegrityQ1DownFlex_def,
      edgeCovector_single (n := 3) printedTenSegrityConfig 3 5 3 _ (by decide)]
    simp [edgeVec_def, PiLp.inner_apply, Fin.sum_univ_three]; norm_num
  have hother : ∀ i j : Fin 6, i ≠ j → (3 : Fin 6) ≠ i → (3 : Fin 6) ≠ j →
      edgeCovector (n := 3) printedTenSegrityConfig i j printedTenSegrityQ1DownFlex = 0 := by
    intro i j hij h3i h3j
    rw [printedTenSegrityQ1DownFlex_def,
      edgeCovector_single (n := 3) printedTenSegrityConfig i j 3 _ hij,
      ite_eq_right_of_eq_false _ _ (eq_false h3j), ite_eq_right_of_eq_false _ _ (eq_false h3i),
      sub_zero]
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9⟩ := threeRodTenStringPairs_vals
  have hadm : IsAdmissibleDisplacement (n := 3) (σ := 10) printedTenSegrityConfig
      threeRodTenStringPairs printedTenSegrityQ1DownFlex := by
    rw [isAdmissibleDisplacement_iff]
    refine ⟨hrod, fun k ↦ ?_⟩
    rcases fin10_cases k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hp0, hother 0 2 (by decide) (by decide) (by decide)]
    · rw [hp1]; simp only [hs03]; norm_num
    · rw [hp2, hother 0 4 (by decide) (by decide) (by decide)]
    · rw [hp3, hother 1 2 (by decide) (by decide) (by decide)]
    · rw [hp4, hother 1 4 (by decide) (by decide) (by decide)]
    · rw [hp5, hother 1 5 (by decide) (by decide) (by decide)]
    · rw [hp6, hother 2 4 (by decide) (by decide) (by decide)]
    · rw [hp7, hother 2 5 (by decide) (by decide) (by decide)]
    · rw [hp8]; simp only [hs34]; norm_num
    · rw [hp9]; simp only [hs35]; norm_num
  exact ⟨hfix, hnot_triv, hrod, hs03, hs34, hs35, hadm⟩

/-- The literal printed $z = +1/2$ coordinate configuration `printedTenSegrityConfig` admits no
positive string self-stress on `threeRodTenStringPairs`. -/
theorem printedTenSegrity_not_hasPositiveStringSelfStress :
    ¬ HasPositiveStringSelfStress (n := 3) (σ := 10)
      printedTenSegrityConfig threeRodTenStringPairs := by
  intro hb
  obtain ⟨-, -, -, hs03, -, -, hadm⟩ := printedTenSegrityQ1DownFlex_properties
  have heq0 := edgeCovector_string_eq_zero_of_hasPositiveStringSelfStress hb hadm 1
  rw [threeRodTenStringPairs_vals.2.1] at heq0
  linarith [hs03, heq0]

/-- The literal printed $z = +1/2$ coordinate configuration `printedTenSegrityConfig` fails
`IsLinearizationStable` on `threeRodTenStringPairs`. -/
theorem printedTenSegrity_not_isLinearizationStable :
    ¬ IsLinearizationStable (n := 3) (σ := 10)
      printedTenSegrityConfig threeRodTenStringPairs :=
  fun hs ↦ printedTenSegrity_not_hasPositiveStringSelfStress hs.2

private lemma threeRodTenStringConfig_vals :
    threeRodTenStringConfig 0 = !₂[(1 / 2 : ℝ), 0, -2] ∧
    threeRodTenStringConfig 1 = !₂[(1 / 2 : ℝ), 0, 2] ∧
    threeRodTenStringConfig 2 = !₂[0, -2, (-1 / 2 : ℝ)] ∧
    threeRodTenStringConfig 3 = !₂[0, 2, (-1 / 2 : ℝ)] ∧
    threeRodTenStringConfig 4 = !₂[2, (1 / 2 : ℝ), 0] ∧
    threeRodTenStringConfig 5 = !₂[-2, (1 / 2 : ℝ), 0] :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Every rod `(rodEnd0 r, rodEnd1 r)` of the stabilized 10-segrity `threeRodTenStringConfig` has
squared Euclidean length `16`. -/
theorem sqDist_threeRodTenString_rod (r : Fin 3) :
    ‖threeRodTenStringConfig (rodEnd1 r) - threeRodTenStringConfig (rodEnd0 r)‖ ^ 2 = 16 := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := threeRodTenStringConfig_vals
  rcases fin3_cases r with rfl | rfl | rfl
  · rw [rodEnd1_vals.1, rodEnd0_vals.1, h1, h0, vec3_sub_norm_sq]; norm_num
  · rw [rodEnd1_vals.2.1, rodEnd0_vals.2.1, h3, h2, vec3_sub_norm_sq]; norm_num
  · rw [rodEnd1_vals.2.2, rodEnd0_vals.2.2, h5, h4, vec3_sub_norm_sq]; norm_num

/-- Every rod `(rodEnd0 r, rodEnd1 r)` of `threeRodTenStringConfig` has Euclidean length `4`,
matching the 4-unit rod length of `nineSegrityConfig θ (rodHeight θ 4)`. -/
theorem edgeModulus_threeRodTenString_rod (r : Fin 3) :
    edgeModulus (n := 3) threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) = 4 := by
  have hsq : edgeModulus (n := 3) threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) ^ 2 = 4 ^ 2 := by
    rw [edgeModulus_def, edgeVec_def, sqDist_threeRodTenString_rod]; norm_num
  rw [← Real.sqrt_sq (edgeModulus_nonneg (n := 3) _ _ _), hsq, Real.sqrt_sq (by norm_num)]

/-- Exact 4-unit rod-length equality between the stabilized 10-segrity and the unit-cylinder
9-segrity `nineSegrityConfig θ (rodHeight θ 4)` for every twist angle $\theta$. -/
theorem edgeModulus_threeRodTenString_eq_nineSegrity_rodHeight_four (θ : ℝ) (r : Fin 3) :
    edgeModulus (n := 3) threeRodTenStringConfig (rodEnd0 r) (rodEnd1 r) =
      edgeModulus (n := 3) (nineSegrityConfig θ (rodHeight θ 4)) (rodEnd0 r) (rodEnd1 r) := by
  rw [edgeModulus_threeRodTenString_rod,
    edgeModulus_nineSegrity_rod_rodHeight θ (by norm_num : (2 : ℝ) ≤ 4) r]

/-- Unconstrained first-order rigidity of the stabilized 10-segrity: a configuration displacement
`δp` satisfies the rod equalities and string inequalities of
`(threeRodTenStringConfig, threeRodTenStringPairs)` if and only if `δp` belongs to the
6-dimensional rigid-body motion space `EuclideanGeometry.trivialFlexSubmodule`. -/
theorem threeRodTenString_isAdmissibleDisplacement_iff
    (δp : Fin 6 → EuclideanSpace ℝ (Fin 3)) :
    IsAdmissibleDisplacement (n := 3) (σ := 10)
        threeRodTenStringConfig threeRodTenStringPairs δp ↔
      δp ∈ EuclideanGeometry.trivialFlexSubmodule threeRodTenStringConfig := by
  constructor
  · exact mem_trivialFlexSubmodule_of_isLinearizationStable (n := 3) (σ := 10)
      not_collinear_threeRodTenStringConfig isLinearizationStable_threeRodTenString
  · intro hmem
    rw [isAdmissibleDisplacement_iff]
    exact ⟨fun r ↦ edgeCovector_eq_zero_of_mem_trivialFlexSubmodule (n := 3) hmem _ _,
      fun k ↦ le_of_eq (edgeCovector_eq_zero_of_mem_trivialFlexSubmodule (n := 3) hmem _ _)⟩

/-- The three `rodEnd0` endpoints $p_0, p_1, p_2$ of `threeRodTenStringConfig` are non-collinear
in $\mathbb{R}^3$. -/
theorem not_collinear_threeRodTenString_rodEnd0 :
    ¬ Collinear ℝ (Set.range fun r : Fin 3 ↦ threeRodTenStringConfig (rodEnd0 r)) := by
  obtain ⟨h0, -, h2, -, h4, -⟩ := threeRodTenStringConfig_vals
  intro hcol
  have hm0 : threeRodTenStringConfig (rodEnd0 (0 : Fin 3)) ∈
      Set.range (fun r : Fin 3 ↦ threeRodTenStringConfig (rodEnd0 r)) := ⟨0, rfl⟩
  have hm1 : threeRodTenStringConfig (rodEnd0 (1 : Fin 3)) ∈
      Set.range (fun r : Fin 3 ↦ threeRodTenStringConfig (rodEnd0 r)) := ⟨1, rfl⟩
  have hm2 : threeRodTenStringConfig (rodEnd0 (2 : Fin 3)) ∈
      Set.range (fun r : Fin 3 ↦ threeRodTenStringConfig (rodEnd0 r)) := ⟨2, rfl⟩
  rw [collinear_iff_of_mem hm0] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨r₁, hr₁⟩ := hv _ hm1
  obtain ⟨r₂, hr₂⟩ := hv _ hm2
  have h1x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₁
  have h1y := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hr₁
  have h2x := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hr₂
  have h2y := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hr₂
  rw [rodEnd0_vals.1, rodEnd0_vals.2.1, h0, h2] at h1x h1y
  rw [rodEnd0_vals.1, rodEnd0_vals.2.2, h0, h4] at h2x h2y
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h1x h1y h2x h2y
  nlinarith

/-- Fixed-base first-order rigidity of the stabilized 10-segrity: when one endpoint `rodEnd0 r`
of each of the three rods is fixed (`δp (rodEnd0 r) = 0`), the only admissible displacement is
`δp = 0`, in sharp contrast to the 9-segrity and any 10-cable extension of the 9-segrity. -/
theorem threeRodTenString_fixedBase_admissible_iff_eq_zero
    (δp : Fin 6 → EuclideanSpace ℝ (Fin 3)) :
    (IsAdmissibleDisplacement (n := 3) (σ := 10)
        threeRodTenStringConfig threeRodTenStringPairs δp ∧
      ∀ r : Fin 3, δp (rodEnd0 r) = 0) ↔
      δp = 0 := by
  constructor
  · rintro ⟨hadm, hfix⟩
    have hmem := (threeRodTenString_isAdmissibleDisplacement_iff δp).mp hadm
    have hcol : ¬ Collinear ℝ
        ({threeRodTenStringConfig (rodEnd0 (0 : Fin 3)),
          threeRodTenStringConfig (rodEnd0 (1 : Fin 3)),
          threeRodTenStringConfig (rodEnd0 (2 : Fin 3))} : Set (EuclideanSpace ℝ (Fin 3))) := by
      intro hc
      apply not_collinear_threeRodTenString_rodEnd0
      have hset : (Set.range fun r : Fin 3 ↦ threeRodTenStringConfig (rodEnd0 r)) =
          {threeRodTenStringConfig (rodEnd0 (0 : Fin 3)),
            threeRodTenStringConfig (rodEnd0 (1 : Fin 3)),
            threeRodTenStringConfig (rodEnd0 (2 : Fin 3))} := by
        ext x
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨r, rfl⟩
          rcases fin3_cases r with rfl | rfl | rfl <;> tauto
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
      rwa [hset]
    exact eq_zero_of_mem_trivialFlexSubmodule_of_fixed_triple hmem hcol
      (hfix 0) (hfix 1) (hfix 2)
  · rintro rfl
    exact ⟨isAdmissibleDisplacement_iff.mpr ⟨fun _ ↦ map_zero _, fun _ ↦ le_of_eq (map_zero _)⟩,
      fun _ ↦ rfl⟩

end Papers.arxiv_2101_09616
