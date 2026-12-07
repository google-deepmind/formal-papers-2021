module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ol'ga Sipacheva, "The Covering Dimension of
   the Sorgenfrey Plane", arXiv:2110.08867, https://arxiv.org/abs/2110.08867. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BernsteinPartition
public import PaperLib.Topology.Dimension.CozeroCoveringDimension
public import PaperLib.Topology.Dimension.ZeroDimensional
public import PaperLib.Topology.Order.SorgenfreyLine

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Topological and Dimension Properties of the Sorgenfrey Line and Sorgenfrey Plane

This module formalizes the introductory properties of the Sorgenfrey line `SorgenfreyLine` ($S$),
its countable product $S^\omega$, and the Sorgenfrey plane $S \times S$, together with the shared
Baire-category nested-interval density lemma used in the proof of $\dim(S \times S) = \infty$:

1. **Zero-dimensionality and Lindelöf property of $S$ and $S^\omega$**:
   $\mathrm{ind}(S) = 0$, $\mathrm{ind}(S^\omega) = 0$, `LindelofSpace SorgenfreyLine`, and
   $\dim(S) = 0$.
2. **Non-normality and dimension lower bounds on $S \times S$**:
   the closed discrete anti-diagonal $D = \{(x, -x) \mid x \in \mathbb{R}\} \subseteq S \times S$,
   non-normality of $S \times S$ (via Baire category on rational and irrational anti-diagonal
   points), $\mathrm{Ind}(S \times S) = \infty$, and $\dim(S \times S) > 0$.
3. **Baire-category nested-interval density lemma**:
   inductive construction of $k_0 \le \dots \le k_{m}$ and nested open intervals
   $(a_0, b_0) \supseteq \dots \supseteq (a_{m}, b_{m})$ making monotone Bernstein exhaustions
   $C_i(k_j) \cap (a_j, b_j)$ dense in $(a_j, b_j)$.

## Main declarations

- `Papers.arxiv_2110_08867.smallInductiveDimension_sorgenfreyLine`,
  `Papers.arxiv_2110_08867.smallInductiveDimension_nat_pi_sorgenfreyLine`,
  `Papers.arxiv_2110_08867.lindelofSpace_sorgenfreyLine`,
  `Papers.arxiv_2110_08867.coveringDim_sorgenfreyLine`:
  introductory dimension and Lindelöf properties of $S$ and $S^\omega$.
- `Papers.arxiv_2110_08867.sorgenfreyAntiDiagonal`,
  `Papers.arxiv_2110_08867.isClosed_sorgenfreyAntiDiagonal`,
  `Papers.arxiv_2110_08867.isClosed_subset_sorgenfreyAntiDiagonal`,
  `Papers.arxiv_2110_08867.not_normalSpace_sorgenfreyPlane`,
  `Papers.arxiv_2110_08867.largeInductiveDimension_sorgenfreyPlane`,
  `Papers.arxiv_2110_08867.coveringDim_pos_sorgenfreyPlane`:
  closed discrete anti-diagonal, non-normality, $\mathrm{Ind}(S \times S) = \infty$, and
  $\dim(S \times S) > 0$.
- `Papers.arxiv_2110_08867.exists_dense_interval_of_bernstein_exhaustion_real`,
  `Papers.arxiv_2110_08867.exists_nested_interval_of_bernstein_exhaustion`,
  `Papers.arxiv_2110_08867.exists_nested_intervals_dense_inter`:
  shared Baire-category nested-interval density lemmas for Bernstein exhaustions.

## Source correspondence

- Paper: `main.tex` (`arXiv:2110.08867v2`, lines 134–141 and
  201–226).
- `main.tex:135–138`: `smallInductiveDimension_sorgenfreyLine`,
  `smallInductiveDimension_nat_pi_sorgenfreyLine`, `lindelofSpace_sorgenfreyLine`,
  `coveringDim_sorgenfreyLine`, `not_normalSpace_sorgenfreyPlane`,
  `largeInductiveDimension_sorgenfreyPlane`, `coveringDim_pos_sorgenfreyPlane`.
- `main.tex:201–226`: `exists_dense_interval_of_bernstein_exhaustion_real`,
  `exists_nested_interval_of_bernstein_exhaustion`, `exists_nested_intervals_dense_inter`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2110_08867

open Descriptive Filter Function Set TopologicalSpace Topology

section SorgenfreyIntroProperties

/-- The Sorgenfrey line has small inductive dimension $0$ ($\mathrm{ind}(S) = 0$). -/
theorem smallInductiveDimension_sorgenfreyLine :
    smallInductiveDimension SorgenfreyLine = 0 :=
  smallInductiveDimension_eq_zero_of_zeroDimensionalSpace SorgenfreyLine

/-- The countable product $S^\omega$ of the Sorgenfrey line has small inductive dimension $0$
($\mathrm{ind}(S^\omega) = 0$). -/
theorem smallInductiveDimension_nat_pi_sorgenfreyLine :
    smallInductiveDimension (ℕ → SorgenfreyLine) = 0 :=
  smallInductiveDimension_eq_zero_of_zeroDimensionalSpace (ℕ → SorgenfreyLine)

/-- The Sorgenfrey line `SorgenfreyLine` is a Lindelöf space. -/
theorem lindelofSpace_sorgenfreyLine : LindelofSpace SorgenfreyLine := by
  refine isLindelof_univ_iff.mp <| isLindelof_of_countable_subcover fun {ι} U hUo hUcov ↦ ?_
  have hex : ∀ x : ℝ, ∃ (i : ι) (b : ℝ), x < b ∧
      Set.Ico (SorgenfreyLine.ofReal x) (SorgenfreyLine.ofReal b) ⊆ U i := by
    intro x
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hUcov (mem_univ (SorgenfreyLine.ofReal x)))
    obtain ⟨b, hxb, hsub⟩ :=
      SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp (hUo i) (SorgenfreyLine.ofReal x) hxi
    exact ⟨i, b.toReal, hxb, hsub⟩
  choose idx b hxb hsub using hex
  let G : Set ℝ := ⋃ x : ℝ, Set.Ioo x (b x)
  have hL : LindelofSpace G := inferInstance
  obtain ⟨t₁, ht₁_cnt, ht₁_cov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x : ℝ ↦ (Subtype.val : G → ℝ) ⁻¹' Set.Ioo x (b x))
    (fun x ↦ isOpen_Ioo.preimage continuous_subtype_val)
    (fun ⟨y, hyG⟩ _ ↦ by
      obtain ⟨x, hx⟩ := mem_iUnion.mp hyG
      exact mem_iUnion.mpr ⟨x, hx⟩)
  let A : Set ℝ := Gᶜ
  choose q hxq hqb using fun x : A ↦ exists_rat_btwn (hxb x.1)
  have hq_inj : Function.Injective q := by
    intro x y hxy
    by_contra hne
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · have hy_not : y.1 ∉ Set.Ioo x.1 (b x.1) := fun hy ↦ x.2 |> fun _ ↦
        y.2 (mem_iUnion.mpr ⟨x.1, hy⟩)
      have hle : b x.1 ≤ y.1 := not_lt.mp fun hlt2 ↦ hy_not ⟨hlt, hlt2⟩
      have hqlt : (q x : ℝ) < (q y : ℝ) := (hqb x).trans_le (hle.trans (hxq y).le)
      rw [hxy] at hqlt
      exact lt_irrefl _ hqlt
    · exact hne (Subtype.ext heq)
    · have hx_not : x.1 ∉ Set.Ioo y.1 (b y.1) := fun hx ↦ x.2 (mem_iUnion.mpr ⟨y.1, hx⟩)
      have hle : b y.1 ≤ x.1 := not_lt.mp fun hlt2 ↦ hx_not ⟨hgt, hlt2⟩
      have hqlt : (q y : ℝ) < (q x : ℝ) := (hqb y).trans_le (hle.trans (hxq x).le)
      rw [hxy] at hqlt
      exact lt_irrefl _ hqlt
  have hA_cnt : A.Countable := hq_inj.countable
  refine ⟨idx '' (t₁ ∪ A), (ht₁_cnt.union hA_cnt).image idx, fun p _ ↦ ?_⟩
  by_cases hpG : p.toReal ∈ G
  · obtain ⟨x, hx_t₁, hpx⟩ := mem_iUnion₂.mp (ht₁_cov (mem_univ (⟨p.toReal, hpG⟩ : G)))
    refine mem_iUnion₂.mpr ⟨idx x, mem_image_of_mem idx (Or.inl hx_t₁), hsub x ?_⟩
    exact ⟨(SorgenfreyLine.toReal_le_toReal.mp hpx.1.le), hpx.2⟩
  · refine mem_iUnion₂.mpr ⟨idx p.toReal, mem_image_of_mem idx (Or.inr hpG),
      hsub p.toReal ⟨le_rfl, hxb p.toReal⟩⟩

/-- The Sorgenfrey line has Lebesgue covering dimension $0$ ($\dim(S) = 0$). -/
theorem coveringDim_sorgenfreyLine : coveringDim SorgenfreyLine = 0 :=
  let _ : LindelofSpace SorgenfreyLine := lindelofSpace_sorgenfreyLine
  coveringDim_eq_zero_of_zeroDimensionalSpace SorgenfreyLine

/-- Since $\dim(S) = 0$, the Sorgenfrey line is normal, so its cozero covering dimension also
vanishes ($\dim_0(S) = 0$). -/
theorem cozeroCoveringDim_sorgenfreyLine : cozeroCoveringDim SorgenfreyLine = 0 := by
  have : NormalSpace SorgenfreyLine :=
    normalSpace_of_coveringDim_eq_zero coveringDim_sorgenfreyLine
  exact (cozeroCoveringDim_eq_coveringDim_of_normalSpace SorgenfreyLine).trans
    coveringDim_sorgenfreyLine

end SorgenfreyIntroProperties

section SorgenfreyPlaneAntiDiagonal

/-- The anti-diagonal $D = \{(x, -x) \mid x \in \mathbb{R}\}$ in the Sorgenfrey plane
$S \times S$. -/
@[expose] def sorgenfreyAntiDiagonal : Set (SorgenfreyLine × SorgenfreyLine) :=
  {p | p.2.toReal = -p.1.toReal}

/-- Definitional formula for `sorgenfreyAntiDiagonal`. -/
theorem sorgenfreyAntiDiagonal_def :
    sorgenfreyAntiDiagonal = {p : SorgenfreyLine × SorgenfreyLine | p.2.toReal = -p.1.toReal} :=
  rfl

/-- Membership characterization for `sorgenfreyAntiDiagonal`. -/
@[simp, grind =]
theorem mem_sorgenfreyAntiDiagonal_iff {p : SorgenfreyLine × SorgenfreyLine} :
    p ∈ sorgenfreyAntiDiagonal ↔ p.2.toReal = -p.1.toReal :=
  Iff.rfl

/-- The anti-diagonal $D \subseteq S \times S$ is closed in $S \times S$. -/
theorem isClosed_sorgenfreyAntiDiagonal : IsClosed sorgenfreyAntiDiagonal :=
  isClosed_eq (SorgenfreyLine.continuous_toReal.comp continuous_snd)
    (SorgenfreyLine.continuous_toReal.comp continuous_fst).neg

/-- Every subset of the anti-diagonal $D \subseteq S \times S$ is closed in $S \times S$ (so $D$
is closed and discrete). -/
theorem isClosed_subset_sorgenfreyAntiDiagonal {A : Set (SorgenfreyLine × SorgenfreyLine)}
    (hA : A ⊆ sorgenfreyAntiDiagonal) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro p hpA
  by_cases hpD : p ∈ sorgenfreyAntiDiagonal
  · let U : Set (SorgenfreyLine × SorgenfreyLine) :=
      Set.Ico p.1 (p.1 + SorgenfreyLine.ofReal 1) ×ˢ
        Set.Ico p.2 (p.2 + SorgenfreyLine.ofReal 1)
    have hUo : IsOpen U :=
      (SorgenfreyLine.isOpen_Ico _ _).prod (SorgenfreyLine.isOpen_Ico _ _)
    have hpU : p ∈ U := by
      refine ⟨⟨le_rfl, ?_⟩, ⟨le_rfl, ?_⟩⟩ <;>
        · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_add,
            SorgenfreyLine.toReal_ofReal]
          linarith
    refine ⟨U, fun q hqU hqA ↦ ?_, hUo, hpU⟩
    have hqD : q ∈ sorgenfreyAntiDiagonal := hA hqA
    have hle1 : p.1.toReal ≤ q.1.toReal := hqU.1.1
    have hle2 : p.2.toReal ≤ q.2.toReal := hqU.2.1
    have hp_eq : p.2.toReal = -p.1.toReal := hpD
    have hq_eq : q.2.toReal = -q.1.toReal := hqD
    have heq1 : q.1.toReal = p.1.toReal := by linarith
    have heq2 : q.2.toReal = p.2.toReal := by linarith
    have hpq : q = p := Prod.ext (SorgenfreyLine.ext heq1) (SorgenfreyLine.ext heq2)
    exact hpA (hpq ▸ hqA)
  · refine ⟨sorgenfreyAntiDiagonalᶜ, fun q hq hqA ↦ hq (hA hqA),
      isClosed_sorgenfreyAntiDiagonal.isOpen_compl, hpD⟩

/-- The Sorgenfrey plane $S \times S$ is not normal. -/
theorem not_normalSpace_sorgenfreyPlane : ¬ NormalSpace (SorgenfreyLine × SorgenfreyLine) := by
  intro hnorm
  let diagPt : ℝ → SorgenfreyLine × SorgenfreyLine :=
    fun x ↦ (SorgenfreyLine.ofReal x, SorgenfreyLine.ofReal (-x))
  let A : Set (SorgenfreyLine × SorgenfreyLine) :=
    diagPt '' Set.range ((↑) : ℚ → ℝ)
  let B : Set (SorgenfreyLine × SorgenfreyLine) :=
    diagPt '' (Set.range ((↑) : ℚ → ℝ))ᶜ
  have hAD : A ⊆ sorgenfreyAntiDiagonal := by
    rintro _ ⟨x, -, rfl⟩
    simp [diagPt]
  have hBD : B ⊆ sorgenfreyAntiDiagonal := by
    rintro _ ⟨x, -, rfl⟩
    simp [diagPt]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxQ, rfl⟩ ⟨y, hyQ, hyx⟩
    have hxy : x = y := by
      have h1 := congrArg (fun p : SorgenfreyLine × SorgenfreyLine ↦ p.1.toReal) hyx
      simpa [diagPt] using h1.symm
    exact hyQ (hxy ▸ hxQ)
  obtain ⟨U, V, hUo, hVo, hAU, hBV, hUV⟩ :=
    normal_separation (isClosed_subset_sorgenfreyAntiDiagonal hAD)
      (isClosed_subset_sorgenfreyAntiDiagonal hBD) hdisj
  let irr : Set ℝ := (Set.range ((↑) : ℚ → ℝ))ᶜ
  let E : ℕ → Set ℝ := fun k ↦
    {x ∈ irr | Set.Ico (SorgenfreyLine.ofReal x) (SorgenfreyLine.ofReal (x + 1 / ((k : ℝ) + 1))) ×ˢ
      Set.Ico (SorgenfreyLine.ofReal (-x)) (SorgenfreyLine.ofReal (-x + 1 / ((k : ℝ) + 1))) ⊆ V}
  have hE_union : (⋃ k : ℕ, E k) = irr := by
    ext x
    simp only [mem_iUnion, E, mem_ofPred_eq]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    have hmem : diagPt x ∈ V := hBV ⟨x, hx, rfl⟩
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hx₁, hx₂, hprod⟩ := isOpen_prod_iff.mp hVo _ _ hmem
    obtain ⟨k₁, -, hk₁⟩ :=
      (SorgenfreyLine.hasBasis_nhds_Ico_nat (SorgenfreyLine.ofReal x)).mem_iff.mp
        (hU₁o.mem_nhds hx₁)
    obtain ⟨k₂, -, hk₂⟩ :=
      (SorgenfreyLine.hasBasis_nhds_Ico_nat (SorgenfreyLine.ofReal (-x))).mem_iff.mp
        (hU₂o.mem_nhds hx₂)
    let k := max k₁ k₂
    refine ⟨k, hx, Subset.trans (Set.prod_mono ?_ ?_) hprod⟩
    · refine (Set.Ico_subset_Ico_right ?_).trans hk₁
      rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_add,
        SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal]
      have hk1 : (k₁ : ℝ) + 1 ≤ (k : ℝ) + 1 :=
        by exact_mod_cast Nat.add_le_add_right (le_max_left k₁ k₂) 1
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hk1) x
    · refine (Set.Ico_subset_Ico_right ?_).trans hk₂
      rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_add,
        SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal, SorgenfreyLine.toReal_ofReal]
      have hk2 : (k₂ : ℝ) + 1 ≤ (k : ℝ) + 1 :=
        by exact_mod_cast Nat.add_le_add_right (le_max_right k₁ k₂) 1
      exact add_le_add_right (one_div_le_one_div_of_le (by positivity) hk2) (-x)
  have hirr_nonmeagre : ¬ IsMeagre irr := by
    intro hmeag
    have hQ : IsMeagre (Set.range ((↑) : ℚ → ℝ)) := by
      have h_eq : Set.range ((↑) : ℚ → ℝ) = ⋃ q : ℚ, ({(q : ℝ)} : Set ℝ) := by
        ext z
        simp
      rw [h_eq]
      refine isMeagre_iUnion fun q ↦ IsNowhereDense.isMeagre ?_
      change interior (closure ({(q : ℝ)} : Set ℝ)) = ∅
      rw [isClosed_singleton.closure_eq, eq_empty_iff_forall_notMem]
      intro z hz
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
      have hmem : z + r / 2 ∈ ({(q : ℝ)} : Set ℝ) := interior_subset <| hball (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
        linarith)
      have hz' : z ∈ ({(q : ℝ)} : Set ℝ) := interior_subset hz
      simp only [Set.mem_singleton_iff] at hmem hz'
      linarith
    have huniv : IsMeagre (Set.univ : Set ℝ) := by
      rw [← Set.union_compl_self (Set.range ((↑) : ℚ → ℝ))]
      exact hQ.union hmeag
    exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty huniv
  have hex_k : ∃ k : ℕ, ¬ IsNowhereDense (E k) := by
    by_contra! hnw
    exact hirr_nonmeagre (hE_union ▸ isMeagre_iUnion fun k ↦ (hnw k).isMeagre)
  obtain ⟨k, hk_not⟩ := hex_k
  have hk_ne : (interior (closure (E k))).Nonempty := Set.nonempty_iff_ne_empty.mpr hk_not
  obtain ⟨y, hy⟩ := hk_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (sub_lt_self y hr)
  have hqU : diagPt (q : ℝ) ∈ U := hAU ⟨(q : ℝ), ⟨q, rfl⟩, rfl⟩
  obtain ⟨U₁, U₂, hU₁o, hU₂o, hq₁, hq₂, hU_prod⟩ := isOpen_prod_iff.mp hUo _ _ hqU
  obtain ⟨b₁, hqb₁, hb₁_sub⟩ := SorgenfreyLine.mem_nhds_iff_exists_Ico.mp (hU₁o.mem_nhds hq₁)
  obtain ⟨b₂, hqb₂, hb₂_sub⟩ := SorgenfreyLine.mem_nhds_iff_exists_Ico.mp (hU₂o.mem_nhds hq₂)
  let δ : ℝ := min (min (b₁.toReal - (q : ℝ)) (b₂.toReal - (-((q : ℝ)))))
    (min (y + r - (q : ℝ)) (1 / ((k : ℝ) + 1)))
  have hδ : 0 < δ := by
    have h1 : 0 < b₁.toReal - (q : ℝ) := sub_pos.mpr (SorgenfreyLine.toReal_lt_toReal.mpr hqb₁)
    have h2 : 0 < b₂.toReal - (-((q : ℝ))) :=
      sub_pos.mpr (by simpa using SorgenfreyLine.toReal_lt_toReal.mpr hqb₂)
    have h3 : 0 < y + r - (q : ℝ) := sub_pos.mpr (hq_lt.trans (lt_add_of_pos_right y hr))
    have h4 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    exact lt_min (lt_min h1 h2) (lt_min h3 h4)
  have hz_ball : (q : ℝ) + δ / 2 ∈ Metric.ball y r := by
    have hδ_le : δ ≤ y + r - (q : ℝ) := (min_le_right _ _).trans (min_le_left _ _)
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith
  have hz_cl : (q : ℝ) + δ / 2 ∈ closure (E k) := interior_subset (hball hz_ball)
  obtain ⟨x, hx_Ioo, hxE⟩ :=
    mem_closure_iff.mp hz_cl (Set.Ioo (q : ℝ) ((q : ℝ) + δ)) isOpen_Ioo ⟨by linarith, by linarith⟩
  have hx_lt_b1 : x < b₁.toReal := by
    have : δ ≤ b₁.toReal - (q : ℝ) := (min_le_left _ _).trans (min_le_left _ _)
    linarith [hx_Ioo.2]
  have hx_lt_inv : x < (q : ℝ) + 1 / ((k : ℝ) + 1) := by
    have : δ ≤ 1 / ((k : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
    linarith [hx_Ioo.2]
  let pt : SorgenfreyLine × SorgenfreyLine := (SorgenfreyLine.ofReal x, SorgenfreyLine.ofReal (-q))
  have hptU : pt ∈ U := by
    refine hU_prod ⟨hb₁_sub ⟨?_, ?_⟩, hb₂_sub ⟨le_rfl, hqb₂⟩⟩
    · rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      exact hx_Ioo.1.le
    · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal]
      exact hx_lt_b1
  have hptV : pt ∈ V := by
    refine hxE.2 ⟨⟨le_rfl, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · rw [← SorgenfreyLine.toReal_le_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      linarith [hx_Ioo.1]
    · rw [← SorgenfreyLine.toReal_lt_toReal, SorgenfreyLine.toReal_ofReal,
        SorgenfreyLine.toReal_ofReal]
      linarith
  exact Set.disjoint_left.mp hUV hptU hptV

/-- The Sorgenfrey plane has infinite large inductive dimension
($\mathrm{Ind}(S \times S) = \infty$). -/
theorem largeInductiveDimension_sorgenfreyPlane :
    largeInductiveDimension (SorgenfreyLine × SorgenfreyLine) = ⊤ := by
  cases hd : largeInductiveDimension (SorgenfreyLine × SorgenfreyLine) using WithBot.recBotCoe with
  | bot =>
    exact absurd hd (largeInductiveDimension_eq_bot.not.mpr
      (not_isEmpty_of_nonempty (SorgenfreyLine × SorgenfreyLine)))
  | coe d =>
    cases d using ENat.recTopCoe with
    | top => rfl
    | coe n =>
      have hle : largeInductiveDimension (SorgenfreyLine × SorgenfreyLine) ≤ n := hd.le
      exact absurd (largeInductiveDimension_le_iff.mp hle).normalSpace
        not_normalSpace_sorgenfreyPlane

/-- The Sorgenfrey plane has strictly positive covering dimension ($\dim(S \times S) > 0$). -/
theorem coveringDim_pos_sorgenfreyPlane :
    0 < coveringDim (SorgenfreyLine × SorgenfreyLine) := by
  refine lt_of_le_of_ne (coveringDim_nonneg_of_nonempty (SorgenfreyLine × SorgenfreyLine)) ?_
  intro h0
  exact not_normalSpace_sorgenfreyPlane (normalSpace_of_coveringDim_eq_zero h0.symm)

end SorgenfreyPlaneAntiDiagonal

section BaireNestedIntervals

private lemma closure_inter_Ioo_eq_Icc {S : Set ℝ} {a b : ℝ} (hab : a < b)
    (hsub : Set.Ioo a b ⊆ closure S) : closure (S ∩ Set.Ioo a b) = Set.Icc a b := by
  refine Subset.antisymm
    (closure_minimal (inter_subset_right.trans Set.Ioo_subset_Icc_self) isClosed_Icc) ?_
  rw [← closure_Ioo hab.ne]
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closure
  rw [mem_closure_iff]
  intro O hOo hzO
  obtain ⟨w, ⟨hwO, hwIoo⟩, hwS⟩ :=
    mem_closure_iff.mp (hsub hz) (O ∩ Set.Ioo a b) (hOo.inter isOpen_Ioo) ⟨hzO, hz⟩
  exact ⟨w, hwO, hwS, hwIoo⟩

/-- Given a Bernstein set `B ⊆ ℝ` covered by `⋃ k, C k`, there exist `k : ℕ` and an open
interval `(a, b)` with `a < b` such that `C k ∩ (a, b)` is dense in `[a, b]`. -/
theorem exists_dense_interval_of_bernstein_exhaustion_real {B : Set ℝ} (hB : IsBernsteinSet B)
    {C : ℕ → Set ℝ} (hC_sub : B ⊆ ⋃ k, C k) :
    ∃ (k : ℕ) (a b : ℝ), a < b ∧ closure (C k ∩ Set.Ioo a b) = Set.Icc a b := by
  have hex : ∃ k : ℕ, ¬ IsNowhereDense (C k) := by
    by_contra! hnw
    have hmeag : IsMeagre B :=
      (isMeagre_iUnion fun k ↦ (hnw k).isMeagre).mono hC_sub
    exact hB.not_isMeagre_of_isCompletelyMetrizableSpace hmeag
  obtain ⟨k, hk⟩ := hex
  have hk_ne : (interior (closure (C k))).Nonempty := Set.nonempty_iff_ne_empty.mpr hk
  obtain ⟨y, hy⟩ := hk_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  refine ⟨k, y - r, y + r, by linarith, closure_inter_Ioo_eq_Icc (by linarith) fun z hz ↦ ?_⟩
  rw [← Real.ball_eq_Ioo] at hz
  exact interior_subset (hball hz)

/-- Given a Bernstein set `B ⊆ ℝ`, a monotone increasing sequence `C : ℕ → Set ℝ` covering `B`, a
lower index bound `k₀`, and an open interval `(a₀, b₀)` with `a₀ < b₀`, there exist `k ≥ k₀` and
a nested nonempty subinterval `(a, b) ⊆ (a₀, b₀)` with `C k ∩ (a, b)` dense in `[a, b]`. -/
theorem exists_nested_interval_of_bernstein_exhaustion {B : Set ℝ} (hB : IsBernsteinSet B)
    {C : ℕ → Set ℝ} (hC_mono : ∀ ⦃m k⦄, m ≤ k → C m ⊆ C k) (hC_sub : B ⊆ ⋃ k, C k)
    (k₀ : ℕ) {a₀ b₀ : ℝ} (hab₀ : a₀ < b₀) :
    ∃ (k : ℕ) (a b : ℝ), k₀ ≤ k ∧ a₀ ≤ a ∧ a < b ∧ b ≤ b₀ ∧
      closure (C k ∩ Set.Ioo a b) = Set.Icc a b := by
  have hcov : B ∩ Set.Ioo a₀ b₀ ⊆ ⋃ m : ℕ, (C (k₀ + m) ∩ Set.Ioo a₀ b₀) := by
    rintro x ⟨hxB, hxI⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp (hC_sub hxB)
    exact mem_iUnion.mpr ⟨m, hC_mono (Nat.le_add_left m k₀) hm, hxI⟩
  have hex : ∃ m : ℕ, ¬ IsNowhereDense (C (k₀ + m) ∩ Set.Ioo a₀ b₀) := by
    by_contra! hnw
    have hmeag : IsMeagre (B ∩ Set.Ioo a₀ b₀) :=
      (isMeagre_iUnion fun m ↦ (hnw m).isMeagre).mono hcov
    exact hB.not_isMeagre_inter_Ioo hab₀ hmeag
  obtain ⟨m, hm⟩ := hex
  have hm_ne : (interior (closure (C (k₀ + m) ∩ Set.Ioo a₀ b₀))).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr hm
  obtain ⟨y, hy⟩ := hm_ne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hint_sub : interior (closure (C (k₀ + m) ∩ Set.Ioo a₀ b₀)) ⊆ Set.Ioo a₀ b₀ := by
    have hcl_sub : closure (C (k₀ + m) ∩ Set.Ioo a₀ b₀) ⊆ Set.Icc a₀ b₀ :=
      closure_minimal (inter_subset_right.trans Set.Ioo_subset_Icc_self) isClosed_Icc
    exact (interior_mono hcl_sub).trans_eq interior_Icc
  have hball_sub : Set.Ioo (y - r) (y + r) ⊆ Set.Ioo a₀ b₀ := by
    intro z hz
    rw [← Real.ball_eq_Ioo] at hz
    exact hint_sub (hball hz)
  have hsub_iff := (Set.Ioo_subset_Ioo_iff (by linarith : y - r < y + r)).mp hball_sub
  refine ⟨k₀ + m, y - r, y + r, Nat.le_add_right k₀ m, hsub_iff.1, by linarith, hsub_iff.2, ?_⟩
  refine closure_inter_Ioo_eq_Icc (by linarith) fun z hz ↦ ?_
  rw [← Real.ball_eq_Ioo] at hz
  exact closure_mono inter_subset_left (interior_subset (hball hz))

/-- Given `m + 1` Bernstein sets `B i ⊆ ℝ` and monotone increasing exhaustions `C i : ℕ → Set ℝ`
with `B i ⊆ ⋃ k, C i k`, there exist `k₀ ≤ … ≤ kₘ` and nested intervals
`(a₀, b₀) ⊇ … ⊇ (aₘ, bₘ)` such that `C i (k j) ∩ (a j, b j)` is dense in `[a j, b j]` for all
`i ≤ j`. -/
theorem exists_nested_intervals_dense_inter (m : ℕ) (B : Fin (m + 1) → Set ℝ)
    (hB : ∀ i, IsBernsteinSet (B i)) (C : Fin (m + 1) → ℕ → Set ℝ)
    (hC_mono : ∀ i ⦃p q⦄, p ≤ q → C i p ⊆ C i q) (hC_sub : ∀ i, B i ⊆ ⋃ k, C i k) :
    ∃ (k : Fin (m + 1) → ℕ) (a b : Fin (m + 1) → ℝ),
      Monotone k ∧ (∀ j, a j < b j) ∧
        (∀ j₁ j₂, j₁ ≤ j₂ → Set.Ioo (a j₂) (b j₂) ⊆ Set.Ioo (a j₁) (b j₁)) ∧
        ∀ j i, i ≤ j → closure (C i (k j) ∩ Set.Ioo (a j) (b j)) = Set.Icc (a j) (b j) := by
  classical
  let State (r : ℕ) := {p : ℕ × ℝ × ℝ // p.2.1 < p.2.2 ∧
    (∀ h : r < m + 1, closure (C ⟨r, h⟩ p.1 ∩ Set.Ioo p.2.1 p.2.2) = Set.Icc p.2.1 p.2.2)}
  have h0 : Nonempty (State 0) := by
    obtain ⟨k0, a0, b0, hab0, hcl0⟩ := exists_dense_interval_of_bernstein_exhaustion_real
      (hB 0) (hC_sub 0)
    exact ⟨⟨(k0, a0, b0), hab0, fun _ ↦ hcl0⟩⟩
  let step : ∀ r : ℕ, State r → State (r + 1) := fun r s ↦
    if hr : r + 1 < m + 1 then
      let hex := exists_nested_interval_of_bernstein_exhaustion (hB ⟨r + 1, hr⟩)
        (hC_mono ⟨r + 1, hr⟩) (hC_sub ⟨r + 1, hr⟩) s.1.1 s.2.1
      ⟨(hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose),
        hex.choose_spec.choose_spec.choose_spec.2.2.1,
        fun _ ↦ hex.choose_spec.choose_spec.choose_spec.2.2.2.2⟩
    else
      ⟨s.1, s.2.1, fun h ↦ False.elim (hr h)⟩
  let seq : ∀ r : ℕ, State r := Nat.rec h0.some step
  have hstep_rel (r : ℕ) (hr : r + 1 < m + 1) :
      (seq r).1.1 ≤ (seq (r + 1)).1.1 ∧
      (seq r).1.2.1 ≤ (seq (r + 1)).1.2.1 ∧
      (seq (r + 1)).1.2.2 ≤ (seq r).1.2.2 := by
    change (seq r).1.1 ≤ (step r (seq r)).1.1 ∧
      (seq r).1.2.1 ≤ (step r (seq r)).1.2.1 ∧
      (step r (seq r)).1.2.2 ≤ (seq r).1.2.2
    dsimp only [step]
    split_ifs
    let hex := exists_nested_interval_of_bernstein_exhaustion (hB ⟨r + 1, hr⟩)
      (hC_mono ⟨r + 1, hr⟩) (hC_sub ⟨r + 1, hr⟩) (seq r).1.1 (seq r).2.1
    exact ⟨hex.choose_spec.choose_spec.choose_spec.1,
      hex.choose_spec.choose_spec.choose_spec.2.1,
      hex.choose_spec.choose_spec.choose_spec.2.2.2.1⟩
  have hmono_nat {r₁ r₂ : ℕ} (hr12 : r₁ ≤ r₂) (hr2 : r₂ < m + 1) :
      (seq r₁).1.1 ≤ (seq r₂).1.1 ∧
      Set.Ioo (seq r₂).1.2.1 (seq r₂).1.2.2 ⊆ Set.Ioo (seq r₁).1.2.1 (seq r₁).1.2.2 := by
    induction r₂ with
    | zero =>
      obtain rfl : r₁ = 0 := Nat.eq_zero_of_le_zero hr12
      exact ⟨le_rfl, Subset.rfl⟩
    | succ r₂ ih =>
      rcases eq_or_lt_of_le hr12 with rfl | hlt
      · exact ⟨le_rfl, Subset.rfl⟩
      · have hle : r₁ ≤ r₂ := Nat.lt_succ_iff.mp hlt
        obtain ⟨hk_ih, hI_ih⟩ := ih hle (Nat.lt_of_succ_lt hr2)
        obtain ⟨hk_step, ha_step, hb_step⟩ := hstep_rel r₂ hr2
        refine ⟨hk_ih.trans hk_step, fun z hz ↦
          hI_ih ⟨ha_step.trans_lt hz.1, hz.2.trans_le hb_step⟩⟩
  let k : Fin (m + 1) → ℕ := fun j ↦ (seq j.1).1.1
  let a : Fin (m + 1) → ℝ := fun j ↦ (seq j.1).1.2.1
  let b : Fin (m + 1) → ℝ := fun j ↦ (seq j.1).1.2.2
  refine ⟨k, a, b, fun j₁ j₂ hj ↦ (hmono_nat hj j₂.2).1, fun j ↦ (seq j.1).2.1,
    fun j₁ j₂ hj ↦ (hmono_nat hj j₂.2).2, fun j i hij ↦ ?_⟩
  have hcl_i : closure (C i (k i) ∩ Set.Ioo (a i) (b i)) = Set.Icc (a i) (b i) :=
    (seq i.1).2.2 i.2
  have hI_sub : Set.Ioo (a j) (b j) ⊆ Set.Ioo (a i) (b i) := (hmono_nat hij j.2).2
  have hk_le : k i ≤ k j := (hmono_nat hij j.2).1
  refine closure_inter_Ioo_eq_Icc (seq j.1).2.1 fun z hz ↦ ?_
  have hzi : z ∈ closure (C i (k i) ∩ Set.Ioo (a i) (b i)) := by
    rw [hcl_i]
    exact Set.Ioo_subset_Icc_self (hI_sub hz)
  exact closure_mono (inter_subset_left.trans (hC_mono i hk_le)) hzi

/-- Corollary yielding a single index `k` and open interval `(a, b)` with `a < b` such that
`C i k ∩ (a, b)` is dense in `[a, b]` for every `i : Fin (m + 1)`. -/
theorem exists_common_interval_dense_inter (m : ℕ) (B : Fin (m + 1) → Set ℝ)
    (hB : ∀ i, IsBernsteinSet (B i)) (C : Fin (m + 1) → ℕ → Set ℝ)
    (hC_mono : ∀ i ⦃p q⦄, p ≤ q → C i p ⊆ C i q) (hC_sub : ∀ i, B i ⊆ ⋃ k, C i k) :
    ∃ (k : ℕ) (a b : ℝ), a < b ∧
      ∀ i : Fin (m + 1), closure (C i k ∩ Set.Ioo a b) = Set.Icc a b := by
  obtain ⟨kseq, aseq, bseq, -, hab, -, hcl⟩ :=
    exists_nested_intervals_dense_inter m B hB C hC_mono hC_sub
  exact ⟨kseq (Fin.last m), aseq (Fin.last m), bseq (Fin.last m), hab (Fin.last m),
    fun i ↦ hcl (Fin.last m) i (Fin.le_last i)⟩

end BaireNestedIntervals

end Papers.arxiv_2110_08867
