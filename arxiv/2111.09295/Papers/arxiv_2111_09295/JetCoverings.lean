module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas Lenseth, Boris Goldfarb, "Merging
   discrete Morse vector fields: a case of stubborn geometric parallelization", arXiv:2111.09295
   (v1), https://arxiv.org/abs/2111.09295, DOI: https://doi.org/10.3390/a14120360. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TreeRealization
public import Papers.arxiv_2111_09295.NerveDecompositions
public import TauCeti.Topology.MetricSpace.Length

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Jet Coverings on Metric Trees and Tree Realizations

Formalization of jet subsets, geodesic lemmas, margin $r - 1$ tree-like jet coverings
(`DefRef{NMNYCF}`, `RemRef{GASS}`), and combinatorial tree-realization specializations from
Section 5 (`SecRef{EX}`) of Douglas Lenseth and Boris Goldfarb, *"Merging discrete Morse vector
fields: a case of stubborn geometric parallelization"* (`arXiv:2111.09295v2`, lines 891–960), under
standard Lean axioms.

## Formalization Notes formalized

1. **Margin $r - 1$ vs. $r$ (`not_isSimplicialForest_thicken_r_jetCover_real`)**: on
   $T = \mathbb{R}$ with $v_0 = 0$ and $r > 1$, $z = 3r - 1/2$ lies in the triple intersection of
   the $r$-thickenings of $B(0, 2r)$, $J(r; r - 1, 3r)$, and $J(3r; r - 1, 3r)$.
2. **Nerve edge radius $3r$ vs. $2(n+1)r$ (`not_oneSkeleton_nerve_adj_of_step_two`)**: for
   $r = 2$, $n_1 = 2$, $n_2 = 4$ on $\mathbb{R}$, $14 \in J(6, 12)$ holds while
   $J(6; 1, 6) \cap J(14; 1, 6) = \emptyset$.
-/

@[expose] public section

namespace Papers.arxiv_2111_09295

/-! ### 3. Jet Subsets, Metric Tree Geodesic Lemmas, and Margin `r - 1` Jet Coverings -/

section JetCoverings

/-- The half-open geodesic interval $[v_0, t) = \{v \in T \mid d(v_0, v) + d(v, t) = d(v_0, t)
\text{ and } v \ne t\}$. -/
def halfOpenGeodesic {T : Type*} [MetricSpace T] (v₀ t : T) : Set T :=
  {v : T | dist v₀ v + dist v t = dist v₀ t ∧ v ≠ t}

@[simp] theorem mem_halfOpenGeodesic {T : Type*} [MetricSpace T] (v₀ t v : T) :
    v ∈ halfOpenGeodesic v₀ t ↔ dist v₀ v + dist v t = dist v₀ t ∧ v ≠ t := Iff.rfl

theorem halfOpenGeodesic.trans {T : Type*} [MetricSpace T] {v₀ v₁ v₂ t : T}
    (h₁ : v₁ ∈ halfOpenGeodesic v₀ v₂) (h₂ : v₂ ∈ halfOpenGeodesic v₀ t) :
    v₁ ∈ halfOpenGeodesic v₀ t ∧ dist v₁ t = dist v₁ v₂ + dist v₂ t := by
  have htri1 := dist_triangle v₀ v₁ t; have htri2 := dist_triangle v₁ v₂ t
  have hadd : dist v₀ v₁ + dist v₁ t = dist v₀ t := by linarith [h₁.1, h₂.1]
  have hdist : dist v₁ t = dist v₁ v₂ + dist v₂ t := by linarith [h₁.1, h₂.1]
  refine ⟨⟨hadd, fun hvt ↦ h₁.2 ?_⟩, hdist⟩
  subst hvt; rw [dist_self] at hdist
  exact dist_eq_zero.mp
    (by linarith [dist_nonneg (x := v₁) (y := v₂), dist_nonneg (x := v₂) (y := v₁)])

/-- In any geodesic metric space, $v \in [v_0, t)$ holds iff $v \ne t$ and $v$ lies on a geodesic
segment $\gamma : [0, 1] \to T$ from $v_0$ to $t$. -/
theorem mem_halfOpenGeodesic_iff_geodesicSegment {T : Type*} [MetricSpace T]
    [TauCeti.IsGeodesicSpace T] (v₀ t v : T) :
    v ∈ halfOpenGeodesic v₀ t ↔
      v ≠ t ∧ ∃ γ : ℝ → T, TauCeti.IsGeodesicSegment γ v₀ t ∧ v ∈ γ '' Set.Icc 0 1 := by
  constructor
  · rintro ⟨hdist, hvt⟩; refine ⟨hvt, ?_⟩
    obtain ⟨γ₁, hγ₁⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment v₀ v
    obtain ⟨γ₂, hγ₂⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment v t
    set D : ℝ := dist v₀ t
    have hD_pos : 0 < D := by linarith [dist_nonneg (x := v₀) (y := v), dist_pos.mpr hvt, hdist]
    set α : ℝ := dist v₀ v / D
    have hα0 : 0 ≤ α := div_nonneg dist_nonneg hD_pos.le
    have hαlt1 : α < 1 := (div_lt_one hD_pos).mpr (by linarith [dist_pos.mpr hvt])
    have h1α : 0 < 1 - α := sub_pos.mpr hαlt1
    have hα_eq : α * D = dist v₀ v := div_mul_cancel₀ _ hD_pos.ne'
    have h1α_eq : (1 - α) * D = dist v t := by dsimp only [α]; field_simp [hD_pos.ne']; linarith
    let γ : ℝ → T := fun s ↦ if s ≤ α then γ₁ (s / α) else γ₂ ((s - α) / (1 - α))
    have hseg : TauCeti.IsGeodesicSegment γ v₀ t := by
      refine TauCeti.isGeodesicSegment_of_dist_le (by simp [γ, hα0, hγ₁.source])
        (by simp [γ, not_le.mpr hαlt1, div_self h1α.ne', hγ₂.target]) fun s₁ hs₁ s₂ hs₂ hs12 ↦ ?_
      by_cases h1 : s₁ ≤ α <;> by_cases h2 : s₂ ≤ α
      · simp only [γ, h1, h2, ↓reduceIte]
        rcases eq_or_lt_of_le hα0 with hαz | hαpos
        · simp [le_antisymm (h1.trans hαz.symm.le) hs₁.1,
            le_antisymm (h2.trans hαz.symm.le) hs₂.1]
        · rw [hγ₁.dist_eq _ ⟨div_nonneg hs₁.1 hαpos.le, (div_le_one hαpos).mpr h1⟩ _
            ⟨div_nonneg hs₂.1 hαpos.le, (div_le_one hαpos).mpr h2⟩,
            abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hs12 hαpos.le)),
            neg_sub, ← sub_div, ← hα_eq]
          exact le_of_eq (by dsimp only [D]; field_simp [hαpos.ne'])
      · have h2gt : α < s₂ := lt_of_not_ge h2; simp only [γ, h1, h2, ↓reduceIte]
        have hd1 : dist (γ₁ (s₁ / α)) v ≤ (α - s₁) * D := by
          rcases eq_or_lt_of_le hα0 with hαz | hαpos
          · have hv₀v : dist v₀ v = 0 := by simpa [← hαz] using hα_eq.symm
            rw [le_antisymm (h1.trans hαz.symm.le) hs₁.1, zero_div, hγ₁.source, ← hαz, sub_zero,
              zero_mul, hv₀v]
          · rw [hγ₁.dist_apply_target ⟨div_nonneg hs₁.1 hαpos.le, (div_le_one hαpos).mpr h1⟩,
              one_sub_div hαpos.ne', ← hα_eq]
            exact le_of_eq (by dsimp only [D]; field_simp [hαpos.ne'])
        have hd2 : dist v (γ₂ ((s₂ - α) / (1 - α))) ≤ (s₂ - α) * D := by
          rw [hγ₂.dist_source_apply ⟨div_nonneg (sub_nonneg.mpr h2gt.le) h1α.le,
            (div_le_one h1α).mpr (sub_le_sub_right hs₂.2 α)⟩, ← h1α_eq]
          exact le_of_eq (by dsimp only [D]; field_simp [h1α.ne'])
        linarith [dist_triangle (γ₁ (s₁ / α)) v (γ₂ ((s₂ - α) / (1 - α)))]
      · exact False.elim (h1 (hs12.trans h2))
      · have h1gt : α < s₁ := lt_of_not_ge h1; have h2gt : α < s₂ := lt_of_not_ge h2
        simp only [γ, h1, h2, ↓reduceIte]
        rw [hγ₂.dist_eq _ ⟨div_nonneg (sub_nonneg.mpr h1gt.le) h1α.le,
            (div_le_one h1α).mpr (sub_le_sub_right hs₁.2 α)⟩ _
          ⟨div_nonneg (sub_nonneg.mpr h2gt.le) h1α.le,
            (div_le_one h1α).mpr (sub_le_sub_right hs₂.2 α)⟩,
          abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right (sub_le_sub_right hs12 α)
            h1α.le)), neg_sub, ← sub_div, sub_sub_sub_cancel_right]
        exact le_of_eq (by rw [← h1α_eq]; dsimp only [D]; field_simp [h1α.ne'])
    refine ⟨γ, hseg, α, ⟨hα0, hαlt1.le⟩, ?_⟩; simp only [γ, le_rfl, ↓reduceIte]
    rcases eq_or_lt_of_le hα0 with hαz | hαpos
    · have hv0 : dist v₀ v = 0 := by simpa [← hαz] using hα_eq.symm
      rw [← hαz, zero_div, hγ₁.source, dist_eq_zero.mp hv0]
    · rw [div_self hαpos.ne', hγ₁.target]
  · rintro ⟨hvt, γ, hγ, s, hs, rfl⟩
    exact ⟨by rw [hγ.dist_source_apply hs, hγ.dist_apply_target hs]; ring, hvt⟩

/-- In any metric tree `T`, for `0 ≤ d ≤ dist v₀ t`, there exists a unique point `v` on `[v₀, t]`
at distance `d` from `v₀`. -/
theorem existsUnique_on_geodesic_of_isRealTree {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ t : T) {d : ℝ} (hd0 : 0 ≤ d) (hdt : d ≤ dist v₀ t) :
    ∃! v : T, dist v₀ v + dist v t = dist v₀ t ∧ dist v₀ v = d := by
  by_cases hD0 : dist v₀ t = 0
  · refine ⟨v₀, ⟨by simp [hD0], by simp; linarith⟩, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    exact dist_eq_zero.mp (by rw [dist_comm]; linarith)
  · set γ := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment v₀ t).choose
    have hγ := (TauCeti.IsGeodesicSpace.exists_isGeodesicSegment v₀ t).choose_spec
    have hDpos : 0 < dist v₀ t := lt_of_le_of_ne dist_nonneg (Ne.symm hD0)
    have hs : d / dist v₀ t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hd0 hDpos.le, (div_le_one hDpos).mpr hdt⟩
    have h1 : dist v₀ (γ (d / dist v₀ t)) = d := by
      rw [hγ.dist_source_apply hs, div_mul_cancel₀ _ hDpos.ne']
    have h2 : dist (γ (d / dist v₀ t)) t = dist v₀ t - d := by
      rw [hγ.dist_apply_target hs, one_sub_div hDpos.ne', div_mul_cancel₀ _ hDpos.ne']
    refine ⟨γ (d / dist v₀ t), ⟨by linarith, h1⟩, fun v₁ ⟨_, hd1⟩ ↦ ?_⟩
    have hmin := Metric.IsRealTree.min_le_gromovProduct v₀ v₁ t (γ (d / dist v₀ t))
    have gp1 : Metric.gromovProduct v₀ v₁ t = d := by rw [Metric.gromovProduct_eq]; linarith
    have gp2 : Metric.gromovProduct v₀ t (γ (d / dist v₀ t)) = d := by
      rw [Metric.gromovProduct_eq, dist_comm t]; linarith
    rw [gp1, gp2, min_self, Metric.gromovProduct_eq, hd1, h1] at hmin
    exact dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)

private lemma treeRealization_depth_le_dist_vert {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (v₀ : V) (x : Metric.TreeRealization hT v₀) :
    x.depth ≤ (G.dist v₀ x.vert : ℝ) := by
  rcases x with _ | ⟨⟨v, _⟩, t⟩
  · change (0 : ℝ) ≤ (G.dist v₀ v₀ : ℝ); simp
  · change (G.dist v₀ v : ℝ) - 1 + t.1 ≤ (G.dist v₀ v : ℝ); linarith [t.2.2]

/-- On `Metric.TreeRealization hT v₀`, any integer distance `d ≤ dist (root hT v₀) t` is realized
along `[root, t]` by `TreeRealization.ofVertex hT v₀ w` with `G.dist v₀ w = d`. -/
theorem exists_vertex_on_geodesic_treeRealization {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (v₀ : V) (t : Metric.TreeRealization hT v₀) {d : ℕ}
    (hd : (d : ℝ) ≤ dist (Metric.TreeRealization.root hT v₀) t) :
    ∃ w : V, G.dist v₀ w = d ∧
      dist (Metric.TreeRealization.root hT v₀) (Metric.TreeRealization.ofVertex hT v₀ w) +
        dist (Metric.TreeRealization.ofVertex hT v₀ w) t =
        dist (Metric.TreeRealization.root hT v₀) t := by
  rw [Metric.TreeRealization.dist_root_eq_depth] at hd
  have hdt_vert : d ≤ G.dist v₀ t.vert :=
    Nat.cast_le.mp (hd.trans (treeRealization_depth_le_dist_vert hT v₀ t))
  let p := hT.connected.geodesicWalk v₀ t.vert
  have hp_geo := hT.connected.isGeodesic_geodesicWalk v₀ t.vert
  have hp_len : p.length = G.dist v₀ t.vert := hT.connected.geodesicWalk_length v₀ t.vert
  let w : V := p.getVert d
  have hdw : G.dist v₀ w = d := by
    have h := hp_geo.dist_getVert (i := 0) (j := d) (Nat.zero_le d) (by rw [hp_len]; exact hdt_vert)
    simpa only [SimpleGraph.Walk.getVert_zero, Nat.sub_zero] using h
  have hdwt : G.dist w t.vert = G.dist v₀ t.vert - d := by
    have h := hp_geo.dist_getVert (i := d) (j := p.length) (by rw [hp_len]; exact hdt_vert) le_rfl
    dsimp only [w]; rwa [SimpleGraph.Walk.getVert_length p, hp_len] at h
  let v := Metric.TreeRealization.ofVertex hT v₀ w
  have hov : v.overlap t = (d : ℝ) := by
    rw [Metric.TreeRealization.overlap_def, Metric.TreeRealization.depth_ofVertex,
      Metric.TreeRealization.vert_ofVertex, hdw, hdwt, Nat.cast_sub hdt_vert,
      show ((d : ℝ) + (G.dist v₀ t.vert : ℝ) - ((G.dist v₀ t.vert : ℝ) - (d : ℝ))) / 2 =
        (d : ℝ) by ring, min_eq_left hd, min_self]
  refine ⟨w, hdw, ?_⟩
  rw [Metric.TreeRealization.dist_root_eq_depth, Metric.TreeRealization.dist_root_eq_depth,
    Metric.TreeRealization.dist_eq, Metric.TreeRealization.depth_ofVertex, hdw, hov]
  ring

/-- Branch trichotomy in a metric tree: points on `[v₀, z]` are ordered by distance from `v₀`. -/
theorem halfOpenGeodesic_trichotomy {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {v₀ z v₁ v₂ : T} (hv₁ : dist v₀ v₁ + dist v₁ z = dist v₀ z)
    (hv₂ : dist v₀ v₂ + dist v₂ z = dist v₀ z) :
    (v₁ ∈ halfOpenGeodesic v₀ v₂ ∧ dist v₀ v₁ < dist v₀ v₂) ∨ v₁ = v₂ ∨
    (v₂ ∈ halfOpenGeodesic v₀ v₁ ∧ dist v₀ v₂ < dist v₀ v₁) := by
  have step : ∀ a b : T, dist v₀ a + dist a z = dist v₀ z →
      dist v₀ b + dist b z = dist v₀ z → dist v₀ a ≤ dist v₀ b →
      dist v₀ a + dist a b = dist v₀ b := fun a b ha hb hab ↦ by
    have hmin := Metric.IsRealTree.min_le_gromovProduct v₀ a z b
    have gpa : Metric.gromovProduct v₀ a z = dist v₀ a := by rw [Metric.gromovProduct_eq]; linarith
    have gpb : Metric.gromovProduct v₀ z b = dist v₀ b := by
      rw [Metric.gromovProduct_eq, dist_comm z b]; linarith
    rw [gpa, gpb, min_eq_left hab, Metric.gromovProduct_eq] at hmin
    exact le_antisymm (by linarith) (dist_triangle v₀ a b)
  rcases lt_trichotomy (dist v₀ v₁) (dist v₀ v₂) with hlt | heq | hgt
  · exact Or.inl ⟨⟨step v₁ v₂ hv₁ hv₂ hlt.le, fun h ↦ by rw [h] at hlt; exact lt_irrefl _ hlt⟩, hlt⟩
  · have hadd := step v₁ v₂ hv₁ hv₂ heq.le
    exact Or.inr (Or.inl (dist_eq_zero.mp (by linarith)))
  · exact Or.inr (Or.inr
      ⟨⟨step v₂ v₁ hv₂ hv₁ hgt.le, fun h ↦ by rw [h] at hgt; exact lt_irrefl _ hgt⟩, hgt⟩)

/-- The **jet** $\J(v) = \{t \in T \mid v \in [v_0, t)\}$ (`DefRef{NMNYCF}`). -/
def jet {T : Type*} [MetricSpace T] (v₀ v : T) : Set T := {t : T | v ∈ halfOpenGeodesic v₀ t}

@[simp] theorem mem_jet {T : Type*} [MetricSpace T] (v₀ v t : T) :
    t ∈ jet v₀ v ↔ v ∈ halfOpenGeodesic v₀ t := Iff.rfl

/-- The **jet ball** $\J(v, l) = \J(v) \cap B(v, l)$ (`DefRef{NMNYCF}`). -/
def jetBall {T : Type*} [MetricSpace T] (v₀ v : T) (l : ℝ) : Set T := jet v₀ v ∩ Metric.ball v l

@[simp] theorem mem_jetBall {T : Type*} [MetricSpace T] (v₀ v t : T) (l : ℝ) :
    t ∈ jetBall v₀ v l ↔ v ∈ halfOpenGeodesic v₀ t ∧ dist v t < l := by
  simp [jetBall, dist_comm]

/-- The **jet annulus** $\J(v; l_1, l_2) = (\J(v, l_2) \setminus B(v, l_1)) \setminus S(v, l_1)$
(`DefRef{NMNYCF}`). -/
def jetAnnulus {T : Type*} [MetricSpace T] (v₀ v : T) (l₁ l₂ : ℝ) : Set T :=
  (jetBall v₀ v l₂ \ Metric.ball v l₁) \ Metric.sphere v l₁

@[simp] theorem mem_jetAnnulus_iff {T : Type*} [MetricSpace T] (v₀ v t : T) (l₁ l₂ : ℝ) :
    t ∈ jetAnnulus v₀ v l₁ l₂ ↔ v ∈ halfOpenGeodesic v₀ t ∧ l₁ < dist v t ∧ dist v t < l₂ := by
  simp only [jetAnnulus, Set.mem_sdiff, mem_jetBall, Metric.mem_ball', Metric.mem_sphere', not_lt]
  exact ⟨fun ⟨⟨⟨hm, h2⟩, h1⟩, hne⟩ ↦ ⟨hm, lt_of_le_of_ne h1 (Ne.symm hne), h2⟩,
    fun ⟨hm, h1, h2⟩ ↦ ⟨⟨⟨hm, h2⟩, h1.le⟩, h1.ne'⟩⟩

theorem halfOpenGeodesic_of_dist_lt {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {v₀ v u x : T} (hvu : v ∈ halfOpenGeodesic v₀ u) (hux : dist u x < dist v u) :
    v ∈ halfOpenGeodesic v₀ x := by
  have hmin := Metric.IsRealTree.min_le_gromovProduct v₀ v u x
  have gpv : Metric.gromovProduct v₀ v u = dist v₀ v := by
    rw [Metric.gromovProduct_eq]; linarith [hvu.1]
  have gpu : dist v₀ v < Metric.gromovProduct v₀ u x := by
    rw [Metric.gromovProduct_eq]
    have htri := dist_triangle v₀ x u; rw [dist_comm x u] at htri; linarith [hvu.1]
  rw [gpv, min_eq_left gpu.le, Metric.gromovProduct_eq] at hmin
  refine ⟨le_antisymm (by linarith) (dist_triangle v₀ v x), fun hvx ↦ ?_⟩
  rw [hvx, dist_comm u x] at hux; exact lt_irrefl _ hux

theorem halfOpenGeodesic_of_mem_jetAnnulus_of_dist_le {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] {v₀ v u x : T} {r m : ℝ}
    (hu : u ∈ jetAnnulus v₀ v (r - 1) (3 * r)) (hux : dist x u ≤ m) (hm : m ≤ r - 1) :
    v ∈ halfOpenGeodesic v₀ x ∧ dist v₀ u - m ≤ dist v₀ x ∧ dist v₀ x ≤ dist v₀ u + m := by
  obtain ⟨hvu, hlt1, _⟩ := (mem_jetAnnulus_iff v₀ v u (r - 1) (3 * r)).mp hu
  refine ⟨halfOpenGeodesic_of_dist_lt hvu (by rw [dist_comm]; linarith),
    by linarith [dist_triangle v₀ x u],
    by rw [dist_comm x u] at hux; linarith [dist_triangle v₀ u x]⟩

theorem mem_thicken_jetAnnulus_bounds {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {v₀ v x : T} {r m : ℝ}
    (hx : x ∈ Metric.thicken m (jetAnnulus v₀ v (r - 1) (3 * r))) (hm : m ≤ r - 1) :
    v ∈ halfOpenGeodesic v₀ x ∧ r - 1 - m < dist v x ∧ dist v x < 3 * r + m := by
  obtain ⟨u, hu, hxu⟩ := hx
  obtain ⟨hvx, hlo, hhi⟩ := halfOpenGeodesic_of_mem_jetAnnulus_of_dist_le hu hxu hm
  obtain ⟨hvu, hlt1, hlt2⟩ := (mem_jetAnnulus_iff v₀ v u (r - 1) (3 * r)).mp hu
  exact ⟨hvx, by linarith [hvx.1, hvu.1], by linarith [hvx.1, hvu.1]⟩

/-- Index type for the scale-`r` jet cover of `T` rooted at `v₀`. -/
abbrev JetCoverIndex {T : Type*} [MetricSpace T] (v₀ : T) (r : ℝ) : Type _ :=
  Option (Σ n : ℕ+, {v : T // dist v₀ v = ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * r})

/-- The scale-`r` jet cover of a metric tree `T` rooted at `v₀` (`DefRef{NMNYCF}`). -/
def jetCover {T : Type*} [MetricSpace T] (v₀ : T) (r : ℝ) : JetCoverIndex v₀ r → Set T
  | none => Metric.ball v₀ (2 * r)
  | some ⟨_, v, _⟩ => jetAnnulus v₀ v (r - 1) (3 * r)

@[simp] theorem jetCover_none {T : Type*} [MetricSpace T] (v₀ : T) (r : ℝ) :
    jetCover v₀ r none = Metric.ball v₀ (2 * r) := rfl

@[simp] theorem jetCover_some {T : Type*} [MetricSpace T] (v₀ : T) (r : ℝ)
    (p : Σ n : ℕ+, {v : T // dist v₀ v = ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * r}) :
    jetCover v₀ r (some p) = jetAnnulus v₀ p.2.1 (r - 1) (3 * r) := rfl

private def jetLevel {T : Type*} [MetricSpace T] {v₀ : T} {r : ℝ} : JetCoverIndex v₀ r → ℕ
  | none => 0
  | some ⟨n, _, _⟩ => n

private lemma dist_jetCenter {T : Type*} [MetricSpace T] {v₀ : T} {r : ℝ}
    (p : Σ n : ℕ+, {v : T // dist v₀ v = ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * r}) :
    dist v₀ p.2.1 = (2 * ((p.1 : ℕ) : ℝ) - 1) * r := by
  have hn : 1 ≤ (p.1 : ℕ) := p.1.2
  rw [p.2.2, Nat.cast_sub (by linarith : 1 ≤ 2 * (p.1 : ℕ)),
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

private lemma dist_root_of_mem_thicken_jetCover {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {v₀ z : T} {r m : ℝ} (hm : m ≤ r - 1) {i : JetCoverIndex v₀ r}
    (hz : z ∈ Metric.thicken m (jetCover v₀ r i)) :
    match i with
    | none => dist v₀ z < 2 * r + m
    | some p => p.2.1 ∈ halfOpenGeodesic v₀ z ∧
        (2 * ((p.1 : ℕ) : ℝ)) * r - 1 - m < dist v₀ z ∧
        dist v₀ z < (2 * ((p.1 : ℕ) : ℝ) + 2) * r + m := by
  cases i with
  | none =>
    obtain ⟨u, hu, hzu⟩ := hz; rw [jetCover_none, Metric.mem_ball'] at hu
    linarith [dist_triangle v₀ u z, dist_comm u z]
  | some p =>
    rw [jetCover_some] at hz
    obtain ⟨hvz, hlo, hhi⟩ := mem_thicken_jetAnnulus_bounds hz hm
    have hv' := dist_jetCenter p; exact ⟨hvz, by linarith [hvz.1], by linarith [hvz.1]⟩

/-- **Property 1 (Covering)**: for $r > 1$, `jetCover v₀ r` covers `T`. -/
theorem isCoverFamily_jetCover {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r : ℝ} (hr : 1 < r) : Metric.IsCoverFamily (Set.range (jetCover v₀ r)) := by
  refine Metric.isCoverFamily_range.mpr fun t ↦ ?_
  by_cases ht : dist v₀ t < 2 * r
  · exact ⟨none, Metric.mem_ball'.mpr ht⟩
  · have hge : 2 * r ≤ dist v₀ t := le_of_not_gt ht
    have hrpos : 0 < r := zero_lt_one.trans hr
    set q : ℝ := dist v₀ t / (2 * r)
    have hq1 : 1 ≤ q := (one_le_div (by positivity)).mpr hge
    set n : ℕ := ⌊q⌋₊; have hn1 : 1 ≤ n := Nat.le_floor (by simpa using hq1)
    have hdiv : q * (2 * r) = dist v₀ t := div_mul_cancel₀ _ (by positivity)
    have h2nr_le : (2 * (n : ℝ)) * r ≤ dist v₀ t := by
      linarith [mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ q))
        (by positivity : 0 ≤ 2 * r)]
    have hdt_lt : dist v₀ t < (2 * (n : ℝ) + 2) * r := by
      linarith [mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) (by positivity : 0 < 2 * r)]
    set d : ℝ := ((2 * n - 1 : ℕ) : ℝ) * r
    have hd_eq : d = (2 * (n : ℝ) - 1) * r := by
      dsimp only [d]; rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hd0 : 0 ≤ d := by rw [hd_eq]; nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1]
    obtain ⟨v, ⟨hadd, hdv⟩, _⟩ :=
      existsUnique_on_geodesic_of_isRealTree v₀ t hd0 (by rw [hd_eq]; linarith)
    have hvt : v ≠ t := fun hvt ↦ by rw [hvt] at hdv; linarith
    refine ⟨some ⟨⟨n, hn1⟩, v, hdv⟩, ?_⟩
    rw [jetCover_some, mem_jetAnnulus_iff]; exact ⟨⟨hadd, hvt⟩, by linarith, by linarith⟩

theorem jetCover_inter_isCoverFamily {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r : ℝ} (hr : 1 < r) (X : Set T) :
    Metric.IsCoverFamily (Set.range fun i ↦ (Subtype.val : ↥X → T) ⁻¹' jetCover v₀ r i) :=
  Metric.isCoverFamily_range.mpr fun x ↦
    let ⟨_, ⟨i, rfl⟩, hx⟩ := isCoverFamily_jetCover v₀ hr x.1; ⟨i, hx⟩

/-- **Property 2 (Diameter bound)**: for $r > 1$, `jetCover v₀ r` is $6r$-bounded. -/
theorem isBoundedCover_jetCover {T : Type*} [MetricSpace T] (v₀ : T) {r : ℝ} (hr : 1 < r) :
    Metric.IsBoundedCover (6 * r) (Set.range (jetCover v₀ r)) := by
  rintro _ ⟨i, rfl⟩ x hx y hy
  cases i with
  | none =>
    rw [jetCover_none, Metric.mem_ball'] at hx hy; linarith [dist_triangle x v₀ y, dist_comm x v₀]
  | some p =>
    rw [jetCover_some, mem_jetAnnulus_iff] at hx hy
    linarith [dist_triangle x p.2.1 y, dist_comm x p.2.1]

theorem jetCover_inter_isBoundedCover {T : Type*} [MetricSpace T] (v₀ : T) {r : ℝ} (hr : 1 < r)
    (X : Set T) :
    Metric.IsBoundedCover (6 * r)
      (Set.range fun i ↦ (Subtype.val : ↥X → T) ⁻¹' jetCover v₀ r i) :=
  fun _ ⟨i, hi⟩ x hx y hy ↦ by
    subst hi; exact isBoundedCover_jetCover v₀ hr (jetCover v₀ r i) ⟨i, rfl⟩ x.1 hx y.1 hy

private lemma halfOpenGeodesic_of_mem_thicken_lt {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] {v₀ z : T} {r m₁ m₂ : ℝ} (hr : 1 < r)
    (hm₁ : m₁ ≤ r - 1) (hm₂ : m₂ ≤ r - 1)
    {p₁ p₂ : Σ n : ℕ+, {v : T // dist v₀ v = ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * r}}
    (hz₁ : z ∈ Metric.thicken m₁ (jetCover v₀ r (some p₁)))
    (hz₂ : z ∈ Metric.thicken m₂ (jetCover v₀ r (some p₂))) (hlt : (p₁.1 : ℕ) < p₂.1) :
    p₁.2.1 ∈ halfOpenGeodesic v₀ p₂.2.1 := by
  have h1 := dist_root_of_mem_thicken_jetCover hm₁ hz₁
  have h2 := dist_root_of_mem_thicken_jetCover hm₂ hz₂
  have hlt_dist : dist v₀ p₁.2.1 < dist v₀ p₂.2.1 := by
    rw [dist_jetCenter, dist_jetCenter]
    have h12 : (p₁.1 : ℝ) + 1 ≤ (p₂.1 : ℝ) := by exact_mod_cast hlt
    nlinarith
  rcases halfOpenGeodesic_trichotomy h1.1.1 h2.1.1 with ⟨h, _⟩ | heq | ⟨_, hgt⟩
  · exact h
  · rw [heq] at hlt_dist; exact False.elim (lt_irrefl _ hlt_dist)
  · exact False.elim (lt_asymm hlt_dist hgt)

private lemma exists_overlap_root_of_mem_jetAnnulus {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] {v₀ v t : T} {r : ℝ} (hr : 1 < r) (hv : dist v₀ v = r)
    (ht : t ∈ jetAnnulus v₀ v (r - 1) (3 * r)) :
    (Metric.ball v₀ (2 * r) ∩ jetAnnulus v₀ v (r - 1) (3 * r)).Nonempty := by
  rw [mem_jetAnnulus_iff] at ht
  rcases lt_or_ge (dist v₀ t) (2 * r) with hlt | hge
  · exact ⟨t, Metric.mem_ball'.mpr hlt, (mem_jetAnnulus_iff _ _ _ _ _).mpr ht⟩
  · obtain ⟨y, ⟨hy_add, hy_dist⟩, _⟩ :=
      existsUnique_on_geodesic_of_isRealTree v₀ t (by linarith)
        (by linarith : 2 * r - 1 / 2 ≤ dist v₀ t)
    have hv_lt : dist v₀ v < dist v₀ y := by linarith
    have hvy : v ∈ halfOpenGeodesic v₀ y := by
      rcases halfOpenGeodesic_trichotomy ht.1.1 hy_add with ⟨h, _⟩ | heq | ⟨_, hgt⟩
      · exact h
      · rw [heq] at hv_lt; exact False.elim (lt_irrefl _ hv_lt)
      · exact False.elim (lt_asymm hv_lt hgt)
    exact ⟨y, Metric.mem_ball'.mpr (by linarith),
      (mem_jetAnnulus_iff _ _ _ _ _).mpr ⟨hvy, by linarith [hvy.1], by linarith [hvy.1]⟩⟩

private lemma exists_overlap_step_of_mem_jetAnnulus {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] {v₀ v₁ v₂ t : T} {r : ℝ} (hr : 1 < r)
    (hv₁ : v₁ ∈ halfOpenGeodesic v₀ v₂) (hd12 : dist v₁ v₂ = 2 * r)
    (ht : t ∈ jetAnnulus v₀ v₂ (r - 1) (3 * r)) :
    (jetAnnulus v₀ v₁ (r - 1) (3 * r) ∩ jetAnnulus v₀ v₂ (r - 1) (3 * r)).Nonempty := by
  rw [mem_jetAnnulus_iff] at ht
  obtain ⟨hv₁t, _⟩ := halfOpenGeodesic.trans hv₁ ht.1
  rcases lt_or_ge (dist v₂ t) r with hlt | hge
  · exact ⟨t, (mem_jetAnnulus_iff _ _ _ _ _).mpr ⟨hv₁t, by linarith [ht.2.1], by linarith⟩,
      (mem_jetAnnulus_iff _ _ _ _ _).mpr ht⟩
  · obtain ⟨y, ⟨hy_add, hy_dist⟩, _⟩ := existsUnique_on_geodesic_of_isRealTree v₀ t
      (by linarith [dist_nonneg (x := v₀) (y := v₂)]) (by linarith [ht.1.1] :
        dist v₀ v₂ + r - 1 / 2 ≤ dist v₀ t)
    have hv₂_lt : dist v₀ v₂ < dist v₀ y := by linarith
    have hv₂y : v₂ ∈ halfOpenGeodesic v₀ y := by
      rcases halfOpenGeodesic_trichotomy ht.1.1 hy_add with ⟨h, _⟩ | heq | ⟨_, hgt⟩
      · exact h
      · rw [heq] at hv₂_lt; exact False.elim (lt_irrefl _ hv₂_lt)
      · exact False.elim (lt_asymm hv₂_lt hgt)
    obtain ⟨hv₁y, _⟩ := halfOpenGeodesic.trans hv₁ hv₂y
    exact ⟨y, (mem_jetAnnulus_iff _ _ _ _ _).mpr ⟨hv₁y, by linarith [hv₂y.1], by linarith [hv₂y.1]⟩,
      (mem_jetAnnulus_iff _ _ _ _ _).mpr ⟨hv₂y, by linarith [hv₂y.1], by linarith [hv₂y.1]⟩⟩

private lemma eq_of_same_jetLevel_of_mem_thicken {T : Type*} [MetricSpace T]
    [Metric.IsRealTree T] {v₀ z : T} {r m : ℝ} (hm : m ≤ r - 1) {i j : JetCoverIndex v₀ r}
    (hzi : z ∈ Metric.thicken m (jetCover v₀ r i))
    (hzj : z ∈ Metric.thicken m (jetCover v₀ r j)) (hlvl : jetLevel i = jetLevel j) : i = j := by
  rcases i with _ | ⟨n₁, v₁, hv₁⟩ <;> rcases j with _ | ⟨n₂, v₂, hv₂⟩
  · rfl
  · exact False.elim (PNat.ne_zero n₂ hlvl.symm)
  · exact False.elim (PNat.ne_zero n₁ hlvl)
  · have hn : n₁ = n₂ := Subtype.ext hlvl; subst hn
    have hi' := dist_root_of_mem_thicken_jetCover hm hzi
    have hj' := dist_root_of_mem_thicken_jetCover hm hzj
    have hv12 : v₁ = v₂ := by
      rcases halfOpenGeodesic_trichotomy hi'.1.1 hj'.1.1 with ⟨_, hlt⟩ | heq | ⟨_, hgt⟩
      · linarith
      · exact heq
      · linarith
    subst hv12; rfl

private lemma jetCover_step_of_mem_thicken {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    {v₀ z : T} {r m₁ m₂ : ℝ} (hr : 1 < r) (hm₁ : m₁ ≤ r - 1) (hm₂ : m₂ ≤ r - 1)
    {i j : JetCoverIndex v₀ r}
    (hzi : z ∈ Metric.thicken m₁ (jetCover v₀ r i))
    (hzj : z ∈ Metric.thicken m₂ (jetCover v₀ r j)) (hlt : jetLevel i < jetLevel j) :
    jetLevel i + 1 = jetLevel j ∧ (jetCover v₀ r i ∩ jetCover v₀ r j).Nonempty := by
  have ha' := dist_root_of_mem_thicken_jetCover hm₁ hzi
  have hb' := dist_root_of_mem_thicken_jetCover hm₂ hzj
  rcases j with _ | qb
  · simp [jetLevel] at hlt
  · obtain ⟨t, ht⟩ : (jetCover v₀ r (some qb)).Nonempty := let ⟨u, hu, _⟩ := hzj; ⟨u, hu⟩
    rcases i with _ | qa
    · simp only [jetLevel] at hlt ⊢
      have hnb1 : (qb.1 : ℕ) = 1 := by
        by_contra hne
        have hnb2 : (2 : ℝ) ≤ (qb.1 : ℕ) := by
          exact_mod_cast (by have := qb.1.2; omega : 2 ≤ (qb.1 : ℕ))
        nlinarith [hb'.2.1]
      exact ⟨by omega, exists_overlap_root_of_mem_jetAnnulus hr
        (by rw [dist_jetCenter, hnb1]; norm_num) ht⟩
    · simp only [jetLevel] at hlt ⊢
      have hnb_eq : (qb.1 : ℕ) = (qa.1 : ℕ) + 1 := by
        by_contra hne
        have hnb2 : (qa.1 : ℝ) + 2 ≤ (qb.1 : ℝ) := by
          exact_mod_cast (by omega : (qa.1 : ℕ) + 2 ≤ qb.1)
        nlinarith [ha'.2.2, hb'.2.1]
      have hvab := halfOpenGeodesic_of_mem_thicken_lt hr hm₁ hm₂ hzi hzj hlt
      have hdab : dist qa.2.1 qb.2.1 = 2 * r := by
        have h1 := dist_jetCenter qa; have h2 := dist_jetCenter qb
        have hnbR : ((qb.1 : ℕ) : ℝ) = (qa.1 : ℝ) + 1 := by exact_mod_cast hnb_eq
        have hsub : dist v₀ qb.2.1 - dist v₀ qa.2.1 = dist qa.2.1 qb.2.1 := by linarith [hvab.1]
        rw [← hsub, h1, h2, hnbR]; ring
      exact ⟨hnb_eq.symm, exists_overlap_step_of_mem_jetAnnulus hr hvab hdab ht⟩

/-- For any $0 \le m \le r - 1$ ($r > 1$), the $m$-thickening of `jetCover v₀ r` has **no triple
intersections**. -/
theorem no_triple_thicken_jetCover {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r m : ℝ} (hr : 1 < r) (hm : m ≤ r - 1)
    (s : Finset (JetCoverIndex v₀ r)) (hs : 3 ≤ s.card) :
    ¬ (⋂ i ∈ s, Metric.thicken m (jetCover v₀ r i)).Nonempty := by
  rintro ⟨z, hz⟩; simp only [Set.mem_iInter] at hz
  have hinj : Set.InjOn (jetLevel (v₀ := v₀) (r := r)) (s : Set (JetCoverIndex v₀ r)) :=
    fun i hi j hj heq ↦ eq_of_same_jetLevel_of_mem_thicken hm (hz i hi) (hz j hj) heq
  let imgs := s.image (jetLevel (v₀ := v₀) (r := r))
  have hcard : 3 ≤ imgs.card := by rw [Finset.card_image_of_injOn hinj]; exact hs
  have hne : imgs.Nonempty := Finset.card_pos.mp (by omega)
  set a := imgs.min' hne; set b := imgs.max' hne
  have ha_mem := Finset.min'_mem imgs hne; have hb_mem := Finset.max'_mem imgs hne
  have hab_le := Finset.min'_le imgs b hb_mem
  have hcard_le : imgs.card ≤ (Finset.Icc a b).card := Finset.card_le_card fun k hk ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le imgs k hk, Finset.le_max' imgs k hk⟩
  rw [Nat.card_Icc] at hcard_le
  have hab2 : a + 2 ≤ b := by omega
  obtain ⟨ia, hia, ha_eq⟩ := Finset.mem_image.mp ha_mem
  obtain ⟨ib, hib, hb_eq⟩ := Finset.mem_image.mp hb_mem
  have hza := dist_root_of_mem_thicken_jetCover hm (hz ia hia)
  have hzb := dist_root_of_mem_thicken_jetCover hm (hz ib hib)
  have hrpos : 0 < r := zero_lt_one.trans hr
  rcases ib with _ | qb
  · simp [jetLevel] at hb_eq; omega
  · simp only [jetLevel] at hb_eq
    rcases ia with _ | qa
    · simp only [jetLevel] at ha_eq
      have hnb2 : (2 : ℝ) ≤ (qb.1 : ℕ) := by exact_mod_cast (by omega : 2 ≤ (qb.1 : ℕ))
      nlinarith [hzb.2.1]
    · simp only [jetLevel] at ha_eq
      have hab_real : (qa.1 : ℝ) + 2 ≤ (qb.1 : ℝ) := by
        exact_mod_cast (by omega : (qa.1 : ℕ) + 2 ≤ qb.1)
      nlinarith [hza.2.2, hzb.2.1]

/-- For any $0 \le m \le r - 1$ ($r > 1$), the $m$-thickening of `jetCover v₀ r` has the **exact
same nerve $1$-skeleton** as `jetCover v₀ r`. -/
theorem oneSkeleton_nerve_thicken_jetCover_eq {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r m : ℝ} (hr : 1 < r) (hm0 : 0 ≤ m) (hm : m ≤ r - 1) :
    (PreAbstractSimplicialComplex.nerve Set.univ
        fun i ↦ Metric.thicken m (jetCover v₀ r i)).oneSkeleton =
      (PreAbstractSimplicialComplex.nerve Set.univ (jetCover v₀ r)).oneSkeleton := by
  ext i j; simp only [oneSkeleton_nerve_adj_iff, and_congr_right_iff]; intro hij
  refine ⟨fun ⟨z, hzi, hzj⟩ ↦ ?_, fun ⟨x, hxi, hxj⟩ ↦
    ⟨x, Metric.subset_thicken hm0 _ hxi, Metric.subset_thicken hm0 _ hxj⟩⟩
  rcases lt_trichotomy (jetLevel i) (jetLevel j) with hlt | heq | hgt
  · exact (jetCover_step_of_mem_thicken hr hm hm hzi hzj hlt).2
  · exact False.elim (hij (eq_of_same_jetLevel_of_mem_thicken hm hzi hzj heq))
  · rw [Set.inter_comm]; exact (jetCover_step_of_mem_thicken hr hm hm hzj hzi hgt).2

/-- Exact adjacency characterization in the nerve $1$-skeleton of `jetCover v₀ r` for
$n_1 < n_2$. -/
theorem jetCover_oneSkeleton_nerve_adj_iff {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r : ℝ} (hr : 1 < r)
    (p₁ p₂ : Σ n : ℕ+, {v : T // dist v₀ v = ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * r})
    (hn : (p₁.1 : ℕ) < p₂.1) :
    (PreAbstractSimplicialComplex.nerve Set.univ (jetCover v₀ r)).oneSkeleton.Adj
        (some p₁) (some p₂) ↔
      p₂.2.1 ∈ jetBall v₀ p₁.2.1 (3 * r) ∧
        (jetAnnulus v₀ p₂.2.1 (r - 1) (3 * r)).Nonempty := by
  rw [oneSkeleton_nerve_adj_iff]
  have h1 := dist_jetCenter p₁; have h2 := dist_jetCenter p₂
  constructor
  · rintro ⟨_, z, hz1, hz2⟩
    have hn2_eq := (jetCover_step_of_mem_thicken hr (m₁ := 0) (m₂ := 0) (by linarith)
      (by linarith) (Metric.subset_thicken le_rfl _ hz1)
      (Metric.subset_thicken le_rfl _ hz2) hn).1
    change (p₁.1 : ℕ) + 1 = (p₂.1 : ℕ) at hn2_eq
    have hv12 := halfOpenGeodesic_of_mem_thicken_lt hr (m₁ := 0) (m₂ := 0)
      (by linarith) (by linarith) (Metric.subset_thicken le_rfl _ hz1)
      (Metric.subset_thicken le_rfl _ hz2) hn
    have hn2R : ((p₂.1 : ℕ) : ℝ) = (p₁.1 : ℝ) + 1 := by exact_mod_cast hn2_eq.symm
    have hd12 : dist p₁.2.1 p₂.2.1 = 2 * r := by
      have hsub : dist v₀ p₂.2.1 - dist v₀ p₁.2.1 = dist p₁.2.1 p₂.2.1 := by linarith [hv12.1]
      rw [← hsub, h1, h2, hn2R]; ring
    exact ⟨(mem_jetBall v₀ p₁.2.1 p₂.2.1 (3 * r)).mpr ⟨hv12, by linarith⟩, ⟨z, hz2⟩⟩
  · rintro ⟨hjb, hne2⟩; rw [mem_jetBall] at hjb
    have hn2_eq : (p₂.1 : ℕ) = (p₁.1 : ℕ) + 1 := by
      have hlt2' : 2 * (p₂.1 : ℕ) < 2 * (p₁.1 : ℕ) + 3 := by
        exact_mod_cast (by nlinarith [hjb.1.1, hjb.2, h1, h2] :
          2 * ((p₂.1 : ℕ) : ℝ) < 2 * ((p₁.1 : ℕ) : ℝ) + 3)
      omega
    have hd12 : dist p₁.2.1 p₂.2.1 = 2 * r := by
      have hn2R : ((p₂.1 : ℕ) : ℝ) = (p₁.1 : ℝ) + 1 := by exact_mod_cast hn2_eq
      have hsub : dist v₀ p₂.2.1 - dist v₀ p₁.2.1 = dist p₁.2.1 p₂.2.1 := by linarith [hjb.1.1]
      rw [← hsub, h1, h2, hn2R]; ring
    refine ⟨fun heq ↦ ?_, exists_overlap_step_of_mem_jetAnnulus hr hjb.1 hd12 hne2.some_mem⟩
    exact (Nat.ne_of_lt hn) (congrArg PNat.val (Sigma.ext_iff.mp (Option.some.inj heq)).1)

/-- For any $0 \le m \le r - 1$ ($r > 1$), the $m$-thickened jet cover is a **simplicial tree**. -/
theorem isSimplicialTree_thicken_jetCover {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r m : ℝ} (hr : 1 < r) (hm0 : 0 ≤ m) (hm : m ≤ r - 1) :
    IsSimplicialTree (fun i ↦ Metric.thicken m (jetCover v₀ r i)) := by
  let W : JetCoverIndex v₀ r → Set T := fun i ↦ Metric.thicken m (jetCover v₀ r i)
  have hne_iff : ∀ i : JetCoverIndex v₀ r, (W i).Nonempty ↔ (jetCover v₀ r i).Nonempty := fun i ↦
    ⟨fun ⟨_, u, hu, _⟩ ↦ ⟨u, hu⟩, fun ⟨u, hu⟩ ↦ ⟨u, Metric.subset_thicken hm0 _ hu⟩⟩
  have hW_none : (W none).Nonempty :=
    (hne_iff none).mpr ⟨v₀, by rw [jetCover_none, Metric.mem_ball', dist_self]; linarith⟩
  have hstep_full : ∀ ⦃i j : JetCoverIndex v₀ r⦄,
      (PreAbstractSimplicialComplex.nerve Set.univ W).oneSkeleton.Adj i j →
      jetLevel i + 1 = jetLevel j ∨ jetLevel j + 1 = jetLevel i := by
    intro i j hadj
    obtain ⟨hij, z, hzi, hzj⟩ := (oneSkeleton_nerve_adj_iff W i j).mp hadj
    rcases lt_trichotomy (jetLevel i) (jetLevel j) with hlt | heq | hgt
    · exact Or.inl (jetCover_step_of_mem_thicken hr hm hm hzi hzj hlt).1
    · exact False.elim (hij (eq_of_same_jetLevel_of_mem_thicken hm hzi hzj heq))
    · exact Or.inr (jetCover_step_of_mem_thicken hr hm hm hzj hzi hgt).1
  have hparent_full : ∀ ⦃u₁ u₂ v : JetCoverIndex v₀ r⦄,
      (PreAbstractSimplicialComplex.nerve Set.univ W).oneSkeleton.Adj u₁ v →
      jetLevel u₁ + 1 = jetLevel v →
      (PreAbstractSimplicialComplex.nerve Set.univ W).oneSkeleton.Adj u₂ v →
      jetLevel u₂ + 1 = jetLevel v → u₁ = u₂ := by
    intro u₁ u₂ v hadj₁ h1 hadj₂ h2
    obtain ⟨_, z₁, hz₁u, hz₁v⟩ := (oneSkeleton_nerve_adj_iff W u₁ v).mp hadj₁
    obtain ⟨_, z₂, hz₂u, hz₂v⟩ := (oneSkeleton_nerve_adj_iff W u₂ v).mp hadj₂
    rcases v with _ | ⟨n, v, hv_eq⟩
    · simp [jetLevel] at h1
    · set mv : ℕ := (n : ℕ); have hmv : 0 < mv := n.2
      rcases u₁ with _ | ⟨n₁, v₁, hv₁⟩ <;> rcases u₂ with _ | ⟨n₂, v₂, hv₂⟩
      · rfl
      · set m₂ : ℕ := (n₂ : ℕ); have hm2 : 0 < m₂ := n₂.2
        change 0 + 1 = mv at h1; change m₂ + 1 = mv at h2; omega
      · set m₁ : ℕ := (n₁ : ℕ); have hm1 : 0 < m₁ := n₁.2
        change m₁ + 1 = mv at h1; change 0 + 1 = mv at h2; omega
      · set m₁ : ℕ := (n₁ : ℕ); set m₂ : ℕ := (n₂ : ℕ)
        change m₁ + 1 = mv at h1; change m₂ + 1 = mv at h2
        have hn12 : n₁ = n₂ := Subtype.ext (by change m₁ = m₂; omega); subst hn12
        have hv1v := halfOpenGeodesic_of_mem_thicken_lt hr hm hm hz₁u hz₁v
          (by change m₁ < mv; omega)
        have hv2v := halfOpenGeodesic_of_mem_thicken_lt hr hm hm hz₂u hz₂v
          (by change m₁ < mv; omega)
        have hd12 : dist v₀ v₁ = dist v₀ v₂ := by rw [hv₁, hv₂]
        have hv12 : v₁ = v₂ := by
          rcases halfOpenGeodesic_trichotomy hv1v.1 hv2v.1 with ⟨_, hlt⟩ | heq | ⟨_, hgt⟩
          · linarith
          · exact heq
          · linarith
        subst hv12; rfl
  have hparent_exists : ∀ i : {i : JetCoverIndex v₀ r // (W i).Nonempty},
      i.1 ≠ none → ∃ u : {i : JetCoverIndex v₀ r // (W i).Nonempty},
        ((PreAbstractSimplicialComplex.nerve Set.univ W).oneSkeleton.induce
          {j : JetCoverIndex v₀ r | (W j).Nonempty}).Adj u i ∧
          jetLevel u.1 + 1 = jetLevel i.1 := by
    rintro ⟨i, hi⟩ hine
    rcases i with _ | ⟨n, v, hv⟩
    · exact False.elim (hine rfl)
    · obtain ⟨t, ht⟩ := (hne_iff (some ⟨n, v, hv⟩)).mp hi; rw [jetCover_some] at ht
      set mNat : ℕ := (n : ℕ); have hm_pos : 0 < mNat := n.2
      rcases Nat.eq_or_lt_of_le hm_pos with hm1 | hm1
      · have hn1 : n = 1 := Subtype.ext (by change (n : ℕ) = 1; omega)
        subst hn1
        have hv_r : dist v₀ v = r := by dsimp only [mNat] at hv; rw [hv]; norm_num
        obtain ⟨y, hy1, hy2⟩ := exists_overlap_root_of_mem_jetAnnulus hr hv_r ht
        exact ⟨⟨none, hW_none⟩, (induce_oneSkeleton_nerve_adj_iff W _ _).mpr
          ⟨by simp, y, Metric.subset_thicken hm0 _ hy1, Metric.subset_thicken hm0 _ hy2⟩, rfl⟩
      · set k : ℕ := mNat - 1
        have hk_pos : 0 < k := by omega
        have hm_eq : mNat = k + 1 := by omega
        let kp : ℕ+ := ⟨k, hk_pos⟩
        have hd_eq : ((2 * (kp : ℕ) - 1 : ℕ) : ℝ) * r = (2 * (k : ℝ) - 1) * r := by
          change ((2 * k - 1 : ℕ) : ℝ) * r = (2 * (k : ℝ) - 1) * r
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        have hv_eq := dist_jetCenter ⟨n, v, hv⟩
        have hm_coe : ((n : ℕ) : ℝ) = (k : ℝ) + 1 := by
          change (mNat : ℝ) = (k : ℝ) + 1; exact_mod_cast hm_eq
        have hd0 : 0 ≤ ((2 * (kp : ℕ) - 1 : ℕ) : ℝ) * r := by
          rw [hd_eq]; nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hk_pos]
        have hdv : ((2 * (kp : ℕ) - 1 : ℕ) : ℝ) * r ≤ dist v₀ v := by
          rw [hd_eq, hv_eq, hm_coe]; nlinarith
        obtain ⟨v', ⟨hv'add, hv'dist⟩, _⟩ := existsUnique_on_geodesic_of_isRealTree v₀ v hd0 hdv
        have hv'dist' : dist v₀ v' = (2 * (k : ℝ) - 1) * r := hv'dist.trans hd_eq
        have hv'ne : v' ≠ v := fun h ↦ by
          have hdist_eq := congrArg (dist v₀) h; rw [hv'dist', hv_eq, hm_coe] at hdist_eq
          have h12 : (k : ℝ) = (k : ℝ) + 1 := by nlinarith
          linarith
        have hd12 : dist v' v = 2 * r := by
          have hsub : dist v₀ v - dist v₀ v' = dist v' v := by linarith [hv'add]
          rw [← hsub, hv'dist', hv_eq, hm_coe]; ring
        obtain ⟨y, hy1, hy2⟩ := exists_overlap_step_of_mem_jetAnnulus hr ⟨hv'add, hv'ne⟩ hd12 ht
        refine ⟨⟨some ⟨kp, v', hv'dist⟩, (hne_iff _).mpr ⟨y, hy1⟩⟩,
          (induce_oneSkeleton_nerve_adj_iff W _ _).mpr ⟨fun h ↦ ?_, y,
            Metric.subset_thicken hm0 _ hy1, Metric.subset_thicken hm0 _ hy2⟩, ?_⟩
        · exact absurd (congrArg (fun x : Σ m : ℕ+, {w // _} ↦ (x.1 : ℕ)) (Option.some.inj h))
            (by change k ≠ mNat; omega)
        · change (kp : ℕ) + 1 = mNat; rw [hm_eq]; rfl
  have htree_skel : ((PreAbstractSimplicialComplex.nerve Set.univ W).oneSkeleton.induce
      {i : JetCoverIndex v₀ r | (W i).Nonempty}).IsTree :=
    isTree_of_level_parent
      ((PreAbstractSimplicialComplex.nerve Set.univ W).oneSkeleton.induce
        {i : JetCoverIndex v₀ r | (W i).Nonempty})
      (fun i ↦ jetLevel i.1) ⟨none, hW_none⟩ rfl
      (fun ⟨i, _⟩ h0 ↦ match i with
        | none => rfl
        | some p => False.elim (PNat.ne_zero p.1 (by simp [jetLevel] at h0)))
      (fun u v h ↦ hstep_full h)
      (fun u₁ u₂ v h1 hl1 h2 hl2 ↦ Subtype.ext (hparent_full h1 hl1 h2 hl2))
      (fun i hi ↦ hparent_exists i (fun heq ↦ hi (Subtype.ext heq)))
  exact ⟨⟨⟨none, hW_none⟩⟩,
    ⟨no_triple_thicken_jetCover v₀ hr hm,
      isAcyclic_of_level_parent
        (PreAbstractSimplicialComplex.nerve Set.univ W).oneSkeleton
        jetLevel hstep_full hparent_full⟩,
    htree_skel⟩

/-- **Property 1 (Simplicial Tree Nerve)**: for $r > 1$, `jetCover v₀ r` is a simplicial tree. -/
theorem isSimplicialTree_jetCover {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r : ℝ} (hr : 1 < r) : IsSimplicialTree (jetCover v₀ r) := by
  have h0 : ∀ i : JetCoverIndex v₀ r, Metric.thicken 0 (jetCover v₀ r i) = jetCover v₀ r i :=
    fun i ↦ by ext x; simp
  simpa only [h0] using isSimplicialTree_thicken_jetCover v₀ hr le_rfl (by linarith)

/-- **Property 3 (Repaired Margin $r - 1$)**: for $r > 1$ and $0 \le m \le r - 1$, `jetCover v₀ r`
is a tree-like decomposition of `T` with margin $m$. -/
theorem isTreeLikeDecomp_jetCover {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r m : ℝ} (hr : 1 < r) (hm0 : 0 ≤ m) (hm : m ≤ r - 1) :
    IsTreeLikeDecomp T m (jetCover v₀ r) :=
  ⟨isCoverFamily_jetCover v₀ hr, isSimplicialTree_thicken_jetCover v₀ hr hm0 hm⟩

theorem isForestLikeDecomp_jetCover_inter {T : Type*} [MetricSpace T] [Metric.IsRealTree T]
    (v₀ : T) {r m : ℝ} (hr : 1 < r) (hm0 : 0 ≤ m) (hm : m ≤ r - 1) (X : Set T) :
    IsForestLikeDecomp ↥X m (fun i ↦ (Subtype.val : ↥X → T) ⁻¹' jetCover v₀ r i) :=
  (isTreeLikeDecomp_jetCover v₀ hr hm0 hm).isForestLikeDecomp.restrict X

/-- **Erratum 1 Counterexample (Margin $r$ fails on $T = \mathbb{R}$)**: for any $r > 1$, the
$r$-thickening of `jetCover (0 : ℝ) r` has a nonempty triple intersection at $z = 3r - 1/2$, hence
is not a simplicial forest. -/
theorem not_isSimplicialForest_thicken_r_jetCover_real {r : ℝ} (hr : 1 < r) :
    ¬ IsSimplicialForest (fun i ↦ Metric.thicken r (jetCover (0 : ℝ) r i)) := by
  intro ⟨hno3, _⟩
  have h0r : dist (0 : ℝ) r = r := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
  have h03r : dist (0 : ℝ) (3 * r) = 3 * r := by
    rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
  have hv1 : dist (0 : ℝ) r = ((2 * (1 : ℕ+) - 1 : ℕ) : ℝ) * r := by simp [h0r]
  have hv2 : dist (0 : ℝ) (3 * r) = ((2 * (2 : ℕ+) - 1 : ℕ) : ℝ) * r := by rw [h03r]; norm_num
  let i₀ : JetCoverIndex (0 : ℝ) r := none
  let i₁ : JetCoverIndex (0 : ℝ) r := some ⟨1, r, hv1⟩
  let i₂ : JetCoverIndex (0 : ℝ) r := some ⟨2, 3 * r, hv2⟩
  have h12 : i₁ ≠ i₂ := fun h ↦
    absurd (congrArg PNat.val (Sigma.ext_iff.mp (Option.some.inj h)).1) (by norm_num)
  let s : Finset (JetCoverIndex (0 : ℝ) r) := {i₀, i₁, i₂}
  have hcard : s.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [i₀, i₁, i₂]), Finset.card_pair h12]
  refine hno3 s (by omega) ⟨3 * r - 1 / 2, ?_⟩
  simp only [s, Finset.mem_insert, Finset.mem_singleton, Set.mem_iInter]
  rintro i (rfl | rfl | rfl)
  · refine ⟨2 * r - 1 / 2, ?_, ?_⟩
    · rw [jetCover_none, Metric.mem_ball', Real.dist_eq, zero_sub, abs_neg,
        abs_of_pos (by linarith)]; linarith
    · rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
  · refine Metric.subset_thicken (by linarith) _ ?_
    rw [jetCover_some, mem_jetAnnulus_iff]
    have hrt : dist r (3 * r - 1 / 2) = 2 * r - 1 / 2 := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
    have h0t : dist (0 : ℝ) (3 * r - 1 / 2) = 3 * r - 1 / 2 := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · refine ⟨4 * r - 1 / 2, ?_, ?_⟩
    · rw [jetCover_some, mem_jetAnnulus_iff]
      have h3rt : dist (3 * r) (4 * r - 1 / 2) = r - 1 / 2 := by
        rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
      have h0t : dist (0 : ℝ) (4 * r - 1 / 2) = 4 * r - 1 / 2 := by
        rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith

/-- **Erratum 2 Counterexample (Edge radius $2(n+1)r$ vs. $3r$ on $T = \mathbb{R}$)**: for $r = 2$,
$n_1 = 2$ ($v_1 = 6$), and $n_2 = 4$ ($v_2 = 14$), $v_2 \in \J(v_1, 2(n_1 + 1)r) = \J(6, 12)$ holds,
yet $(v_1, v_2)$ is not an edge of the nerve $1$-skeleton of `jetCover (0 : ℝ) 2`. -/
theorem not_oneSkeleton_nerve_adj_of_step_two :
    let r : ℝ := 2
    have hv1 : dist (0 : ℝ) 6 = ((2 * (2 : ℕ+) - 1 : ℕ) : ℝ) * r := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by norm_num)]; norm_num
    have hv2 : dist (0 : ℝ) 14 = ((2 * (4 : ℕ+) - 1 : ℕ) : ℝ) * r := by
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by norm_num)]; norm_num
    (14 : ℝ) ∈ jetBall (0 : ℝ) 6 (2 * ((2 : ℕ) + 1) * r) ∧
      ¬ (PreAbstractSimplicialComplex.nerve Set.univ (jetCover (0 : ℝ) r)).oneSkeleton.Adj
          (some ⟨2, 6, hv1⟩) (some ⟨4, 14, hv2⟩) := by
  intro r hv1 hv2
  refine ⟨?_, fun hadj ↦ ?_⟩
  · rw [mem_jetBall]
    exact ⟨⟨by rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num, by norm_num⟩,
      by rw [Real.dist_eq]; norm_num⟩
  · have h := (jetCover_oneSkeleton_nerve_adj_iff (0 : ℝ) (by norm_num : (1 : ℝ) < r)
      ⟨2, 6, hv1⟩ ⟨4, 14, hv2⟩ (by norm_num)).mp hadj
    rw [mem_jetBall, Real.dist_eq] at h; norm_num at h

/-- Combinatorial vertex-indexed jet cover index for a tree `G : SimpleGraph V` rooted at `v₀`. -/
abbrev TreeJetCoverIndex {V : Type*} (G : SimpleGraph V) (v₀ : V) (r : ℕ) : Type _ :=
  Option (Σ n : ℕ+, {w : V // G.dist v₀ w = (2 * (n : ℕ) - 1) * r})

/-- Jet cover of `Metric.TreeRealization hT v₀` indexed by `TreeJetCoverIndex G v₀ r`. -/
noncomputable def treeJetCover {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (v₀ : V)
    (r : ℕ) : TreeJetCoverIndex G v₀ r → Set (Metric.TreeRealization hT v₀)
  | none => Metric.ball (Metric.TreeRealization.root hT v₀) (2 * (r : ℝ))
  | some ⟨_, w, _⟩ => jetAnnulus (Metric.TreeRealization.root hT v₀)
      (Metric.TreeRealization.ofVertex hT v₀ w) ((r : ℝ) - 1) (3 * (r : ℝ))

/-- Lower endpoint vertex distance equals integer depth on `Metric.TreeRealization`. -/
theorem treeRealization_vert_dist_of_depth {V : Type*} {G : SimpleGraph V}
    (hT : G.IsTree) (v₀ : V) {d : ℕ} (hd : 0 < d) (x : Metric.TreeRealization hT v₀)
    (hx : dist (Metric.TreeRealization.root hT v₀) x = (d : ℝ)) : G.dist v₀ x.vert = d := by
  rw [Metric.TreeRealization.dist_root_eq_depth] at hx
  rcases x with _ | ⟨⟨w, _⟩, s⟩
  · change (0 : ℝ) = (d : ℝ) at hx
    have hpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    linarith
  · change (G.dist v₀ w : ℝ) - 1 + s.1 = (d : ℝ) at hx
    change G.dist v₀ w = d
    have h1 : G.dist v₀ w < d + 1 := by
      exact_mod_cast (by linarith [s.2.1] : (G.dist v₀ w : ℝ) < (d : ℝ) + 1)
    have h2 : d ≤ G.dist v₀ w := by
      exact_mod_cast (by linarith [s.2.2] : (d : ℝ) ≤ (G.dist v₀ w : ℝ))
    omega

/-- Equivalence between combinatorial vertex-indexed jet cover indices on `G` and real-tree jet
cover indices on `Metric.TreeRealization hT v₀`. -/
noncomputable def treeJetCoverEquiv {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (v₀ : V)
    {r : ℕ} (hr : 2 ≤ r) :
    TreeJetCoverIndex G v₀ r ≃ JetCoverIndex (Metric.TreeRealization.root hT v₀) (r : ℝ) where
  toFun
    | none => none
    | some ⟨n, w, hw⟩ => some ⟨n, Metric.TreeRealization.ofVertex hT v₀ w, by
        rw [Metric.TreeRealization.dist_root_eq_depth, Metric.TreeRealization.depth_ofVertex, hw]
        push_cast; rfl⟩
  invFun
    | none => none
    | some ⟨n, x, hx⟩ =>
        have hn_pos : 0 < (n : ℕ) := n.2
        some ⟨n, x.vert, treeRealization_vert_dist_of_depth hT v₀
          (d := (2 * (n : ℕ) - 1) * r)
          (Nat.mul_pos (by omega) (Nat.zero_lt_of_lt hr)) x (by rw [Nat.cast_mul]; exact hx)⟩
  left_inv := by rintro (_ | ⟨n, w, hw⟩) <;> [rfl; simp [Metric.TreeRealization.vert_ofVertex]]
  right_inv := by
    rintro (_ | ⟨n, x, hx⟩)
    · rfl
    · dsimp only; congr 1; refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
      have hn_pos : 0 < (n : ℕ) := n.2
      have hd_pos : 0 < (2 * (n : ℕ) - 1) * r := Nat.mul_pos (by omega) (by omega)
      have hdw := treeRealization_vert_dist_of_depth hT v₀
        (d := (2 * (n : ℕ) - 1) * r) hd_pos x (by rw [Nat.cast_mul]; exact hx)
      rw [Metric.TreeRealization.dist_root_eq_depth] at hx
      rcases x with _ | ⟨⟨w, hw⟩, s⟩
      · change (0 : ℝ) = ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * (r : ℝ) at hx
        have hpos : (0 : ℝ) < ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * (r : ℝ) := by
          rw [← Nat.cast_mul]; exact Nat.cast_pos.mpr hd_pos
        linarith
      · change (G.dist v₀ w : ℝ) - 1 + s.1 = ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * (r : ℝ) at hx
        change G.dist v₀ w = (2 * (n : ℕ) - 1) * r at hdw
        have hdwR : (G.dist v₀ w : ℝ) = ((2 * (n : ℕ) - 1 : ℕ) : ℝ) * (r : ℝ) := by
          rw [← Nat.cast_mul]; exact_mod_cast hdw
        have hs1 : s = ⟨1, zero_lt_one, le_rfl⟩ := Subtype.ext (by linarith)
        subst hs1
        change Metric.TreeRealization.ofVertex hT v₀ w =
          Metric.TreeRealization.edgePt hT w hw ⟨1, zero_lt_one, le_rfl⟩
        exact Metric.TreeRealization.ofVertex_ne_root hT hw

@[simp] theorem jetCover_treeJetCoverEquiv {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (v₀ : V) {r : ℕ} (hr : 2 ≤ r) (i : TreeJetCoverIndex G v₀ r) :
    jetCover (Metric.TreeRealization.root hT v₀) (r : ℝ) (treeJetCoverEquiv hT v₀ hr i) =
      treeJetCover hT v₀ r i := by
  cases i with
  | none => rfl
  | some p => rcases p with ⟨n, w, hw⟩; rfl

theorem isCoverFamily_treeJetCover {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (v₀ : V)
    {r : ℕ} (hr : 2 ≤ r) : Metric.IsCoverFamily (Set.range (treeJetCover hT v₀ r)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hrange : Set.range (treeJetCover hT v₀ r) =
      Set.range (jetCover (Metric.TreeRealization.root hT v₀) (r : ℝ)) := by
    rw [← (treeJetCoverEquiv hT v₀ hr).surjective.range_comp]
    congr 1; funext i; exact (jetCover_treeJetCoverEquiv hT v₀ hr i).symm
  rw [hrange]; exact isCoverFamily_jetCover (Metric.TreeRealization.root hT v₀) hrR

theorem isBoundedCover_treeJetCover {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (v₀ : V)
    {r : ℕ} (hr : 2 ≤ r) :
    Metric.IsBoundedCover (6 * (r : ℝ)) (Set.range (treeJetCover hT v₀ r)) := by
  have hrR : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  rintro _ ⟨i, rfl⟩ x hx y hy; rw [← jetCover_treeJetCoverEquiv hT v₀ hr i] at hx hy
  exact isBoundedCover_jetCover (Metric.TreeRealization.root hT v₀) hrR _ ⟨_, rfl⟩ x hx y hy

lemma isTreeLikeDecomp_of_equiv {X : Type*} [MetricSpace X] {k : ℝ}
    {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) {U₁ : ι₁ → Set X} {U₂ : ι₂ → Set X}
    (hcov : Metric.IsCoverFamily (Set.range U₁)) (hU₂ : IsTreeLikeDecomp X k U₂)
    (hset : ∀ i : ι₁, U₁ i = U₂ (e i)) : IsTreeLikeDecomp X k U₁ := by
  let W₁ : ι₁ → Set X := fun i ↦ Metric.thicken k (U₁ i)
  let W₂ : ι₂ → Set X := fun j ↦ Metric.thicken k (U₂ j)
  have hW : ∀ i, W₁ i = W₂ (e i) := fun i ↦ by simp [W₁, W₂, hset i]
  have hfor : IsSimplicialForest W₁ := by
    convert hU₂.2.isSimplicialForest.comap W₂ e.toEmbedding using 1; funext i; exact hW i
  let g : (PreAbstractSimplicialComplex.nerve Set.univ W₁).oneSkeleton.induce
        {i : ι₁ | (W₁ i).Nonempty} ≃g
      (PreAbstractSimplicialComplex.nerve Set.univ W₂).oneSkeleton.induce
        {j : ι₂ | (W₂ j).Nonempty} :=
    { toFun := fun i ↦ ⟨e i.1, show (W₂ (e i.1)).Nonempty from hW i.1 ▸ i.2⟩
      invFun := fun j ↦ ⟨e.symm j.1, show (W₁ (e.symm j.1)).Nonempty by
        rw [hW, e.apply_symm_apply]; exact j.2⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (e.symm_apply_apply i)
      right_inv := fun ⟨j, _⟩ ↦ Subtype.ext (e.apply_symm_apply j)
      map_rel_iff' := fun {a b} ↦ by
        simp only [induce_oneSkeleton_nerve_adj_iff, hW]
        exact and_congr_left fun _ ↦ e.apply_eq_iff_eq.not }
  obtain ⟨⟨j₀, hj₀⟩⟩ := hU₂.2.1
  have hj₀' : (W₂ (e (e.symm j₀))).Nonempty := by simpa [W₂] using hj₀
  rw [← hW (e.symm j₀)] at hj₀'
  exact ⟨hcov, ⟨⟨⟨e.symm j₀, hj₀'⟩⟩, hfor, g.isTree_iff.mpr hU₂.2.2.2⟩⟩

theorem isTreeLikeDecomp_treeJetCover {V : Type*} {G : SimpleGraph V} (hT : G.IsTree) (v₀ : V)
    {r : ℕ} (hr : 2 ≤ r) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ (r : ℝ) - 1) :
    IsTreeLikeDecomp (Metric.TreeRealization hT v₀) m (treeJetCover hT v₀ r) :=
  isTreeLikeDecomp_of_equiv (treeJetCoverEquiv hT v₀ hr) (isCoverFamily_treeJetCover hT v₀ hr)
    (isTreeLikeDecomp_jetCover (Metric.TreeRealization.root hT v₀)
      (by exact_mod_cast (by omega : 1 < r)) hm0 hm)
    fun i ↦ (jetCover_treeJetCoverEquiv hT v₀ hr i).symm

theorem isForestLikeDecomp_treeJetCover_inter {V : Type*} {G : SimpleGraph V} (hT : G.IsTree)
    (v₀ : V) {r : ℕ} (hr : 2 ≤ r) {m : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ (r : ℝ) - 1)
    (X : Set (Metric.TreeRealization hT v₀)) :
    IsForestLikeDecomp ↥X m (fun i ↦ (Subtype.val : ↥X → _) ⁻¹' treeJetCover hT v₀ r i) :=
  (isTreeLikeDecomp_treeJetCover hT v₀ hr hm0 hm).isForestLikeDecomp.restrict X

end JetCoverings

end Papers.arxiv_2111_09295
