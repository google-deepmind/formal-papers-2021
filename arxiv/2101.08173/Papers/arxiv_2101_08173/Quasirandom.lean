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

public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Closeness
public import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.SmallGraphs

/-!
# Asymptotic Labeled Subgraph Counts and Chung–Graham–Wilson Properties

This module formalizes the foundational definitions of Section 2 of Shapira and Tyomkyn
(*Quasirandom Graphs and the Pantograph Equation*, `arXiv:2101.08173v2`): edge counts for small
pattern graphs, isomorphism invariance of labeled copy counts and homomorphism densities, asymptotic
labeled copy counts `N(H, G_k) = (1 + o(1)) p^{|E(H)|} |V(G_k)|^{|V(H)|}`, and the three
Chung–Graham–Wilson properties `(P1)`, `(P2)`, and `(P3)` (``).

## Main declarations

- `Papers.arxiv_2101_08173.natCard_edgeSet_top_fin_two`,
  `Papers.arxiv_2101_08173.natCard_edgeSet_cycleGraph_four`,
  `Papers.arxiv_2101_08173.copyCongrIso`,
  `Papers.arxiv_2101_08173.labelledCopyCount_congr_iso`,
  `Papers.arxiv_2101_08173.homDensityFin_congr_iso`,
  `Papers.arxiv_2101_08173.labelledCopyCount_induce_top_fin_two_eq_sum`,
  `Papers.arxiv_2101_08173.labelledCopyCount_induce_top_fin_two_le_sq`,
  `Papers.arxiv_2101_08173.labelledCopyCount_induce_top_fin_two_eq_zero_of_isIndepSet`:
  small-pattern edge cardinalities, isomorphism invariance, and induced-edge formulas.
- `Papers.arxiv_2101_08173.HasAsymptoticLabelledCopyCount`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_def`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_iff`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_iff_exists_littleO`,
  `Papers.arxiv_2101_08173.HasAsymptoticLabelledCopyCount.congr_iso`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_congr_iso`,
  `Papers.arxiv_2101_08173.hasAsymptoticLabelledCopyCount_iff_tendsto_homDensityFin`:
  asymptotic labeled copy counts, `(1 + o(1))` relative-error characterization, and homomorphism
  density bridge.
- `Papers.arxiv_2101_08173.QuasirandomP1`, `Papers.arxiv_2101_08173.quasirandomP1_def`,
  `Papers.arxiv_2101_08173.quasirandomP1_iff`,
  `Papers.arxiv_2101_08173.quasirandomP1_iff_tendsto`,
  `Papers.arxiv_2101_08173.QuasirandomP1.congr_iso`,
  `Papers.arxiv_2101_08173.QuasirandomP2`, `Papers.arxiv_2101_08173.quasirandomP2_def`,
  `Papers.arxiv_2101_08173.quasirandomP2_iff`,
  `Papers.arxiv_2101_08173.quasirandomP2_iff_forall_fintype`,
  `Papers.arxiv_2101_08173.QuasirandomP2.quasirandomP1`,
  `Papers.arxiv_2101_08173.QuasirandomP2.congr_iso`,
  `Papers.arxiv_2101_08173.QuasirandomP3`, `Papers.arxiv_2101_08173.quasirandomP3_def`,
  `Papers.arxiv_2101_08173.quasirandomP3_iff`,
  `Papers.arxiv_2101_08173.QuasirandomP3.congr_iso`,
  `Papers.arxiv_2101_08173.quasirandomP3_iff_exists_littleO`:
  the three Chung–Graham–Wilson quasirandomness properties `(P1)`, `(P2)`, and `(P3)`.

## Source correspondence

- Section 2 (`Quasirandom graphs and forcing families`) of `main.tex`
  (`arXiv:2101.08173v2`, lines 80–139):
  - Asymptotic labeled copy counts (lines 86–115): `HasAsymptoticLabelledCopyCount`,
    `hasAsymptoticLabelledCopyCount_def`, `hasAsymptoticLabelledCopyCount_iff`,
    `hasAsymptoticLabelledCopyCount_iff_exists_littleO`, `HasAsymptoticLabelledCopyCount.congr_iso`,
    `hasAsymptoticLabelledCopyCount_congr_iso`,
    `hasAsymptoticLabelledCopyCount_iff_tendsto_homDensityFin`.
  - `` properties (Theorem 1, lines 120–130): `QuasirandomP1`, `quasirandomP1_def`,
    `quasirandomP1_iff`, `quasirandomP1_iff_tendsto`, `QuasirandomP2`, `quasirandomP2_def`,
    `quasirandomP2_iff`, `quasirandomP2_iff_forall_fintype`, `QuasirandomP3`, `quasirandomP3_def`,
    `quasirandomP3_iff`, `quasirandomP3_iff_exists_littleO`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter TauCeti.DenseGraphLimits
open scoped Finset Topology

namespace Papers.arxiv_2101_08173

/-! ### 1. Cardinality of small pattern edge sets and labeled copy counts -/

section SmallGraphEdges

/-- The complete graph `K₂` on `Fin 2` has `1` edge. -/
theorem natCard_edgeSet_top_fin_two :
    Nat.card (⊤ : SimpleGraph (Fin 2)).edgeSet = 1 := by
  have hk2 : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rwa [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

/-- The `4`-cycle `SimpleGraph.cycleGraph 4` has `4` edges. -/
theorem natCard_edgeSet_cycleGraph_four :
    Nat.card (SimpleGraph.cycleGraph 4).edgeSet = 4 := by
  have hc4 : (SimpleGraph.cycleGraph 4).edgeFinset.card = 4 := by decide
  rwa [Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]

end SmallGraphEdges

section CopyIso

/-- Graph isomorphisms on pattern and host induce an equivalence of `SimpleGraph.Copy` types. -/
def copyCongrIso {V V' W W' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    SimpleGraph.Copy H G ≃ SimpleGraph.Copy H' G' where
  toFun c := (eG.toCopy.comp c).comp eH.symm.toCopy
  invFun c := (eG.symm.toCopy.comp c).comp eH.toCopy
  left_inv c := by ext w; simp
  right_inv c := by ext w; simp

/-- Labeled copy counts are invariant under isomorphisms of both the host and pattern graphs. -/
theorem labelledCopyCount_congr_iso {V V' W W' : Type*} [Fintype V] [Fintype V']
    [Fintype W] [Fintype W'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    G.labelledCopyCount H = G'.labelledCopyCount H' := by
  classical
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount,
    ← SimpleGraph.card_injective_hom_eq_labelledCopyCount]
  exact Nat.card_congr
    { toFun := fun φ ↦ ⟨(eG.toHom.comp φ.1).comp eH.symm.toHom,
        eG.injective.comp (φ.2.comp eH.symm.injective)⟩
      invFun := fun ψ ↦ ⟨(eG.symm.toHom.comp ψ.1).comp eH.toHom,
        eG.symm.injective.comp (ψ.2.comp eH.injective)⟩
      left_inv := fun φ ↦ by ext w; simp
      right_inv := fun ψ ↦ by ext w; simp }

/-- Homomorphism densities `homDensityFin` are invariant under graph isomorphisms of both the
pattern and host graphs. -/
theorem homDensityFin_congr_iso {V V' W W' : Type*} [Fintype V] [Fintype V']
    [Fintype W] [Fintype W'] {G : SimpleGraph V} {G' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : G ≃g G') (eH : H ≃g H') :
    homDensityFin H G = homDensityFin H' G' := by
  rw [homDensityFin_def, homDensityFin_def, Fintype.card_congr eG.toEquiv,
    Fintype.card_congr eH.toEquiv]
  congr 2
  exact Nat.card_congr
    { toFun := fun φ ↦ (eG.toHom.comp φ).comp eH.symm.toHom
      invFun := fun ψ ↦ (eG.symm.toHom.comp ψ).comp eH.toHom
      left_inv := fun φ ↦ by ext w; simp
      right_inv := fun ψ ↦ by ext w; simp }

private lemma natCard_edgeSet_congr_iso {W W' : Type*} {H : SimpleGraph W} {H' : SimpleGraph W'}
    (eH : H ≃g H') : Nat.card H.edgeSet = Nat.card H'.edgeSet :=
  Nat.card_congr eH.mapEdgeSet

private lemma labelledCopyCount_top_fin_two_eq_natCard_hom {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.labelledCopyCount (⊤ : SimpleGraph (Fin 2)) = Nat.card ((⊤ : SimpleGraph (Fin 2)) →g G) := by
  rw [← SimpleGraph.card_injective_hom_eq_labelledCopyCount, SimpleGraph.card_injective_top_hom]

/-- In an induced subgraph `G.induce S`, the number of labeled copies of `K₂` equals the number of
ordered adjacent pairs in `S × S`. -/
theorem labelledCopyCount_induce_top_fin_two_eq_sum {V : Type*} (G : SimpleGraph V)
    [DecidableRel G.Adj] (S : Finset V) :
    ((G.induce (S : Set V)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) =
      ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℝ) else 0 := by
  classical
  rw [labelledCopyCount_top_fin_two_eq_natCard_hom, SimpleGraph.card_hom_eq_card_adjPreservingMaps]
  let e : {ψ : Fin 2 → ↥(S : Set V) //
      ∀ a b, (⊤ : SimpleGraph (Fin 2)).Adj a b → (G.induce (S : Set V)).Adj (ψ a) (ψ b)} ≃
      {p : ↥(S : Set V) × ↥(S : Set V) // G.Adj p.1.val p.2.val} :=
    { toFun := fun ψ ↦ ⟨(ψ.1 0, ψ.1 1), ψ.2 0 1 (by decide)⟩
      invFun := fun p ↦ ⟨![p.val.1, p.val.2], fun a b hab ↦ by
        fin_cases a <;> fin_cases b
        exacts [(hab rfl).elim, p.property, p.property.symm, (hab rfl).elim]⟩
      left_inv := fun ψ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsum : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then (1 : ℕ) else 0) =
      #{p : ↥(S : Set V) × ↥(S : Set V) | G.Adj p.1.val p.2.val} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hattach : ∀ f : ↥(S : Set V) → ℕ, (∑ x : ↥(S : Set V), f x) = ∑ x ∈ S.attach, f x :=
      fun _ ↦ rfl
    rw [hattach, ← Finset.sum_attach S fun u ↦ ∑ v ∈ S, if G.Adj u v then 1 else 0]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [hattach, ← Finset.sum_attach S fun v ↦ if G.Adj u.val v then 1 else 0]
  rw [← hsum]; push_cast
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> rfl

/-- In `G.induce S`, the number of labeled copies of `K₂` is bounded by `|S| ^ 2`. -/
theorem labelledCopyCount_induce_top_fin_two_le_sq {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    ((G.induce (S : Set V)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) ≤
      (S.card : ℝ) ^ 2 := by
  classical
  rw [labelledCopyCount_induce_top_fin_two_eq_sum]
  refine (Finset.sum_le_sum fun u _ ↦
    Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun v _ ↦ ?_).trans_eq (by simp [sq])
  split_ifs <;> norm_num

/-- If `S` is an independent set in `G`, then `G.induce S` contains `0` labeled copies of `K₂`. -/
theorem labelledCopyCount_induce_top_fin_two_eq_zero_of_isIndepSet {V : Type*}
    {G : SimpleGraph V} {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (G.induce (S : Set V)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) = 0 := by
  classical
  have h0 : ((G.induce (S : Set V)).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) = 0 := by
    rw [labelledCopyCount_induce_top_fin_two_eq_sum]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    rw [ite_eq_right_iff]; exact fun hadj ↦ False.elim (hS hu hv hadj.ne hadj)
  exact_mod_cast h0

end CopyIso

/-! ### 2. Asymptotic labeled copy counts -/

section AsymptoticCopyCount

/-- A sequence of finite graphs `G k` on `V k` has **asymptotic labeled copy count**
`(1 + o(1)) p ^ |E(H)| |V k| ^ |V(H)|` of a finite pattern graph `H` if the normalized labeled copy
count `labelledCopyCount (G k) H / |V k| ^ |V(H)|` converges to `p ^ |E(H)|` as `k → ∞`. -/
def HasAsymptoticLabelledCopyCount {V : ℕ → Type*} [∀ k, Fintype (V k)] {W : Type*} [Fintype W]
    (p : ℝ) (G : ∀ k, SimpleGraph (V k)) (H : SimpleGraph W) : Prop :=
  Tendsto
    (fun k ↦ ((G k).labelledCopyCount H : ℝ) / (Fintype.card (V k) : ℝ) ^ Fintype.card W)
    atTop (𝓝 (p ^ Nat.card H.edgeSet))

/-- Defining equation of `HasAsymptoticLabelledCopyCount`. -/
theorem hasAsymptoticLabelledCopyCount_def {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {W : Type*} [Fintype W] (p : ℝ) (G : ∀ k, SimpleGraph (V k)) (H : SimpleGraph W) :
    HasAsymptoticLabelledCopyCount p G H =
      Tendsto
        (fun k ↦ ((G k).labelledCopyCount H : ℝ) / (Fintype.card (V k) : ℝ) ^ Fintype.card W)
        atTop (𝓝 (p ^ Nat.card H.edgeSet)) := by rfl
@[simp, grind =] theorem hasAsymptoticLabelledCopyCount_iff {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {W : Type*} [Fintype W] {p : ℝ} {G : ∀ k, SimpleGraph (V k)} {H : SimpleGraph W} :
    HasAsymptoticLabelledCopyCount p G H ↔
      Tendsto
        (fun k ↦ ((G k).labelledCopyCount H : ℝ) / (Fintype.card (V k) : ℝ) ^ Fintype.card W)
        atTop (𝓝 (p ^ Nat.card H.edgeSet)) := by rfl

/-- Isomorphism invariance of `HasAsymptoticLabelledCopyCount` along sequences of host isomorphisms
and pattern isomorphisms. -/
theorem HasAsymptoticLabelledCopyCount.congr_iso {V V' : ℕ → Type*}
    [∀ k, Fintype (V k)] [∀ k, Fintype (V' k)] {W W' : Type*} [Fintype W] [Fintype W']
    {p : ℝ} {G : ∀ k, SimpleGraph (V k)} {G' : ∀ k, SimpleGraph (V' k)}
    {H : SimpleGraph W} {H' : SimpleGraph W'}
    (eG : ∀ k, G k ≃g G' k) (eH : H ≃g H') (h : HasAsymptoticLabelledCopyCount p G H) :
    HasAsymptoticLabelledCopyCount p G' H' := by
  rw [hasAsymptoticLabelledCopyCount_iff] at h ⊢
  rw [← natCard_edgeSet_congr_iso eH]; convert h using 1; ext k
  rw [labelledCopyCount_congr_iso (eG k) eH, Fintype.card_congr (eG k).toEquiv,
    Fintype.card_congr eH.toEquiv]

/-- Equivalence of `HasAsymptoticLabelledCopyCount` under graph isomorphisms of the host sequence
and the pattern graph. -/
theorem hasAsymptoticLabelledCopyCount_congr_iso {V V' : ℕ → Type*}
    [∀ k, Fintype (V k)] [∀ k, Fintype (V' k)] {W W' : Type*} [Fintype W] [Fintype W']
    {p : ℝ} {G : ∀ k, SimpleGraph (V k)} {G' : ∀ k, SimpleGraph (V' k)}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eG : ∀ k, G k ≃g G' k) (eH : H ≃g H') :
    HasAsymptoticLabelledCopyCount p G H ↔ HasAsymptoticLabelledCopyCount p G' H' :=
  ⟨fun h ↦ h.congr_iso eG eH, fun h ↦ h.congr_iso (fun k ↦ (eG k).symm) eH.symm⟩

/-- Characterization of `HasAsymptoticLabelledCopyCount` in `(1 + o(1))` relative-error form when
`0 < p` and `|V k| → ∞`: there exists `δ : ℕ → ℝ` with `δ k → 0` such that eventually
`labelledCopyCount (G k) H = (1 + δ k) * p ^ |E(H)| * |V k| ^ |V(H)|`. -/
theorem hasAsymptoticLabelledCopyCount_iff_exists_littleO {V : ℕ → Type*} [∀ k, Fintype (V k)]
    {W : Type*} [Fintype W] {p : ℝ} (hp : 0 < p) {G : ∀ k, SimpleGraph (V k)}
    (hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop) (H : SimpleGraph W) :
    HasAsymptoticLabelledCopyCount p G H ↔
      ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, ((G k).labelledCopyCount H : ℝ) =
          (1 + δ k) * p ^ Nat.card H.edgeSet * (Fintype.card (V k) : ℝ) ^ Fintype.card W := by
  set e := Nat.card H.edgeSet; set m := Fintype.card W
  have hpe : 0 < p ^ e := pow_pos hp e
  constructor
  · intro h; rw [hasAsymptoticLabelledCopyCount_iff] at h
    let δ : ℕ → ℝ := fun k ↦
      (((G k).labelledCopyCount H : ℝ) / (Fintype.card (V k) : ℝ) ^ m) / p ^ e - 1
    have hδ : Tendsto δ atTop (𝓝 0) := by
      have hdiv := h.div_const (p ^ e); rw [div_self hpe.ne'] at hdiv
      simpa [δ] using hdiv.sub_const 1
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hV.eventually_gt_atTop 0] with k hk
    have hn0 : (Fintype.card (V k) : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hk.ne')
    have hpe0 : p ^ e ≠ 0 := hpe.ne'
    dsimp only [δ]; field_simp [hn0, hpe0]; ring
  · rintro ⟨δ, hδ, hev⟩; rw [hasAsymptoticLabelledCopyCount_iff]
    have h1 : Tendsto (fun k ↦ (1 + δ k) * p ^ e) atTop (𝓝 ((1 + 0) * p ^ e)) :=
      (tendsto_const_nhds.add hδ).mul_const (p ^ e)
    rw [add_zero, one_mul] at h1; refine h1.congr' ?_
    filter_upwards [hev, hV.eventually_gt_atTop 0] with k hk hpos
    have hn0 : (Fintype.card (V k) : ℝ) ^ m ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr hpos.ne')
    rw [hk, mul_div_cancel_right₀ _ hn0]

private lemma tendsto_descFactorial_div_pow {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) (m : ℕ) :
    Tendsto (fun k ↦ ((n k).descFactorial m : ℝ) / (n k : ℝ) ^ m) atTop (𝓝 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hterm : Tendsto (fun k ↦ ((n k : ℝ) - (m : ℝ)) / (n k : ℝ)) atTop (𝓝 1) := by
      have hsub : Tendsto (fun k ↦ (1 : ℝ) - (m : ℝ) / (n k : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn))
      rw [sub_zero] at hsub; refine hsub.congr' ?_
      filter_upwards [hn.eventually_gt_atTop m] with k hk
      have hnk0 : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
      field_simp [hnk0]
    have hprod := ih.mul hterm; rw [mul_one] at hprod; refine hprod.congr' ?_
    filter_upwards [hn.eventually_gt_atTop m] with k hk
    rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hk.le, pow_succ]; ring

/-- When `|V k| → ∞`, asymptotic labeled copy count `(1 + o(1)) p ^ |E(H)| |V k| ^ |V(H)|` is
equivalent to convergence of the finite homomorphism density `homDensityFin H (G k)` to
`p ^ |E(H)|`. -/
theorem hasAsymptoticLabelledCopyCount_iff_tendsto_homDensityFin
    {V : ℕ → Type*} [∀ k, Fintype (V k)] {W : Type*} [Fintype W] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} (hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop)
    (H : SimpleGraph W) :
    HasAsymptoticLabelledCopyCount p G H ↔
      Tendsto (fun k ↦ homDensityFin H (G k)) atTop (𝓝 (p ^ Nat.card H.edgeSet)) := by
  have hdesc := tendsto_descFactorial_div_pow hV (Fintype.card W)
  have hgap : Tendsto (fun k ↦ homDensityFin H (G k) - injHomDensity H (G k)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ by
      rw [Real.norm_eq_abs]; exact homDensityFin_sub_injHomDensity_le H (G k))
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hV))
  have hev_eq : ∀ᶠ k in atTop,
      (((G k).labelledCopyCount H : ℝ) / (Fintype.card (V k) : ℝ) ^ Fintype.card W) =
        injHomDensity H (G k) * (((Fintype.card (V k)).descFactorial (Fintype.card W) : ℝ) /
          (Fintype.card (V k) : ℝ) ^ Fintype.card W) := by
    filter_upwards [hV.eventually_gt_atTop (Fintype.card W)] with k hk
    have hdf_ne : ((Fintype.card (V k)).descFactorial (Fintype.card W) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hk.le).ne'
    rw [injHomDensity_eq_labelledCopyCount_div]; field_simp [hdf_ne]
  constructor
  · intro hcopy; rw [hasAsymptoticLabelledCopyCount_iff] at hcopy
    have hinj : Tendsto (fun k ↦ injHomDensity H (G k)) atTop (𝓝 (p ^ Nat.card H.edgeSet)) := by
      have hdiv := hcopy.div hdesc one_ne_zero; rw [div_one] at hdiv; refine hdiv.congr' ?_
      filter_upwards [hev_eq, hV.eventually_gt_atTop (Fintype.card W)] with k hkEq hkGt
      have hdf_pos := Nat.descFactorial_pos.mpr hkGt.le
      have hnk_pos : 0 < Fintype.card (V k) := lt_of_le_of_lt (Nat.zero_le _) hkGt
      have hratio_ne : (((Fintype.card (V k)).descFactorial (Fintype.card W) : ℝ) /
          (Fintype.card (V k) : ℝ) ^ Fintype.card W) ≠ 0 :=
        div_ne_zero (Nat.cast_ne_zero.mpr hdf_pos.ne')
          (pow_ne_zero _ (Nat.cast_ne_zero.mpr hnk_pos.ne'))
      change (((G k).labelledCopyCount H : ℝ) / (Fintype.card (V k) : ℝ) ^ Fintype.card W) /
          (((Fintype.card (V k)).descFactorial (Fintype.card W) : ℝ) /
            (Fintype.card (V k) : ℝ) ^ Fintype.card W) = injHomDensity H (G k)
      rw [hkEq, mul_div_cancel_right₀ _ hratio_ne]
    have hhom := hinj.add hgap; rw [add_zero] at hhom; exact hhom.congr fun k ↦ by ring
  · intro hhom; rw [hasAsymptoticLabelledCopyCount_iff]
    have hinj : Tendsto (fun k ↦ injHomDensity H (G k)) atTop (𝓝 (p ^ Nat.card H.edgeSet)) := by
      have hsub := hhom.sub hgap; rw [sub_zero] at hsub; exact hsub.congr fun k ↦ by ring
    have hmul := hinj.mul hdesc; rw [mul_one] at hmul
    exact hmul.congr' (hev_eq.mono fun _ hk ↦ hk.symm)

end AsymptoticCopyCount

/-! ### 3. Chung–Graham–Wilson properties `(P1)`, `(P2)`, and `(P3)` -/

section CGWProperties

/-- **Chung–Graham–Wilson property `(P1)`:** `G k` has `(1 + o(1)) p |V k| ^ 2` labeled edges and
`(1 + o(1)) p ^ 4 |V k| ^ 4` labeled copies of `C₄`. -/
def QuasirandomP1 {V : ℕ → Type*} [∀ k, Fintype (V k)] (p : ℝ)
    (G : ∀ k, SimpleGraph (V k)) : Prop :=
  HasAsymptoticLabelledCopyCount p G (⊤ : SimpleGraph (Fin 2)) ∧
    HasAsymptoticLabelledCopyCount p G (SimpleGraph.cycleGraph 4)

/-- Defining equation of `QuasirandomP1`. -/
theorem quasirandomP1_def {V : ℕ → Type*} [∀ k, Fintype (V k)] (p : ℝ)
    (G : ∀ k, SimpleGraph (V k)) :
    QuasirandomP1 p G = (HasAsymptoticLabelledCopyCount p G (⊤ : SimpleGraph (Fin 2)) ∧
      HasAsymptoticLabelledCopyCount p G (SimpleGraph.cycleGraph 4)) := by rfl
@[simp, grind =] theorem quasirandomP1_iff {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} :
    QuasirandomP1 p G ↔ HasAsymptoticLabelledCopyCount p G (⊤ : SimpleGraph (Fin 2)) ∧
      HasAsymptoticLabelledCopyCount p G (SimpleGraph.cycleGraph 4) := by rfl

/-- Explicit limit form of `QuasirandomP1`: normalized labeled edge counts tend to `p` and
normalized labeled `C₄` counts tend to `p ^ 4`. -/
theorem quasirandomP1_iff_tendsto {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} :
    QuasirandomP1 p G ↔
      Tendsto (fun k ↦ ((G k).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) /
        (Fintype.card (V k) : ℝ) ^ 2) atTop (𝓝 p) ∧
      Tendsto (fun k ↦ ((G k).labelledCopyCount (SimpleGraph.cycleGraph 4) : ℝ) /
        (Fintype.card (V k) : ℝ) ^ 4) atTop (𝓝 (p ^ 4)) := by
  rw [quasirandomP1_iff, hasAsymptoticLabelledCopyCount_iff, hasAsymptoticLabelledCopyCount_iff,
    natCard_edgeSet_top_fin_two, natCard_edgeSet_cycleGraph_four, pow_one, Fintype.card_fin,
    Fintype.card_fin]

/-- Isomorphism invariance of `QuasirandomP1`. -/
theorem QuasirandomP1.congr_iso {V V' : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Fintype (V' k)]
    {p : ℝ} {G : ∀ k, SimpleGraph (V k)} {G' : ∀ k, SimpleGraph (V' k)}
    (eG : ∀ k, G k ≃g G' k) (h : QuasirandomP1 p G) : QuasirandomP1 p G' :=
  ⟨h.1.congr_iso eG .refl, h.2.congr_iso eG .refl⟩

/-- **Chung–Graham–Wilson property `(P2)`:** for every finite simple graph `H` on `Fin m`, `G k`
has `(1 + o(1)) p ^ |E(H)| |V k| ^ m` labeled copies of `H`. -/
def QuasirandomP2 {V : ℕ → Type*} [∀ k, Fintype (V k)] (p : ℝ)
    (G : ∀ k, SimpleGraph (V k)) : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)), HasAsymptoticLabelledCopyCount p G H

/-- Defining equation of `QuasirandomP2`. -/
theorem quasirandomP2_def {V : ℕ → Type*} [∀ k, Fintype (V k)] (p : ℝ)
    (G : ∀ k, SimpleGraph (V k)) :
    QuasirandomP2 p G = ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      HasAsymptoticLabelledCopyCount p G H := by rfl
@[simp, grind =] theorem quasirandomP2_iff {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} :
    QuasirandomP2 p G ↔ ∀ (m : ℕ) (H : SimpleGraph (Fin m)),
      HasAsymptoticLabelledCopyCount p G H := by rfl

/-- `QuasirandomP2` is equivalent to having the asymptotic labeled copy count for every finite
simple graph `H : SimpleGraph W` on an arbitrary `Fintype` vertex type `W` in any universe `w`. -/
theorem quasirandomP2_iff_forall_fintype.{w} {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} :
    QuasirandomP2 p G ↔
      ∀ (W : Type w) [Fintype W] (H : SimpleGraph W), HasAsymptoticLabelledCopyCount p G H := by
  refine ⟨fun h W _ H ↦ ?_, fun h m H ↦ ?_⟩
  · let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
    exact (h (Fintype.card W) (H.comap eW.symm)).congr_iso (fun _ ↦ .refl)
      { toEquiv := eW.symm, map_rel_iff' := Iff.rfl }
  · exact (h (ULift.{w} (Fin m)) (H.comap Equiv.ulift)).congr_iso (fun _ ↦ .refl)
      { toEquiv := Equiv.ulift, map_rel_iff' := Iff.rfl }

/-- Property `(P2)` specializes immediately to `(P1)`. -/
theorem QuasirandomP2.quasirandomP1 {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} (h : QuasirandomP2 p G) : QuasirandomP1 p G :=
  ⟨h 2 ⊤, h 4 (SimpleGraph.cycleGraph 4)⟩

/-- Isomorphism invariance of `QuasirandomP2`. -/
theorem QuasirandomP2.congr_iso {V V' : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Fintype (V' k)]
    {p : ℝ} {G : ∀ k, SimpleGraph (V k)} {G' : ∀ k, SimpleGraph (V' k)}
    (eG : ∀ k, G k ≃g G' k) (h : QuasirandomP2 p G) : QuasirandomP2 p G' :=
  fun m H ↦ (h m H).congr_iso eG .refl

/-- **Chung–Graham–Wilson property `(P3)`:** for every `c > 0` and `ε > 0`, eventually for every
subset `S ⊆ V k` of size `|S| ≥ c |V k|`, the number of labeled edges induced on `S` is within
`ε * (p * |S| ^ 2)` of `p * |S| ^ 2`. -/
def QuasirandomP3 {V : ℕ → Type*} [∀ k, Fintype (V k)] (p : ℝ)
    (G : ∀ k, SimpleGraph (V k)) : Prop :=
  ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ S : Finset (V k),
    c * (Fintype.card (V k) : ℝ) ≤ (S.card : ℝ) →
      |(((G k).induce (S : Set (V k))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
        p * (S.card : ℝ) ^ 2| ≤ ε * (p * (S.card : ℝ) ^ 2)

/-- Defining equation of `QuasirandomP3`. -/
theorem quasirandomP3_def {V : ℕ → Type*} [∀ k, Fintype (V k)] (p : ℝ)
    (G : ∀ k, SimpleGraph (V k)) :
    QuasirandomP3 p G =
      (∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ S : Finset (V k),
        c * (Fintype.card (V k) : ℝ) ≤ (S.card : ℝ) →
          |(((G k).induce (S : Set (V k))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
            p * (S.card : ℝ) ^ 2| ≤ ε * (p * (S.card : ℝ) ^ 2)) := by rfl
@[simp, grind =] theorem quasirandomP3_iff {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    {G : ∀ k, SimpleGraph (V k)} :
    QuasirandomP3 p G ↔
      ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ S : Finset (V k),
        c * (Fintype.card (V k) : ℝ) ≤ (S.card : ℝ) →
          |(((G k).induce (S : Set (V k))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
            p * (S.card : ℝ) ^ 2| ≤ ε * (p * (S.card : ℝ) ^ 2) := by rfl

/-- Isomorphism invariance of `QuasirandomP3`. -/
theorem QuasirandomP3.congr_iso {V V' : ℕ → Type*} [∀ k, Fintype (V k)] [∀ k, Fintype (V' k)]
    {p : ℝ} {G : ∀ k, SimpleGraph (V k)} {G' : ∀ k, SimpleGraph (V' k)}
    (eG : ∀ k, G k ≃g G' k) (h : QuasirandomP3 p G) : QuasirandomP3 p G' := by
  intro c hc ε hε
  filter_upwards [h c hc ε hε] with k hk S' hS'
  let S : Finset (V k) := S'.map (eG k).symm.toEquiv.toEmbedding
  have hcard : S.card = S'.card := Finset.card_map _
  have hS : c * (Fintype.card (V k) : ℝ) ≤ (S.card : ℝ) := by
    rwa [hcard, Fintype.card_congr (eG k).toEquiv]
  have hiso : (G k).induce (S : Set (V k)) ≃g (G' k).induce (S' : Set (V' k)) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨eG k x.1, by
            rcases Finset.mem_map.mp x.2 with ⟨y, hy, hyEq⟩
            have hx : eG k x.1 = y := by simp [← hyEq]
            rwa [hx]⟩
          invFun := fun y ↦ ⟨(eG k).symm y.1, Finset.mem_map_of_mem _ y.2⟩
          left_inv := fun x ↦ Subtype.ext ((eG k).symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext ((eG k).apply_symm_apply y.1) }
      map_rel_iff' := fun {_ _} ↦ (eG k).map_rel_iff }
  have hcnt :=
    labelledCopyCount_congr_iso hiso (SimpleGraph.Iso.refl (G := (⊤ : SimpleGraph (Fin 2))))
  simpa [hcnt, hcard] using hk S hS

private lemma fold_max_zero_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)

/-- Equivalence of `QuasirandomP3` with the uniform `(1 + o(1))` relative-error bound across all
subsets `S ⊆ V k` satisfying `|S| ≥ c |V k|` when `0 < p` and `|V k| → ∞`. -/
theorem quasirandomP3_iff_exists_littleO {V : ℕ → Type*} [∀ k, Fintype (V k)] {p : ℝ}
    (hp : 0 < p) {G : ∀ k, SimpleGraph (V k)}
    (hV : Tendsto (fun k ↦ Fintype.card (V k)) atTop atTop) :
    QuasirandomP3 p G ↔
      ∀ c : ℝ, 0 < c → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
        ∀ᶠ k in atTop, ∀ S : Finset (V k), c * (Fintype.card (V k) : ℝ) ≤ (S.card : ℝ) →
          |(((G k).induce (S : Set (V k))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
            p * (S.card : ℝ) ^ 2| ≤ δ k * (p * (S.card : ℝ) ^ 2) := by
  constructor
  · intro hP3 c hc; classical
    let err (k : ℕ) (S : Finset (V k)) : ℝ :=
      |(((G k).induce (S : Set (V k))).labelledCopyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) -
        p * (S.card : ℝ) ^ 2| / (p * (S.card : ℝ) ^ 2)
    let valid (k : ℕ) : Finset (Finset (V k)) :=
      Finset.univ.filter fun S : Finset (V k) ↦ c * (Fintype.card (V k) : ℝ) ≤ (S.card : ℝ)
    let δ : ℕ → ℝ := fun k ↦ (valid k).fold max (0 : ℝ) (err k)
    have hδ : Tendsto δ atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [hP3 c hc (ε / 2) (half_pos hε), hV.eventually_gt_atTop 0] with k hk hpos
      have hle : δ k ≤ ε / 2 := by
        dsimp only [δ]; rw [Finset.fold_max_le]
        refine ⟨(half_pos hε).le, fun S hS ↦ ?_⟩
        have hSc := (Finset.mem_filter.mp hS).2
        have hSc_pos := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hpos)) hSc
        exact (div_le_iff₀ (mul_pos hp (sq_pos_of_pos hSc_pos))).mpr (hk S hSc)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (fold_max_zero_nonneg (valid k) (err k))]
      linarith
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hV.eventually_gt_atTop 0] with k hpos S hSc
    have hmem : S ∈ valid k := Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSc⟩
    have hSc_pos := lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hpos)) hSc
    exact (div_le_iff₀ (mul_pos hp (sq_pos_of_pos hSc_pos))).mp
      ((Finset.fold_max_le (c := δ k)).mp le_rfl |>.2 S hmem)
  · intro h c hc ε hε
    obtain ⟨δ, hδ, hev⟩ := h c hc
    have hδ_lt : ∀ᶠ k in atTop, δ k < ε := (Metric.tendsto_nhds.mp hδ ε hε).mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero] at hk; exact (le_abs_self _).trans_lt hk
    filter_upwards [hev, hδ_lt] with k hk hlt S hSc
    exact (hk S hSc).trans (mul_le_mul_of_nonneg_right hlt.le (mul_nonneg hp.le (sq_nonneg _)))

end CGWProperties

end Papers.arxiv_2101_08173
