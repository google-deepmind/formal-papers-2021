module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyuben Lichev, "The giant component after
   percolation of product graphs", arXiv:2103.07325v3, https://arxiv.org/abs/2103.07325, DOI:
   https://doi.org/10.1002/jgt.22758. Original paper copyright (c) 2021 Lyuben Lichev, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_07325.QuadraticCells

/-!
# Polynomial-Sized Open Cells and Multi-Round Induction in `piBoxProd`

Formalization of Lemma 4.7, Claim 4.8, and Claim 4.9 (`main.tex` lines 437–503) of
Lyuben Lichev, *The giant component after percolation of product graphs* (`arXiv:2103.07325v3`),
proved under standard Lean axioms:

- `aksBeta`: recursive degree-slack denominator $\beta_k = 32^{k - 1}$.
- `HasSliceRangePpk`: coordinate-range slice-cell refinement of $P_{p,k}$.
- `bondMeasure_real_hasPropertyPpk_aksClaim2`: Claim 4.8.
- `bondMeasure_real_hasPropertyPpkBar_aksClaim2Bar`: Claim 4.9.
- `bondMeasure_real_hasLargeComponentNeighbors_aksLemmaPlus`,
  `bondMeasure_real_hasLargeComponentNeighbors_aksLemmaPlus_asymptotic`: Lemma 4.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2103_07325

open SimpleGraph MeasureTheory ProbabilityTheory Filter Set
open scoped Finset ENNReal unitInterval

private lemma discreteMeasurableSpace_pi_bool (α : Type*) [Finite α] :
    DiscreteMeasurableSpace (α → Bool) :=
  ⟨fun _ ↦ measurableSpace_pi_bool_eq_top (ι := α) ▸ trivial⟩

/-! ### 3. Claims 4.8 & 4.9 and Inductive Lemma 4.7 -/

section PolynomialInduction

universe u

/-- Recursive degree-slack denominator $\beta_k = 32^{k - 1}$ (`main.tex` line 501). -/
@[nolint defsWithUnderscore]
def aksBeta (k : ℕ) : ℝ := (32 : ℝ) ^ (k - 1)

theorem aksBeta_def (k : ℕ) : aksBeta k = (32 : ℝ) ^ (k - 1) := by rfl

@[simp, grind =]
theorem aksBeta_two : aksBeta 2 = 32 := by norm_num [aksBeta_def]

theorem aksBeta_succ {k : ℕ} (hk : 1 ≤ k) : aksBeta (k + 1) = 32 * aksBeta k := by
  rw [aksBeta_def, aksBeta_def, Nat.add_sub_cancel]
  conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']

theorem thirty_two_le_aksBeta {k : ℕ} (hk : 2 ≤ k) : 32 ≤ aksBeta k := by
  rw [aksBeta_def]
  calc (32 : ℝ) = (32 : ℝ) ^ 1 := (pow_one 32).symm
    _ ≤ (32 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem aksBeta_pos (k : ℕ) : 0 < aksBeta k := by rw [aksBeta_def]; positivity

private def piBoxReindexIso {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) {W : ι₂ → Type*}
    (H : ∀ j, SimpleGraph (W j)) :
    piBoxProd (fun i : ι₁ ↦ H (e i)) ≃g piBoxProd H where
  toEquiv := Equiv.piCongrLeft W e
  map_rel_iff' {f₁ f₂} := by
    change (piBoxProd H).Adj (Equiv.piCongrLeft W e f₁) (Equiv.piCongrLeft W e f₂) ↔ _
    simp only [piBoxProd_adj]
    refine ⟨fun ⟨b, hadj, hrest⟩ ↦ ?_, fun ⟨a, hadj, hrest⟩ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := e.surjective b
      exact ⟨a, by simpa using hadj, fun a' ha' ↦ by simpa using hrest (e a') (e.injective.ne ha')⟩
    · refine ⟨e a, by simpa using hadj, fun b hb ↦ ?_⟩
      obtain ⟨a', rfl⟩ := e.surjective b
      simpa using hrest a' fun h ↦ hb (congrArg e h)

private lemma iso_ncard_neighborSet_eq {W₁ W₂ : Type*}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (φ : H₁ ≃g H₂) (x : W₁) :
    (H₁.neighborSet x).ncard = (H₂.neighborSet (φ x)).ncard := by
  have himg : H₂.neighborSet (φ x) = φ '' H₁.neighborSet x := by
    ext y; simp only [mem_neighborSet, Set.mem_image]
    refine ⟨fun hy ↦ ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩, ?_⟩
    · rw [← φ.apply_symm_apply y] at hy; exact φ.map_adj_iff.mp hy
    · rintro ⟨z, hz, rfl⟩; exact φ.map_adj_iff.mpr hz
  rw [himg, Set.ncard_image_of_injective _ φ.injective]

private lemma bondMeasure_real_exists_star_open_ge {W : Type*} [Finite W] (H : SimpleGraph W)
    (p : unitInterval) (u : W) {S : Set W} (hS : ∀ x ∈ S, H.Adj u x) :
    (H.bondMeasure p).real
      {ω : H.edgeSet → Bool | ∃ x : W, ∃ hx : x ∈ S,
        ω ⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩ = true} =
      1 - (1 - (p : ℝ)) ^ S.ncard := by
  classical
  let _ := Fintype.ofFinite W; have _ := discreteMeasurableSpace_pi_bool H.edgeSet
  let edgeFn : S → H.edgeSet := fun x ↦ ⟨s(u, x.1), H.mem_edgeSet.mpr (hS x.1 x.2)⟩
  have hedgeFn_inj : Function.Injective edgeFn := fun ⟨x₁, _⟩ ⟨x₂, hx₂⟩ heq ↦
    (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim (fun h ↦ Subtype.ext h.2)
      fun h ↦ False.elim ((hS x₂ hx₂).ne h.1)
  let F : Finset H.edgeSet := Finset.univ.image edgeFn
  let Ev : Set (H.edgeSet → Bool) :=
    {ω | ∃ x : W, ∃ hx : x ∈ S, ω ⟨s(u, x), H.mem_edgeSet.mpr (hS x hx)⟩ = true}
  have hEv_compl : Evᶜ = {ω : H.edgeSet → Bool | ∀ e ∈ F, ω e = false} := by
    ext ω; simp only [Ev, F, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_image,
      Finset.mem_univ, true_and, Subtype.exists, not_exists, Bool.not_eq_true]
    exact ⟨fun h _ ⟨x, hx, he⟩ ↦ he ▸ h x hx, fun h x hx ↦ h _ ⟨x, hx, rfl⟩⟩
  rw [show (H.bondMeasure p).real Ev = 1 - (H.bondMeasure p).real Evᶜ by
    rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete]; ring,
    hEv_compl, bondMeasure_def, bernoulliHomMeasure_real_forall_false,
    Finset.card_image_of_injective _ hedgeFn_inj, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

/-- Slice-range restricted `HasPropertyPpk`: cells use only `edgesInSliceRange G v u Ilo Ihi`
and lie in single coordinate slices `i ∈ [Ilo, Ihi)`. -/
@[nolint defsWithUnderscore]
def HasSliceRangePpk {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (k : ℕ) (a b : ℝ) (v : ∀ j, V j) (u : ∀ i : Fin n, V i) (Ilo Ihi : ℕ)
    (ω : (piBoxProd G).edgeSet → Bool) : Prop :=
  ∃ t : ℕ, a * (n : ℝ) ≤ (t : ℝ) ∧
    ∃ cell : Fin t → Set (∀ j, V j),
      (∀ r, (((piBoxProd G).bondOpenGraph
        (restrictBond (edgesInSliceRange G v u Ilo Ihi) ω)).induce (cell r)).Connected) ∧
      (Set.univ : Set (Fin t)).PairwiseDisjoint cell ∧
      (∀ r, ∃ w ∈ cell r, (piBoxProd G).Adj v w) ∧
      (∀ r, b * (n : ℝ) ^ k ≤ ((cell r).ncard : ℝ)) ∧
      (∀ r, ∃ i : Fin n, Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi ∧
        cell r ⊆ Set.range (sliceNeighborEmbedding G v i (u i)))

theorem HasSliceRangePpk_def {n : ℕ} {V : Fin n → Type*} (G : ∀ j, SimpleGraph (V j))
    (k : ℕ) (a b : ℝ) (v : ∀ j, V j) (u : ∀ i : Fin n, V i) (Ilo Ihi : ℕ)
    (ω : (piBoxProd G).edgeSet → Bool) :
    HasSliceRangePpk G k a b v u Ilo Ihi ω =
      (∃ t : ℕ, a * (n : ℝ) ≤ (t : ℝ) ∧
        ∃ cell : Fin t → Set (∀ j, V j),
          (∀ r, (((piBoxProd G).bondOpenGraph
            (restrictBond (edgesInSliceRange G v u Ilo Ihi) ω)).induce (cell r)).Connected) ∧
          (Set.univ : Set (Fin t)).PairwiseDisjoint cell ∧
          (∀ r, ∃ w ∈ cell r, (piBoxProd G).Adj v w) ∧
          (∀ r, b * (n : ℝ) ^ k ≤ ((cell r).ncard : ℝ)) ∧
          (∀ r, ∃ i : Fin n, Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi ∧
            cell r ⊆ Set.range (sliceNeighborEmbedding G v i (u i)))) := by rfl

theorem hasPropertyPpk_of_hasSliceRangePpk {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) {k : ℕ} {a b : ℝ} {v : ∀ j, V j} {u : ∀ i : Fin n, V i}
    {Ilo Ihi : ℕ} {ω : (piBoxProd G).edgeSet → Bool}
    (h : HasSliceRangePpk G k a b v u Ilo Ihi ω) : HasPropertyPpk G k a b ω v := by
  rcases h with ⟨t, ht, cell, hconn, hdisj, hadj, hcard, _⟩
  rw [HasPropertyPpk_def]
  exact ⟨t, ht, cell, fun r ↦ (hconn r).mono fun _ _ hxy ↦
    (piBoxProd G).bondOpenGraph_mono (restrictBond_le _ ω) hxy, hdisj, hadj, hcard⟩

theorem hasSliceRangePpk_iff_of_eqOn {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (k : ℕ) (a b : ℝ) (v : ∀ j, V j) (u : ∀ i : Fin n, V i)
    (Ilo Ihi : ℕ) {ω₁ ω₂ : (piBoxProd G).edgeSet → Bool}
    (h : ∀ e ∈ edgesInSliceRange G v u Ilo Ihi, ω₁ e = ω₂ e) :
    HasSliceRangePpk G k a b v u Ilo Ihi ω₁ ↔ HasSliceRangePpk G k a b v u Ilo Ihi ω₂ := by
  simp only [HasSliceRangePpk_def, restrictBond_eq_of_eqOn (edgesInSliceRange G v u Ilo Ihi) h]

private lemma single_slice_cluster_prob_ge {n C k : ℕ} (hC1 : 1 ≤ C) (hn2 : 2 ≤ n)
    {V : Fin n → Type u} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hmax : ∀ j, (G j).maxDegree ≤ C)
    {ε cOrd cNbr cRate : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hcNbr0 : 0 < cNbr) (hcNbr1 : cNbr ≤ 1) (hcRate : 0 < cRate)
    {N_ih : ℕ}
    (hih : ∀ m ≥ N_ih, ∀ {V' : Fin m → Type u} [∀ j, Fintype (V' j)] [∀ j, DecidableEq (V' j)]
      (G' : ∀ j, SimpleGraph (V' j)) [∀ j, DecidableRel (G' j).Adj],
      (∀ j, (G' j).Connected) → (∀ j, (G' j).edgeSet.Nonempty) → (∀ j, (G' j).maxDegree ≤ C) →
      ∀ (p : unitInterval), (1 + ε / 4) / (piBoxProd G').averageDegree ≤ (p : ℝ) →
      ∀ (w : ∀ j, V' j),
        (1 - (ε / 4) / aksBeta k) * (piBoxProd G').averageDegree ≤
          ((piBoxProd G').degree w : ℝ) →
        1 - Real.exp (-cRate * (m : ℝ)) ≤
          ((piBoxProd G').bondMeasure p).real
            {η | HasLargeComponentNeighbors G' cNbr (cOrd * (m : ℝ) ^ k) η w})
    (hk2 : 2 ≤ k) (w : ∀ j, V j) (i : Fin n)
    (hm_ge : max N_ih ⌈1 / cRate⌉₊ ≤ n - ((i : ℕ) + 1))
    (hm_half : (n : ℝ) / 2 ≤ ((n - ((i : ℕ) + 1) : ℕ) : ℝ))
    (hCi : (C : ℝ) * ((i : ℕ) + 1 : ℝ) ≤ ε * (n : ℝ) / (32 * aksBeta k))
    (hw_deg : (1 - (ε / 4) / aksBeta k) *
        (piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)).averageDegree ≤
      ((piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)).degree (sliceTailRoot w i) : ℝ))
    (hcOrd : 0 ≤ cOrd) :
    let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
    let p₁ := clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree)
    ε * cNbr / (64 * (C : ℝ)) ≤
      (Hi.bondMeasure p₁).real
        {η | (cOrd / (2 : ℝ) ^ k) * (n : ℝ) ^ k ≤
          ((Hi.bondCluster η (sliceTailRoot w i)).ncard : ℝ)} := by
  dsimp only
  classical
  let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
  have _ := discreteMeasurableSpace_pi_bool Hi.edgeSet
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  let dbar := (piBoxProd G).averageDegree
  have hdbar_ge_n : (n : ℝ) ≤ dbar := natCast_le_averageDegree_piBoxProd G hconn hedge
  have hdbar_le_Cn : dbar ≤ (C : ℝ) * (n : ℝ) := averageDegree_piBoxProd_le_mul G hconn hmax
  have hdbar_ge : 1 + ε ≤ dbar := (by linarith only [hε1, hn2_r] : 1 + ε ≤ (n : ℝ)).trans hdbar_ge_n
  let p₀ := clampedUnitProb ((1 + 3 * ε / 8) / dbar)
  let p₁ := clampedUnitProb ((1 + ε / 2) / dbar)
  let p₀' := sprinklingProb p₀ p₁
  have hp₀_coe : (p₀ : ℝ) = (1 + 3 * ε / 8) / dbar :=
    coe_clampedUnitProb_add_div (piBoxProd G) (by positivity) (by linarith)
  have hp₁_coe : (p₁ : ℝ) = (1 + ε / 2) / dbar :=
    coe_clampedUnitProb_add_div (piBoxProd G) (by positivity) (by linarith)
  have hp₀p₁ : p₀ ≤ p₁ :=
    clampedUnitProb_mono (div_le_div_of_nonneg_right (by linarith) (by linarith))
  have hp₀_lt : (p₀ : ℝ) < 1 := by rw [hp₀_coe, div_lt_one (by linarith)]; linarith
  have hp₀'_ge : ε / (8 * (C : ℝ) * (n : ℝ)) ≤ (p₀' : ℝ) := by
    have hdiff : ε / (8 * dbar) = (p₁ : ℝ) - (p₀ : ℝ) := by
      rw [hp₁_coe, hp₀_coe]; field_simp [(by linarith : (0 : ℝ) < dbar).ne']; ring
    exact (div_le_div_of_nonneg_left hε0.le (by linarith) (by linarith only [hdbar_le_Cn])).trans
      (hdiff.trans_le (sub_le_coe_sprinklingProb hp₀p₁ hp₀_lt))
  let m : ℕ := (sliceTailCoords n i).card
  have hm_eq : m = n - ((i : ℕ) + 1) := card_sliceTailCoords i
  have hm_Nih : N_ih ≤ m := hm_eq ▸ ((le_max_left _ _).trans hm_ge)
  have hm_cRate : 1 ≤ cRate * (m : ℝ) := (div_le_iff₀' hcRate).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (hm_eq ▸ ((le_max_right _ _).trans hm_ge))))
  have hm_half' : (n : ℝ) / 2 ≤ (m : ℝ) := hm_eq ▸ hm_half
  have hd_Hi_ge : (m : ℝ) ≤ Hi.averageDegree :=
    natCast_le_averageDegree_piBoxSlice G hconn hedge (sliceTailCoords n i)
  have hd_Hi_pos : 0 < Hi.averageDegree := lt_of_lt_of_le (by positivity) (hm_half'.trans hd_Hi_ge)
  have hp₀_Hi : (1 + ε / 4) / Hi.averageDegree ≤ (p₀ : ℝ) := by
    rw [hp₀_coe, div_le_div_iff₀ hd_Hi_pos (by linarith)]
    have hβ32 : 32 ≤ aksBeta k := thirty_two_le_aksBeta hk2
    have hCi_le : (C : ℝ) * ((i : ℕ) + 1 : ℝ) ≤ (ε / 1024) * dbar := by
      have h1 : ε * (n : ℝ) / (32 * aksBeta k) ≤ ε * (n : ℝ) / 1024 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)
      exact hCi.trans (h1.trans ((by ring : ε * (n : ℝ) / 1024 = (ε / 1024) * (n : ℝ)).trans_le
        (mul_le_mul_of_nonneg_left hdbar_ge_n (by positivity))))
    have hHi_d : (1 - ε / 1024) * dbar ≤ Hi.averageDegree := by
      linarith only [averageDegree_piBoxProd_le_sliceTail_add G hconn hmax i, hCi_le,
        show (1 - ε / 1024) * dbar = dbar - (ε / 1024) * dbar by ring]
    have hcoef : 1 + ε / 4 ≤ (1 + 3 * ε / 8) * (1 - ε / 1024) := by nlinarith only [hε0, hε1]
    exact (mul_le_mul_of_nonneg_right hcoef (by linarith : 0 ≤ dbar)).trans
      ((mul_assoc _ _ dbar).trans_le (mul_le_mul_of_nonneg_left hHi_d (by positivity)))
  let eqv : Fin m ≃ sliceTailCoords n i := (sliceTailCoords n i).equivFin.symm
  let G' : ∀ t : Fin m, SimpleGraph (V (eqv t).1) := fun t ↦ G (eqv t).1
  let φ : piBoxProd G' ≃g Hi := piBoxReindexIso eqv (fun j : sliceTailCoords n i ↦ G j.1)
  let r₀ := sliceTailRoot w i
  let z₀ := φ.symm r₀
  have hφ_z₀ : φ z₀ = r₀ := φ.apply_symm_apply r₀
  have hd_eq : (piBoxProd G').averageDegree = Hi.averageDegree := φ.averageDegree_eq
  have hdeg_z₀ : (piBoxProd G').degree z₀ = Hi.degree r₀ := by
    rw [← (piBoxProd G').ncard_neighborSet z₀, ← Hi.ncard_neighborSet r₀, ← hφ_z₀]
    exact iso_ncard_neighborSet_eq φ z₀
  have _ := discreteMeasurableSpace_pi_bool (piBoxProd G').edgeSet
  have hih_G' := hih m hm_Nih G' (fun t ↦ hconn (eqv t).1) (fun t ↦ hedge (eqv t).1)
    (fun t ↦ hmax (eqv t).1) p₀ (hd_eq.symm ▸ hp₀_Hi) z₀
    (by rw [hd_eq, hdeg_z₀]; exact hw_deg)
  let sMin : ℝ := (cOrd / (2 : ℝ) ^ k) * (n : ℝ) ^ k
  have hsMin_le : sMin ≤ cOrd * (m : ℝ) ^ k := by
    dsimp [sMin]
    have hpow : ((n : ℝ) / 2) ^ k ≤ (m : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hm_half' k
    exact (by rw [div_pow]; ring : (cOrd / (2 : ℝ) ^ k) * (n : ℝ) ^ k =
      cOrd * ((n : ℝ) / 2) ^ k).trans_le (mul_le_mul_of_nonneg_left hpow hcOrd)
  let Good₀ : Set (Hi.edgeSet → Bool) :=
    {η₀ | cNbr * (m : ℝ) ≤ (({u ∈ Hi.neighborSet r₀ |
      sMin ≤ ((Hi.bondCluster η₀ u).ncard : ℝ)}).ncard : ℝ)}
  have hGood₀_prob : (1 / 2 : ℝ) ≤ (Hi.bondMeasure p₀).real Good₀ := by
    have hexp_half : Real.exp (-cRate * (m : ℝ)) ≤ 1 / 2 := by
      have hexp1 := Real.add_one_le_exp (cRate * (m : ℝ))
      calc Real.exp (-cRate * (m : ℝ))
          = (Real.exp (cRate * (m : ℝ)))⁻¹ := by
            rw [show -cRate * (m : ℝ) = -(cRate * (m : ℝ)) by ring, Real.exp_neg]
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hm_cRate, hexp1])
        _ = 1 / 2 := by norm_num
    let Ev' : Set ((piBoxProd G').edgeSet → Bool) :=
      {η' | HasLargeComponentNeighbors G' cNbr (cOrd * (m : ℝ) ^ k) η' z₀}
    have hmp := (measurePreserving_bondRestrict φ.toEmbedding p₀).measureReal_preimage
      (MeasurableSet.of_discrete (s := Ev')).nullMeasurableSet
    have hpre_sub : bondRestrict φ.toEmbedding ⁻¹' Ev' ⊆ Good₀ := fun η₀ hη₀ ↦ by
      simp only [Set.mem_preimage, Ev', Set.mem_ofPred_eq, HasLargeComponentNeighbors_def] at hη₀
      let S' := {u' ∈ (piBoxProd G').neighborSet z₀ |
        cOrd * (m : ℝ) ^ k ≤ (((piBoxProd G').bondCluster (bondRestrict φ.toEmbedding η₀)
          u').ncard : ℝ)}
      have himg_sub : φ '' S' ⊆ {u ∈ Hi.neighborSet r₀ |
          sMin ≤ ((Hi.bondCluster η₀ u).ncard : ℝ)} := by
        rintro _ ⟨u', ⟨hu'_adj, hu'_sz⟩, rfl⟩
        refine ⟨by rw [mem_neighborSet, ← hφ_z₀]; exact φ.map_adj_iff.mpr hu'_adj, ?_⟩
        exact hsMin_le.trans (hu'_sz.trans (Nat.cast_le.mpr
          (ncard_bondCluster_le_of_embedding φ.toEmbedding η₀ u')))
      exact hη₀.trans (Nat.cast_le.mpr ((Set.ncard_image_of_injective S' φ.injective).symm.trans_le
        (Set.ncard_le_ncard himg_sub (Set.toFinite _))))
    linarith only [hih_G', hexp_half, hmp,
      measureReal_mono (μ := Hi.bondMeasure p₀) hpre_sub (measure_ne_top _ _)]
  let GoodHi : Set (Hi.edgeSet → Bool) := {η | sMin ≤ ((Hi.bondCluster η r₀).ncard : ℝ)}
  have hstep2 : ∀ η₀ ∈ Good₀, ε * cNbr / (32 * (C : ℝ)) ≤
      (Hi.bondMeasure p₀').real {η₀' | bondUnion η₀ η₀' ∈ GoodHi} := fun η₀ hη₀ ↦ by
    let S := {u ∈ Hi.neighborSet r₀ | sMin ≤ ((Hi.bondCluster η₀ u).ncard : ℝ)}
    have hS_adj : ∀ x ∈ S, Hi.Adj r₀ x := fun x hx ↦ (Hi.mem_neighborSet r₀ x).mp hx.1
    have hS_card : cNbr / 2 * (n : ℝ) ≤ (S.ncard : ℝ) :=
      ((by ring : cNbr / 2 * (n : ℝ) = cNbr * ((n : ℝ) / 2)).trans_le
        (mul_le_mul_of_nonneg_left hm_half' hcNbr0.le)).trans hη₀
    have hstar_sub : {η₀' : Hi.edgeSet → Bool | ∃ x : ∀ j : sliceTailCoords n i, V j.1,
        ∃ hx : x ∈ S, η₀' ⟨s(r₀, x), Hi.mem_edgeSet.mpr (hS_adj x hx)⟩ = true} ⊆
        {η₀' | bondUnion η₀ η₀' ∈ GoodHi} := by
      rintro η₀' ⟨x, hx, hopen⟩
      have hadj_u : (Hi.bondOpenGraph (bondUnion η₀ η₀')).Adj r₀ x := by
        rw [bondOpenGraph_adj]; refine ⟨hS_adj x hx, ?_⟩; simp [bondUnion_apply, hopen]
      have hsub_cl : Hi.bondCluster η₀ x ⊆ Hi.bondCluster (bondUnion η₀ η₀') r₀ := fun z hz ↦
        (Hi.mem_bondCluster _ r₀ z).mpr (hadj_u.reachable.trans
          (((Hi.mem_bondCluster η₀ x z).mp hz).mono
            (Hi.bondOpenGraph_mono (le_bondUnion_left η₀ η₀'))))
      exact hx.2.trans (Nat.cast_le.mpr (Set.ncard_le_ncard hsub_cl (Set.toFinite _)))
    refine (( ?_ : ε * cNbr / (32 * (C : ℝ)) ≤ 1 - (1 - (p₀' : ℝ)) ^ S.ncard).trans_eq
      (bondMeasure_real_exists_star_open_ge Hi p₀' r₀ hS_adj).symm).trans
        (measureReal_mono hstar_sub (measure_ne_top _ _))
    have h1 := one_sub_pow_ge_of_prob_ge (p := p₀') (p₀ := ε / (8 * (C : ℝ) * (n : ℝ)))
      (a := cNbr / 2 * (n : ℝ)) (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith only [hε1, hC1_r, hn2_r])) hp₀'_ge
      (by positivity) ((by
        have hle : cNbr / 2 * (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by nlinarith only [hcNbr1, hn2_r]
        exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans
          ((by field_simp [hn_pos.ne']; ring : ε / (8 * (C : ℝ) * (n : ℝ)) * (2 * (n : ℝ)) =
            ε / (4 * (C : ℝ))).trans_le ((div_le_one (by positivity)).mpr
              (by linarith only [hε1, hC1_r]))))) hS_card
    exact (by field_simp [hC_pos.ne', hn_pos.ne']; ring :
      ε * cNbr / (32 * (C : ℝ)) =
        ε / (8 * (C : ℝ) * (n : ℝ)) * (cNbr / 2 * (n : ℝ)) / 2).trans_le h1
  exact (by ring : ε * cNbr / (64 * (C : ℝ)) = (1 / 2 : ℝ) * (ε * cNbr / (32 * (C : ℝ)))).trans_le
    (bondMeasure_twoRound_good_ge Hi hp₀p₁ hp₀_lt Good₀ GoodHi (by positivity)
      hGood₀_prob hstep2)

private lemma bondMeasure_real_hasSliceRangePpk_ge {n C k : ℕ} (hC1 : 1 ≤ C) (hk2 : 2 ≤ k)
    (hn2 : 2 ≤ n) {V : Fin n → Type u} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hmax : ∀ j, (G j).maxDegree ≤ C)
    {ε cOrd cNbr cRate α_len : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hcOrd : 0 ≤ cOrd) (hcNbr0 : 0 < cNbr) (hcNbr1 : cNbr ≤ 1) (hcRate : 0 < cRate)
    {N_ih : ℕ}
    (hih : ∀ m ≥ N_ih, ∀ {V' : Fin m → Type u} [∀ j, Fintype (V' j)] [∀ j, DecidableEq (V' j)]
      (G' : ∀ j, SimpleGraph (V' j)) [∀ j, DecidableRel (G' j).Adj],
      (∀ j, (G' j).Connected) → (∀ j, (G' j).edgeSet.Nonempty) → (∀ j, (G' j).maxDegree ≤ C) →
      ∀ (p : unitInterval), (1 + ε / 4) / (piBoxProd G').averageDegree ≤ (p : ℝ) →
      ∀ (w : ∀ j, V' j),
        (1 - (ε / 4) / aksBeta k) * (piBoxProd G').averageDegree ≤
          ((piBoxProd G').degree w : ℝ) →
        1 - Real.exp (-cRate * (m : ℝ)) ≤
          ((piBoxProd G').bondMeasure p).real
            {η | HasLargeComponentNeighbors G' cNbr (cOrd * (m : ℝ) ^ k) η w})
    (v : ∀ j, V j) {Ilo Ihi : ℕ} (hIhi_half : (Ihi : ℝ) ≤ (n : ℝ) / 2)
    (hIhi_Ci : (C : ℝ) * (Ihi : ℝ) ≤ ε * (n : ℝ) / (32 * aksBeta k))
    (hm_ge_all : max N_ih ⌈1 / cRate⌉₊ ≤ n - Ihi)
    (u : ∀ i : Fin n, V i)
    (hu : ∀ i : Fin n, Ilo ≤ (i : ℕ) → (i : ℕ) < Ihi → (G i).Adj (v i) (u i))
    (hlen : α_len * (n : ℝ) ≤ ((Ihi - Ilo : ℕ) : ℝ))
    (hdeg : ∀ i : Fin n, Ilo ≤ (i : ℕ) → (i : ℕ) < Ihi →
      (1 - (ε / 4) / aksBeta k) *
        (piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)).averageDegree ≤
        ((piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)).degree (sliceTailRoot v i) : ℝ)) :
    let q_sl := ε * cNbr / (64 * (C : ℝ))
    let p₁ := clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree)
    1 - Real.exp (-q_sl * ((Ihi - Ilo : ℕ) : ℝ) / 8) ≤
      ((piBoxProd G).bondMeasure p₁).real
        {ω | HasSliceRangePpk G k (q_sl * α_len / 2) (cOrd / (2 : ℝ) ^ k) v u Ilo Ihi ω} := by
  dsimp only
  classical
  have _ := discreteMeasurableSpace_pi_bool (piBoxProd G).edgeSet
  have hIhi_n : Ihi ≤ n := by exact_mod_cast hIhi_half.trans (half_le_self (Nat.cast_nonneg n))
  let q_sl := ε * cNbr / (64 * (C : ℝ))
  have hq_sl_pos : 0 < q_sl := by have : (0 : ℝ) < C := Nat.cast_pos.mpr hC1; positivity
  let b_sl := cOrd / (2 : ℝ) ^ k
  let p₁ := clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree)
  choose uAlt huAlt using fun i : Fin n ↦
    exists_adj_of_connected_of_edgeSet_nonempty (hconn i) (hedge i) (v i)
  let u' : ∀ i : Fin n, V i := fun i ↦ if Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi then u i else uAlt i
  have hu'_adj (i : Fin n) : (G i).Adj (v i) (u' i) := by
    by_cases h : Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi
    · simpa [u', h] using hu i h.1 h.2
    · simpa [u', h] using huAlt i
  have hu'_ne (i : Fin n) : u' i ≠ v i := fun heq ↦ (G i).loopless.irrefl (v i) (heq ▸ hu'_adj i)
  let s : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ Ilo ≤ (i : ℕ) ∧ (i : ℕ) < Ihi
  have hs_card : s.card = Ihi - Ilo := by
    rw [← Nat.card_Ico Ilo Ihi]
    exact Finset.card_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      fun m hm ↦ let ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hm; ⟨⟨m, lt_of_lt_of_le hm2 hIhi_n⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1, hm2⟩, rfl⟩
  let A : Fin n → Set ((piBoxProd G).edgeSet → Bool) := fun i ↦
    let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
    {ω | b_sl * (n : ℝ) ^ k ≤ ((Hi.bondCluster
      (bondRestrict (sliceNeighborEmbedding G v i (u' i)) ω) (sliceTailRoot v i)).ncard : ℝ)}
  have h_indep : iIndepFun (fun i ω ↦ (A i).indicator (fun _ ↦ (1 : ℝ)) ω)
      ((piBoxProd G).bondMeasure p₁) :=
    (iIndepFun_bondRestrict_sliceNeighborEmbedding G v hu'_ne p₁).comp
      (fun i η ↦ {η' | b_sl * (n : ℝ) ^ k ≤ (((piBoxProd fun j : sliceTailCoords n i ↦
        G j.1).bondCluster η' (sliceTailRoot v i)).ncard : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) η)
      fun i ↦ by
        have _ := discreteMeasurableSpace_pi_bool
          (piBoxProd fun j : sliceTailCoords n i ↦ G j.1).edgeSet
        exact measurable_const.indicator .of_discrete
  have hA_prob : ∀ i ∈ s, q_sl ≤ ((piBoxProd G).bondMeasure p₁).real (A i) := by
    intro i hi; obtain ⟨hi_lo, hi_hi⟩ := (Finset.mem_filter.mp hi).2
    let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
    have _ := discreteMeasurableSpace_pi_bool Hi.edgeSet
    let B' : Set (Hi.edgeSet → Bool) :=
      {η | b_sl * (n : ℝ) ^ k ≤ ((Hi.bondCluster η (sliceTailRoot v i)).ncard : ℝ)}
    have hi1_le : (i : ℕ) + 1 ≤ Ihi := hi_hi
    have hm_half_i : (n : ℝ) / 2 ≤ ((n - ((i : ℕ) + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hi1_le.trans hIhi_n), Nat.cast_add, Nat.cast_one]
      linarith only [(by exact_mod_cast hi1_le : ((i : ℕ) + 1 : ℝ) ≤ (Ihi : ℝ)), hIhi_half]
    have hCi_i : (C : ℝ) * ((i : ℕ) + 1 : ℝ) ≤ ε * (n : ℝ) / (32 * aksBeta k) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hi1_le) (Nat.cast_nonneg C)).trans hIhi_Ci
    exact (single_slice_cluster_prob_ge hC1 hn2 G hconn hedge hmax hε0 hε1 hcNbr0 hcNbr1 hcRate
      hih hk2 v i (hm_ge_all.trans (by omega)) hm_half_i hCi_i (hdeg i hi_lo hi_hi) hcOrd).trans_eq
      ((measurePreserving_bondRestrict (sliceNeighborEmbedding G v i (u' i))
        p₁).measureReal_preimage (MeasurableSet.of_discrete (s := B')).nullMeasurableSet).symm
  have hch := one_sub_exp_le_measureReal_gt_of_iIndepFun s (fun _ _ ↦ .of_discrete) h_indep hA_prob
  rw [hs_card] at hch
  refine hch.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top _ _))
  simp only [Set.mem_ofPred_eq] at hω; let hits := s.filter fun i ↦ ω ∈ A i
  rw [show ∑ i ∈ s, (A i).indicator (fun _ ↦ (1 : ℝ)) ω = (hits.card : ℝ) by
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : ω ∈ A i <;> simp [hi]] at hω
  have hk_ge : (q_sl * α_len / 2) * (n : ℝ) ≤ (hits.card : ℝ) :=
    ((by ring : (q_sl * α_len / 2) * (n : ℝ) = (1 / 2 : ℝ) * (q_sl * (α_len * (n : ℝ)))).trans_le
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlen hq_sl_pos.le)
        (by norm_num))).trans hω.le
  let e := hits.equivFin.symm; let ωE := restrictBond (edgesInSliceRange G v u Ilo Ihi) ω
  have he_mem (r : Fin hits.card) := Finset.mem_filter.mp (e r).2
  have he_rng (r : Fin hits.card) := (Finset.mem_filter.mp (he_mem r).1).2
  have hu_eq (r : Fin hits.card) : u (e r).1 = u' (e r).1 := by simp [u', he_rng r]
  refine ⟨hits.card, hk_ge, fun r ↦ sliceNeighborEmbedding G v (e r).1 (u (e r).1) ''
    ((piBoxProd (fun j : sliceTailCoords n (e r).1 ↦ G j.1)).bondCluster
      (bondRestrict (sliceNeighborEmbedding G v (e r).1 (u (e r).1)) ωE)
      (sliceTailRoot v (e r).1)),
    fun r ↦ connected_induce_image_bondCluster _ ωE _, fun r₁ _ r₂ _ hr ↦
      (disjoint_range_sliceNeighborEmbedding G v hu'_ne
        (fun heq ↦ hr (e.injective (Subtype.ext heq)))).mono
        (by rw [← hu_eq r₁]; exact Set.image_subset_range _ _)
        (by rw [← hu_eq r₂]; exact Set.image_subset_range _ _),
    fun r ↦ ⟨_, Set.mem_image_of_mem _ (self_mem_bondCluster _ _ _),
      adj_sliceNeighborEmbedding_root G v (e r).1 (hu (e r).1 (he_rng r).1 (he_rng r).2)⟩,
    fun r ↦ ?_, fun r ↦ ⟨(e r).1, (he_rng r).1, (he_rng r).2, Set.image_subset_range _ _⟩⟩
  rw [ncard_image_bondCluster, show bondRestrict (sliceNeighborEmbedding G v (e r).1
      (u (e r).1)) ωE = bondRestrict (sliceNeighborEmbedding G v (e r).1 (u' (e r).1)) ω by
    ext e₀; simp only [ωE, bondRestrict_apply, hu_eq r]; refine restrictBond_apply_mem _ ω ?_
    rw [edgesInSliceRange_def, Set.mem_iUnion]; exact ⟨(e r).1, by simp [he_rng r, ← hu_eq r]⟩]
  exact (he_mem r).2

private lemma bondMeasure_real_splitSet' {W : Type*} [Finite W] (H : SimpleGraph W)
    (p : unitInterval) (S : Set H.edgeSet) (Ev : Set (H.edgeSet → Bool)) :
    (H.bondMeasure p).real Ev =
      ∫ η : S → Bool, (bernoulliHomMeasure (Sᶜ : Set H.edgeSet) p).real
        {ω' | (splitSetMeasurableEquiv S).symm (η, ω') ∈ Ev} ∂bernoulliHomMeasure S p := by
  classical
  have _ := discreteMeasurableSpace_pi_bool H.edgeSet; have _ := discreteMeasurableSpace_pi_bool S
  let eqv := splitSetMeasurableEquiv S
  have hmp := (measurePreserving_splitSetMeasurableEquiv (fun _ : H.edgeSet ↦ p) S).symm
  rw [H.bondMeasure_def, bernoulliHomMeasure_def, ← hmp.map_eq,
    map_measureReal_apply eqv.symm.measurable .of_discrete, measureReal_def,
    Measure.prod_apply (eqv.symm.measurable .of_discrete)]
  simp_rw [show ∀ η : S → Bool, (bernoulliProdMeasure fun _ : (Sᶜ : Set H.edgeSet) ↦ p)
      (Prod.mk η ⁻¹' (eqv.symm ⁻¹' Ev)) = ENNReal.ofReal ((bernoulliHomMeasure
        (Sᶜ : Set H.edgeSet) p).real {ω' | eqv.symm (η, ω') ∈ Ev}) from fun η ↦ by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _), bernoulliHomMeasure_def]; rfl]
  rw [← bernoulliHomMeasure_def S p, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

private lemma bondMeasure_real_eq_of_eqOn_splitSet' {W : Type*} [Finite W] (H : SimpleGraph W)
    (p : unitInterval) (E : Set H.edgeSet) (Ev : Set (H.edgeSet → Bool))
    (hEv : ∀ ω₁ ω₂, (∀ e ∈ E, ω₁ e = ω₂ e) → (ω₁ ∈ Ev ↔ ω₂ ∈ Ev)) :
    (bernoulliHomMeasure E p).real
        {η : E → Bool | (splitSetMeasurableEquiv E).symm (η, fun _ ↦ false) ∈ Ev} =
      (H.bondMeasure p).real Ev := by
  rw [bondMeasure_real_splitSet' H p E Ev]
  let G_E : Set (E → Bool) := {η | (splitSetMeasurableEquiv E).symm (η, fun _ ↦ false) ∈ Ev}
  have _ := discreteMeasurableSpace_pi_bool E
  refine ((integral_congr_ae (Filter.Eventually.of_forall fun η ↦ ?_)).trans
    (integral_indicator_one .of_discrete)).symm
  simp_rw [show ∀ ω' : (Eᶜ : Set H.edgeSet) → Bool,
      (splitSetMeasurableEquiv E).symm (η, ω') ∈ Ev ↔ η ∈ G_E from fun ω' ↦ hEv _ _ fun e he ↦ by
    rw [splitSetMeasurableEquiv_symm_apply_of_mem E (η, ω') he,
      splitSetMeasurableEquiv_symm_apply_of_mem E (η, fun _ ↦ false) he]]
  by_cases hη : η ∈ G_E
  · rw [Set.indicator_of_mem hη]; simp [hη, Set.ofPred_true]
  · rw [Set.indicator_of_notMem hη]; simp [hη, Set.ofPred_false]

private lemma measureReal_preimage_symm_eq_of_subset_compl' {W : Type*} [Finite W]
    (H : SimpleGraph W) (p : unitInterval) (E S : Set H.edgeSet) (hSE : S ⊆ Eᶜ)
    (Ev : Set (H.edgeSet → Bool))
    (hEv : ∀ ω₁ ω₂, (∀ e ∈ S, ω₁ e = ω₂ e) → (ω₁ ∈ Ev ↔ ω₂ ∈ Ev)) (η : E → Bool) :
    (bernoulliHomMeasure (Eᶜ : Set H.edgeSet) p).real
        {ω' | (splitSetMeasurableEquiv E).symm (η, ω') ∈ Ev} = (H.bondMeasure p).real Ev := by
  have hsp := bondMeasure_real_splitSet' H p E Ev
  simp_rw [show ∀ η' : E → Bool, {ω' : (Eᶜ : Set H.edgeSet) → Bool |
      (splitSetMeasurableEquiv E).symm (η', ω') ∈ Ev} = {ω' | (splitSetMeasurableEquiv E).symm
        (η, ω') ∈ Ev} from fun η' ↦ Set.ext fun ω' ↦ hEv _ _ fun e he ↦ by
      rw [splitSetMeasurableEquiv_symm_apply_of_notMem E (η', ω') (hSE he),
        splitSetMeasurableEquiv_symm_apply_of_notMem E (η, ω') (hSE he)],
    integral_const, probReal_univ, one_smul] at hsp
  exact hsp.symm

private lemma disjoint_edgesInSliceRange' {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) (v : ∀ j, V j) {u : ∀ i : Fin n, V i}
    (hne : ∀ i, u i ≠ v i) {a₁ b₁ a₂ b₂ : ℕ} (hsep : b₁ ≤ a₂) :
    Disjoint (edgesInSliceRange G v u a₁ b₁) (edgesInSliceRange G v u a₂ b₂) := by
  rw [Set.disjoint_left]; rintro e he₁ he₂; rw [edgesInSliceRange_def, Set.mem_iUnion] at he₁ he₂
  rcases he₁ with ⟨i₁, hi₁⟩; rcases he₂ with ⟨i₂, hi₂⟩
  by_cases h1 : a₁ ≤ (i₁ : ℕ) ∧ (i₁ : ℕ) < b₁ <;> [simp only [h1] at hi₁;
    (simp only [h1, ite_false] at hi₁; exact hi₁)]
  by_cases h2 : a₂ ≤ (i₂ : ℕ) ∧ (i₂ : ℕ) < b₂ <;> [simp only [h2] at hi₂;
    (simp only [h2, ite_false] at hi₂; exact hi₂)]
  rcases hi₁ with ⟨⟨e₁, he₁'⟩, rfl⟩; rcases hi₂ with ⟨e₂, he₂'⟩
  have hval : Sym2.map (sliceNeighborEmbedding G v i₁ (u i₁)) e₁ =
      Sym2.map (sliceNeighborEmbedding G v i₂ (u i₂)) e₂.1 := by
    rw [← coe_edgeLift _ ⟨e₁, he₁'⟩, ← coe_edgeLift _ e₂, he₂']
  refine Sym2.ind (fun x₁ _ _ hx₁ ↦ ?_) e₁ he₁' hval
  rcases Sym2.mem_map.mp (by rw [← hx₁]; simp [Sym2.map_mk] :
      sliceNeighborEmbedding G v i₁ (u i₁) x₁ ∈
        Sym2.map (sliceNeighborEmbedding G v i₂ (u i₂)) e₂.1) with ⟨x₂, _, hx₂⟩
  exact Set.disjoint_left.mp
    (disjoint_range_sliceNeighborEmbedding G v hne (Fin.ne_of_lt (by omega)))
    ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩

private lemma edgesInSliceRange_eq_of_eq_lt' {n : ℕ} {V : Fin n → Type*}
    (G : ∀ j, SimpleGraph (V j)) {v w : ∀ j, V j} (u : ∀ i : Fin n, V i)
    {m_low : ℕ} (hvw : ∀ j : Fin n, (j : ℕ) < m_low → w j = v j) :
    edgesInSliceRange G w u 0 m_low = edgesInSliceRange G v u 0 m_low := by
  rw [edgesInSliceRange_def, edgesInSliceRange_def]
  refine iUnion_congr fun k ↦ ?_
  by_cases hk : (k : ℕ) < m_low
  · have hφ : sliceNeighborEmbedding G w k (u k) = sliceNeighborEmbedding G v k (u k) := by
      rw [sliceNeighborEmbedding_def, sliceNeighborEmbedding_def]; congr 1; ext ⟨j, hj⟩
      have hjk : (j : ℕ) ≤ (k : ℕ) := by
        by_contra hlt; exact hj ((mem_sliceTailCoords k j).mpr (by omega))
      by_cases heq : j = k
      · subst heq; simp [sliceTailBase_self]
      · rw [sliceTailBase_of_ne w k (u k) hj heq, sliceTailBase_of_ne v k (u k) hj heq]
        exact hvw j (lt_of_le_of_lt hjk hk)
    simp [hk, hφ]
  · simp [hk]

private lemma exp_quad_tail_le {c : ℝ} (hc : 0 < c) {n : ℕ}
    (hn1 : ⌈2 / c⌉₊ ≤ n) (hn3 : ⌈32 / c ^ 3⌉₊ ≤ n) :
    Real.exp (-2 * c * (n : ℝ)) + ((n : ℝ) ^ 2) * Real.exp (-2 * c * (n : ℝ)) ≤
      Real.exp (-c * (n : ℝ)) := by
  have h2c : 2 / c ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hn1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by positivity) h2c
  have hcn : 2 ≤ c * (n : ℝ) := (div_le_iff₀' hc).mp h2c
  have hc3n : 32 ≤ c ^ 3 * (n : ℝ) :=
    (div_le_iff₀' (pow_pos hc 3)).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn3))
  have h1_2 : Real.exp (-c * (n : ℝ)) ≤ 1 / 2 := by
    have hexp1 := Real.add_one_le_exp (c * (n : ℝ))
    calc Real.exp (-c * (n : ℝ))
        = (Real.exp (c * (n : ℝ)))⁻¹ := by
          rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith only [hcn, hexp1])
      _ = 1 / 2 := by norm_num
  have hser := Real.pow_div_factorial_le_exp (c * (n : ℝ)) (by positivity) 3
  rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num [Nat.factorial]] at hser
  have hexp_cub : Real.exp (-c * (n : ℝ)) ≤ 6 / (c ^ 3 * (n : ℝ) ^ 3) := by
    have hge : c ^ 3 * (n : ℝ) ^ 3 / 6 ≤ Real.exp (c * (n : ℝ)) := by
      linarith only [hser, show (c * (n : ℝ)) ^ 3 / 6 = c ^ 3 * (n : ℝ) ^ 3 / 6 by ring]
    calc Real.exp (-c * (n : ℝ))
        = (Real.exp (c * (n : ℝ)))⁻¹ := by
          rw [show -c * (n : ℝ) = -(c * (n : ℝ)) by ring, Real.exp_neg]
      _ ≤ (c ^ 3 * (n : ℝ) ^ 3 / 6)⁻¹ := inv_anti₀ (by positivity) hge
      _ = 6 / (c ^ 3 * (n : ℝ) ^ 3) := by field_simp [(pow_pos hc 3).ne', hn_pos.ne']
  have hn2_exp : (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ)) ≤ 1 / 2 := calc
    (n : ℝ) ^ 2 * Real.exp (-c * (n : ℝ))
      ≤ (n : ℝ) ^ 2 * (6 / (c ^ 3 * (n : ℝ) ^ 3)) :=
        mul_le_mul_of_nonneg_left hexp_cub (sq_nonneg _)
    _ = 6 / (c ^ 3 * (n : ℝ)) := by field_simp [(pow_pos hc 3).ne', hn_pos.ne']
    _ ≤ 6 / 32 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hc3n
    _ ≤ 1 / 2 := by norm_num
  have hsplit : Real.exp (-2 * c * (n : ℝ)) =
      Real.exp (-c * (n : ℝ)) * Real.exp (-c * (n : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have ht1 : Real.exp (-c * (n : ℝ)) * Real.exp (-c * (n : ℝ)) ≤
      (1 / 2 : ℝ) * Real.exp (-c * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right h1_2 (Real.exp_pos _).le
  have ht2 : (n : ℝ) ^ 2 * (Real.exp (-c * (n : ℝ)) * Real.exp (-c * (n : ℝ))) ≤
      (1 / 2 : ℝ) * Real.exp (-c * (n : ℝ)) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn2_exp (Real.exp_pos _).le
  linarith only [ht1, ht2]

/-- Inductive step for **Claim 4.8 (`main.tex` lines 455–467)**: given the
`(k)`-th level `HasLargeComponentNeighbors` bound at `ε / 4`, every vertex `v` of degree at least
`(1 - ε / (8 * aksBeta k)) d̄` satisfies `HasPropertyPpk G k` at `p₁ = (1 + ε / 2) / d̄` with
probability `1 - exp (-Ω(n))`. -/
private lemma step_aksClaim2 (C k : ℕ) (hk2 : 2 ≤ k)
    {ε cOrd cNbr cRate : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hcOrd : 0 < cOrd) (hcNbr0 : 0 < cNbr) (hcNbr1 : cNbr ≤ 1) (hcRate : 0 < cRate)
    {N_ih : ℕ}
    (hih : ∀ m ≥ N_ih, ∀ {V' : Fin m → Type u} [∀ j, Fintype (V' j)] [∀ j, DecidableEq (V' j)]
      (G' : ∀ j, SimpleGraph (V' j)) [∀ j, DecidableRel (G' j).Adj],
      (∀ j, (G' j).Connected) → (∀ j, (G' j).edgeSet.Nonempty) → (∀ j, (G' j).maxDegree ≤ C) →
      ∀ (p : unitInterval), (1 + ε / 4) / (piBoxProd G').averageDegree ≤ (p : ℝ) →
      ∀ (w : ∀ j, V' j),
        (1 - (ε / 4) / aksBeta k) * (piBoxProd G').averageDegree ≤
          ((piBoxProd G').degree w : ℝ) →
        1 - Real.exp (-cRate * (m : ℝ)) ≤
          ((piBoxProd G').bondMeasure p).real
            {η | HasLargeComponentNeighbors G' cNbr (cOrd * (m : ℝ) ^ k) η w}) :
    ∃ a > 0, ∃ b > 0, ∃ cOut > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Fin n → Type u} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
        (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
        (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
        ∀ (v : ∀ j, V j),
          (1 - ε / (8 * aksBeta k)) * (piBoxProd G).averageDegree ≤
            ((piBoxProd G).degree v : ℝ) →
          1 - Real.exp (-cOut * (n : ℝ)) ≤
            ((piBoxProd G).bondMeasure
              (clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree))).real
              {ω | HasPropertyPpk G k a b ω v} := by
  by_cases hC0 : C = 0
  · subst hC0
    exact ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, 1,
      fun n hn _ _ _ G _ _ hedge hmax _ _ ↦
        False.elim (by have := one_le_of_maxDegree_le hn hedge hmax; omega)⟩
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hβ_pos : 0 < aksBeta k := aksBeta_pos k
  have hβ32 : 32 ≤ aksBeta k := thirty_two_le_aksBeta hk2
  let q_sl := ε * cNbr / (64 * (C : ℝ))
  have hq_sl : 0 < q_sl := by positivity
  let α_len := ε / (64 * aksBeta k * (C : ℝ))
  have hα_len : 0 < α_len := by positivity
  let a := q_sl * α_len / 2
  let b := cOrd / (2 : ℝ) ^ k
  let cOut := q_sl * α_len / 8
  let M_ih := max N_ih ⌈1 / cRate⌉₊
  let N₀ := max 2 (max (2 * M_ih + 2) ⌈64 * aksBeta k * (C : ℝ) / ε⌉₊)
  refine ⟨a, by positivity, b, by positivity, cOut, by positivity, N₀,
    fun n hn V _ _ G _ hconn hedge hmax v hv ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hrest := (le_max_right _ _).trans hn
  have hn_Mih : 2 * M_ih + 2 ≤ n := (le_max_left _ _).trans hrest
  have hn_64 : 64 * aksBeta k * (C : ℝ) ≤ ε * (n : ℝ) := (div_le_iff₀' hε0).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hrest)))
  let Ihi : ℕ := ⌊ε * (n : ℝ) / (32 * aksBeta k * (C : ℝ))⌋₊
  have hIhi_le : (Ihi : ℝ) ≤ ε * (n : ℝ) / (32 * aksBeta k * (C : ℝ)) :=
    Nat.floor_le (by positivity)
  have hIhi_half : (Ihi : ℝ) ≤ (n : ℝ) / 2 := hIhi_le.trans (by
    have h1 : ε / (32 * aksBeta k * (C : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 ≤ aksBeta k * (C : ℝ) := by nlinarith only [hβ32, hC1_r]
      linarith only [hε1, this]
    exact (by ring : ε * (n : ℝ) / (32 * aksBeta k * (C : ℝ)) =
      (ε / (32 * aksBeta k * (C : ℝ))) * (n : ℝ)).trans_le
      ((mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)).trans_eq (by ring)))
  have hIhi_n : 2 * Ihi ≤ n := by exact_mod_cast (by linarith only [hIhi_half] :
    2 * (Ihi : ℝ) ≤ (n : ℝ))
  have hIhi_Ci : (C : ℝ) * (Ihi : ℝ) ≤ ε * (n : ℝ) / (32 * aksBeta k) := calc
    (C : ℝ) * (Ihi : ℝ) ≤ (C : ℝ) * (ε * (n : ℝ) / (32 * aksBeta k * (C : ℝ))) :=
      mul_le_mul_of_nonneg_left hIhi_le (by positivity)
    _ = ε * (n : ℝ) / (32 * aksBeta k) := by
      field_simp [(Nat.cast_pos.mpr hC1).ne', hβ_pos.ne']
  have hlen : α_len * (n : ℝ) ≤ ((Ihi - 0 : ℕ) : ℝ) := by
    rw [Nat.sub_zero]; dsimp [α_len]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hfl : ε * (n : ℝ) <
        32 * ((Ihi : ℝ) * (aksBeta k * (C : ℝ))) + 32 * (aksBeta k * (C : ℝ)) :=
      ((div_lt_iff₀ (by positivity)).mp
        (Nat.lt_floor_add_one (ε * (n : ℝ) / (32 * aksBeta k * (C : ℝ))))).trans_eq (by ring)
    linarith only [hfl, hn_64,
      show (Ihi : ℝ) * (64 * aksBeta k * (C : ℝ)) =
        64 * ((Ihi : ℝ) * (aksBeta k * (C : ℝ))) by ring,
      show 64 * aksBeta k * (C : ℝ) = 64 * (aksBeta k * (C : ℝ)) by ring]
  choose u hu using fun i : Fin n ↦
    exists_adj_of_connected_of_edgeSet_nonempty (hconn i) (hedge i) (v i)
  have hdeg : ∀ i : Fin n, 0 ≤ (i : ℕ) → (i : ℕ) < Ihi →
      (1 - (ε / 4) / aksBeta k) *
        (piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)).averageDegree ≤
        ((piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)).degree (sliceTailRoot v i) : ℝ) := by
    intro i _ hi
    let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
    have hd_half : (n : ℝ) / 2 ≤ Hi.averageDegree := by
      have h1 := natCast_le_averageDegree_piBoxSlice G hconn hedge (sliceTailCoords n i)
      rw [card_sliceTailCoords i, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
      linarith only [h1, (by exact_mod_cast hi : ((i : ℕ) + 1 : ℝ) ≤ (Ihi : ℝ)).trans hIhi_half]
    have hd_le : Hi.averageDegree ≤ (piBoxProd G).averageDegree := by
      have _ : ∀ j, Nonempty (V j) := fun j ↦ (hconn j).nonempty
      have _ : ∀ j : sliceTailCoords n i, Nonempty (V j.1) := fun j ↦ (hconn j.1).nonempty
      rw [averageDegree_piBoxProd_of_connected G hconn, averageDegree_piBoxSlice G hconn,
        Finset.sum_coe_sort (sliceTailCoords n i) fun j ↦ (G j).averageDegree]
      exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ (G j).averageDegree_nonneg
    have hCi : (C : ℝ) * ((i : ℕ) + 1 : ℝ) ≤ (ε / (16 * aksBeta k)) * Hi.averageDegree :=
      ((mul_le_mul_of_nonneg_left (by exact_mod_cast hi) (Nat.cast_nonneg C)).trans hIhi_Ci).trans
        ((by field_simp [hβ_pos.ne']; ring : ε * (n : ℝ) / (32 * aksBeta k) =
          (ε / (16 * aksBeta k)) * ((n : ℝ) / 2)).trans_le
            (mul_le_mul_of_nonneg_left hd_half (by positivity)))
    have hcoef_nn : 0 ≤ 1 - ε / (8 * aksBeta k) := by
      have : ε ≤ 8 * aksBeta k := by linarith
      rw [sub_nonneg]; exact (div_le_one (by positivity)).mpr this
    have h1 := mul_le_mul_of_nonneg_left hd_le hcoef_nn
    have hslack : 0 ≤ (ε / (16 * aksBeta k)) * Hi.averageDegree :=
      mul_nonneg (by positivity) ((by positivity : (0 : ℝ) ≤ (n : ℝ) / 2).trans hd_half)
    linarith only [degree_sliceTailRoot_ge G hmax v i, hv, h1, hCi, hslack,
      show (1 - (ε / 4) / aksBeta k) * Hi.averageDegree =
        (1 - ε / (8 * aksBeta k)) * Hi.averageDegree -
          (ε / (16 * aksBeta k)) * Hi.averageDegree -
          (ε / (16 * aksBeta k)) * Hi.averageDegree by field_simp [hβ_pos.ne']; ring]
  have hrng := bondMeasure_real_hasSliceRangePpk_ge hC1 hk2 hn2 G hconn hedge hmax hε0 hε1
    hcOrd.le hcNbr0 hcNbr1 hcRate hih v hIhi_half hIhi_Ci (by omega) u (fun i _ _ ↦ hu i)
    hlen hdeg
  have hexp_le : Real.exp (-q_sl * ((Ihi - 0 : ℕ) : ℝ) / 8) ≤
      Real.exp (-cOut * (n : ℝ)) := Real.exp_le_exp.mpr (by
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlen hq_sl.le)
      (by norm_num : (0 : ℝ) ≤ 8)
    have hc : cOut * (n : ℝ) = q_sl * (α_len * (n : ℝ)) / 8 := by dsimp [cOut]; ring
    linarith only [hm, hc])
  have hmono : ((piBoxProd G).bondMeasure
      (clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree))).real
      {ω | HasSliceRangePpk G k a b v u 0 Ihi ω} ≤
      ((piBoxProd G).bondMeasure
        (clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree))).real
        {ω | HasPropertyPpk G k a b ω v} :=
    measureReal_mono (fun _ hω ↦ hasPropertyPpk_of_hasSliceRangePpk G hω) (measure_ne_top _ _)
  linarith only [hrng, hexp_le, hmono]

private lemma step_aksClaim2Bar_high_slice {n C k : ℕ} (hC1 : 1 ≤ C) (hk2 : 2 ≤ k)
    (hn2 : 2 ≤ n) {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hmax : ∀ j, (G j).maxDegree ≤ C) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (v : ∀ j, V j)
    (hv : (1 - ε / (16 * aksBeta k)) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ))
    {m_low m_high : ℕ} (hm_high_le : (m_high : ℝ) ≤ (ε / 2) * (n : ℝ) / (12 * (C : ℝ)))
    (hm_high_half : (m_high : ℝ) ≤ (n : ℝ) / 2) :
    let ε₁ := ε / 2
    let p₁ := clampedUnitProb ((1 + ε₁) / (piBoxProd G).averageDegree)
    ∀ i : Fin n, m_low ≤ (i : ℕ) → (i : ℕ) < m_high →
      let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
      (1 + 7 * ε₁ / 8) / Hi.averageDegree ≤ (p₁ : ℝ) ∧
      (1 - ε₁ / 4) * Hi.averageDegree ≤ (Hi.degree (sliceTailRoot v i) : ℝ) ∧
      (n : ℝ) / 2 ≤ Hi.averageDegree := by
  intro ε₁ p₁ i _ hi
  dsimp only
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hβ32 : 32 ≤ aksBeta k := thirty_two_le_aksBeta hk2
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ < 1 / 10 := by dsimp [ε₁]; linarith
  let Hi := piBoxProd (fun j : sliceTailCoords n i ↦ G j.1)
  have hCi : (C : ℝ) * ((i : ℕ) + 1 : ℝ) ≤ (ε₁ / 12) * (n : ℝ) := calc
    (C : ℝ) * ((i : ℕ) + 1 : ℝ) ≤ (C : ℝ) * (m_high : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hi) hC_pos.le
    _ ≤ (C : ℝ) * (ε₁ * (n : ℝ) / (12 * (C : ℝ))) :=
      mul_le_mul_of_nonneg_left hm_high_le hC_pos.le
    _ = (ε₁ / 12) * (n : ℝ) := by field_simp [hC_pos.ne']
  have hd_half : (n : ℝ) / 2 ≤ Hi.averageDegree := by
    have h1 := natCast_le_averageDegree_piBoxSlice G hconn hedge (sliceTailCoords n i)
    rw [card_sliceTailCoords i, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
    linarith only [h1, (by exact_mod_cast hi : ((i : ℕ) + 1 : ℝ) ≤ (m_high : ℝ)).trans hm_high_half]
  have hd_pos : 0 < Hi.averageDegree :=
    lt_of_lt_of_le (by linarith [Nat.one_le_cast (α := ℝ).mpr (by omega : 1 ≤ n)]) hd_half
  have hd_le : Hi.averageDegree ≤ (piBoxProd G).averageDegree := by
    have _ : ∀ j, Nonempty (V j) := fun j ↦ (hconn j).nonempty
    have _ : ∀ j : sliceTailCoords n i, Nonempty (V j.1) := fun j ↦ (hconn j.1).nonempty
    rw [averageDegree_piBoxProd_of_connected G hconn, averageDegree_piBoxSlice G hconn,
      Finset.sum_coe_sort (sliceTailCoords n i) fun j ↦ (G j).averageDegree]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ (G j).averageDegree_nonneg
  have hdbar_ge_n := natCast_le_averageDegree_piBoxProd G hconn hedge
  refine ⟨?_, ?_, hd_half⟩
  · have hn2_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hdbar_ge : 1 + ε₁ ≤ (piBoxProd G).averageDegree :=
      (by linarith only [hε₁1, hn2_r] : 1 + ε₁ ≤ (n : ℝ)).trans hdbar_ge_n
    rw [coe_clampedUnitProb_add_div (piBoxProd G) hε₁0.le hdbar_ge,
      div_le_div_iff₀ hd_pos (by linarith)]
    have hHi_ge : (1 - ε₁ / 12) * (piBoxProd G).averageDegree ≤ Hi.averageDegree := by
      have hεn := mul_le_mul_of_nonneg_left hdbar_ge_n (by positivity : 0 ≤ ε₁ / 12)
      linarith only [averageDegree_piBoxProd_le_sliceTail_add G hconn hmax i, hCi, hεn,
        show (1 - ε₁ / 12) * (piBoxProd G).averageDegree =
          (piBoxProd G).averageDegree - (ε₁ / 12) * (piBoxProd G).averageDegree by ring]
    have hcoef : 1 + 7 * ε₁ / 8 ≤ (1 + ε₁) * (1 - ε₁ / 12) := by nlinarith only [hε₁0, hε₁1]
    exact (mul_le_mul_of_nonneg_right hcoef (piBoxProd G).averageDegree_nonneg).trans
      ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hHi_ge (by positivity)))
  · have hv_weak : (1 - ε₁ / 16) * (piBoxProd G).averageDegree ≤
        ((piBoxProd G).degree v : ℝ) := by
      refine (mul_le_mul_of_nonneg_right ?_ (piBoxProd G).averageDegree_nonneg).trans hv
      have : ε / (16 * aksBeta k) ≤ ε₁ / 16 := by
        dsimp [ε₁]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith only [hε0, hβ32]
      linarith
    have h1 := mul_le_mul_of_nonneg_left hd_le (by linarith : 0 ≤ 1 - ε₁ / 16)
    have h2 := (by ring : (ε₁ / 12) * (n : ℝ) = (ε₁ / 6) * ((n : ℝ) / 2)).trans_le
      (mul_le_mul_of_nonneg_left hd_half (by positivity))
    have h3 : 0 ≤ (ε₁ / 48) * Hi.averageDegree := by positivity
    linarith only [degree_sliceTailRoot_ge G hmax v i, hv_weak, hCi, h1, h2, h3,
      show (1 - ε₁ / 4) * Hi.averageDegree = (1 - ε₁ / 16) * Hi.averageDegree -
        (ε₁ / 6) * Hi.averageDegree - (ε₁ / 48) * Hi.averageDegree by ring]

private lemma step_aksClaim2Bar_low_vertex {n C k : ℕ} (hC1 : 1 ≤ C) (hk2 : 2 ≤ k)
    (hn2 : 2 ≤ n) {V : Fin n → Type u} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj]
    (hconn : ∀ j, (G j).Connected) (hedge : ∀ j, (G j).edgeSet.Nonempty)
    (hmax : ∀ j, (G j).maxDegree ≤ C)
    {ε cOrd cNbr cRate : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hcOrd : 0 ≤ cOrd) (hcNbr0 : 0 < cNbr) (hcNbr1 : cNbr ≤ 1) (hcRate : 0 < cRate)
    {N_ih : ℕ}
    (hih : ∀ m ≥ N_ih, ∀ {V' : Fin m → Type u} [∀ j, Fintype (V' j)] [∀ j, DecidableEq (V' j)]
      (G' : ∀ j, SimpleGraph (V' j)) [∀ j, DecidableRel (G' j).Adj],
      (∀ j, (G' j).Connected) → (∀ j, (G' j).edgeSet.Nonempty) → (∀ j, (G' j).maxDegree ≤ C) →
      ∀ (p : unitInterval), (1 + ε / 4) / (piBoxProd G').averageDegree ≤ (p : ℝ) →
      ∀ (w : ∀ j, V' j),
        (1 - (ε / 4) / aksBeta k) * (piBoxProd G').averageDegree ≤
          ((piBoxProd G').degree w : ℝ) →
        1 - Real.exp (-cRate * (m : ℝ)) ≤
          ((piBoxProd G').bondMeasure p).real
            {η | HasLargeComponentNeighbors G' cNbr (cOrd * (m : ℝ) ^ k) η w})
    (hn_128β : 128 * aksBeta k * (C : ℝ) ≤ ε * (n : ℝ))
    (v : ∀ j, V j)
    (hv : (1 - ε / (16 * aksBeta k)) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ))
    (u : ∀ i : Fin n, V i) (hu : ∀ i : Fin n, (G i).Adj (v i) (u i))
    {m_low M : ℕ} (E_high : Set (piBoxProd G).edgeSet)
    (hdisj_E : Disjoint (edgesInSliceRange G v u 0 m_low) E_high)
    (hm_low_le : (m_low : ℝ) ≤ ε * (n : ℝ) / (64 * aksBeta k * (C : ℝ)))
    (hm_low_half : (m_low : ℝ) ≤ (n : ℝ) / 2)
    (hm_low_Ci : (C : ℝ) * (m_low : ℝ) ≤ ε * (n : ℝ) / (32 * aksBeta k))
    (hm_low_len : (ε / (128 * aksBeta k * (C : ℝ))) * (n : ℝ) ≤ ((m_low - 0 : ℕ) : ℝ))
    (hm_ge_low : max N_ih ⌈1 / cRate⌉₊ ≤ n - m_low)
    (hM_lt : (M : ℝ) < (ε / (32 * aksBeta k * (C : ℝ))) * (n : ℝ) + 1)
    (η : E_high → Bool) {w : ∀ j, V j} (hvw : ∀ j : Fin n, (j : ℕ) < m_low → w j = v j)
    (hdist_w : (piBoxProd G).dist v w ≤ M) :
    let q_sl := ε * cNbr / (64 * (C : ℝ))
    let α_low := ε / (128 * aksBeta k * (C : ℝ))
    let bInner := cOrd / (2 : ℝ) ^ k
    let p₁ := clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree)
    (bernoulliHomMeasure (E_highᶜ : Set (piBoxProd G).edgeSet) p₁).real
      {ω' | ¬ HasSliceRangePpk G k (q_sl * α_low / 2) bInner w u 0 m_low
        ((splitSetMeasurableEquiv E_high).symm (η, ω'))} ≤
      Real.exp (-q_sl * (m_low : ℝ) / 8) := by
  dsimp only
  have _ := discreteMeasurableSpace_pi_bool (piBoxProd G).edgeSet
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hβ_pos : 0 < aksBeta k := aksBeta_pos k
  have hβ32 : 32 ≤ aksBeta k := thirty_two_le_aksBeta hk2
  let q_sl := ε * cNbr / (64 * (C : ℝ))
  let α_low := ε / (128 * aksBeta k * (C : ℝ))
  let bInner := cOrd / (2 : ℝ) ^ k
  let p₁ := clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree)
  have hw_deg_slice : ∀ j : Fin n, 0 ≤ (j : ℕ) → (j : ℕ) < m_low →
      (1 - (ε / 4) / aksBeta k) *
        (piBoxProd (fun t : sliceTailCoords n j ↦ G t.1)).averageDegree ≤
        ((piBoxProd (fun t : sliceTailCoords n j ↦ G t.1)).degree (sliceTailRoot w j) : ℝ) := by
    intro j _ hj
    let Hj := piBoxProd (fun t : sliceTailCoords n j ↦ G t.1)
    have hd_half : (n : ℝ) / 2 ≤ Hj.averageDegree := by
      have h1 := natCast_le_averageDegree_piBoxSlice G hconn hedge (sliceTailCoords n j)
      rw [card_sliceTailCoords j, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h1
      linarith only [h1, (by exact_mod_cast hj : ((j : ℕ) + 1 : ℝ) ≤ (m_low : ℝ)).trans hm_low_half]
    have hd_le : Hj.averageDegree ≤ (piBoxProd G).averageDegree := by
      have _ : ∀ t, Nonempty (V t) := fun t ↦ (hconn t).nonempty
      have _ : ∀ t : sliceTailCoords n j, Nonempty (V t.1) := fun t ↦ (hconn t.1).nonempty
      rw [averageDegree_piBoxProd_of_connected G hconn, averageDegree_piBoxSlice G hconn,
        Finset.sum_coe_sort (sliceTailCoords n j) fun t ↦ (G t).averageDegree]
      exact Finset.sum_le_univ_sum_of_nonneg fun t ↦ (G t).averageDegree_nonneg
    have hdiff := (le_abs_self _).trans
      ((abs_degree_piBoxProd_sub_le_sub_one_mul_dist G hconn hedge hmax v w).trans
        (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le C 1)) (Nat.cast_le.mpr hdist_w)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hCM : (C : ℝ) * (M : ℝ) ≤ ε * (n : ℝ) / (32 * aksBeta k) + (C : ℝ) := calc
      (C : ℝ) * (M : ℝ) ≤ (C : ℝ) * ((ε / (32 * aksBeta k * (C : ℝ))) * (n : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hM_lt.le hC_pos.le
      _ = ε * (n : ℝ) / (32 * aksBeta k) + (C : ℝ) := by
        field_simp [hC_pos.ne', hβ_pos.ne']
    have hεn_d : ε * (n : ℝ) / (32 * aksBeta k) ≤
        (ε / (32 * aksBeta k)) * (piBoxProd G).averageDegree :=
      (by ring : ε * (n : ℝ) / (32 * aksBeta k) = (ε / (32 * aksBeta k)) * (n : ℝ)).trans_le
        (mul_le_mul_of_nonneg_left (natCast_le_averageDegree_piBoxProd G hconn hedge)
          (by positivity))
    have hw_G : (1 - 3 * ε / (32 * aksBeta k)) * (piBoxProd G).averageDegree - (C : ℝ) ≤
        ((piBoxProd G).degree w : ℝ) := by
      linarith only [hv, hdiff, hCM, hεn_d,
        show (1 - 3 * ε / (32 * aksBeta k)) * (piBoxProd G).averageDegree =
          (1 - ε / (16 * aksBeta k)) * (piBoxProd G).averageDegree -
            (ε / (32 * aksBeta k)) * (piBoxProd G).averageDegree by
          field_simp [hβ_pos.ne']; ring]
    have hCj : (C : ℝ) * ((j : ℕ) + 1 : ℝ) ≤
        (ε / (32 * aksBeta k)) * Hj.averageDegree := calc
      (C : ℝ) * ((j : ℕ) + 1 : ℝ) ≤ (C : ℝ) * (m_low : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hC_pos.le
      _ ≤ (C : ℝ) * (ε * (n : ℝ) / (64 * aksBeta k * (C : ℝ))) :=
        mul_le_mul_of_nonneg_left hm_low_le hC_pos.le
      _ = (ε / (32 * aksBeta k)) * ((n : ℝ) / 2) := by
        field_simp [hC_pos.ne', hβ_pos.ne']; ring
      _ ≤ (ε / (32 * aksBeta k)) * Hj.averageDegree :=
        mul_le_mul_of_nonneg_left hd_half (by positivity)
    have hC_sl : (C : ℝ) ≤ (ε / (32 * aksBeta k)) * Hj.averageDegree := by
      have h1 : (C : ℝ) ≤ (ε / (64 * aksBeta k)) * (n : ℝ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : 0 ≤ aksBeta k * (C : ℝ) := by positivity
        linarith only [hn_128β, this,
          show (C : ℝ) * (64 * aksBeta k) = 64 * (aksBeta k * (C : ℝ)) by ring,
          show 128 * aksBeta k * (C : ℝ) = 128 * (aksBeta k * (C : ℝ)) by ring]
      exact h1.trans ((by field_simp [hβ_pos.ne']; ring :
        (ε / (64 * aksBeta k)) * (n : ℝ) = (ε / (32 * aksBeta k)) * ((n : ℝ) / 2)).trans_le
        (mul_le_mul_of_nonneg_left hd_half (by positivity)))
    have h1 := mul_le_mul_of_nonneg_left hd_le (show 0 ≤ 1 - 3 * ε / (32 * aksBeta k) by
      rw [sub_nonneg]; exact (div_le_one (by positivity)).mpr (by linarith))
    have hslack : 0 ≤ (3 * ε / (32 * aksBeta k)) * Hj.averageDegree :=
      mul_nonneg (by positivity) ((by positivity : (0 : ℝ) ≤ (n : ℝ) / 2).trans hd_half)
    linarith only [degree_sliceTailRoot_ge G hmax w j, hw_G, h1, hCj, hC_sl, hslack,
      show (1 - (ε / 4) / aksBeta k) * Hj.averageDegree =
        (1 - 3 * ε / (32 * aksBeta k)) * Hj.averageDegree -
          (ε / (32 * aksBeta k)) * Hj.averageDegree -
          (ε / (32 * aksBeta k)) * Hj.averageDegree -
          (3 * ε / (32 * aksBeta k)) * Hj.averageDegree by field_simp [hβ_pos.ne']; ring]
  have hlow_w := bondMeasure_real_hasSliceRangePpk_ge hC1 hk2 hn2 G hconn hedge hmax
    hε0 hε1 hcOrd hcNbr0 hcNbr1 hcRate hih w hm_low_half hm_low_Ci hm_ge_low u
    (fun j _ hj ↦ hvw j hj ▸ hu j) hm_low_len hw_deg_slice
  refine (measureReal_preimage_symm_eq_of_subset_compl' (piBoxProd G) p₁ E_high
    (edgesInSliceRange G w u 0 m_low)
    ((edgesInSliceRange_eq_of_eq_lt' G u hvw).symm ▸ hdisj_E.subset_compl_right)
    {ω | ¬ HasSliceRangePpk G k (q_sl * α_low / 2) bInner w u 0 m_low ω}
    (fun _ _ h ↦ not_congr
      (hasSliceRangePpk_iff_of_eqOn G k (q_sl * α_low / 2) bInner w u 0 m_low h))
    η).trans_le ?_
  have hcomp := measureReal_compl (μ := (piBoxProd G).bondMeasure p₁)
    (s := {ω | HasSliceRangePpk G k (q_sl * α_low / 2) bInner w u 0 m_low ω}) .of_discrete
  rw [probReal_univ] at hcomp; rw [Nat.sub_zero] at hlow_w
  change ((piBoxProd G).bondMeasure p₁).real
    ({ω | HasSliceRangePpk G k (q_sl * α_low / 2) bInner w u 0 m_low ω})ᶜ ≤ _
  linarith only [hcomp, hlow_w]

/-- Inductive step for **Claim 4.9 (`main.tex` lines 469–489)**: given
the `(k)`-th level `HasLargeComponentNeighbors` bound at `ε / 4`, every vertex `v` of degree at
least `(1 - ε / (16 * aksBeta k)) d̄` satisfies `HasPropertyPpkBar G k` at `p₁ = (1 + ε / 2) / d̄`
with probability `1 - exp (-Ω(n))`. -/
private lemma step_aksClaim2Bar (C k : ℕ) (hk2 : 2 ≤ k)
    {ε cOrd cNbr cRate : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10)
    (hcOrd : 0 < cOrd) (hcNbr0 : 0 < cNbr) (hcNbr1 : cNbr ≤ 1) (hcRate : 0 < cRate)
    {N_ih : ℕ}
    (hih : ∀ m ≥ N_ih, ∀ {V' : Fin m → Type u} [∀ j, Fintype (V' j)] [∀ j, DecidableEq (V' j)]
      (G' : ∀ j, SimpleGraph (V' j)) [∀ j, DecidableRel (G' j).Adj],
      (∀ j, (G' j).Connected) → (∀ j, (G' j).edgeSet.Nonempty) → (∀ j, (G' j).maxDegree ≤ C) →
      ∀ (p : unitInterval), (1 + ε / 4) / (piBoxProd G').averageDegree ≤ (p : ℝ) →
      ∀ (w : ∀ j, V' j),
        (1 - (ε / 4) / aksBeta k) * (piBoxProd G').averageDegree ≤
          ((piBoxProd G').degree w : ℝ) →
        1 - Real.exp (-cRate * (m : ℝ)) ≤
          ((piBoxProd G').bondMeasure p).real
            {η | HasLargeComponentNeighbors G' cNbr (cOrd * (m : ℝ) ^ k) η w}) :
    ∃ aBar > 0, ∃ mCoef > 0, ∃ aInner > 0, aInner ≤ 1 ∧ ∃ bInner > 0, ∃ cOut > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ {V : Fin n → Type u} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
          (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
          (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
          ∀ (v : ∀ j, V j),
            (1 - ε / (16 * aksBeta k)) * (piBoxProd G).averageDegree ≤
              ((piBoxProd G).degree v : ℝ) →
            1 - Real.exp (-cOut * (n : ℝ)) ≤
              ((piBoxProd G).bondMeasure
                (clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree))).real
                {ω | HasPropertyPpkBar G k aBar mCoef aInner bInner ω v} := by
  classical
  by_cases hC0 : C = 0
  · subst hC0
    exact ⟨1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one, le_rfl, 1, zero_lt_one, 1, zero_lt_one,
      1, fun n hn _ _ _ G _ _ hedge hmax _ _ ↦
        False.elim (by have := one_le_of_maxDegree_le hn hedge hmax; omega)⟩
  have hC1 : 1 ≤ C := Nat.pos_of_ne_zero hC0
  have hC1_r : (1 : ℝ) ≤ (C : ℝ) := Nat.one_le_cast.mpr hC1
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC1
  have hβ_pos : 0 < aksBeta k := aksBeta_pos k
  have hβ32 : 32 ≤ aksBeta k := thirty_two_le_aksBeta hk2
  let ε₁ := ε / 2
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₁1 : ε₁ < 1 / 10 := by dsimp [ε₁]; linarith
  let aBar := aksLem1Const ε₁ * ε₁ / (64 * (C : ℝ))
  let mCoef := ε / (32 * aksBeta k * (C : ℝ))
  let q_sl := ε * cNbr / (64 * (C : ℝ))
  have hq_sl : 0 < q_sl := by positivity
  let α_low := ε / (128 * aksBeta k * (C : ℝ))
  have hα_low : 0 < α_low := by positivity
  let aInner := min 1 (q_sl * α_low / 2)
  let bInner := cOrd / (2 : ℝ) ^ k
  let c_hi := aksLem1Const ε₁ * ε₁ / (256 * (C : ℝ))
  let c_lo := q_sl * α_low / 8
  let cOut := min (c_hi / 2) (c_lo / 2)
  have hcOut : 0 < cOut := lt_min (by have := aksLem1Const_pos hε₁0; positivity) (by positivity)
  let M_ih := max N_ih ⌈1 / cRate⌉₊
  let N₀ := max 2 (max (2 * M_ih + 2)
    (max ⌈128 * aksBeta k * (C : ℝ) / ε⌉₊
      (max ⌈64 / ε₁⌉₊ (max ⌈2 / cOut⌉₊ ⌈32 / cOut ^ 3⌉₊))))
  refine ⟨aBar, by have := aksLem1Const_pos hε₁0; positivity, mCoef, by positivity,
    aInner, lt_min zero_lt_one (by positivity), min_le_left _ _, bInner, by positivity,
    cOut, hcOut, N₀, fun n hn _ _ _ G _ hconn hedge hmax v hv ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hr1 := (le_max_right _ _).trans hn
  have hn_Mih : 2 * M_ih + 2 ≤ n := (le_max_left _ _).trans hr1
  have hr2 := (le_max_right _ _).trans hr1
  have hn_128β : 128 * aksBeta k * (C : ℝ) ≤ ε * (n : ℝ) := (div_le_iff₀' hε0).mp
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hr2)))
  have hr3 := (le_max_right _ _).trans hr2
  have hn_64ε₁ : 64 / ε₁ ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hr3))
  have hr4 := (le_max_right _ _).trans hr3
  have hn_c1 : ⌈2 / cOut⌉₊ ≤ n := (le_max_left _ _).trans hr4
  have hn_c3 : ⌈32 / cOut ^ 3⌉₊ ≤ n := (le_max_right _ _).trans hr4
  have _ := discreteMeasurableSpace_pi_bool (piBoxProd G).edgeSet
  let p₁ := clampedUnitProb ((1 + ε₁) / (piBoxProd G).averageDegree)
  choose u hu using fun i : Fin n ↦
    exists_adj_of_connected_of_edgeSet_nonempty (hconn i) (hedge i) (v i)
  have hu_ne (i : Fin n) : u i ≠ v i := fun heq ↦ (G i).loopless.irrefl (v i) (heq ▸ hu i)
  let m_low : ℕ := ⌊ε * (n : ℝ) / (64 * aksBeta k * (C : ℝ))⌋₊
  let m_high : ℕ := ⌊ε₁ * (n : ℝ) / (12 * (C : ℝ))⌋₊
  let M : ℕ := ⌈mCoef * (n : ℝ)⌉₊
  let k₀ : ℕ := ⌈aBar * (n : ℝ)⌉₊
  have hm_low_le : (m_low : ℝ) ≤ ε * (n : ℝ) / (64 * aksBeta k * (C : ℝ)) :=
    Nat.floor_le (by positivity)
  have hm_low_le_simple : (m_low : ℝ) ≤ ε * (n : ℝ) / (2048 * (C : ℝ)) :=
    hm_low_le.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith))
  have hm_low_len : α_low * (n : ℝ) ≤ ((m_low - 0 : ℕ) : ℝ) := by
    rw [Nat.sub_zero]; dsimp [α_low]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hfl : ε * (n : ℝ) <
        64 * ((m_low : ℝ) * (aksBeta k * (C : ℝ))) + 64 * (aksBeta k * (C : ℝ)) :=
      ((div_lt_iff₀ (by positivity)).mp
        (Nat.lt_floor_add_one (ε * (n : ℝ) / (64 * aksBeta k * (C : ℝ))))).trans_eq (by ring)
    linarith only [hfl, hn_128β,
      show (m_low : ℝ) * (128 * aksBeta k * (C : ℝ)) =
        128 * ((m_low : ℝ) * (aksBeta k * (C : ℝ))) by ring,
      show 128 * aksBeta k * (C : ℝ) = 128 * (aksBeta k * (C : ℝ)) by ring]
  have hm_high_le : (m_high : ℝ) ≤ ε₁ * (n : ℝ) / (12 * (C : ℝ)) := Nat.floor_le (by positivity)
  have hm_high_half : (m_high : ℝ) ≤ (n : ℝ) / 2 := hm_high_le.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hε₁0, hε₁1, hC1_r, Nat.cast_nonneg (α := ℝ) n])
  have hm_high_n : m_high ≤ n :=
    by exact_mod_cast hm_high_half.trans (half_le_self (Nat.cast_nonneg n))
  have hεn_big : 4096 * (C : ℝ) ≤ ε * (n : ℝ) := by nlinarith only [hn_128β, hβ32, hC1_r]
  have hfl_high : ε₁ * (n : ℝ) < ((m_high : ℝ) + 1) * (12 * (C : ℝ)) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hm_low_mul : (m_low : ℝ) * (2048 * (C : ℝ)) ≤ ε * (n : ℝ) :=
    (le_div_iff₀ (by positivity)).mp hm_low_le_simple
  have hm_low_high : m_low ≤ m_high := by
    exact_mod_cast (le_of_mul_le_mul_right (by
      dsimp [ε₁] at hfl_high
      nlinarith only [hm_low_mul, hfl_high, hεn_big] :
      (m_low : ℝ) * (24576 * (C : ℝ)) ≤ (m_high : ℝ) * (24576 * (C : ℝ))) (by positivity))
  have hm_low_half : (m_low : ℝ) ≤ (n : ℝ) / 2 := (Nat.cast_le.mpr hm_low_high).trans hm_high_half
  have hm_low_2n : 2 * m_low ≤ n :=
    by exact_mod_cast (by linarith only [hm_low_half] : 2 * (m_low : ℝ) ≤ (n : ℝ))
  have hm_high_len : ε₁ * (n : ℝ) / (32 * (C : ℝ)) ≤ ((m_high - m_low : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm_low_high, div_le_iff₀ (by positivity)]
    dsimp [ε₁] at hfl_high ⊢
    nlinarith only [hm_low_mul, hfl_high, hεn_big]
  have hcard_high : ⌈8 / ε₁⌉₊ ≤ n - m_high := by
    have h1 : (1 : ℝ) < 8 / ε₁ := by rw [lt_div_iff₀ hε₁0]; linarith only [hε₁1]
    exact_mod_cast (show (⌈8 / ε₁⌉₊ : ℝ) < ((n - m_high : ℕ) : ℝ) by
      rw [Nat.cast_sub hm_high_n]
      linarith only [Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 / ε₁ by positivity), h1, hn_64ε₁,
        hm_high_half, show 64 / ε₁ = 8 * (8 / ε₁) by ring]).le
  have hhigh_prob := bondMeasure_real_hasPropertyPp_range G hconn hedge hmax hε₁0 hε₁1 v
    hm_high_n u (fun i _ _ ↦ hu i) p₁ hcard_high hm_high_len
    (step_aksClaim2Bar_high_slice hC1 hk2 hn2 G hconn hedge hmax hε0 hε1 v hv hm_high_le
      hm_high_half)
  let E_high := edgesInSliceRange G v u m_low m_high
  let GoodHigh : Set ((piBoxProd G).edgeSet → Bool) :=
    {ω | HasSliceRangeCells G C ε₁ (aksLem1Const ε₁) v u m_low m_high ω}
  let G_high : Set (E_high → Bool) :=
    {η | (splitSetMeasurableEquiv E_high).symm (η, fun _ ↦ false) ∈ GoodHigh}
  have _ := discreteMeasurableSpace_pi_bool E_high
  have hG_high_compl : (bernoulliHomMeasure E_high p₁).real G_highᶜ ≤
      Real.exp (-aksLem1Const ε₁ * ((m_high - m_low : ℕ) : ℝ) / 8) := by
    rw [measureReal_compl .of_discrete, probReal_univ, bondMeasure_real_eq_of_eqOn_splitSet'
      (piBoxProd G) p₁ E_high GoodHigh
      (fun _ _ h ↦ hasSliceRangeCells_iff_of_eqOn _ _ _ _ _ _ _ _ h)]
    linarith only [hhigh_prob]
  have hM_pos : 1 ≤ M := Nat.ceil_pos.mpr (by positivity)
  have hM_lt : (M : ℝ) < mCoef * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hM_le_cell : (M : ℝ) ≤ ε₁ * (n : ℝ) / (8 * (C : ℝ)) := by
    dsimp [mCoef] at hM_lt; dsimp [ε₁]; rw [le_div_iff₀ (by positivity)]
    have h1 : (M : ℝ) * (32 * aksBeta k * (C : ℝ)) < ε * (n : ℝ) + 32 * aksBeta k * (C : ℝ) :=
      calc (M : ℝ) * (32 * aksBeta k * (C : ℝ))
          < (ε / (32 * aksBeta k * (C : ℝ)) * (n : ℝ) + 1) * (32 * aksBeta k * (C : ℝ)) :=
            mul_lt_mul_of_pos_right hM_lt (by positivity)
        _ = ε * (n : ℝ) + 32 * aksBeta k * (C : ℝ) := by field_simp [hβ_pos.ne', hC_pos.ne']
    have hMC_le : 32 * (M : ℝ) * (C : ℝ) ≤ (M : ℝ) * (aksBeta k * (C : ℝ)) := by
      have : 0 ≤ (M : ℝ) * (C : ℝ) := by positivity
      nlinarith only [hβ32, this]
    nlinarith only [h1, hn_128β, hMC_le, hβ32, hC1_r, Nat.cast_nonneg (α := ℝ) M]
  have hk₀_le_n : k₀ ≤ n := Nat.ceil_le.mpr ((by
    have h1 : aBar ≤ 1 / 2 := by
      have hε2 : ε₁ * ε₁ ≤ 1 := by nlinarith only [hε₁0, hε₁1]
      dsimp [aBar]
      rw [aksLem1Const_def, div_mul_eq_mul_div, div_div,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hε2, hC1_r]
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)).trans_eq (by ring) :
    aBar * (n : ℝ) ≤ (n : ℝ) / 2).trans (half_le_self (Nat.cast_nonneg n)))
  have hM_le_n : M ≤ n := Nat.ceil_le.mpr ((by
    have h1 : mCoef ≤ 1 / 2 := by
      dsimp [mCoef]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 ≤ aksBeta k * (C : ℝ) := by nlinarith only [hβ32, hC1_r]
      linarith only [hε1, this]
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg n)).trans_eq (by ring) :
    mCoef * (n : ℝ) ≤ (n : ℝ) / 2).trans (half_le_self (Nat.cast_nonneg n)))
  have hm_low_Ci : (C : ℝ) * (m_low : ℝ) ≤ ε * (n : ℝ) / (32 * aksBeta k) := calc
    (C : ℝ) * (m_low : ℝ) ≤ (C : ℝ) * (ε * (n : ℝ) / (64 * aksBeta k * (C : ℝ))) :=
      mul_le_mul_of_nonneg_left hm_low_le hC_pos.le
    _ = ε * (n : ℝ) / (64 * aksBeta k) := by field_simp [hC_pos.ne', hβ_pos.ne']
    _ ≤ ε * (n : ℝ) / (32 * aksBeta k) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  let BadAll : Set ((piBoxProd G).edgeSet → Bool) :=
    {ω | ¬ HasPropertyPpkBar G k aBar mCoef aInner bInner ω v}
  have hpt_bound : ∀ η : E_high → Bool, (bernoulliHomMeasure (E_highᶜ : Set (piBoxProd G).edgeSet)
      p₁).real {ω' | (splitSetMeasurableEquiv E_high).symm (η, ω') ∈ BadAll} ≤
      G_highᶜ.indicator (fun _ ↦ (1 : ℝ)) η +
        ((k₀ * M : ℕ) : ℝ) * Real.exp (-q_sl * (m_low : ℝ) / 8) := fun η ↦ by
    by_cases hη : η ∈ G_high
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hη), zero_add]
      let ω₀ := (splitSetMeasurableEquiv E_high).symm (η, fun _ ↦ false)
      have hω₀_le (ω' : (E_highᶜ : Set (piBoxProd G).edgeSet) → Bool) :
          restrictBond E_high ω₀ ≤ (splitSetMeasurableEquiv E_high).symm (η, ω') := fun e ↦ by
        by_cases he : e ∈ E_high
        · rw [restrictBond_apply_mem _ _ he, splitSetMeasurableEquiv_symm_apply_of_mem _ _ he]
          exact (splitSetMeasurableEquiv_symm_apply_of_mem E_high (η, fun _ ↦ false) he).le
        · simp [he]
      rw [show η ∈ G_high ↔ HasSliceRangeCells G C ε₁ (aksLem1Const ε₁) v u m_low m_high ω₀ from
        Iff.rfl, HasSliceRangeCells_def] at hη
      rcases hη with ⟨t_c, htc, cell_c, hconn_c, hdisj_c, hadj_c, hcard_c, hslice_c⟩
      let idx : Fin k₀ → Fin t_c := fun r ↦
        ⟨r.1, lt_of_lt_of_le r.2 (Nat.ceil_le.mpr ((div_mul_eq_mul_div _ _ _).trans_le htc))⟩
      choose ur hur_mem hur_adj using fun r : Fin k₀ ↦ hadj_c (idx r)
      choose S' hS'_sub hS'_ur hS'_card hS'_conn hS'_dist using fun r : Fin k₀ ↦
        exists_connected_subset_ncard_eq_and_dist_le
          ((piBoxProd G).bondOpenGraph (restrictBond E_high ω₀)) (hconn_c (idx r)) (hur_mem r)
          hM_pos (by exact_mod_cast hM_le_cell.trans (hcard_c (idx r)))
      let Wf := Finset.univ.biUnion fun r : Fin k₀ ↦ (S' r).toFinset
      have hWf_card : Wf.card ≤ k₀ * M := Finset.card_biUnion_le.trans_eq
        ((Finset.sum_congr rfl fun r _ ↦ by rw [← Set.ncard_eq_toFinset_card', hS'_card r]).trans
          (by simp))
      have hBad_sub : {ω' : (E_highᶜ : Set (piBoxProd G).edgeSet) → Bool |
          (splitSetMeasurableEquiv E_high).symm (η, ω') ∈ BadAll} ⊆
          ⋃ w ∈ Wf, {ω' | ¬ HasSliceRangePpk G k (q_sl * α_low / 2) bInner w u 0 m_low
            ((splitSetMeasurableEquiv E_high).symm (η, ω'))} := by
        intro ω' hω'; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
        by_contra h_all; push Not at h_all; apply hω'; rw [HasPropertyPpkBar_def]
        refine ⟨k₀, Nat.le_ceil _, S',
          fun r ↦ (hS'_conn r).mono fun _ _ hxy ↦ (piBoxProd G).bondOpenGraph_mono (hω₀_le ω') hxy,
          fun r₁ _ r₂ _ hr ↦ (hdisj_c (Set.mem_univ _) (Set.mem_univ _)
            (fun h ↦ hr (Fin.ext (congrArg (Fin.val : Fin t_c → ℕ) h)))).mono
              (hS'_sub r₁) (hS'_sub r₂),
          fun r ↦ ⟨ur r, hS'_ur r, hur_adj r⟩, fun r ↦ ?_⟩
        have hsub : S' r ⊆ {w ∈ S' r | HasPropertyPpk G k aInner bInner
            ((splitSetMeasurableEquiv E_high).symm (η, ω')) w} := fun w hw_r ↦
          ⟨hw_r, hasPropertyPpk_mono G (min_le_right _ _) le_rfl
            (hasPropertyPpk_of_hasSliceRangePpk G
              (h_all w (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
                Set.mem_toFinset.mpr hw_r⟩)))⟩
        rw [le_antisymm ((Set.ncard_le_ncard (Set.sep_subset (S' r) _) (Set.toFinite _)).trans
          (hS'_card r).le) ((hS'_card r).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _)))]
        exact Nat.le_ceil _
      have hw_prob : ∀ w ∈ Wf, (bernoulliHomMeasure (E_highᶜ : Set (piBoxProd G).edgeSet) p₁).real
          {ω' | ¬ HasSliceRangePpk G k (q_sl * α_low / 2) bInner w u 0 m_low
            ((splitSetMeasurableEquiv E_high).symm (η, ω'))} ≤
          Real.exp (-q_sl * (m_low : ℝ) / 8) := by
        intro w hw_mem; rcases Finset.mem_biUnion.mp hw_mem with ⟨r, _, hwr⟩
        have hwS : w ∈ S' r := Set.mem_toFinset.mp hwr
        obtain ⟨i_c, hi_lo, _, hi_range⟩ := hslice_c (idx r)
        have hvw : ∀ j : Fin n, (j : ℕ) < m_low → w j = v j := fun j hj ↦ by
          obtain ⟨z, hz⟩ := hi_range (hS'_sub r hwS)
          rw [← hz, sliceNeighborEmbedding_def, piBoxSliceEmbedding_apply_notMem _ _ _ _
            (notMem_sliceTailCoords_of_le (by omega)),
            sliceTailBase_of_ne _ _ _ _ (Fin.ne_of_lt (by omega))]
        obtain ⟨pw⟩ := (hS'_conn r).preconnected ⟨ur r, hS'_ur r⟩ ⟨w, hwS⟩
        have hdist_w : (piBoxProd G).dist v w ≤ M := by
          have hr_uw : ((piBoxProd G).bondOpenGraph (restrictBond E_high ω₀)).Reachable
              (ur r) w := ⟨pw.map (Embedding.induce (S' r)).toHom⟩
          obtain ⟨p_walk, hp_len⟩ := hr_uw.exists_walk_length_eq_dist
          exact ((piBoxProd G).dist_le (Walk.cons (hur_adj r)
            (p_walk.map (SimpleGraph.Hom.ofLE ((piBoxProd G).bondOpenGraph_le _))))).trans
            (by
              have := hS'_dist r w hwS
              simp only [Walk.length_cons, Walk.length_map, hp_len]; omega)
        exact step_aksClaim2Bar_low_vertex hC1 hk2 hn2 G hconn hedge hmax hε0 hε1 hcOrd.le
          hcNbr0 hcNbr1 hcRate hih hn_128β v hv u hu E_high
          (disjoint_edgesInSliceRange' G v hu_ne le_rfl) hm_low_le hm_low_half hm_low_Ci
          hm_low_len (by omega) hM_lt η hvw hdist_w
      have _ := discreteMeasurableSpace_pi_bool (E_highᶜ : Set (piBoxProd G).edgeSet)
      exact ((measureReal_mono hBad_sub (measure_ne_top _ _)).trans
        (measureReal_biUnion_finset_le Wf _)).trans ((Finset.sum_le_sum hw_prob).trans (by
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hWf_card) (Real.exp_pos _).le))
    · rw [Set.indicator_of_mem hη]
      exact ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        probReal_univ).trans (le_add_of_nonneg_right (by positivity))
  have hint_bad : ((piBoxProd G).bondMeasure p₁).real BadAll ≤
      Real.exp (-aksLem1Const ε₁ * ((m_high - m_low : ℕ) : ℝ) / 8) +
        ((k₀ * M : ℕ) : ℝ) * Real.exp (-q_sl * (m_low : ℝ) / 8) := by
    rw [bondMeasure_real_splitSet' (piBoxProd G) p₁ E_high BadAll]
    have h_int := integral_mono (μ := bernoulliHomMeasure E_high p₁) Integrable.of_finite
      Integrable.of_finite hpt_bound
    rw [integral_add Integrable.of_finite (integrable_const _),
      integral_indicator_const _ .of_discrete, smul_eq_mul, mul_one,
      integral_const, probReal_univ, one_smul] at h_int
    linarith only [h_int, hG_high_compl]
  have hterm1 : Real.exp (-aksLem1Const ε₁ * ((m_high - m_low : ℕ) : ℝ) / 8) ≤
      Real.exp (-2 * cOut * (n : ℝ)) := Real.exp_le_exp.mpr (by
    have h1 := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hm_high_len (aksLem1Const_pos hε₁0).le) (by norm_num : (0 : ℝ) ≤ 8)
    have h2 : 2 * cOut ≤ c_hi := by have := min_le_left (c_hi / 2) (c_lo / 2); linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
    have h4 : c_hi * (n : ℝ) = aksLem1Const ε₁ * (ε₁ * (n : ℝ) / (32 * (C : ℝ))) / 8 := by
      dsimp [c_hi]; ring
    linarith only [h1, h3, h4])
  have hterm2 : ((k₀ * M : ℕ) : ℝ) * Real.exp (-q_sl * (m_low : ℝ) / 8) ≤
      ((n : ℝ) ^ 2) * Real.exp (-2 * cOut * (n : ℝ)) := mul_le_mul (by
    rw [Nat.cast_mul, sq]
    exact mul_le_mul (Nat.cast_le.mpr hk₀_le_n) (Nat.cast_le.mpr hM_le_n)
      (by positivity) (by positivity)) (Real.exp_le_exp.mpr (by
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm_low_len hq_sl.le)
      (by norm_num : (0 : ℝ) ≤ 8)
    rw [Nat.sub_zero] at hm
    have h2 : 2 * cOut ≤ c_lo := by have := min_le_right (c_hi / 2) (c_lo / 2); linarith
    have h3 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)
    have h4 : c_lo * (n : ℝ) = q_sl * (α_low * (n : ℝ)) / 8 := by dsimp [c_lo]; ring
    linarith only [hm, h3, h4])) (Real.exp_pos _).le (sq_nonneg _)
  have hbad_le := hint_bad.trans ((add_le_add hterm1 hterm2).trans
    (exp_quad_tail_le hcOut hn_c1 hn_c3))
  have hcomp_all := measureReal_compl (μ := (piBoxProd G).bondMeasure p₁)
    (s := {ω | HasPropertyPpkBar G k aBar mCoef aInner bInner ω v}) .of_discrete
  rw [probReal_univ] at hcomp_all
  change ((piBoxProd G).bondMeasure p₁).real
    ({ω | HasPropertyPpkBar G k aBar mCoef aInner bInner ω v})ᶜ ≤ _ at hbad_le
  linarith only [hbad_le, hcomp_all]

/-- Inductive core of **Lemma 4.7**: for every `k ≥ 2` and
`0 < ε < 1 / 10`, vertices of degree at least `(1 - ε / aksBeta k) d̄` satisfy
`HasLargeComponentNeighbors` of order `n ^ k` for all `p ≥ (1 + ε) / d̄`. -/
private lemma aksLemmaPlus_core (C : ℕ) :
    ∀ k ≥ 2, ∀ {ε : ℝ}, 0 < ε → ε < 1 / 10 →
      ∃ cOrd > 0, ∃ cNbr > 0, cNbr ≤ 1 ∧ ∃ cRate > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ {V : Fin n → Type u} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
          (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
          (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
          ∀ (p : unitInterval), (1 + ε) / (piBoxProd G).averageDegree ≤ (p : ℝ) →
          ∀ (v : ∀ j, V j),
            (1 - ε / aksBeta k) * (piBoxProd G).averageDegree ≤
              ((piBoxProd G).degree v : ℝ) →
            1 - Real.exp (-cRate * (n : ℝ)) ≤
              ((piBoxProd G).bondMeasure p).real
                {ω | HasLargeComponentNeighbors G cNbr (cOrd * (n : ℝ) ^ k) ω v} := by
  intro k hk2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk2
  induction d with
  | zero =>
    intro ε hε0 hε1
    by_cases hC0 : C = 0
    · subst hC0
      exact ⟨1, zero_lt_one, 1, zero_lt_one, le_rfl, 1, zero_lt_one, 1,
        fun n hn _ _ _ G _ _ hedge hmax _ _ _ _ ↦
          False.elim (by have := one_le_of_maxDegree_le hn hedge hmax; omega)⟩
    have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hC0)
    obtain ⟨c₃, hc₃, hc₃1, c₄, hc₄, N₀, hN₀⟩ :=
      bondMeasure_real_hasLargeComponentNeighbors_aksLem3 C hε0 hε1
    refine ⟨c₃ * ε / (32 * (C : ℝ)), by positivity, c₃, hc₃, hc₃1, c₄, hc₄, N₀,
      fun n hn _ _ _ G _ hconn hedge hmax p hp v hv ↦ ?_⟩
    rw [aksBeta_two] at hv
    simpa only [show (c₃ * ε / (32 * (C : ℝ))) * (n : ℝ) ^ 2 =
      c₃ * ε * (n : ℝ) ^ 2 / (32 * (C : ℝ)) by ring] using
      hN₀ n hn G hconn hedge hmax p hp v hv
  | succ d ih =>
    intro ε hε0 hε1
    let k₀ := d + 2
    have hk₀2 : 2 ≤ k₀ := by omega
    obtain ⟨cOrd, hcOrd, cNbr, hcNbr0, hcNbr1, cRate, hcRate, N_ih, hih⟩ :=
      ih hk₀2 (ε := ε / 4) (by positivity) (by linarith)
    obtain ⟨aBar, haBar, mCoef, hmCoef, aInner, haIn0, haIn1, bInner, hbIn, cBar, hcBar, N₁, hN₁⟩ :=
      step_aksClaim2Bar C k₀ hk₀2 hε0 hε1 hcOrd hcNbr0 hcNbr1 hcRate hih
    refine twoRound_hasLargeComponentNeighbors_of_ppkBar C k₀ hε0 hε1 haBar hmCoef haIn0 haIn1
      hbIn hcBar (N₁ := N₁) (δ_deg := ε / aksBeta (k₀ + 1)) fun n hn _ _ _ G _ hconn hedge hmax
        v hv ↦ hN₁ n hn G hconn hedge hmax v <| ?_
    refine (mul_le_mul_of_nonneg_right ?_ (piBoxProd G).averageDegree_nonneg).trans hv
    rw [aksBeta_succ (by omega : 1 ≤ k₀)]
    have hβ_pos : 0 < aksBeta k₀ := aksBeta_pos k₀
    have hle : ε / (32 * aksBeta k₀) ≤ ε / (16 * aksBeta k₀) :=
      div_le_div_of_nonneg_left hε0.le (by positivity) (by linarith)
    linarith only [hle]

/-- **Claim 4.8 (`main.tex` lines 445, 455–467)**: for any `k ≥ 3` and
`0 < ε < 1 / 10`, every vertex of degree at least `(1 - ε / (8 * aksBeta (k - 1))) d̄` satisfies
`HasPropertyPpk G (k - 1)` at `p₁ = (1 + ε / 2) / d̄` with probability `1 - exp (-Ω(n))`. -/
theorem bondMeasure_real_hasPropertyPpk_aksClaim2 (C k : ℕ) (hk : 3 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ a > 0, ∃ b > 0, ∃ cOut > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
        (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
        (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
        ∀ (v : ∀ j, V j),
          (1 - ε / (8 * aksBeta (k - 1))) * (piBoxProd G).averageDegree ≤
            ((piBoxProd G).degree v : ℝ) →
          1 - Real.exp (-cOut * (n : ℝ)) ≤
            ((piBoxProd G).bondMeasure
              (clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree))).real
              {ω | HasPropertyPpk G (k - 1) a b ω v} := by
  have hk1 : 2 ≤ k - 1 := by omega
  obtain ⟨cOrd, hcOrd, cNbr, hcNbr0, hcNbr1, cRate, hcRate, N_ih, hih⟩ :=
    aksLemmaPlus_core C (k - 1) hk1 (ε := ε / 4) (by positivity) (by linarith)
  exact step_aksClaim2 C (k - 1) hk1 hε0 hε1 hcOrd hcNbr0 hcNbr1 hcRate hih

/-- **Claim 4.9 (`main.tex` lines 445, 469–489)**: for any `k ≥ 3` and
`0 < ε < 1 / 10`, every vertex of degree at least `(1 - ε / (16 * aksBeta (k - 1))) d̄` satisfies
`HasPropertyPpkBar G (k - 1)` at `p₁ = (1 + ε / 2) / d̄` with probability `1 - exp (-Ω(n))`. -/
theorem bondMeasure_real_hasPropertyPpkBar_aksClaim2Bar (C k : ℕ) (hk : 3 ≤ k) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ aBar > 0, ∃ mCoef > 0, ∃ aInner > 0, ∃ bInner > 0, ∃ cOut > 0,
      ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
          (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
          (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
          ∀ (v : ∀ j, V j),
            (1 - ε / (16 * aksBeta (k - 1))) * (piBoxProd G).averageDegree ≤
              ((piBoxProd G).degree v : ℝ) →
            1 - Real.exp (-cOut * (n : ℝ)) ≤
              ((piBoxProd G).bondMeasure
                (clampedUnitProb ((1 + ε / 2) / (piBoxProd G).averageDegree))).real
                {ω | HasPropertyPpkBar G (k - 1) aBar mCoef aInner bInner ω v} := by
  have hk1 : 2 ≤ k - 1 := by omega
  obtain ⟨cOrd, hcOrd, cNbr, hcNbr0, hcNbr1, cRate, hcRate, N_ih, hih⟩ :=
    aksLemmaPlus_core C (k - 1) hk1 (ε := ε / 4) (by positivity) (by linarith)
  obtain ⟨aBar, haBar, mCoef, hmCoef, aInner, haIn0, _, bInner, hbIn, cOut, hcOut, N₀, hN₀⟩ :=
    step_aksClaim2Bar C (k - 1) hk1 hε0 hε1 hcOrd hcNbr0 hcNbr1 hcRate hih
  exact ⟨aBar, haBar, mCoef, hmCoef, aInner, haIn0, bInner, hbIn, cOut, hcOut, N₀, hN₀⟩

/-- **Lemma 4.7 (`main.tex` lines 439–441)**: for every integer `k ≥ 2`
and `0 < ε < 1 / 10`, there exist constants `β_k ≥ 32`, `C_k > 0`, `C'_k > 0`, `C''_k > 0`, and
`N₀ : ℕ` such that for all `n ≥ N₀`, every `p ≥ (1 + ε) / d̄`, and every vertex `v` satisfying
`(1 - ε / β_k) d̄ ≤ deg(v)`, `v` is adjacent in `piBoxProd G` to at least `C'_k n` vertices
participating in open connected components of order at least `C_k n^k` with probability at least
`1 - exp (-C''_k n)`. -/
theorem bondMeasure_real_hasLargeComponentNeighbors_aksLemmaPlus (C k : ℕ) (hk : 2 ≤ k)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ β_k ≥ (32 : ℝ), ∃ C_k > 0, ∃ C'_k > 0, C'_k ≤ 1 ∧ ∃ C''_k > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
        (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
        (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
        ∀ (p : unitInterval), (1 + ε) / (piBoxProd G).averageDegree ≤ (p : ℝ) →
        ∀ (v : ∀ j, V j),
          (1 - ε / β_k) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
          1 - Real.exp (-C''_k * (n : ℝ)) ≤
            ((piBoxProd G).bondMeasure p).real
              {ω | HasLargeComponentNeighbors G C'_k (C_k * (n : ℝ) ^ k) ω v} :=
  ⟨aksBeta k, thirty_two_le_aksBeta hk, aksLemmaPlus_core C k hk hε0 hε1⟩

/-- Asymptotic `(C''_k + o(1))` equality-density form of Lemma 4.7. -/
theorem bondMeasure_real_hasLargeComponentNeighbors_aksLemmaPlus_asymptotic (C k : ℕ)
    (hk : 2 ≤ k) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 10) :
    ∃ β_k ≥ (32 : ℝ), ∃ C_k > 0, ∃ C'_k > 0, ∃ C''_k > 0,
      ∃ r : ℕ → ℝ, Filter.Tendsto r Filter.atTop (nhds 0) ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
        ∀ {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
          (G : ∀ j, SimpleGraph (V j)) [∀ j, DecidableRel (G j).Adj],
          (∀ j, (G j).Connected) → (∀ j, (G j).edgeSet.Nonempty) → (∀ j, (G j).maxDegree ≤ C) →
          ∀ (v : ∀ j, V j),
            (1 - ε / β_k) * (piBoxProd G).averageDegree ≤ ((piBoxProd G).degree v : ℝ) →
            1 - Real.exp (-(C''_k + r n) * (n : ℝ)) ≤
              ((piBoxProd G).bondMeasure
                (clampedUnitProb ((1 + ε) / (piBoxProd G).averageDegree))).real
                {ω | HasLargeComponentNeighbors G C'_k (C_k * (n : ℝ) ^ k) ω v} := by
  by_cases hC0 : C = 0
  · subst hC0
    exact ⟨32, le_rfl, 1, zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun _ ↦ 0, tendsto_const_nhds, 1,
      fun n hn _ _ _ G _ _ hedge hmax _ _ ↦
        False.elim (by have := one_le_of_maxDegree_le hn hedge hmax; omega)⟩
  obtain ⟨β_k, hβ, C_k, hCk, C'_k, hC'k, _, C''_k, hC''k, N₀, hN₀⟩ :=
    bondMeasure_real_hasLargeComponentNeighbors_aksLemmaPlus C k hk hε0 hε1
  refine ⟨β_k, hβ, C_k, hCk, C'_k, hC'k, C''_k, hC''k, fun _ ↦ 0, tendsto_const_nhds, max N₀ 2,
    fun n hn _ _ _ G _ hconn hedge hmax v hv ↦ ?_⟩
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_right N₀ 2).trans hn
  have hdbar_ge : 1 + ε ≤ (piBoxProd G).averageDegree :=
    (by linarith only [hε1, hn2] : 1 + ε ≤ (n : ℝ)).trans
      (natCast_le_averageDegree_piBoxProd G hconn hedge)
  have hp := (coe_clampedUnitProb_add_div (piBoxProd G) hε0.le hdbar_ge).symm.le
  simpa using hN₀ n ((le_max_left N₀ 2).trans hn) G hconn hedge hmax _ hp v hv

end PolynomialInduction

end Papers.arxiv_2103_07325

end
