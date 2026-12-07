module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enhui Shi, Hui Xu, "A dynamical argument
   for a Ramsey property", arXiv:2104.02358, https://arxiv.org/abs/2104.02358. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Enhui Shi and Hui Xu,
"A dynamical argument for a Ramsey property", arXiv:2104.02358 (v3),
https://arxiv.org/abs/2104.02358. Original paper copyright (c) 2021 Enhui Shi and Hui Xu,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Opposite-Ramsey Numbers and Symmetric Multicolor Ramsey Bounds

This module develops the Ramsey-theoretic foundations of Enhui Shi and Hui Xu, *A dynamical
argument for a Ramsey property* (`arXiv:2104.02358v3`):

1. **Opposite-Ramsey numbers (`oppositeRamsey`)**: definition of $r(p, q)$, attainment, threshold
   equivalences, monochromatic `Finset` extraction, monotonicity, and boundary values.
2. **Symmetric multicolor Ramsey numbers (`symmetricMulticolorRamsey`)**: definition of $R_g(k)$,
   Galois connection $R_g(k) \le q \iff k \le r(g, q)$ ($g \ge 1$), boundary values, divergence
   $\liminf_{q \to \infty} r(p, q) = \infty$, and the Ramsey sandwich when $r(g, q) = r$.
3. **Greenwood–Gleason and Schur–Abbott / Lefmann–Rödl bounds**: multinomial-to-power inequality,
   $R_g(k) \le g^{g(k - 1)} \le g^{gk}$ ($g \ge 2$, $k \ge 1$), Abbott's product inequality,
   $2^{(g / 2)(k / 2)} < R_g(k)$ ($k \ge 3$), $2^{gk / 9} < R_g(k)$ ($g \ge 2$, $k \ge 3$), and
   $g = (2n + 1)^2$.

## Main declarations

- `Papers.arxiv_2104_02358.multinomial_univ_le_card_pow`
- `Papers.arxiv_2104_02358.oppositeRamsey`,
  `Papers.arxiv_2104_02358.le_oppositeRamsey_iff`,
  `Papers.arxiv_2104_02358.oppositeRamsey_lt_iff`,
  `Papers.arxiv_2104_02358.exists_monochromatic_finset_card_eq_oppositeRamsey`
- `Papers.arxiv_2104_02358.symmetricMulticolorRamsey`,
  `Papers.arxiv_2104_02358.symmetricMulticolorRamsey_le_iff_le_oppositeRamsey`,
  `Papers.arxiv_2104_02358.galoisConnection_symmetricMulticolorRamsey_oppositeRamsey`,
  `Papers.arxiv_2104_02358.tendsto_oppositeRamsey_atTop`,
  `Papers.arxiv_2104_02358.liminf_oppositeRamsey_eq_top`
- `Papers.arxiv_2104_02358.symmetricMulticolorRamsey_le_pow_pred`,
  `Papers.arxiv_2104_02358.symmetricMulticolorRamsey_le_pow`,
  `Papers.arxiv_2104_02358.mul_lt_symmetricMulticolorRamsey_add`,
  `Papers.arxiv_2104_02358.mul_pred_add_one_le_symmetricMulticolorRamsey_add`,
  `Papers.arxiv_2104_02358.two_pow_div_two_mul_lt_symmetricMulticolorRamsey`,
  `Papers.arxiv_2104_02358.two_rpow_mul_div_nine_lt_symmetricMulticolorRamsey`,
  `Papers.arxiv_2104_02358.symmetricMulticolorRamsey_sq_odd_bounds`,
  `Papers.arxiv_2104_02358.symmetricMulticolorRamsey_sq_odd_rpow_bounds`

## Source correspondence

Source file: `main.tex` (`arXiv:2104.02358v3`):
- Section 1 (lines 129, 134–136): `oppositeRamsey`,
  `exists_monochromatic_finset_card_eq_oppositeRamsey`, `tendsto_oppositeRamsey_atTop`,
  `liminf_oppositeRamsey_eq_top`.
- Section 3 (lines 213–229):
  `symmetricMulticolorRamsey`, `symmetricMulticolorRamsey_le_pow`,
  `two_rpow_mul_div_nine_lt_symmetricMulticolorRamsey`,
  `symmetricMulticolorRamsey_sq_odd_bounds`, `symmetricMulticolorRamsey_sq_odd_rpow_bounds`,
  `symmetricMulticolorRamsey_le_of_oppositeRamsey_eq`,
  `lt_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq`,
  `le_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq`,
  `symmetricMulticolorRamsey_sq_odd_sandwich_of_oppositeRamsey_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2104_02358

open SimpleGraph
open scoped ENNReal

/-! ### 1. Multinomial-to-Power Bound -/

/-- For any finite type `κ` and `f : κ → ℕ`, `Nat.multinomial Finset.univ f` is at most
`(Fintype.card κ) ^ (∑ i, f i)`. -/
theorem multinomial_univ_le_card_pow {κ : Type*} [Fintype κ] (f : κ → ℕ) :
    Nat.multinomial Finset.univ f ≤ (Fintype.card κ) ^ (∑ i : κ, f i) := by
  classical
  have hpow := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset κ)
    (fun _ ↦ (1 : ℕ)) (∑ i : κ, f i)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, one_pow,
    Finset.prod_const_one] at hpow
  rw [hpow]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩)

/-! ### 2. Opposite-Ramsey Numbers -/

section OppositeRamsey

/-- The opposite-Ramsey number `r(p, q)`: the largest `k` such that every `Fin p`-edge-labeling of
`K_q` contains a monochromatic copy of `K_k`. -/
noncomputable def oppositeRamsey (p q : ℕ) : ℕ :=
  sSup {k : ℕ | (⊤ : SimpleGraph (Fin q)).IsEdgeRamsey (fun _ : Fin p ↦ (⊤ : SimpleGraph (Fin k)))}

lemma oppositeRamsey_def (p q : ℕ) :
    oppositeRamsey p q =
      sSup {k : ℕ |
        (⊤ : SimpleGraph (Fin q)).IsEdgeRamsey (fun _ : Fin p ↦ (⊤ : SimpleGraph (Fin k)))} := by
  rfl

/-- For `1 ≤ p`, the defining set of `oppositeRamsey p q` is nonempty (it contains `0`). -/
theorem nonempty_oppositeRamsey_set {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    {k : ℕ | (⊤ : SimpleGraph (Fin q)).IsEdgeRamsey
      (fun _ : Fin p ↦ (⊤ : SimpleGraph (Fin k)))}.Nonempty :=
  ⟨0, isEdgeRamsey_iff.mpr fun _ ↦ ⟨⟨0, hp⟩, ⟨⟨⟨Fin.elim0, fun {x} ↦ Fin.elim0 x⟩,
    fun {x} ↦ Fin.elim0 x⟩⟩⟩⟩

/-- For `1 ≤ p`, the defining set of `oppositeRamsey p q` is bounded above by `q`. -/
theorem bddAbove_oppositeRamsey_set {p : ℕ} (hp : 1 ≤ p) (q : ℕ) :
    BddAbove {k : ℕ | (⊤ : SimpleGraph (Fin q)).IsEdgeRamsey
      (fun _ : Fin p ↦ (⊤ : SimpleGraph (Fin k)))} := by
  refine ⟨q, fun k hk ↦ ?_⟩
  obtain ⟨_, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hk (fun _ ↦ ⟨0, hp⟩)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- Attainment of `oppositeRamsey` for `1 ≤ p`. -/
theorem isEdgeRamsey_top_oppositeRamsey {p q : ℕ} (hp : 1 ≤ p) :
    (⊤ : SimpleGraph (Fin q)).IsEdgeRamsey
      (fun _ : Fin p ↦ (⊤ : SimpleGraph (Fin (oppositeRamsey p q)))) :=
  Nat.sSup_mem (nonempty_oppositeRamsey_set hp q) (bddAbove_oppositeRamsey_set hp q)

/-- Threshold characterization of `oppositeRamsey` for `1 ≤ p`. -/
@[simp, grind =]
theorem le_oppositeRamsey_iff {p q k : ℕ} (hp : 1 ≤ p) :
    k ≤ oppositeRamsey p q ↔
      (⊤ : SimpleGraph (Fin q)).IsEdgeRamsey (fun _ : Fin p ↦ (⊤ : SimpleGraph (Fin k))) :=
  ⟨fun hk ↦ (isEdgeRamsey_top_oppositeRamsey hp).mono_target fun _ ↦
      isContained_top_iff.mpr ⟨Fin.castLEEmb hk⟩,
    le_csSup (bddAbove_oppositeRamsey_set hp q)⟩

/-- Strict upper-bound characterization of `oppositeRamsey` for `1 ≤ p`. -/
theorem oppositeRamsey_lt_iff {p q k : ℕ} (hp : 1 ≤ p) :
    oppositeRamsey p q < k ↔
      ¬ (⊤ : SimpleGraph (Fin q)).IsEdgeRamsey (fun _ : Fin p ↦ (⊤ : SimpleGraph (Fin k))) := by
  rw [← not_le, le_oppositeRamsey_iff hp]

/-- Every edge labeling `C` of the complete graph on a finite type `V` with colors in a nonempty
finite palette `κ` admits a color `c : κ` and a monochromatic `Finset V` of cardinality
`oppositeRamsey (Fintype.card κ) (Fintype.card V)`. -/
theorem exists_monochromatic_finset_card_eq_oppositeRamsey {V κ : Type*} [Fintype V] [Fintype κ]
    [Nonempty κ] (C : TopEdgeLabeling V κ) :
    ∃ (c : κ) (S : Finset V),
      S.card = oppositeRamsey (Fintype.card κ) (Fintype.card V) ∧
        ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → (hxy : x ≠ y) → C.get x y hxy = c := by
  classical
  have hp : 1 ≤ Fintype.card κ := Fintype.card_pos
  let eV : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let eκ : κ ≃ Fin (Fintype.card κ) := Fintype.equivFin κ
  let C' : TopEdgeLabeling (Fin (Fintype.card V)) (Fin (Fintype.card κ)) :=
    (TopEdgeLabeling.pullback C eV.toEmbedding).compRight eκ
  obtain ⟨i, ⟨f⟩⟩ := isEdgeRamsey_iff.mp (isEdgeRamsey_top_oppositeRamsey hp) C'
  let emb : Fin (oppositeRamsey (Fintype.card κ) (Fintype.card V)) ↪ V :=
    ⟨fun a ↦ eV (f a), fun _ _ h ↦ f.injective (eV.injective h)⟩
  refine ⟨eκ.symm i, Finset.univ.map emb, by simp, fun x y hx hy hxy ↦ ?_⟩
  rcases Finset.mem_map.mp hx with ⟨a, -, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨b, -, rfl⟩
  obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f a) (f b)).mp
    (f.toHom.map_adj fun h ↦ hxy (congrArg emb h))
  rw [EdgeLabeling.compRight_get] at hget
  exact eκ.injective (hget.trans (eκ.apply_symm_apply i).symm)

/-- Upper bound `oppositeRamsey p q ≤ q` for `1 ≤ p`. -/
theorem oppositeRamsey_le_right {p q : ℕ} (hp : 1 ≤ p) : oppositeRamsey p q ≤ q := by
  rw [oppositeRamsey_def]
  refine csSup_le (nonempty_oppositeRamsey_set hp q) fun k hk ↦ ?_
  obtain ⟨_, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hk (fun _ ↦ ⟨0, hp⟩)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective

/-- Zero-vertex boundary value: for `1 ≤ p`, `oppositeRamsey p 0 = 0`. -/
@[simp, grind =]
theorem oppositeRamsey_zero_right {p : ℕ} (hp : 1 ≤ p) : oppositeRamsey p 0 = 0 :=
  Nat.le_zero.mp (oppositeRamsey_le_right hp)

/-- For `1 ≤ p` and `1 ≤ q`, `1 ≤ oppositeRamsey p q`. -/
theorem one_le_oppositeRamsey {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) : 1 ≤ oppositeRamsey p q := by
  rw [le_oppositeRamsey_iff hp, isEdgeRamsey_iff]
  exact fun _ ↦ ⟨⟨0, hp⟩, ⟨⟨⟨fun _ ↦ ⟨0, hq⟩, fun {x y} hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩,
    Function.injective_of_subsingleton _⟩⟩⟩

/-- For `1 ≤ p` and `2 ≤ q`, `2 ≤ oppositeRamsey p q` since a single edge is monochromatic. -/
theorem two_le_oppositeRamsey {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) : 2 ≤ oppositeRamsey p q := by
  rw [le_oppositeRamsey_iff hp, isEdgeRamsey_iff]; intro C
  let v₀ : Fin q := ⟨0, by omega⟩; let v₁ : Fin q := ⟨1, by omega⟩
  have hne : v₀ ≠ v₁ := by simp [v₀, v₁]
  refine ⟨C.get v₀ v₁ hne, ⟨⟨⟨fun x ↦ if x = 0 then v₀ else v₁, fun {x y} hxy ↦ ?_⟩,
    fun x y hxy ↦ ?_⟩⟩⟩
  · fin_cases x <;> fin_cases y
    exacts [(hxy rfl).elim, (TopEdgeLabeling.labelGraph_adj v₀ v₁).mpr ⟨hne, rfl⟩,
      ((TopEdgeLabeling.labelGraph_adj v₀ v₁).mpr ⟨hne, rfl⟩).symm, (hxy rfl).elim]
  · fin_cases x <;> fin_cases y
    exacts [rfl, (hne hxy).elim, (hne hxy.symm).elim, rfl]

/-- Antitonicity of `oppositeRamsey` in `p` (`1 ≤ p₁ ≤ p₂`) and monotonicity in `q`. -/
theorem oppositeRamsey_anti_left_mono_right {p₁ p₂ q₁ q₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp : p₁ ≤ p₂)
    (hq : q₁ ≤ q₂) : oppositeRamsey p₂ q₁ ≤ oppositeRamsey p₁ q₂ := by
  set r := oppositeRamsey p₂ q₁
  rcases eq_or_ne r 0 with hr0 | hr0
  · omega
  rcases eq_or_ne r 1 with hr1 | hr1
  · have hq₁ : 1 ≤ q₁ := by_contra fun hq0 ↦
      hr0 (by simp [r, show q₁ = 0 by omega, oppositeRamsey_zero_right (hp₁.trans hp)])
    exact hr1 ▸ one_le_oppositeRamsey hp₁ (hq₁.trans hq)
  · rw [le_oppositeRamsey_iff hp₁, isEdgeRamsey_iff]; intro C
    have hhost := (isContained_top_iff.mpr ⟨Fin.castLEEmb hq⟩).isEdgeRamsey
      (isEdgeRamsey_top_oppositeRamsey (q := q₁) (hp₁.trans hp))
    obtain ⟨j, ⟨f⟩⟩ := isEdgeRamsey_iff.mp hhost (C.compRight (Fin.castLEEmb hp))
    let u₀ : Fin r := ⟨0, by omega⟩; let u₁ : Fin r := ⟨1, by omega⟩
    obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (f u₀) (f u₁)).mp
      (f.toHom.map_adj (by simp [u₀, u₁]))
    rw [EdgeLabeling.compRight_get] at hget
    let i : Fin p₁ := C.get (f u₀) (f u₁) hne
    have hlg : (C.compRight (Fin.castLEEmb hp)).labelGraph j = C.labelGraph i := by
      rw [← hget]; exact C.labelGraph_compRight_of_injective (Fin.castLEEmb hp).injective i
    exact ⟨i, hlg ▸ ⟨f⟩⟩

/-- One-color boundary value: `oppositeRamsey 1 q = q` for every `q : ℕ`. -/
@[simp, grind =]
theorem oppositeRamsey_one_left (q : ℕ) : oppositeRamsey 1 q = q := by
  apply le_antisymm (oppositeRamsey_le_right le_rfl)
  rw [le_oppositeRamsey_iff le_rfl, isEdgeRamsey_iff]; refine fun C ↦ ⟨0, ?_⟩
  have hlg : C.labelGraph 0 = ⊤ := by
    ext x y; simp only [TopEdgeLabeling.labelGraph_adj, top_adj]
    exact ⟨fun ⟨hxy, _⟩ ↦ hxy, fun hxy ↦ ⟨hxy, Subsingleton.elim _ _⟩⟩
  rw [hlg]; exact IsContained.refl _

end OppositeRamsey

/-! ### 3. Symmetric Multicolor Ramsey Numbers, Galois Duality, and Divergence -/

section SymmetricMulticolorRamsey

/-- The symmetric multicolor clique Ramsey number `R_g(k)`: the least `N` such that every
`Fin g`-edge-labeling of `K_N` yields a monochromatic copy of `K_k`. -/
noncomputable def symmetricMulticolorRamsey (g k : ℕ) : ℕ :=
  multicolorCliqueRamsey (fun _ : Fin g ↦ k)

lemma symmetricMulticolorRamsey_def (g k : ℕ) :
    symmetricMulticolorRamsey g k = multicolorCliqueRamsey (fun _ : Fin g ↦ k) := by rfl

/-- Attainment of `symmetricMulticolorRamsey` on `K_{symmetricMulticolorRamsey g k}`. -/
theorem isEdgeRamsey_top_symmetricMulticolorRamsey (g k : ℕ) :
    (⊤ : SimpleGraph (Fin (symmetricMulticolorRamsey g k))).IsEdgeRamsey
      (fun _ : Fin g ↦ (⊤ : SimpleGraph (Fin k))) := by
  rw [symmetricMulticolorRamsey_def]
  exact isEdgeRamsey_top_multicolorCliqueRamsey _

/-- Threshold characterization of `symmetricMulticolorRamsey`. -/
@[simp, grind =]
theorem symmetricMulticolorRamsey_le_iff {g k N : ℕ} :
    symmetricMulticolorRamsey g k ≤ N ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin g ↦ (⊤ : SimpleGraph (Fin k))) := by
  rw [symmetricMulticolorRamsey_def, multicolorCliqueRamsey_le_iff]

/-- Strict lower-bound characterization of `symmetricMulticolorRamsey`. -/
theorem lt_symmetricMulticolorRamsey_iff {g k N : ℕ} :
    N < symmetricMulticolorRamsey g k ↔
      ¬ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey (fun _ : Fin g ↦ (⊤ : SimpleGraph (Fin k))) := by
  rw [← not_le, symmetricMulticolorRamsey_le_iff]

/-- **Galois duality.** For `1 ≤ g`,
`symmetricMulticolorRamsey g k ≤ q ↔ k ≤ oppositeRamsey g q`. -/
theorem symmetricMulticolorRamsey_le_iff_le_oppositeRamsey {g k q : ℕ} (hg : 1 ≤ g) :
    symmetricMulticolorRamsey g k ≤ q ↔ k ≤ oppositeRamsey g q := by
  rw [symmetricMulticolorRamsey_le_iff, le_oppositeRamsey_iff hg]

/-- For `1 ≤ g`, `symmetricMulticolorRamsey g` and `oppositeRamsey g` form a `GaloisConnection`. -/
theorem galoisConnection_symmetricMulticolorRamsey_oppositeRamsey {g : ℕ} (hg : 1 ≤ g) :
    GaloisConnection (symmetricMulticolorRamsey g) (oppositeRamsey g) :=
  fun _ _ ↦ symmetricMulticolorRamsey_le_iff_le_oppositeRamsey hg

/-- Strict contrapositive of Galois duality for `1 ≤ g`. -/
theorem oppositeRamsey_lt_iff_lt_symmetricMulticolorRamsey {g k q : ℕ} (hg : 1 ≤ g) :
    oppositeRamsey g q < k ↔ q < symmetricMulticolorRamsey g k := by
  rw [← not_le, ← symmetricMulticolorRamsey_le_iff_le_oppositeRamsey hg, not_le]

/-- One-color boundary value: `symmetricMulticolorRamsey 1 k = k`. -/
@[simp, grind =]
theorem symmetricMulticolorRamsey_one_left (k : ℕ) : symmetricMulticolorRamsey 1 k = k := by
  rw [symmetricMulticolorRamsey_def, multicolorCliqueRamsey_unique]

/-- Unit-clique boundary value: for `1 ≤ g`, `symmetricMulticolorRamsey g 1 = 1`. -/
theorem symmetricMulticolorRamsey_one_right {g : ℕ} (hg : 1 ≤ g) :
    symmetricMulticolorRamsey g 1 = 1 := by
  rw [symmetricMulticolorRamsey_def]
  exact multicolorCliqueRamsey_eq_one_of_exists_eq_one (fun _ ↦ le_rfl) ⟨⟨0, hg⟩, rfl⟩

/-- Two-vertex clique boundary value: for `1 ≤ g`, `symmetricMulticolorRamsey g 2 = 2`. -/
theorem symmetricMulticolorRamsey_two_right {g : ℕ} (hg : 1 ≤ g) :
    symmetricMulticolorRamsey g 2 = 2 := by
  apply le_antisymm
  · rw [symmetricMulticolorRamsey_le_iff_le_oppositeRamsey hg]
    exact two_le_oppositeRamsey hg le_rfl
  · by_contra! hlt
    have hle1 : 2 ≤ oppositeRamsey g 1 :=
      (symmetricMulticolorRamsey_le_iff_le_oppositeRamsey hg).mp (by omega)
    have hub := oppositeRamsey_le_right hg (q := 1)
    omega

/-- Two-color specialization: `symmetricMulticolorRamsey 2 k = cliqueRamsey k k`. -/
theorem symmetricMulticolorRamsey_two_left (k : ℕ) :
    symmetricMulticolorRamsey 2 k = cliqueRamsey k k := by
  rw [symmetricMulticolorRamsey_def, multicolorCliqueRamsey_fin_two]

/-- Monotonicity of `symmetricMulticolorRamsey` in the target clique order. -/
theorem symmetricMulticolorRamsey_mono_right {g k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    symmetricMulticolorRamsey g k₁ ≤ symmetricMulticolorRamsey g k₂ := by
  rw [symmetricMulticolorRamsey_def, symmetricMulticolorRamsey_def]
  exact multicolorCliqueRamsey_mono fun _ ↦ hk

/-- Monotonicity of `symmetricMulticolorRamsey` in the number of colors (`1 ≤ g₁`). -/
theorem symmetricMulticolorRamsey_mono_left {g₁ g₂ k : ℕ} (hg₁ : 1 ≤ g₁) (hg : g₁ ≤ g₂) :
    symmetricMulticolorRamsey g₁ k ≤ symmetricMulticolorRamsey g₂ k := by
  rw [symmetricMulticolorRamsey_le_iff_le_oppositeRamsey hg₁]
  exact ((galoisConnection_symmetricMulticolorRamsey_oppositeRamsey (hg₁.trans hg)).le_u_l k).trans
    (oppositeRamsey_anti_left_mono_right hg₁ hg le_rfl)

/-- For fixed `p ≥ 1`, `oppositeRamsey p q` tends to `∞` as `q → ∞`. -/
theorem tendsto_oppositeRamsey_atTop {p : ℕ} (hp : 1 ≤ p) :
    Filter.Tendsto (oppositeRamsey p) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun k ↦
    ⟨symmetricMulticolorRamsey p k,
      fun _ hq ↦ (symmetricMulticolorRamsey_le_iff_le_oppositeRamsey hp).mp hq⟩

/-- For fixed `p ≥ 1`,
`Filter.liminf (fun q : ℕ ↦ (oppositeRamsey p q : ℝ≥0∞)) Filter.atTop = ⊤`. -/
theorem liminf_oppositeRamsey_eq_top {p : ℕ} (hp : 1 ≤ p) :
    Filter.liminf (fun q : ℕ ↦ (oppositeRamsey p q : ℝ≥0∞)) Filter.atTop = ⊤ :=
  (ENNReal.tendsto_nat_nhds_top.comp (tendsto_oppositeRamsey_atTop hp)).liminf_eq

/-- If `1 ≤ g` and `oppositeRamsey g q = r`, then `symmetricMulticolorRamsey g r ≤ q`. -/
theorem symmetricMulticolorRamsey_le_of_oppositeRamsey_eq {g q r : ℕ} (hg : 1 ≤ g)
    (hr : oppositeRamsey g q = r) : symmetricMulticolorRamsey g r ≤ q := by
  rw [symmetricMulticolorRamsey_le_iff_le_oppositeRamsey hg, hr]

/-- If `1 ≤ g` and `oppositeRamsey g q = r`, then `q < symmetricMulticolorRamsey g (r + 1)`. -/
theorem lt_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq {g q r : ℕ} (hg : 1 ≤ g)
    (hr : oppositeRamsey g q = r) : q < symmetricMulticolorRamsey g (r + 1) := by
  rw [← oppositeRamsey_lt_iff_lt_symmetricMulticolorRamsey hg, hr]
  exact Nat.lt_succ_self r

/-- If `1 ≤ g` and `oppositeRamsey g q = r`, then `q ≤ symmetricMulticolorRamsey g (r + 1)`. -/
theorem le_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq {g q r : ℕ} (hg : 1 ≤ g)
    (hr : oppositeRamsey g q = r) : q ≤ symmetricMulticolorRamsey g (r + 1) :=
  (lt_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq hg hr).le

/-- Two-sided Ramsey sandwich when `oppositeRamsey ((2 * n + 1) ^ 2) q = r`. -/
theorem symmetricMulticolorRamsey_sq_odd_sandwich_of_oppositeRamsey_eq {n q r : ℕ}
    (hr : oppositeRamsey ((2 * n + 1) ^ 2) q = r) :
    symmetricMulticolorRamsey ((2 * n + 1) ^ 2) r ≤ q ∧
      q < symmetricMulticolorRamsey ((2 * n + 1) ^ 2) (r + 1) ∧
      q ≤ symmetricMulticolorRamsey ((2 * n + 1) ^ 2) (r + 1) := by
  have hg : 1 ≤ (2 * n + 1) ^ 2 := Nat.one_le_pow 2 (2 * n + 1) (by omega)
  exact ⟨symmetricMulticolorRamsey_le_of_oppositeRamsey_eq hg hr,
    lt_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq hg hr,
    le_symmetricMulticolorRamsey_succ_of_oppositeRamsey_eq hg hr⟩

end SymmetricMulticolorRamsey

/-! ### 4. Greenwood–Gleason Upper Bounds and Abbott / Lefmann–Rödl Lower Bounds -/

section MulticolorBounds

/-- **Refined Greenwood–Gleason upper bound.** For `2 ≤ g` and `1 ≤ k`,
`symmetricMulticolorRamsey g k ≤ g ^ (g * (k - 1))`. -/
theorem symmetricMulticolorRamsey_le_pow_pred {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) :
    symmetricMulticolorRamsey g k ≤ g ^ (g * (k - 1)) := by
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.mpr hg
  rw [symmetricMulticolorRamsey_def]
  calc multicolorCliqueRamsey (fun _ : Fin g ↦ k)
      ≤ Nat.multinomial Finset.univ (fun _ : Fin g ↦ k - 1) :=
        multicolorCliqueRamsey_le_multinomial fun _ ↦ hk
    _ ≤ (Fintype.card (Fin g)) ^ (∑ _ : Fin g, (k - 1)) := multinomial_univ_le_card_pow _
    _ = g ^ (g * (k - 1)) := by
        simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Greenwood–Gleason upper bound.** For `2 ≤ g` and `1 ≤ k`,
`symmetricMulticolorRamsey g k ≤ g ^ (g * k)`. -/
theorem symmetricMulticolorRamsey_le_pow {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k) :
    symmetricMulticolorRamsey g k ≤ g ^ (g * k) :=
  (symmetricMulticolorRamsey_le_pow_pred hg hk).trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left g (Nat.sub_le k 1)))

/-- Sharpness of `2 ≤ g` in `symmetricMulticolorRamsey_le_pow` at `g = 1, k = 2`. -/
theorem symmetricMulticolorRamsey_one_two :
    symmetricMulticolorRamsey 1 2 = 2 ∧ 1 ^ (1 * 2) < symmetricMulticolorRamsey 1 2 := by
  have h12 : symmetricMulticolorRamsey 1 2 = 2 := symmetricMulticolorRamsey_one_left 2
  exact ⟨h12, by omega⟩

/-- **Multiplicative strict lower bound for symmetric multicolor Ramsey numbers.** If
`N₁ < symmetricMulticolorRamsey g₁ k` and `N₂ < symmetricMulticolorRamsey g₂ k`, then
`N₁ * N₂ < symmetricMulticolorRamsey (g₁ + g₂) k`. -/
theorem mul_lt_symmetricMulticolorRamsey_add {g₁ g₂ k N₁ N₂ : ℕ}
    (h₁ : N₁ < symmetricMulticolorRamsey g₁ k) (h₂ : N₂ < symmetricMulticolorRamsey g₂ k) :
    N₁ * N₂ < symmetricMulticolorRamsey (g₁ + g₂) k := by
  classical
  rw [lt_symmetricMulticolorRamsey_iff] at h₁ h₂ ⊢
  rw [isEdgeRamsey_iff] at h₁ h₂; push Not at h₁ h₂
  obtain ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩⟩ := h₁, h₂
  suffices hprod : ¬ (⊤ : SimpleGraph (Fin N₁ × Fin N₂)).IsEdgeRamsey
      (fun _ : Fin g₁ ⊕ Fin g₂ ↦ (⊤ : SimpleGraph (Fin k))) by
    intro hR
    have hreidx := multicolorCliqueRamsey_comp_equiv finSumFinEquiv (fun _ : Fin (g₁ + g₂) ↦ k)
    have hsum := multicolorCliqueRamsey_le_iff.mp
      (hreidx.le.trans (multicolorCliqueRamsey_le_iff.mpr hR))
    exact hprod ((isContained_top_iff.mpr ⟨finProdFinEquiv.symm.toEmbedding⟩).isEdgeRamsey hsum)
  rw [isEdgeRamsey_iff]; push Not
  let colorFn : ∀ u v : Fin N₁ × Fin N₂, (⊤ : SimpleGraph (Fin N₁ × Fin N₂)).Adj u v →
      Fin g₁ ⊕ Fin g₂ := fun u v huv ↦
    if hfst : u.1 ≠ v.1 then Sum.inl (C₁.get u.1 v.1 hfst)
    else Sum.inr (C₂.get u.2 v.2 fun hsnd ↦ huv (Prod.ext (not_ne_iff.mp hfst) hsnd))
  have hsymm : ∀ (u v : Fin N₁ × Fin N₂) (huv : (⊤ : SimpleGraph (Fin N₁ × Fin N₂)).Adj u v),
      colorFn v u huv.symm = colorFn u v huv := fun u v _ ↦ by
    dsimp only [colorFn]
    by_cases hfst : u.1 ≠ v.1
    · rw [dite_eq_left_of_eq_true (eq_true hfst.symm), dite_eq_left_of_eq_true (eq_true hfst)]
      exact congrArg Sum.inl (EdgeLabeling.get_comm _ _ _)
    · rw [dite_eq_right_of_eq_false (eq_false fun hvu ↦ hfst hvu.symm),
        dite_eq_right_of_eq_false (eq_false hfst)]
      exact congrArg Sum.inr (EdgeLabeling.get_comm _ _ _)
  refine ⟨EdgeLabeling.mk colorFn hsymm, ?_⟩
  rintro (i | j) <;> refine ⟨fun φ ↦ ?_⟩
  · have hproj : ∀ {a b : Fin k}, a ≠ b →
        ∃ hfst : (φ a).1 ≠ (φ b).1, C₁.get (φ a).1 (φ b).1 hfst = i := fun {a b} hab ↦ by
      obtain ⟨_, hget⟩ := (TopEdgeLabeling.labelGraph_adj (φ a) (φ b)).mp (φ.toHom.map_adj hab)
      rw [EdgeLabeling.get_mk] at hget; dsimp only [colorFn] at hget
      by_cases hfst : (φ a).1 ≠ (φ b).1
      · rw [dite_eq_left_of_eq_true (eq_true hfst), Sum.inl.injEq] at hget; exact ⟨hfst, hget⟩
      · rw [dite_eq_right_of_eq_false (eq_false hfst)] at hget; exact nomatch hget
    exact (hC₁ i).false ⟨⟨fun a ↦ (φ a).1, fun hab ↦ (TopEdgeLabeling.labelGraph_adj _ _).mpr
      (hproj hab)⟩, fun _ _ hab ↦ by_contra fun hne ↦ (hproj hne).1 hab⟩
  · have hproj : ∀ {a b : Fin k}, a ≠ b →
        ∃ hsnd : (φ a).2 ≠ (φ b).2, C₂.get (φ a).2 (φ b).2 hsnd = j := fun {a b} hab ↦ by
      obtain ⟨hne, hget⟩ := (TopEdgeLabeling.labelGraph_adj (φ a) (φ b)).mp (φ.toHom.map_adj hab)
      rw [EdgeLabeling.get_mk] at hget; dsimp only [colorFn] at hget
      by_cases hfst : (φ a).1 ≠ (φ b).1
      · rw [dite_eq_left_of_eq_true (eq_true hfst)] at hget; exact nomatch hget
      · rw [dite_eq_right_of_eq_false (eq_false hfst), Sum.inr.injEq] at hget
        exact ⟨fun hs ↦ hne (Prod.ext (not_ne_iff.mp hfst) hs), hget⟩
    exact (hC₂ j).false ⟨⟨fun a ↦ (φ a).2, fun hab ↦ (TopEdgeLabeling.labelGraph_adj _ _).mpr
      (hproj hab)⟩, fun _ _ hab ↦ by_contra fun hne ↦ (hproj hne).1 hab⟩

/-- **Abbott's product coloring inequality.** For `1 ≤ g₁`, `1 ≤ g₂`, and `1 ≤ k`,
`(symmetricMulticolorRamsey g₁ k - 1) * (symmetricMulticolorRamsey g₂ k - 1) + 1 ≤
  symmetricMulticolorRamsey (g₁ + g₂) k`. -/
theorem mul_pred_add_one_le_symmetricMulticolorRamsey_add {g₁ g₂ k : ℕ} (hg₁ : 1 ≤ g₁)
    (hg₂ : 1 ≤ g₂) (hk : 1 ≤ k) :
    (symmetricMulticolorRamsey g₁ k - 1) * (symmetricMulticolorRamsey g₂ k - 1) + 1 ≤
      symmetricMulticolorRamsey (g₁ + g₂) k := by
  have h1 : 1 ≤ symmetricMulticolorRamsey g₁ k :=
    (symmetricMulticolorRamsey_one_right hg₁).symm.le.trans
      (symmetricMulticolorRamsey_mono_right hk)
  have h2 : 1 ≤ symmetricMulticolorRamsey g₂ k :=
    (symmetricMulticolorRamsey_one_right hg₂).symm.le.trans
      (symmetricMulticolorRamsey_mono_right hk)
  exact Nat.succ_le_of_lt (mul_lt_symmetricMulticolorRamsey_add (by omega) (by omega))

private lemma two_pow_mul_div_two_lt_symmetricMulticolorRamsey_two_mul {m k : ℕ} (hm : 1 ≤ m)
    (hk : 3 ≤ k) : 2 ^ (m * (k / 2)) < symmetricMulticolorRamsey (2 * m) k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa [symmetricMulticolorRamsey_two_left] using two_pow_div_two_lt_cliqueRamsey hk
  | succ d ih =>
    have hbase : 2 ^ (k / 2) < symmetricMulticolorRamsey 2 k := by
      simpa [symmetricMulticolorRamsey_two_left] using two_pow_div_two_lt_cliqueRamsey hk
    have hstep := mul_lt_symmetricMulticolorRamsey_add (ih (by omega)) hbase
    have hexp : (1 + (d + 1)) * (k / 2) = (1 + d) * (k / 2) + k / 2 := by ring
    have hcol : 2 * (1 + (d + 1)) = 2 * (1 + d) + 2 := by ring
    rwa [hexp, pow_add, hcol]

/-- **Exponential multicolor Ramsey lower bound.** For every `g : ℕ` and `3 ≤ k`,
`2 ^ ((g / 2) * (k / 2)) < symmetricMulticolorRamsey g k`. -/
theorem two_pow_div_two_mul_lt_symmetricMulticolorRamsey {g k : ℕ} (hk : 3 ≤ k) :
    2 ^ ((g / 2) * (k / 2)) < symmetricMulticolorRamsey g k := by
  rcases g with _ | _ | g'
  · rw [symmetricMulticolorRamsey_def, multicolorCliqueRamsey_isEmpty, Nat.zero_div, zero_mul]
    decide
  · rw [symmetricMulticolorRamsey_one_left, show (0 + 1) / 2 = 0 from rfl, zero_mul, pow_zero]
    omega
  · have hm : 1 ≤ (g' + 2) / 2 := by omega
    have h2m : 1 ≤ 2 * ((g' + 2) / 2) := by omega
    exact (two_pow_mul_div_two_lt_symmetricMulticolorRamsey_two_mul hm hk).trans_le
      (symmetricMulticolorRamsey_mono_left h2m (Nat.mul_div_le (g' + 2) 2))

/-- **Real-exponent multicolor Ramsey lower bound.** For `2 ≤ g` and `3 ≤ k`,
`(2 : ℝ) ^ ((g : ℝ) * (k : ℝ) / 9) < (symmetricMulticolorRamsey g k : ℝ)`. -/
theorem two_rpow_mul_div_nine_lt_symmetricMulticolorRamsey {g k : ℕ} (hg : 2 ≤ g) (hk : 3 ≤ k) :
    (2 : ℝ) ^ ((g : ℝ) * (k : ℝ) / 9) < (symmetricMulticolorRamsey g k : ℝ) := by
  have hmul : g * k ≤ 9 * ((g / 2) * (k / 2)) := by
    calc g * k ≤ (3 * (g / 2)) * (3 * (k / 2)) := Nat.mul_le_mul (by omega) (by omega)
      _ = 9 * ((g / 2) * (k / 2)) := by ring
  have hexp : (g : ℝ) * (k : ℝ) / 9 ≤ (((g / 2) * (k / 2) : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 9), mul_comm _ (9 : ℝ)]
    exact_mod_cast hmul
  calc (2 : ℝ) ^ ((g : ℝ) * (k : ℝ) / 9)
      ≤ (2 : ℝ) ^ (((g / 2) * (k / 2) : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    _ = ((2 ^ ((g / 2) * (k / 2)) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ < (symmetricMulticolorRamsey g k : ℝ) := by
        exact_mod_cast two_pow_div_two_mul_lt_symmetricMulticolorRamsey hk

/-- Two-sided integer bounds for `symmetricMulticolorRamsey ((2 * n + 1) ^ 2) k` (`1 ≤ n`,
`3 ≤ k`). -/
theorem symmetricMulticolorRamsey_sq_odd_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    2 ^ (((2 * n + 1) ^ 2 / 2) * (k / 2)) < symmetricMulticolorRamsey ((2 * n + 1) ^ 2) k ∧
      symmetricMulticolorRamsey ((2 * n + 1) ^ 2) k ≤
        ((2 * n + 1) ^ 2) ^ ((2 * n + 1) ^ 2 * k) :=
  ⟨two_pow_div_two_mul_lt_symmetricMulticolorRamsey hk,
    symmetricMulticolorRamsey_le_pow (by nlinarith) (by omega)⟩

/-- Two-sided real-exponent bounds for `symmetricMulticolorRamsey ((2 * n + 1) ^ 2) k` (`1 ≤ n`,
`3 ≤ k`). -/
theorem symmetricMulticolorRamsey_sq_odd_rpow_bounds {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k) :
    (2 : ℝ) ^ ((((2 * n + 1) ^ 2 : ℕ) : ℝ) * (k : ℝ) / 9) <
        (symmetricMulticolorRamsey ((2 * n + 1) ^ 2) k : ℝ) ∧
      (symmetricMulticolorRamsey ((2 * n + 1) ^ 2) k : ℝ) ≤
        ((((2 * n + 1) ^ 2) ^ ((2 * n + 1) ^ 2 * k) : ℕ) : ℝ) := by
  have hg : 2 ≤ (2 * n + 1) ^ 2 := by nlinarith
  exact ⟨two_rpow_mul_div_nine_lt_symmetricMulticolorRamsey hg hk,
    by exact_mod_cast symmetricMulticolorRamsey_le_pow hg (by omega)⟩

end MulticolorBounds

end Papers.arxiv_2104_02358

end
