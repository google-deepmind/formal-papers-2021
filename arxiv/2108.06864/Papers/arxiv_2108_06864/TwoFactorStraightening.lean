module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew R. Linshaw, Bailin Song, "Standard
   monomials and invariant theory for arc spaces I: general linear group", arXiv:2108.06864,
   https://arxiv.org/abs/2108.06864, DOI: https://doi.org/10.1142/s021919972350013x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06864.DoubleTableaux
public import Papers.arxiv_2108_06864.LargestProperty
public import Papers.arxiv_2108_06864.ShuffleRelations

/-!
# Preceding-Word Spans and Two-Factor Straightening Relations

Preceding-monomial spans $\mathfrak{R}(\alpha)$, bihomogeneous projections, set-indexed
pair specializations of `relSumF`, and two-factor straightening into $\mathfrak{R}(J_1)$
(Lemma 7.1) in $\mathfrak{R}^{p,q}$ under standard Lean axioms:

1. **Preceding-word submodules $\mathfrak{R}(\alpha)$ and bihomogeneous projections**:
   `precedingMinorWordSpan`, its bidegree-$(D, W)$ refinement `bihomogPrecedingSpan`, projection
   compatibility with `bihomogProj`, and containment of $(D, W)$-projections of
   $\mathfrak{R}[\mathrm{sz}(J_a) + 1]$ in $\mathfrak{R}(J_a)$.
2. **Set-indexed pair specialization and two-factor straightening**:
   block subset helpers (`leftBlock`, `rightBlock`, `iaPrefix`, `ibPrefix`, `ibSuffix`),
   set-indexed specialization of `relSumF` along $(J_a, J_b)$ (`pairTerm`,
   `exists_coeff_specPairHom_relSumF`), replacement reverse-word comparison, and two-factor
   straightening `not_isStandardMinorWord_pair_mem_bihomogPrecedingSpan` and
   `not_isStandardMinorWord_pair_mem_precedingMinorWordSpan`.

## Main declarations

- `Papers.«arxiv-2108.06864».precedingMinorWordSpan`,
  `Papers.«arxiv-2108.06864».bihomogPrecedingSpan`,
  `Papers.«arxiv-2108.06864».mem_bihomogPrecedingSpan_iff_of_bihomog`,
  `Papers.«arxiv-2108.06864».exists_sum_of_mem_bihomogPrecedingSpan`
- `Papers.«arxiv-2108.06864».not_isStandardMinorWord_pair_mem_bihomogPrecedingSpan`,
  `Papers.«arxiv-2108.06864».not_isStandardMinorWord_pair_mem_precedingMinorWordSpan`

## Source correspondence

- Andrew R. Linshaw and Bailin Song, *Standard monomials and invariant theory for arc spaces I:
  general linear group*, `arXiv:2108.06864v4` (`main.tex`,
  Section 7 / `section:proof2.5`):
  - Definition of $\mathfrak{R}(\alpha)$ (`main.tex` line 1068): `precedingMinorWordSpan`,
    `bihomogPrecedingSpan`.
  - Lemma 7.1 (`lemma:case2`, `main.tex` lines 1070–1122):
    `not_isStandardMinorWord_pair_mem_precedingMinorWordSpan`,
    `not_isStandardMinorWord_pair_mem_bihomogPrecedingSpan`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2108_06864

open scoped Matrix Function

/-! ### 1. Preceding-word submodules $\mathfrak{R}(\alpha)$ and bihomogeneous projections -/

section PrecedingSpan

/-- Submodule $\mathfrak{R}^R(\alpha) \subseteq R[x^{(k)}_{ij}]$ spanned by evaluations of minor
words $\beta \in \mathcal{M}(\mathcal{J})$ strictly preceding $\alpha$ in lexicographic order. -/
noncomputable def precedingMinorWordSpan (R : Type*) [CommRing R] {p q : ℕ}
    (α : List (ArcMinorSeq p q)) : Submodule R (ArcMatPoly R p q) :=
  Submodule.span R (evalMinorWord R '' {β : List (ArcMinorSeq p q) | β < α})

/-- Definitional unfolding of `precedingMinorWordSpan`. -/
theorem precedingMinorWordSpan_def (R : Type*) [CommRing R] {p q : ℕ}
    (α : List (ArcMinorSeq p q)) :
    precedingMinorWordSpan R α =
      Submodule.span R (evalMinorWord R '' {β : List (ArcMinorSeq p q) | β < α}) := rfl

/-- Any minor word $\beta \prec \alpha$ evaluates inside `precedingMinorWordSpan R α`. -/
theorem evalMinorWord_mem_precedingMinorWordSpan (R : Type*) [CommRing R] {p q : ℕ}
    {β α : List (ArcMinorSeq p q)} (h : β < α) :
    evalMinorWord R β ∈ precedingMinorWordSpan R α :=
  Submodule.subset_span ⟨β, h, rfl⟩

/-- Monotonicity of `precedingMinorWordSpan` in the bound word $\alpha$. -/
theorem precedingMinorWordSpan_mono (R : Type*) [CommRing R] {p q : ℕ}
    {α₁ α₂ : List (ArcMinorSeq p q)} (h : α₁ ≤ α₂) :
    precedingMinorWordSpan R α₁ ≤ precedingMinorWordSpan R α₂ :=
  Submodule.span_mono <| Set.image_mono fun _ hβ ↦ lt_of_lt_of_le hβ h

/-- Coefficient ring-homomorphism transport of `precedingMinorWordSpan`. -/
theorem map_mem_precedingMinorWordSpan {R S : Type*} [CommRing R] [CommRing S] {p q : ℕ}
    (φ : R →+* S) {α : List (ArcMinorSeq p q)} {f : ArcMatPoly R p q}
    (hf : f ∈ precedingMinorWordSpan R α) :
    MvPolynomial.map φ f ∈ precedingMinorWordSpan S α := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨β, hβ, rfl⟩
    rw [map_evalMinorWord]
    exact evalMinorWord_mem_precedingMinorWordSpan S hβ
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
    rw [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.map_C,
      ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def]
    exact Submodule.smul_mem _ (φ c) ihx

/-- Bihomogeneous refinement of `precedingMinorWordSpan R α` spanned by minor words $\beta \prec
\alpha$ of total size $D$ and total weight $W$. -/
noncomputable def bihomogPrecedingSpan (R : Type*) [CommRing R] {p q : ℕ}
    (D W : ℕ) (α : List (ArcMinorSeq p q)) : Submodule R (ArcMatPoly R p q) :=
  Submodule.span R (evalMinorWord R '' {β : List (ArcMinorSeq p q) |
    β < α ∧ (β.map ArcMinorSeq.sz).sum = D ∧ (β.map ArcMinorSeq.wt).sum = W})

/-- Definitional unfolding of `bihomogPrecedingSpan`. -/
theorem bihomogPrecedingSpan_def (R : Type*) [CommRing R] {p q : ℕ}
    (D W : ℕ) (α : List (ArcMinorSeq p q)) :
    bihomogPrecedingSpan R D W α =
      Submodule.span R (evalMinorWord R '' {β : List (ArcMinorSeq p q) |
        β < α ∧ (β.map ArcMinorSeq.sz).sum = D ∧ (β.map ArcMinorSeq.wt).sum = W}) := rfl

/-- Inclusion `bihomogPrecedingSpan R D W α ≤ precedingMinorWordSpan R α`. -/
theorem bihomogPrecedingSpan_le_precedingMinorWordSpan (R : Type*) [CommRing R] {p q : ℕ}
    (D W : ℕ) (α : List (ArcMinorSeq p q)) :
    bihomogPrecedingSpan R D W α ≤ precedingMinorWordSpan R α :=
  Submodule.span_mono <| Set.image_mono fun _ h ↦ h.1

/-- Applying `bihomogProj R D W` projects `precedingMinorWordSpan R α` into
`bihomogPrecedingSpan R D W α`. -/
theorem bihomogProj_mem_bihomogPrecedingSpan (R : Type*) [CommRing R] {p q : ℕ}
    (D W : ℕ) {α : List (ArcMinorSeq p q)} {f : ArcMatPoly R p q}
    (hf : f ∈ precedingMinorWordSpan R α) :
    bihomogProj R D W f ∈ bihomogPrecedingSpan R D W α := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨β, hβ, rfl⟩
    by_cases hdw : (β.map ArcMinorSeq.sz).sum = D ∧ (β.map ArcMinorSeq.wt).sum = W
    · rw [evalMinorWord_def, bihomogProj_prod_eval_eq_self R hdw.1 hdw.2, ← evalMinorWord_def]
      exact Submodule.subset_span ⟨β, ⟨hβ, hdw.1, hdw.2⟩, rfl⟩
    · rw [evalMinorWord_def, bihomogProj_prod_eval_eq_zero_of_ne R (not_and_or.mp hdw)]
      exact Submodule.zero_mem _
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx

/-- A minor-word evaluation of bidegree $(D, W)$ lies in `precedingMinorWordSpan R α` iff it lies
in `bihomogPrecedingSpan R D W α`. -/
theorem mem_bihomogPrecedingSpan_iff_of_bihomog (R : Type*) [CommRing R] {p q D W : ℕ}
    {js α : List (ArcMinorSeq p q)} (hD : (js.map ArcMinorSeq.sz).sum = D)
    (hW : (js.map ArcMinorSeq.wt).sum = W) :
    evalMinorWord R js ∈ bihomogPrecedingSpan R D W α ↔
      evalMinorWord R js ∈ precedingMinorWordSpan R α :=
  ⟨fun h ↦ bihomogPrecedingSpan_le_precedingMinorWordSpan R D W α h, fun h ↦ by
    have hproj := bihomogProj_mem_bihomogPrecedingSpan R D W h
    rwa [evalMinorWord_def, bihomogProj_prod_eval_eq_self R hD hW, ← evalMinorWord_def] at hproj⟩

/-- Explicit finite linear combination extraction from `bihomogPrecedingSpan`. -/
theorem exists_sum_of_mem_bihomogPrecedingSpan (R : Type*) [CommRing R] {p q D W : ℕ}
    {α : List (ArcMinorSeq p q)} {f : ArcMatPoly R p q}
    (hf : f ∈ bihomogPrecedingSpan R D W α) :
    ∃ (s : Finset (List (ArcMinorSeq p q))) (c : List (ArcMinorSeq p q) → R),
      (∀ β ∈ s, β < α ∧ (β.map ArcMinorSeq.sz).sum = D ∧ (β.map ArcMinorSeq.wt).sum = W) ∧
      f = ∑ β ∈ s, c β • evalMinorWord R β := by
  classical
  rw [bihomogPrecedingSpan_def, Submodule.mem_span_image_iff_exists_fun] at hf
  rcases hf with ⟨s, hs, c, hc⟩
  refine ⟨s, fun β ↦ if hβ : β ∈ s then c ⟨β, hβ⟩ else 0, fun β hβ ↦ hs hβ, ?_⟩
  rw [← hc, ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun ⟨β, hβ⟩ _ ↦ by simp [hβ]

/-- Projecting any element of $\mathfrak{R}[\mathrm{sz}(J_a) + 1]$ to bidegree $(D, W)$ lands in
`bihomogPrecedingSpan R D W [J_a]`. -/
theorem bihomogProj_mem_bihomogPrecedingSpan_of_mem_arcMinorIdeal (R : Type*) [CommRing R]
    {p q : ℕ} (J_a : ArcMinorSeq p q) (D W : ℕ) {f : ArcMatPoly R p q}
    (hf : f ∈ arcMinorIdeal R p q (J_a.sz + 1)) :
    bihomogProj R D W f ∈ bihomogPrecedingSpan R D W [J_a] := by
  refine Submodule.span_mono ?_
    (bihomogProj_mem_span_arcMinorIdeal R (Nat.le_add_left 1 J_a.sz) D W hf)
  rintro _ ⟨w, ⟨hD, hW, hw, hsz⟩, rfl⟩
  have hlt : w.head hw < J_a := (ArcMinorSeq.lt_iff _ _).mpr (Or.inl (by omega))
  rcases w with _ | ⟨J₀, ws⟩
  · exact absurd rfl hw
  · exact ⟨J₀ :: ws, ⟨List.Lex.rel (by simpa using hlt), hD, hW⟩, rfl⟩

end PrecedingSpan

/-! ### 2. Set-indexed pair specialization and replacement word bounds -/

section SetPairSpecialization

/-- Embedding `Fin h_a ↪ Fin (h_a + h_b)` into the left block. -/
def castAddEmb (h_a h_b : ℕ) : Fin h_a ↪ Fin (h_a + h_b) :=
  ⟨Fin.castAdd h_b, Fin.castAdd_injective h_a h_b⟩

/-- Embedding `Fin h_b ↪ Fin (h_a + h_b)` into the right block. -/
def natAddEmb (h_a h_b : ℕ) : Fin h_b ↪ Fin (h_a + h_b) :=
  ⟨Fin.natAdd h_a, Fin.natAdd_injective h_b h_a⟩

/-- Left block `{0, ..., h_a - 1} ⊆ Fin (h_a + h_b)`. -/
def leftBlock (h_a h_b : ℕ) : Finset (Fin (h_a + h_b)) :=
  Finset.univ.map (castAddEmb h_a h_b)

/-- Right block `{h_a, ..., h_a + h_b - 1} ⊆ Fin (h_a + h_b)`. -/
def rightBlock (h_a h_b : ℕ) : Finset (Fin (h_a + h_b)) :=
  Finset.univ.map (natAddEmb h_a h_b)

/-- Prefix `{0, ..., c - 1}` inside the left block `leftBlock h_a h_b`. -/
def iaPrefix (h_a h_b c : ℕ) : Finset (Fin (h_a + h_b)) :=
  (Finset.univ.filter fun r : Fin h_a ↦ r.1 < c).map (castAddEmb h_a h_b)

/-- Prefix `{h_a, ..., h_a + c - 1}` inside the right block `rightBlock h_a h_b`. -/
def ibPrefix (h_a h_b c : ℕ) : Finset (Fin (h_a + h_b)) :=
  (Finset.univ.filter fun b : Fin h_b ↦ b.1 < c).map (natAddEmb h_a h_b)

/-- Suffix `{h_a + c, ..., h_a + h_b - 1}` inside the right block `rightBlock h_a h_b`. -/
def ibSuffix (h_a h_b c : ℕ) : Finset (Fin (h_a + h_b)) :=
  (Finset.univ.filter fun b : Fin h_b ↦ c ≤ b.1).map (natAddEmb h_a h_b)

/-- Membership characterization for `leftBlock h_a h_b`. -/
theorem mem_leftBlock {h_a h_b : ℕ} {x : Fin (h_a + h_b)} :
    x ∈ leftBlock h_a h_b ↔ (x : ℕ) < h_a := by
  simp only [leftBlock, Finset.mem_map, Finset.mem_univ, true_and, castAddEmb,
    Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castAdd]
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ r.2, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- Membership characterization for `rightBlock h_a h_b`. -/
theorem mem_rightBlock {h_a h_b : ℕ} {x : Fin (h_a + h_b)} :
    x ∈ rightBlock h_a h_b ↔ h_a ≤ (x : ℕ) := by
  simp only [rightBlock, Finset.mem_map, Finset.mem_univ, true_and, natAddEmb,
    Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_natAdd]
  exact ⟨fun ⟨b, hb⟩ ↦ by omega, fun hx ↦ ⟨⟨(x : ℕ) - h_a, by omega⟩, by dsimp; omega⟩⟩

/-- Complement of `leftBlock` is `rightBlock`. -/
theorem leftBlock_compl (h_a h_b : ℕ) : (leftBlock h_a h_b)ᶜ = rightBlock h_a h_b := by
  ext x; rw [Finset.mem_compl, mem_leftBlock, mem_rightBlock]; omega

/-- Complement of `rightBlock` is `leftBlock`. -/
theorem rightBlock_compl (h_a h_b : ℕ) : (rightBlock h_a h_b)ᶜ = leftBlock h_a h_b := by
  rw [← leftBlock_compl, compl_compl]

/-- Cardinality of `leftBlock h_a h_b`. -/
theorem card_leftBlock (h_a h_b : ℕ) : (leftBlock h_a h_b).card = h_a := by
  simp [leftBlock]

/-- Cardinality of `rightBlock h_a h_b`. -/
theorem card_rightBlock (h_a h_b : ℕ) : (rightBlock h_a h_b).card = h_b := by
  simp [rightBlock]

/-- Cardinality of `{r : Fin h | r.1 < c}` when `c ≤ h`. -/
theorem card_fin_lt_eq {h c : ℕ} (hc : c ≤ h) :
    (Finset.univ.filter fun r : Fin h ↦ r.1 < c).card = c :=
  (Finset.card_bij (fun r _ ↦ r.1)
    (fun _ hr ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr).2)
    (fun _ _ _ _ hab ↦ Fin.ext hab)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.mp hk).trans_le hc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
    (Finset.card_range c)

/-- Cardinality of `iaPrefix h_a h_b c` when `c ≤ h_a`. -/
theorem card_iaPrefix {h_a h_b c : ℕ} (hc : c ≤ h_a) : (iaPrefix h_a h_b c).card = c := by
  rw [iaPrefix, Finset.card_map, card_fin_lt_eq hc]

/-- Cardinality of `ibPrefix h_a h_b c` when `c ≤ h_b`. -/
theorem card_ibPrefix {h_a h_b c : ℕ} (hc : c ≤ h_b) : (ibPrefix h_a h_b c).card = c := by
  rw [ibPrefix, Finset.card_map, card_fin_lt_eq hc]

/-- Cardinality of `ibSuffix h_a h_b c` when `c ≤ h_b`. -/
theorem card_ibSuffix {h_a h_b c : ℕ} (hc : c ≤ h_b) :
    (ibSuffix h_a h_b c).card = h_b - c := by
  rw [ibSuffix, Finset.card_map]
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin h_b))) (p := fun b : Fin h_b ↦ b.1 < c)
  rw [card_fin_lt_eq hc, Finset.card_fin] at hpart
  have heq : (Finset.univ.filter fun b : Fin h_b ↦ c ≤ b.1) =
      Finset.univ.filter fun b : Fin h_b ↦ ¬ b.1 < c := by ext b; simp
  rw [heq]; omega

/-- Inclusion `iaPrefix h_a h_b c ⊆ leftBlock h_a h_b`. -/
theorem iaPrefix_subset_leftBlock (h_a h_b c : ℕ) :
    iaPrefix h_a h_b c ⊆ leftBlock h_a h_b :=
  Finset.map_subset_map.mpr (Finset.subset_univ _)

/-- Inclusion `ibSuffix h_a h_b c ⊆ rightBlock h_a h_b`. -/
theorem ibSuffix_subset_rightBlock (h_a h_b c : ℕ) :
    ibSuffix h_a h_b c ⊆ rightBlock h_a h_b :=
  Finset.map_subset_map.mpr (Finset.subset_univ _)

/-- Complement of `ibSuffix h_a h_b c` decomposes as `leftBlock h_a h_b ∪ ibPrefix h_a h_b c`. -/
theorem ibSuffix_compl_eq (h_a h_b c : ℕ) :
    (ibSuffix h_a h_b c)ᶜ = leftBlock h_a h_b ∪ ibPrefix h_a h_b c := by
  ext x
  by_cases hx : (x : ℕ) < h_a
  · have hxS : x ∉ ibSuffix h_a h_b c := fun h ↦
      not_le_of_gt hx (mem_rightBlock.mp (ibSuffix_subset_rightBlock h_a h_b c h))
    simp [mem_leftBlock.mpr hx, hxS]
  · let b : Fin h_b := ⟨(x : ℕ) - h_a, by omega⟩
    have hxb : x = Fin.natAdd h_a b := Fin.ext (by dsimp [b]; omega)
    rw [hxb]
    have hxL : Fin.natAdd h_a b ∉ leftBlock h_a h_b := fun h ↦ by
      have hlt := mem_leftBlock.mp h; simp only [Fin.val_natAdd] at hlt; omega
    simp only [Finset.mem_compl, Finset.mem_union, ibSuffix, ibPrefix, Finset.mem_map,
      Finset.mem_filter, Finset.mem_univ, true_and, natAddEmb, Function.Embedding.coeFn_mk]
    constructor
    · intro hnot; right; refine ⟨b, ?_, rfl⟩
      by_contra hge; exact hnot ⟨b, Nat.le_of_not_lt hge, rfl⟩
    · rintro (hL | ⟨b', hb', hbb⟩)
      · exact absurd hL hxL
      · rintro ⟨b'', hb'', hbb''⟩
        have := Fin.natAdd_injective h_b h_a (hbb.trans hbb''.symm); subst this; omega

/-- Disjointness of `leftBlock` and `rightBlock`. -/
theorem disjoint_leftBlock_rightBlock (h_a h_b : ℕ) :
    Disjoint (leftBlock h_a h_b) (rightBlock h_a h_b) :=
  Finset.disjoint_left.mpr fun _ hxL hxR ↦
    not_le_of_gt (mem_leftBlock.mp hxL) (mem_rightBlock.mp hxR)

/-- Specialization algebra homomorphism sending $x^{(k)}_{ij}$ on $(h_a + h_b) \times (h_a + h_b)$
to $x^{(k)}_{(u_a \mathbin{\Vert} u_b)(i), (v_a \mathbin{\Vert} v_b)(j)}$. -/
noncomputable def specPairHom {p q : ℕ} (J_a J_b : ArcMinorSeq p q) :
    ArcMatPoly ℤ (J_a.sz + J_b.sz) (J_a.sz + J_b.sz) →ₐ[ℤ] ArcMatPoly ℤ p q :=
  arcLiftAlgHom (arcBPartial ℤ p q) fun i j ↦
    arcX (Fin.append J_a.u J_b.u i) (Fin.append J_a.v J_b.v j) 0

private lemma specPairHom_evalSignedMinor {p q r : ℕ} (J_a J_b : ArcMinorSeq p q)
    (k : ℕ) (w₁ w₂ : Fin r → Fin (J_a.sz + J_b.sz)) :
    specPairHom J_a J_b (evalSignedMinor ℤ k w₁ w₂) =
      evalSignedMinor ℤ k (Fin.append J_a.u J_b.u ∘ w₁) (Fin.append J_a.v J_b.v ∘ w₂) := by
  rw [evalSignedMinor_def, evalSignedMinor_def, specPairHom,
    arcLiftAlgHom_arcBPartial (isIterative_arcBPartial ℤ p q), minorPoly_def, minorPoly_def]
  congr 1; change (specPairHom J_a J_b).toRingHom _ = _
  rw [RingHom.map_det]; congr 1; ext a b; simp [specPairHom]

private lemma specPairHom_mem_arcMinorIdeal {p q r : ℕ} (J_a J_b : ArcMinorSeq p q)
    {f : ArcMatPoly ℤ (J_a.sz + J_b.sz) (J_a.sz + J_b.sz)}
    (hf : f ∈ arcMinorIdeal ℤ (J_a.sz + J_b.sz) (J_a.sz + J_b.sz) r) :
    specPairHom J_a J_b f ∈ arcMinorIdeal ℤ p q r := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨⟨w₁, w₂, n⟩, rfl⟩; dsimp only
    rw [← evalSignedMinor_def, specPairHom_evalSignedMinor, evalSignedMinor_def]
    exact Ideal.subset_span ⟨(Fin.append J_a.u J_b.u ∘ w₁, Fin.append J_a.v J_b.v ∘ w₂, n), rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ihx

/-- Set-indexed pair specialization term along $(J_a, J_b)$ in weight split
$(\mathrm{wt}(J_a) + \mathrm{wt}(J_b) - k, k)$. -/
noncomputable def pairTerm {p q : ℕ} (J_a J_b : ArcMinorSeq p q) (k : ℕ)
    (N J : Finset (Fin (J_a.sz + J_b.sz))) : ArcMatPoly ℤ p q :=
  specPairHom J_a J_b (laplaceSign N J •
    (arcBPartial ℤ (J_a.sz + J_b.sz) (J_a.sz + J_b.sz) (J_a.wt + J_b.wt - k)
        (setMinorPoly ℤ (J_a.sz + J_b.sz) N J) *
      arcBPartial ℤ (J_a.sz + J_b.sz) (J_a.sz + J_b.sz) k
        (setMinorPoly ℤ (J_a.sz + J_b.sz) Nᶜ Jᶜ)))

/-- Pair specialization at `leftBlock` in weight split `J_b.wt` equals `J_a.eval ℤ * J_b.eval ℤ`. -/
theorem pairTerm_leftBlock_self {p q : ℕ} (J_a J_b : ArcMinorSeq p q) :
    pairTerm J_a J_b J_b.wt (leftBlock J_a.sz J_b.sz) (leftBlock J_a.sz J_b.sz) =
      J_a.eval ℤ * J_b.eval ℤ := by
  have hIa := card_leftBlock J_a.sz J_b.sz
  have hIb := card_rightBlock J_a.sz J_b.sz
  have hIc : (leftBlock J_a.sz J_b.sz)ᶜ.card = J_b.sz := by rw [leftBlock_compl, hIb]
  have hls : laplaceSign (leftBlock J_a.sz J_b.sz) (leftBlock J_a.sz J_b.sz) = 1 := by
    rw [← sign_finSumEquivOfFinset_symm_trans hIa hIc hIa hIc rfl,
      Equiv.symm_trans_self, Equiv.Perm.sign_refl]
  have hL : ⇑((leftBlock J_a.sz J_b.sz).orderEmbOfFin hIa) = Fin.castAdd J_b.sz :=
    (Finset.orderEmbOfFin_unique hIa (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      fun _ _ h ↦ h).symm
  have hR : ⇑((rightBlock J_a.sz J_b.sz).orderEmbOfFin hIb) = Fin.natAdd J_a.sz :=
    (Finset.orderEmbOfFin_unique hIb (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩)
      fun _ _ h ↦ Nat.add_lt_add_left h J_a.sz).symm
  rw [pairTerm, hls, one_smul, Nat.add_sub_cancel_right, leftBlock_compl,
    setMinorPoly_eq_minorPoly hIa hIa, setMinorPoly_eq_minorPoly hIb hIb,
    map_mul, ← evalSignedMinor_def, ← evalSignedMinor_def,
    specPairHom_evalSignedMinor, specPairHom_evalSignedMinor, hL, hR]
  have hu_a : Fin.append (J_a.u : Fin J_a.sz → Fin p) J_b.u ∘ Fin.castAdd J_b.sz = J_a.u := by
    funext i; simp
  have hv_a : Fin.append (J_a.v : Fin J_a.sz → Fin q) J_b.v ∘ Fin.castAdd J_b.sz = J_a.v := by
    funext i; simp
  have hu_b : Fin.append (J_a.u : Fin J_a.sz → Fin p) J_b.u ∘ Fin.natAdd J_a.sz = J_b.u := by
    funext i; simp
  have hv_b : Fin.append (J_a.v : Fin J_a.sz → Fin q) J_b.v ∘ Fin.natAdd J_a.sz = J_b.v := by
    funext i; simp
  rw [hu_a, hv_a, hu_b, hv_b, J_a.evalSignedMinor_eq_eval ℤ, J_b.evalSignedMinor_eq_eval ℤ]

/-- Each `pairTerm` is zero or a signed product of evaluations of two sorted `ArcMinorSeq`s. -/
theorem pairTerm_eq_zero_or_unit_smul_eval {p q : ℕ} (J_a J_b : ArcMinorSeq p q)
    (k : ℕ) {N J : Finset (Fin (J_a.sz + J_b.sz))}
    (hN : N.card = J_a.sz) (hJ : J.card = J_a.sz) :
    have hNc : Nᶜ.card = J_b.sz := by
      have hc := Finset.card_add_card_compl N; rw [Fintype.card_fin, hN] at hc; omega
    have hJc : Jᶜ.card = J_b.sz := by
      have hc := Finset.card_add_card_compl J; rw [Fintype.card_fin, hJ] at hc; omega
    pairTerm J_a J_b k N J = 0 ∨
      ∃ (hu_up : Function.Injective (Fin.append J_a.u J_b.u ∘ N.orderEmbOfFin hN))
        (hv_up : Function.Injective (Fin.append J_a.v J_b.v ∘ J.orderEmbOfFin hJ))
        (hu_lo : Function.Injective (Fin.append J_a.u J_b.u ∘ Nᶜ.orderEmbOfFin hNc))
        (hv_lo : Function.Injective (Fin.append J_a.v J_b.v ∘ Jᶜ.orderEmbOfFin hJc))
        (ε : ℤˣ),
        pairTerm J_a J_b k N J =
          ε • ((ArcMinorSeq.mk J_a.sz J_a.sz_pos (J_a.wt + J_b.wt - k)
                (sortFinEmbedding ⟨_, hu_up⟩) (sortFinEmbedding ⟨_, hv_up⟩)).eval ℤ *
              (ArcMinorSeq.mk J_b.sz J_b.sz_pos k
                (sortFinEmbedding ⟨_, hu_lo⟩) (sortFinEmbedding ⟨_, hv_lo⟩)).eval ℤ) := by
  intro hNc hJc
  have hterm : pairTerm J_a J_b k N J = laplaceSign N J •
      (evalSignedMinor ℤ (J_a.wt + J_b.wt - k)
          (Fin.append J_a.u J_b.u ∘ N.orderEmbOfFin hN)
          (Fin.append J_a.v J_b.v ∘ J.orderEmbOfFin hJ) *
        evalSignedMinor ℤ k
          (Fin.append J_a.u J_b.u ∘ Nᶜ.orderEmbOfFin hNc)
          (Fin.append J_a.v J_b.v ∘ Jᶜ.orderEmbOfFin hJc)) := by
    rw [pairTerm, Units.smul_def, map_zsmul, ← Units.smul_def, map_mul,
      setMinorPoly_eq_minorPoly hN hJ, setMinorPoly_eq_minorPoly hNc hJc,
      ← evalSignedMinor_def, ← evalSignedMinor_def,
      specPairHom_evalSignedMinor, specPairHom_evalSignedMinor]
  rcases evalSignedMinor_eq_zero_or_sign_smul_eval ℤ J_a.sz_pos (J_a.wt + J_b.wt - k)
      (Fin.append J_a.u J_b.u ∘ N.orderEmbOfFin hN)
      (Fin.append J_a.v J_b.v ∘ J.orderEmbOfFin hJ) with ⟨_, h0⟩ | ⟨hu_up, hv_up, h1⟩
  · left; rw [hterm, h0, zero_mul, smul_zero]
  · rcases evalSignedMinor_eq_zero_or_sign_smul_eval ℤ J_b.sz_pos k
        (Fin.append J_a.u J_b.u ∘ Nᶜ.orderEmbOfFin hNc)
        (Fin.append J_a.v J_b.v ∘ Jᶜ.orderEmbOfFin hJc) with ⟨_, h0⟩ | ⟨hu_lo, hv_lo, h2⟩
    · left; rw [hterm, h0, mul_zero, smul_zero]
    · right
      refine ⟨hu_up, hv_up, hu_lo, hv_lo,
        laplaceSign N J *
          ((Equiv.Perm.sign (sortPerm ⟨_, hu_up⟩) * Equiv.Perm.sign (sortPerm ⟨_, hv_up⟩)) *
           (Equiv.Perm.sign (sortPerm ⟨_, hu_lo⟩) * Equiv.Perm.sign (sortPerm ⟨_, hv_lo⟩))),
        ?_⟩
      rw [hterm, h1, h2, smul_mul_smul_comm, smul_smul]

/-- Existence of integer coefficients annihilating prescribed weight window via `relSumF`
specialization into `bihomogPrecedingSpan ℤ (J_a.sz + J_b.sz) (J_a.wt + J_b.wt) [J_a]`. -/
theorem exists_coeff_specPairHom_relSumF {p q : ℕ} (J_a J_b : ArcMinorSeq p q)
    {L₀ L₁ K₀ K₁ : Finset (Fin (J_a.sz + J_b.sz))}
    (hL : Disjoint L₀ L₁) (hK : Disjoint K₀ K₁)
    {k₀ l₀ : ℕ} (hl₀ : l₀ + L₀.card + L₁.card + K₀.card + K₁.card + 1 ≤ 2 * J_b.sz)
    (hk₀ : k₀ + l₀ ≤ J_a.wt + J_b.wt) (a₀ : ℕ → ℤ) :
    ∃ a : ℕ → ℤ, (∀ k : ℕ, k₀ ≤ k → k ≤ k₀ + l₀ → a k = a₀ k) ∧
      ∑ k ∈ Finset.range (J_a.wt + J_b.wt + 1),
        a k • ∑ N ∈ (L₁ᶜ.powersetCard J_a.sz).filter (L₀ ⊆ ·),
          ∑ J ∈ (K₁ᶜ.powersetCard J_a.sz).filter (K₀ ⊆ ·), pairTerm J_a J_b k N J ∈
        bihomogPrecedingSpan ℤ (J_a.sz + J_b.sz) (J_a.wt + J_b.wt) [J_a] := by
  let m := J_a.wt + J_b.wt
  have hl₀' : l₀ + L₀.card + L₁.card + K₀.card + K₁.card + 1 ≤
      2 * ((J_a.sz + J_b.sz) - J_a.sz) := by rw [Nat.add_sub_cancel_left]; exact hl₀
  obtain ⟨a', ha'_init, ha'_mem⟩ := exists_coeff_sum_relSumF_mem_arcMinorIdeal (R := ℤ)
    hL hK hl₀' (by omega : (m - (k₀ + l₀)) + l₀ ≤ m) (fun k' ↦ a₀ (m - k'))
  let a : ℕ → ℤ := fun k ↦ if k ≤ m then a' (m - k) else a₀ k
  refine ⟨a, fun k hk₁ hk₂ ↦ ?_, ?_⟩
  · dsimp only [a]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k ≤ m) h,
      ha'_init (m - k) (by omega) (by omega), show m - (m - k) = k by omega]
  · have hrefl : (∑ k' ∈ Finset.range (m + 1),
        a' k' • relSumF ℤ (J_a.sz + J_b.sz) L₀ L₁ K₀ K₁ J_a.sz m k') =
        ∑ k ∈ Finset.range (m + 1),
          a k • relSumF ℤ (J_a.sz + J_b.sz) L₀ L₁ K₀ K₁ J_a.sz m (m - k) := by
      rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [a]; rw [Nat.add_sub_cancel, ite_eq_left_iff.mpr fun h ↦ absurd hkm h]
    rw [hrefl] at ha'_mem
    have himg := specPairHom_mem_arcMinorIdeal J_a J_b ha'_mem
    rw [map_sum] at himg
    have hproj := bihomogProj_mem_bihomogPrecedingSpan_of_mem_arcMinorIdeal ℤ J_a
      (J_a.sz + J_b.sz) m himg
    have hfix : bihomogProj ℤ (J_a.sz + J_b.sz) m
        (∑ x ∈ Finset.range (m + 1), specPairHom J_a J_b
          (a x • relSumF ℤ (J_a.sz + J_b.sz) L₀ L₁ K₀ K₁ J_a.sz m (m - x))) =
        ∑ k ∈ Finset.range (m + 1), a k •
          ∑ N ∈ (L₁ᶜ.powersetCard J_a.sz).filter (L₀ ⊆ ·),
            ∑ J ∈ (K₁ᶜ.powersetCard J_a.sz).filter (K₀ ⊆ ·), pairTerm J_a J_b k N J := by
      rw [map_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_zsmul, map_zsmul, relSumF_def, show m - (m - k) = k by omega, map_sum, map_sum]
      congr 1; refine Finset.sum_congr rfl fun N hN ↦ ?_; rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hN_c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hN).1).2
      have hJ_c := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
      have hterm_eq : specPairHom J_a J_b (laplaceSign N J •
          (arcBPartial ℤ (J_a.sz + J_b.sz) (J_a.sz + J_b.sz) (m - k)
              (setMinorPoly ℤ (J_a.sz + J_b.sz) N J) *
            arcBPartial ℤ (J_a.sz + J_b.sz) (J_a.sz + J_b.sz) k
              (setMinorPoly ℤ (J_a.sz + J_b.sz) Nᶜ Jᶜ))) =
          pairTerm J_a J_b k N J := rfl
      rw [hterm_eq]
      rcases pairTerm_eq_zero_or_unit_smul_eval J_a J_b k hN_c hJ_c with h0 | ⟨_, _, _, _, ε, heq⟩
      · rw [h0, map_zero]
      · rw [heq, Units.smul_def, map_zsmul, ← Units.smul_def]; congr 1
        simpa [mul_one] using bihomogProj_prod_eval_eq_self ℤ
          (js := [⟨J_a.sz, J_a.sz_pos, J_a.wt + J_b.wt - k, _, _⟩, ⟨J_b.sz, J_b.sz_pos, k, _, _⟩])
          (by simp) (by simp; omega)
    rwa [hfix] at hproj

/-- Evaluation of a two-factor minor word `[A, B]` equals `A.eval R * B.eval R`. -/
theorem evalMinorWord_pair (R : Type*) [CommRing R] {p q : ℕ}
    (A B : ArcMinorSeq p q) : evalMinorWord R [A, B] = A.eval R * B.eval R := by
  rw [evalMinorWord_cons, evalMinorWord_cons, evalMinorWord_nil, mul_one]

/-- Membership of `K_up.eval ℤ * K_lo.eval ℤ` in `bihomogPrecedingSpan ℤ D W [J_a]` when
`K_up < J_a`. -/
theorem mul_eval_mem_bihomogPrecedingSpan_left {p q : ℕ} {J_a K_up K_lo : ArcMinorSeq p q}
    {D W : ℕ} (hD : K_up.sz + K_lo.sz = D) (hW : K_up.wt + K_lo.wt = W) (hlt : K_up < J_a) :
    K_up.eval ℤ * K_lo.eval ℤ ∈ bihomogPrecedingSpan ℤ D W [J_a] := by
  rw [← evalMinorWord_pair]; exact Submodule.subset_span ⟨[K_up, K_lo],
    ⟨List.Lex.rel hlt, by simpa using hD, by simpa using hW⟩, rfl⟩

/-- Membership of `K_up.eval ℤ * K_lo.eval ℤ` in `bihomogPrecedingSpan ℤ D W [J_a]` when
`K_lo < J_a`. -/
theorem mul_eval_mem_bihomogPrecedingSpan_right {p q : ℕ} {J_a K_up K_lo : ArcMinorSeq p q}
    {D W : ℕ} (hD : K_up.sz + K_lo.sz = D) (hW : K_up.wt + K_lo.wt = W) (hlt : K_lo < J_a) :
    K_up.eval ℤ * K_lo.eval ℤ ∈ bihomogPrecedingSpan ℤ D W [J_a] := by
  rw [mul_comm]; exact mul_eval_mem_bihomogPrecedingSpan_left (by omega) (by omega) hlt

/-! ### 3. Replacement reverse-word comparison and two-factor straightening (Lemma 7.1) -/

private lemma list_lex_lt_of_first_diff_s {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α} (i : ℕ) (hi₁ : i < l₁.length) (hi₂ : i < l₂.length),
      (∀ j (hj : j < i), l₁[j]'(lt_trans hj hi₁) = l₂[j]'(lt_trans hj hi₂)) →
      l₁[i]'hi₁ < l₂[i]'hi₂ → l₁ < l₂
  | _ :: _, _ :: _, 0, _, _, _, hlt => List.Lex.rel hlt
  | _ :: _, _ :: _, i + 1, hi₁, hi₂, hpref, hlt => by
    obtain rfl := hpref 0 (Nat.succ_pos _)
    exact List.Lex.cons (list_lex_lt_of_first_diff_s i (Nat.lt_of_succ_lt_succ hi₁)
      (Nat.lt_of_succ_lt_succ hi₂) (fun j hj ↦ hpref (j + 1) (Nat.succ_lt_succ hj)) hlt)

private lemma list_ofFn_reverse_lt_of_suffix {h d : ℕ} {f g : Fin h ↪o Fin d} {m : Fin h}
    (hsuf : ∀ r : Fin h, m.1 < r.1 → f r = g r) (hlt : f m < g m) :
    (List.ofFn fun i : Fin h ↦ (f i : ℕ)).reverse <
      (List.ofFn fun i : Fin h ↦ (g i : ℕ)).reverse := by
  refine list_lex_lt_of_first_diff_s (h - 1 - m.1) (by simp; omega) (by simp; omega)
    (fun j hj ↦ ?_) ?_
  · simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    exact congr_arg Fin.val (hsuf ⟨h - 1 - j, by omega⟩ (by dsimp; omega))
  · simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    rw [show (⟨h - 1 - (h - 1 - m.1), by omega⟩ : Fin h) = m from Fin.ext (by dsimp; omega)]
    exact hlt

private lemma list_append_lex_lt_left {α : Type*} [LinearOrder α] (b d : List α) :
    ∀ {x y : List α}, x < y → x.length = y.length → x ++ b < y ++ d
  | [], _, h, hlen => by cases h; simp at hlen
  | _ :: _, _ :: _, List.Lex.rel hxy, _ => List.Lex.rel hxy
  | _ :: _, _ :: _, List.Lex.cons hxs, hlen =>
    List.Lex.cons (list_append_lex_lt_left b d hxs (by simpa using hlen))

/-- Image of `S.orderEmbOfFin hS` over `Finset.univ` equals `S`. -/
theorem image_orderEmbOfFin_eq {s k : ℕ} (S : Finset (Fin s)) (hS : S.card = k) :
    Finset.univ.image (S.orderEmbOfFin hS) = S := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
    (by rw [Finset.card_image_of_injective _ (S.orderEmbOfFin hS).injective, Finset.card_fin, hS])
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact Finset.orderEmbOfFin_mem S hS i

/-- Image and `InjOn` characterization for sorting `Fin.append f_a f_b ∘ S.orderEmbOfFin hS`. -/
theorem image_sortFin_append_eq {h_a h_b d : ℕ} (f_a : Fin h_a ↪o Fin d)
    (f_b : Fin h_b ↪o Fin d) {S : Finset (Fin (h_a + h_b))} {k : ℕ} (hS : S.card = k)
    (hinj : Function.Injective (Fin.append f_a f_b ∘ S.orderEmbOfFin hS)) :
    Finset.univ.image (sortFinEmbedding ⟨Fin.append f_a f_b ∘ S.orderEmbOfFin hS, hinj⟩) =
      S.image (Fin.append f_a f_b) ∧
      Set.InjOn (Fin.append f_a f_b) (S : Finset (Fin (h_a + h_b))) := by
  constructor
  · rw [image_univ_sortFinEmbedding]
    change Finset.univ.image (Fin.append f_a f_b ∘ S.orderEmbOfFin hS) = _
    rw [← Finset.image_image, image_orderEmbOfFin_eq S hS]
  · intro x₁ hx₁ x₂ hx₂ heq
    rw [← image_orderEmbOfFin_eq S hS] at hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨a₁, _, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨a₂, _, rfl⟩
    exact congr_arg _ (hinj heq)

private lemma sortFinEmbedding_reverse_lt_of_replace {h_a h_b d : ℕ}
    (f_a : Fin h_a ↪o Fin d) (f_b : Fin h_b ↪o Fin d)
    {i₁ : ℕ} {r₂ : Fin h_a} (hlt_piv : ∀ b : Fin h_b, b.1 < i₁ → f_b b < f_a r₂)
    {N : Finset (Fin (h_a + h_b))} (hN : N.card = h_a)
    (hpref : iaPrefix h_a h_b r₂.1 ⊆ N)
    (hsub : N ⊆ leftBlock h_a h_b ∪ ibPrefix h_a h_b i₁)
    (hne : N ≠ leftBlock h_a h_b)
    (hinj : Function.Injective (Fin.append f_a f_b ∘ N.orderEmbOfFin hN)) :
    let g_up := sortFinEmbedding ⟨Fin.append f_a f_b ∘ N.orderEmbOfFin hN, hinj⟩
    (List.ofFn fun i : Fin h_a ↦ (g_up i : ℕ)).reverse <
      (List.ofFn fun i : Fin h_a ↦ (f_a i : ℕ)).reverse := by
  intro g_up
  let F : Fin (h_a + h_b) → Fin d := Fin.append f_a f_b
  obtain ⟨himg_g, hFinj⟩ := image_sortFin_append_eq f_a f_b hN hinj
  have hF_sdiff : ∀ x ∈ N \ leftBlock h_a h_b, F x < f_a r₂ ∧ F x ∉ Finset.univ.image f_a := by
    intro x hx; rcases Finset.mem_sdiff.mp hx with ⟨hxN, hxL⟩
    rcases Finset.mem_map.mp ((Finset.mem_union.mp (hsub hxN)).resolve_left hxL) with ⟨b, hb, rfl⟩
    have hlt_b : F (natAddEmb h_a h_b b) < f_a r₂ := by
      simpa [F, natAddEmb] using hlt_piv b (Finset.mem_filter.mp hb).2
    refine ⟨hlt_b, fun hmem ↦ ?_⟩
    rcases Finset.mem_image.mp hmem with ⟨r', _, hr'⟩
    have hcast_N : Fin.castAdd h_b r' ∈ N := hpref (Finset.mem_map.mpr
      ⟨r', Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_a.lt_iff_lt.mp (hr'.symm ▸ hlt_b)⟩, rfl⟩)
    have hval := congr_arg Fin.val (hFinj hcast_N hxN (by simp [F, natAddEmb, hr']))
    simp only [natAddEmb, Function.Embedding.coeFn_mk, Fin.val_castAdd, Fin.val_natAdd] at hval
    have := r'.2; omega
  have hnot_sub : ¬ N ⊆ leftBlock h_a h_b := fun hs ↦
    hne (Finset.eq_of_subset_of_card_le hs (by rw [card_leftBlock, hN]))
  rcases Finset.not_subset.mp hnot_sub with ⟨x₀, hx₀N, hx₀L⟩
  have hg_ne : g_up ≠ f_a := fun heq ↦
    (hF_sdiff x₀ (Finset.mem_sdiff.mpr ⟨hx₀N, hx₀L⟩)).2
      (heq ▸ himg_g.symm ▸ Finset.mem_image_of_mem F hx₀N)
  let D : Finset (Fin h_a) := Finset.univ.filter fun m ↦ g_up m ≠ f_a m
  have hD_ne : D.Nonempty := by
    by_contra hD0; apply hg_ne; apply DFunLike.coe_injective; funext m
    by_contra hne_m; exact hD0 ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_m⟩⟩
  let m : Fin h_a := D.max' hD_ne
  have hm_ne : g_up m ≠ f_a m := (Finset.mem_filter.mp (Finset.max'_mem D hD_ne)).2
  have hsuf : ∀ r : Fin h_a, m.1 < r.1 → g_up r = f_a r := fun r hr ↦ by
    by_contra hne_r; exact not_le_of_gt hr (Fin.le_def.mp
      (Finset.le_max' D r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_r⟩)))
  refine list_ofFn_reverse_lt_of_suffix hsuf ?_
  rcases lt_or_gt_of_ne hm_ne with hlt | hgt
  · exact hlt
  · exfalso; by_cases hmr₂ : m.1 < r₂.1
    · have hsub_img : (Finset.univ.filter fun r : Fin h_a ↦ r.1 < m.1 + 1).image f_a ⊆
          (Finset.univ.filter fun k : Fin h_a ↦ k.1 < m.1).image g_up := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨r, hr, rfl⟩
        have hr_lt : r.1 < r₂.1 := (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hr).2).trans_lt hmr₂
        have hr_N : Fin.castAdd h_b r ∈ N := hpref (Finset.mem_map.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt⟩, rfl⟩)
        have hmem_im : f_a r ∈ Finset.univ.image g_up := by
          rw [himg_g]; exact Finset.mem_image.mpr ⟨Fin.castAdd h_b r, hr_N, by simp⟩
        rcases Finset.mem_image.mp hmem_im with ⟨k, _, hk⟩
        exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          g_up.lt_iff_lt.mp (hk.symm ▸ lt_of_le_of_lt (f_a.monotone
            (Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hr).2))) hgt)⟩, hk⟩
      have hcard := Finset.card_le_card hsub_img
      rw [Finset.card_image_of_injective _ f_a.injective, Finset.card_image_of_injective _
        g_up.injective, card_fin_lt_eq (Nat.succ_le_of_lt m.2), card_fin_lt_eq m.2.le] at hcard
      omega
    · have hr₂m : f_a r₂ ≤ f_a m := f_a.monotone (Fin.mk_le_mk.mpr (not_lt.mp hmr₂))
      have hsub_gt : (Finset.univ.filter fun k : Fin h_a ↦ ¬ k.1 < m.1).image g_up ⊆
          (Finset.univ.filter fun r : Fin h_a ↦ ¬ r.1 < m.1 + 1).image f_a := fun y hy ↦ by
        rcases Finset.mem_image.mp hy with ⟨k, hk, rfl⟩
        have hgt_y : f_a m < g_up k := lt_of_lt_of_le hgt
          (g_up.monotone (Fin.mk_le_mk.mpr (not_lt.mp (Finset.mem_filter.mp hk).2)))
        rcases Finset.mem_image.mp
            (himg_g ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)) with ⟨x, hxN, hxF⟩
        have hxF' : F x = g_up k := hxF
        have hxL : x ∈ leftBlock h_a h_b := by
          by_contra hx_not; have hlt' := (hF_sdiff x (Finset.mem_sdiff.mpr ⟨hxN, hx_not⟩)).1
          rw [hxF'] at hlt'; exact not_lt_of_ge (hr₂m.trans hgt_y.le) hlt'
        let r : Fin h_a := ⟨x, mem_leftBlock.mp hxL⟩
        have hFr : f_a r = g_up k :=
          (show F (Fin.castAdd h_b r) = f_a r from Fin.append_left _ _ _).symm.trans <|
            (congr_arg F (Fin.ext rfl)).trans hxF'
        exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have := f_a.lt_iff_lt.mp (hFr.symm ▸ hgt_y); omega⟩, hFr⟩
      have hcard := Finset.card_le_card hsub_gt
      rw [Finset.card_image_of_injective _ g_up.injective,
        Finset.card_image_of_injective _ f_a.injective] at hcard
      have hp₁ := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (h_a)))) (p := fun k : Fin h_a ↦ k.1 < m.1)
      have hp₂ := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (h_a)))) (p := fun r : Fin h_a ↦ r.1 < m.1 + 1)
      rw [card_fin_lt_eq m.2.le, Finset.card_fin] at hp₁
      rw [card_fin_lt_eq (Nat.succ_le_of_lt m.2), Finset.card_fin] at hp₂
      have := m.2; omega

/-- Any non-identity good replacement pair `(N, J)` lowers the upper minor below `J_a` under `<`. -/
theorem upper_minor_lt_of_good_sets {p q : ℕ} (J_a J_b : ArcMinorSeq p q)
    {N J : Finset (Fin (J_a.sz + J_b.sz))} (hN : N.card = J_a.sz) (hJ : J.card = J_a.sz)
    (hN_good : N = leftBlock J_a.sz J_b.sz ∨
      ∃ (i₁ : ℕ) (r₂ : Fin J_a.sz), (∀ b : Fin J_b.sz, b.1 < i₁ → J_b.u b < J_a.u r₂) ∧
        iaPrefix J_a.sz J_b.sz r₂.1 ⊆ N ∧ N ⊆ leftBlock J_a.sz J_b.sz ∪ ibPrefix J_a.sz J_b.sz i₁)
    (hJ_good : J = leftBlock J_a.sz J_b.sz ∨
      ∃ (j₁ : ℕ) (c₂ : Fin J_a.sz), (∀ b : Fin J_b.sz, b.1 < j₁ → J_b.v b < J_a.v c₂) ∧
        iaPrefix J_a.sz J_b.sz c₂.1 ⊆ J ∧ J ⊆ leftBlock J_a.sz J_b.sz ∪ ibPrefix J_a.sz J_b.sz j₁)
    (hne : (N, J) ≠ (leftBlock J_a.sz J_b.sz, leftBlock J_a.sz J_b.sz))
    (hu_up : Function.Injective (Fin.append J_a.u J_b.u ∘ N.orderEmbOfFin hN))
    (hv_up : Function.Injective (Fin.append J_a.v J_b.v ∘ J.orderEmbOfFin hJ)) :
    ArcMinorSeq.mk J_a.sz J_a.sz_pos J_a.wt
      (sortFinEmbedding ⟨_, hu_up⟩) (sortFinEmbedding ⟨_, hv_up⟩) < J_a := by
  rw [ArcMinorSeq.lt_iff]; right; right; refine ⟨rfl, rfl, ?_⟩
  rw [ArcMinorSeq.word_def, ArcMinorSeq.word_def]
  by_cases hNeq : N = leftBlock J_a.sz J_b.sz
  · have hJne : J ≠ leftBlock J_a.sz J_b.sz := fun hJeq ↦ hne (Prod.ext hNeq hJeq)
    rcases hJ_good with hJeq | ⟨j₁, c₂, hlt_c, hpref_c, hsub_c⟩
    · exact absurd hJeq hJne
    · have hL := (Finset.orderEmbOfFin_unique (card_leftBlock J_a.sz J_b.sz)
        (fun i ↦ Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩) fun _ _ h ↦ h).symm
      have hu_eq : sortFinEmbedding ⟨Fin.append J_a.u J_b.u ∘ N.orderEmbOfFin hN, hu_up⟩ =
          J_a.u := by
        subst hNeq
        have hc : Fin.append (J_a.u : Fin J_a.sz → Fin p) J_b.u ∘
            (leftBlock J_a.sz J_b.sz).orderEmbOfFin hN = J_a.u := by
          rw [hL]; funext i; change Fin.append J_a.u J_b.u (Fin.castAdd J_b.sz i) = _; simp
        rw [show (⟨_, hu_up⟩ : Fin J_a.sz ↪ Fin p) = J_a.u.toEmbedding from
          Function.Embedding.ext (congr_fun hc), sortFinEmbedding_toEmbedding]
      rw [hu_eq]
      exact List.Lex.append_left _
        (sortFinEmbedding_reverse_lt_of_replace J_a.v J_b.v hlt_c hJ hpref_c hsub_c hJne hv_up) _
  · rcases hN_good with hNeq' | ⟨i₁, r₂, hlt_r, hpref_r, hsub_r⟩
    · exact absurd hNeq' hNeq
    · exact list_append_lex_lt_left _ _
        (sortFinEmbedding_reverse_lt_of_replace J_a.u J_b.u hlt_r hN hpref_r hsub_r hNeq hu_up)
        (by simp)

/-- Pivot extraction when `orderEmbShift f_ah f_b > 0` and `image f_ah ⊆ image f_a`. -/
theorem exists_pivot_of_pos_orderEmbShift {h_a h_b d : ℕ}
    (f_ah f_b : Fin h_b ↪o Fin d) (f_a : Fin h_a ↪o Fin d)
    (hsub : Finset.univ.image f_ah ⊆ Finset.univ.image f_a)
    (hpos : 0 < orderEmbShift f_ah f_b) :
    let s₀ := orderEmbShift f_ah f_b
    ∃ (s₁ : ℕ) (r₂ : Fin h_a) (hs₁_lt : s₁ - s₀ < h_b),
      s₀ ≤ s₁ ∧ s₁ ≤ h_b ∧ s₁ - s₀ ≤ r₂.1 ∧
      f_a r₂ = f_ah ⟨s₁ - s₀, hs₁_lt⟩ ∧ (∀ b : Fin h_b, b.1 < s₁ → f_b b < f_a r₂) := by
  intro s₀
  have hnot : ¬ orderEmbShift f_ah f_b ≤ s₀ - 1 := by dsimp [s₀]; omega
  rw [orderEmbShift_le_iff] at hnot; push Not at hnot
  rcases hnot with ⟨q₁, hq₁_ge, hq₁_lt⟩
  let s₁ := q₁.1 + 1; have hq₁_lt_hb : q₁.1 < h_b := q₁.2
  have hs₁_lt : s₁ - s₀ < h_b := by omega
  let c₁ : Fin h_b := ⟨s₁ - s₀, hs₁_lt⟩
  rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ c₁))) with
    ⟨r₂, _, hr₂⟩
  have hr₂_ge : s₁ - s₀ ≤ r₂.1 := by
    have himg : (Finset.univ.filter fun m : Fin h_b ↦ m.1 < c₁.1).image f_ah ⊆
        (Finset.univ.filter fun r : Fin h_a ↦ r.1 < r₂.1).image f_a := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
      rcases Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ (Finset.mem_univ m))) with
        ⟨r, _, hr⟩
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        f_a.lt_iff_lt.mp (hr.symm ▸ hr₂ ▸ f_ah.strictMono (Finset.mem_filter.mp hm).2)⟩, hr⟩
    have hc := Finset.card_le_card himg
    rw [Finset.card_image_of_injective _ f_ah.injective, Finset.card_image_of_injective _
      f_a.injective, card_fin_lt_eq c₁.2.le, card_fin_lt_eq r₂.2.le] at hc; exact hc
  refine ⟨s₁, r₂, hs₁_lt, by omega, hq₁_lt_hb, hr₂_ge, hr₂, fun b hb ↦ ?_⟩
  have h1 : f_b b ≤ f_b q₁ := f_b.monotone (Fin.mk_le_mk.mpr (by omega))
  have hc₁_eq : (⟨q₁.1 - (s₀ - 1), by omega⟩ : Fin h_b) = c₁ :=
    Fin.ext (by change q₁.1 - (s₀ - 1) = (q₁.1 + 1) - s₀; omega)
  rw [hc₁_eq] at hq₁_lt; exact lt_of_le_of_lt h1 (hq₁_lt.trans_eq hr₂.symm)

private lemma exists_pivot_lt_of_embShift {h_a h_b d : ℕ} (ha_pos : 0 < h_a) (hsz_ba : h_b ≤ h_a)
    (f_ah f_b : Fin h_b ↪o Fin d) (f_a : Fin h_a ↪o Fin d)
    (htr : ∀ r : Fin h_b, f_ah r = f_a (Fin.castLE hsz_ba r)) :
    ∃ (s₁ : ℕ) (hs₁_sub : s₁ - orderEmbShift f_ah f_b < h_a),
      orderEmbShift f_ah f_b ≤ s₁ ∧ s₁ ≤ h_b ∧ (orderEmbShift f_ah f_b = 0 → s₁ = 0) ∧
      (0 < orderEmbShift f_ah f_b →
        ∀ b : Fin h_b, b.1 < s₁ → f_b b < f_a ⟨s₁ - orderEmbShift f_ah f_b, hs₁_sub⟩) := by
  by_cases hs₀ : 0 < orderEmbShift f_ah f_b
  · have hsub : Finset.univ.image f_ah ⊆ Finset.univ.image f_a := fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
      rw [htr]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨s₁, r₂, hs₁_lt, hs₀_le, hs₁_le, _, hr₂_eq, hlt_piv⟩ :=
      exists_pivot_of_pos_orderEmbShift f_ah f_b f_a hsub hs₀
    have hr₂_sub : s₁ - orderEmbShift f_ah f_b < h_a := hs₁_lt.trans_le hsz_ba
    have hr₂_f : r₂ = ⟨s₁ - orderEmbShift f_ah f_b, hr₂_sub⟩ := f_a.injective <|
      hr₂_eq.trans (htr ⟨s₁ - orderEmbShift f_ah f_b, hs₁_lt⟩)
    exact ⟨s₁, hr₂_sub, hs₀_le, hs₁_le, fun h0 ↦ absurd hs₀ (by omega), fun _ b hb ↦
      hr₂_f ▸ hlt_piv b hb⟩
  · exact ⟨0, by omega, by omega, Nat.zero_le _, fun _ ↦ rfl, fun h ↦ absurd h hs₀⟩

/-- Two-factor straightening when the prefix truncation of `E_a` has sorted indices matching the
prefix of `J_a`. -/
theorem pair_mem_bihomogPrecedingSpan_of_prefix_norm {p q : ℕ}
    {E_a : ArcElemSeq p q} {J_a J_b : ArcMinorSeq p q}
    (hlt : J_a < J_b) (hnorm : E_a.norm = J_a) (hnot : ¬ IsGreaterThan E_a J_b)
    (hsz_E : J_b.sz ≤ E_a.sz) (hsz_ba : J_b.sz ≤ J_a.sz)
    (hu_tr : ∀ r : Fin J_b.sz,
      (E_a.trunc J_b.sz J_b.sz_pos hsz_E).norm.u r = J_a.u (Fin.castLE hsz_ba r))
    (hv_tr : ∀ r : Fin J_b.sz,
      (E_a.trunc J_b.sz J_b.sz_pos hsz_E).norm.v r = J_a.v (Fin.castLE hsz_ba r))
    (hwt_lt : J_b.sz < J_a.sz → (E_a.trunc J_b.sz J_b.sz_pos hsz_E).wt = 0) :
    evalMinorWord ℤ [J_a, J_b] ∈
      bihomogPrecedingSpan ℤ (J_a.sz + J_b.sz) (J_a.wt + J_b.wt) [J_a] := by
  let D := J_a.sz + J_b.sz; let W := J_a.wt + J_b.wt
  let i₀ := leftShift E_a J_b hsz_E; let j₀ := rightShift E_a J_b hsz_E
  have hi₀_eq : orderEmbShift (E_a.trunc J_b.sz J_b.sz_pos hsz_E).norm.u J_b.u = i₀ :=
    (leftShift_eq_orderEmbShift E_a J_b hsz_E).symm
  have hj₀_eq : orderEmbShift (E_a.trunc J_b.sz J_b.sz_pos hsz_E).norm.v J_b.v = j₀ :=
    (rightShift_eq_orderEmbShift E_a J_b hsz_E).symm
  obtain ⟨i₁, hi₁_sub, hi₁_ge, hi₁_le, hi₁_zero, hi₁_lt⟩ := exists_pivot_lt_of_embShift
    J_a.sz_pos hsz_ba (E_a.trunc J_b.sz J_b.sz_pos hsz_E).norm.u J_b.u J_a.u hu_tr
  obtain ⟨j₁, hj₁_sub, hj₁_ge, hj₁_le, hj₁_zero, hj₁_lt⟩ := exists_pivot_lt_of_embShift
    J_a.sz_pos hsz_ba (E_a.trunc J_b.sz J_b.sz_pos hsz_E).norm.v J_b.v J_a.v hv_tr
  have hi₁_sub' : i₁ - i₀ < J_a.sz := hi₀_eq ▸ hi₁_sub
  have hi₁_ge' : i₀ ≤ i₁ := hi₀_eq ▸ hi₁_ge
  have hi₁_zero' : i₀ = 0 → i₁ = 0 := fun h ↦ hi₁_zero (hi₀_eq.trans h)
  have hi₁_lt' : 0 < i₀ → ∀ b : Fin J_b.sz, b.1 < i₁ → J_b.u b < J_a.u ⟨i₁ - i₀, hi₁_sub'⟩ :=
    fun h b hb ↦ (hi₁_lt (hi₀_eq.symm ▸ h) b hb).trans_eq
      (congr_arg J_a.u (Fin.ext (congr_arg (i₁ - ·) hi₀_eq)))
  have hj₁_sub' : j₁ - j₀ < J_a.sz := hj₀_eq ▸ hj₁_sub
  have hj₁_ge' : j₀ ≤ j₁ := hj₀_eq ▸ hj₁_ge
  have hj₁_zero' : j₀ = 0 → j₁ = 0 := fun h ↦ hj₁_zero (hj₀_eq.trans h)
  have hj₁_lt' : 0 < j₀ → ∀ b : Fin J_b.sz, b.1 < j₁ → J_b.v b < J_a.v ⟨j₁ - j₀, hj₁_sub'⟩ :=
    fun h b hb ↦ (hj₁_lt (hj₀_eq.symm ▸ h) b hb).trans_eq
      (congr_arg J_a.v (Fin.ext (congr_arg (j₁ - ·) hj₀_eq)))
  let L₀ := iaPrefix J_a.sz J_b.sz (i₁ - i₀); let L₁ := ibSuffix J_a.sz J_b.sz i₁
  let K₀ := iaPrefix J_a.sz J_b.sz (j₁ - j₀); let K₁ := ibSuffix J_a.sz J_b.sz j₁
  have hdisj_L : Disjoint L₀ L₁ := Disjoint.mono (iaPrefix_subset_leftBlock _ _ _)
    (ibSuffix_subset_rightBlock _ _ _) (disjoint_leftBlock_rightBlock _ _)
  have hdisj_K : Disjoint K₀ K₁ := Disjoint.mono (iaPrefix_subset_leftBlock _ _ _)
    (ibSuffix_subset_rightBlock _ _ _) (disjoint_leftBlock_rightBlock _ _)
  have hcard_L : L₀.card + L₁.card = J_b.sz - i₀ := by
    dsimp only [L₀, L₁]; rw [card_iaPrefix hi₁_sub'.le, card_ibSuffix hi₁_le]; omega
  have hcard_K : K₀.card + K₁.card = J_b.sz - j₀ := by
    dsimp only [K₀, K₁]; rw [card_iaPrefix hj₁_sub'.le, card_ibSuffix hj₁_le]; omega
  have hshift_gt : (E_a.trunc J_b.sz J_b.sz_pos hsz_E).wt + i₀ + j₀ > J_b.wt :=
    not_le.mp (mt (isGreaterThan_iff_shift_le hsz_E).mpr hnot)
  let k₀ : ℕ := if J_a.sz = J_b.sz then J_a.wt else 0
  let l₀ : ℕ := J_b.wt - k₀
  have hk₀_le_nb : k₀ ≤ J_b.wt := by
    dsimp only [k₀]; split_ifs with hsz_eq
    · rcases (ArcMinorSeq.lt_iff J_a J_b).mp hlt with h1 | ⟨_, h2⟩ | ⟨_, h2, _⟩ <;> omega
    · exact Nat.zero_le _
  have hm_eq_sz : J_a.sz = J_b.sz → (E_a.trunc J_b.sz J_b.sz_pos hsz_E).wt = J_a.wt :=
    fun hsz_eq ↦ by
      have hE_sz : E_a.sz = J_b.sz := (congr_arg ArcMinorSeq.sz hnorm).trans hsz_eq
      rw [← congr_arg ArcMinorSeq.wt hnorm, ArcElemSeq.norm_wt, ArcElemSeq.wt_def,
        ArcElemSeq.wt_def]
      let e : Fin (E_a.trunc J_b.sz J_b.sz_pos hsz_E).sz ≃ Fin E_a.sz :=
        (Fin.castOrderIso hE_sz.symm).toEquiv
      congr 1
      · exact Fintype.sum_equiv e _ _ (fun _ ↦ congr_arg E_a.k (Fin.ext rfl))
      · exact Fintype.sum_equiv e _ _ (fun _ ↦ congr_arg E_a.l (Fin.ext rfl))
  have hi₀_le : i₀ ≤ J_b.sz := leftShift_le E_a J_b hsz_E
  have hj₀_le : j₀ ≤ J_b.sz := rightShift_le E_a J_b hsz_E
  have hsum_ij_gt : i₀ + j₀ > l₀ := by
    by_cases hsz_eq : J_a.sz = J_b.sz
    · have hk₀_eq : k₀ = J_a.wt := ite_eq_left_iff.mpr fun h ↦ absurd hsz_eq h
      have hwt_eq := hm_eq_sz hsz_eq; dsimp only [l₀]; omega
    · have hk₀_eq : k₀ = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hsz_eq
      have hwt0 := hwt_lt (lt_of_le_of_ne hsz_ba (Ne.symm hsz_eq)); dsimp only [l₀]; omega
  have hl₀_bound : l₀ + L₀.card + L₁.card + K₀.card + K₁.card + 1 ≤ 2 * J_b.sz := by
    have hL_le : L₀.card + L₁.card ≤ J_b.sz - i₀ := hcard_L.le
    have hK_le : K₀.card + K₁.card ≤ J_b.sz - j₀ := hcard_K.le
    have h1 := hi₀_le; have h2 := hj₀_le
    omega
  let rowSet := (L₁ᶜ.powersetCard J_a.sz).filter (L₀ ⊆ ·)
  let colSet := (K₁ᶜ.powersetCard J_a.sz).filter (K₀ ⊆ ·)
  have hIa_row : leftBlock J_a.sz J_b.sz ∈ rowSet := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨by rw [ibSuffix_compl_eq]; exact Finset.subset_union_left,
      card_leftBlock _ _⟩, iaPrefix_subset_leftBlock _ _ _⟩
  have hIa_col : leftBlock J_a.sz J_b.sz ∈ colSet := Finset.mem_filter.mpr
    ⟨Finset.mem_powersetCard.mpr ⟨by rw [ibSuffix_compl_eq]; exact Finset.subset_union_left,
      card_leftBlock _ _⟩, iaPrefix_subset_leftBlock _ _ _⟩
  obtain ⟨a, ha_init, ha_mem⟩ := exists_coeff_specPairHom_relSumF J_a J_b hdisj_L hdisj_K
    (k₀ := k₀) hl₀_bound (by have h := hk₀_le_nb; dsimp [l₀]; omega)
    (fun k ↦ if k = J_b.wt then 1 else 0)
  let innerSum : ℕ → ArcMatPoly ℤ p q := fun k ↦
    ∑ N ∈ rowSet, ∑ J ∈ colSet, pairTerm J_a J_b k N J
  have ha_mem' : (∑ k ∈ Finset.range (W + 1), a k • innerSum k) ∈
      bihomogPrecedingSpan ℤ D W [J_a] := ha_mem
  have hk_ne_mem : ∀ k ∈ (Finset.range (W + 1)).erase J_b.wt,
      a k • innerSum k ∈ bihomogPrecedingSpan ℤ D W [J_a] := fun k hk ↦ by
    rcases Finset.mem_erase.mp hk with ⟨hk_ne, hk_range⟩
    have hk_le : k ≤ W := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_range)
    by_cases hk_ge : k₀ ≤ k ∧ k < J_b.wt
    · rw [ha_init k hk_ge.1 (by dsimp [l₀]; omega), ite_eq_right_iff.mpr fun h ↦ absurd h hk_ne,
        zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ (a k) (Submodule.sum_mem _ fun N hN ↦
        Submodule.sum_mem _ fun J hJ ↦ ?_)
      have hNc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hN).1).2
      have hJc := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hJ).1).2
      rcases pairTerm_eq_zero_or_unit_smul_eval J_a J_b k hNc hJc with h0 | ⟨_, _, _, _, ε, heq⟩
      · rw [h0]; exact Submodule.zero_mem _
      · rw [heq, Units.smul_def]; refine Submodule.smul_mem _ (ε : ℤ) ?_
        rcases (by omega : J_b.wt < k ∨ k < k₀) with hk_gt | hk_lt
        · exact mul_eval_mem_bihomogPrecedingSpan_left rfl
            (by change (W - k) + k = W; omega) ((ArcMinorSeq.lt_iff _ J_a).mpr
              (Or.inr (Or.inl ⟨rfl, by change W - k < J_a.wt; dsimp [W]; omega⟩)))
        · have hsz_eq : J_a.sz = J_b.sz := by by_contra hne; simp [k₀, hne] at hk_lt
          exact mul_eval_mem_bihomogPrecedingSpan_right rfl (by change (W - k) + k = W; omega)
            ((ArcMinorSeq.lt_iff _ J_a).mpr
              (Or.inr (Or.inl ⟨hsz_eq, by simpa [k₀, hsz_eq] using hk_lt⟩)))
  have hnb_range : J_b.wt ∈ Finset.range (W + 1) := Finset.mem_range.mpr (by dsimp [W]; omega)
  rw [← Finset.add_sum_erase _ _ hnb_range] at ha_mem'
  have hnb_mem : a J_b.wt • innerSum J_b.wt ∈ bihomogPrecedingSpan ℤ D W [J_a] := by
    have hsub := Submodule.sub_mem _ ha_mem' (Submodule.sum_mem _ hk_ne_mem)
    simpa only [add_sub_cancel_right] using hsub
  rw [ha_init J_b.wt hk₀_le_nb (by dsimp [l₀]; omega), ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    one_smul] at hnb_mem
  have hgood_side : ∀ {d s₁ s₀ : ℕ} (hs₁_sub : s₁ - s₀ < J_a.sz) (hs₁_0 : s₀ = 0 → s₁ = 0)
      {X : Finset (Fin (J_a.sz + J_b.sz))} (hX : X.card = J_a.sz)
      (hX_sub : X ⊆ (ibSuffix J_a.sz J_b.sz s₁)ᶜ) (hX_pref : iaPrefix J_a.sz J_b.sz (s₁ - s₀) ⊆ X)
      {f_a : Fin J_a.sz ↪o Fin d} {f_b : Fin J_b.sz ↪o Fin d}
      (hs₁_lt : 0 < s₀ → ∀ b : Fin J_b.sz, b.1 < s₁ → f_b b < f_a ⟨s₁ - s₀, hs₁_sub⟩),
      X = leftBlock J_a.sz J_b.sz ∨
        ∃ (i₁' : ℕ) (r₂ : Fin J_a.sz), (∀ b : Fin J_b.sz, b.1 < i₁' → f_b b < f_a r₂) ∧
          iaPrefix J_a.sz J_b.sz r₂.1 ⊆ X ∧
          X ⊆ leftBlock J_a.sz J_b.sz ∪ ibPrefix J_a.sz J_b.sz i₁' := by
    intro d s₁ s₀ hs₁_sub hs₁_0 X hX hX_sub hX_pref f_a f_b hs₁_lt
    rw [ibSuffix_compl_eq] at hX_sub
    by_cases hs₀ : s₀ = 0
    · left; rw [show ibPrefix J_a.sz J_b.sz s₁ = ∅ by simp [ibPrefix, hs₁_0 hs₀],
        Finset.union_empty] at hX_sub
      exact Finset.eq_of_subset_of_card_le hX_sub (by rw [card_leftBlock, hX])
    · right; exact ⟨s₁, ⟨s₁ - s₀, hs₁_sub⟩, hs₁_lt (Nat.pos_of_ne_zero hs₀), hX_pref, hX_sub⟩
  have hother : ∑ p ∈ (rowSet ×ˢ colSet).erase (leftBlock J_a.sz J_b.sz, leftBlock J_a.sz J_b.sz),
      pairTerm J_a J_b J_b.wt p.1 p.2 ∈ bihomogPrecedingSpan ℤ D W [J_a] := by
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_prod⟩
    rcases Finset.mem_product.mp hp_prod with ⟨hN, hJ⟩
    have hNf := Finset.mem_filter.mp hN; have hNp := Finset.mem_powersetCard.mp hNf.1
    have hJf := Finset.mem_filter.mp hJ; have hJp := Finset.mem_powersetCard.mp hJf.1
    rcases pairTerm_eq_zero_or_unit_smul_eval J_a J_b J_b.wt hNp.2 hJp.2 with h0 |
      ⟨hu_up, hv_up, _, _, ε, heq⟩
    · rw [h0]; exact Submodule.zero_mem _
    · rw [heq, Nat.add_sub_cancel_right, Units.smul_def]
      exact Submodule.smul_mem _ (ε : ℤ) (mul_eval_mem_bihomogPrecedingSpan_left rfl rfl
        (upper_minor_lt_of_good_sets J_a J_b hNp.2 hJp.2
          (hgood_side hi₁_sub' hi₁_zero' hNp.2 hNp.1 hNf.2 hi₁_lt')
          (hgood_side hj₁_sub' hj₁_zero' hJp.2 hJp.1 hJf.2 hj₁_lt') hp_ne hu_up hv_up))
  have hsplit : innerSum J_b.wt = J_a.eval ℤ * J_b.eval ℤ +
      ∑ p ∈ (rowSet ×ˢ colSet).erase (leftBlock J_a.sz J_b.sz, leftBlock J_a.sz J_b.sz),
        pairTerm J_a J_b J_b.wt p.1 p.2 := by
    let g : Finset (Fin (J_a.sz + J_b.sz)) × Finset (Fin (J_a.sz + J_b.sz)) → ArcMatPoly ℤ p q :=
      fun p ↦ pairTerm J_a J_b J_b.wt p.1 p.2
    have h1 : innerSum J_b.wt = ∑ p ∈ rowSet ×ˢ colSet, g p := by
      dsimp only [innerSum, g]; exact (Finset.sum_product (s := rowSet) (t := colSet) g).symm
    let lb := leftBlock J_a.sz J_b.sz
    have hmem : (lb, lb) ∈ rowSet ×ˢ colSet := Finset.mem_product.mpr ⟨hIa_row, hIa_col⟩
    have h2 := (Finset.add_sum_erase (rowSet ×ˢ colSet) g hmem).symm
    rw [h1, h2]; dsimp only [g, lb]; rw [pairTerm_leftBlock_self]
  rw [hsplit] at hnb_mem
  have hres := Submodule.sub_mem _ hnb_mem hother
  rw [add_sub_cancel_right, ← evalMinorWord_pair] at hres; exact hres

/-- Bihomogeneous two-factor straightening (Lemma 7.1): if $[J_1, J_2]$ is not standard, then
$J_1 \cdot J_2$ belongs to `bihomogPrecedingSpan ℤ (J₁.sz + J₂.sz) (J₁.wt + J₂.wt) [J₁]`. -/
theorem not_isStandardMinorWord_pair_mem_bihomogPrecedingSpan {p q : ℕ}
    {J₁ J₂ : ArcMinorSeq p q} (hnot : ¬ IsStandardMinorWord [J₁, J₂]) :
    evalMinorWord ℤ [J₁, J₂] ∈
      bihomogPrecedingSpan ℤ (J₁.sz + J₂.sz) (J₁.wt + J₂.wt) [J₁] := by
  rcases lt_trichotomy J₂ J₁ with hlt_21 | h_eq | hlt_12
  · rw [evalMinorWord_pair, mul_comm, ← evalMinorWord_pair]
    exact Submodule.subset_span ⟨[J₂, J₁],
      ⟨List.Lex.rel hlt_21, by simp [Nat.add_comm], by simp [Nat.add_comm]⟩, rfl⟩
  · subst h_eq; exfalso; apply hnot; rw [isStandardMinorWord_pair_iff]
    exact ⟨maxElemOfMinor J₂, maxElemOfMinor_norm J₂, ArcElemSeq.domLE_refl _⟩
  · have hsz : J₂.sz ≤ J₁.sz := by
      rcases (ArcMinorSeq.lt_iff J₁ J₂).mp hlt_12 with h1 | ⟨h1, _⟩ | ⟨h1, _, _⟩ <;> omega
    let E₁ := maxElemOfMinor J₁
    have hnot_gt : ¬ IsGreaterThan E₁ J₂ := mt (isStandardMinorWord_pair_iff J₁ J₂).mpr hnot
    have hsz_E₁ : J₂.sz ≤ E₁.sz := hsz
    have hu_tr : ∀ r : Fin J₂.sz,
        (E₁.trunc J₂.sz J₂.sz_pos hsz_E₁).norm.u r = J₁.u (Fin.castLE hsz r) := fun r ↦ by
      let g : Fin (E₁.trunc J₂.sz J₂.sz_pos hsz_E₁).sz ↪o Fin p :=
        (Fin.castLEOrderEmb hsz).trans J₁.u
      have hemb : (E₁.trunc J₂.sz J₂.sz_pos hsz_E₁).u = g.toEmbedding := rfl
      rw [ArcElemSeq.norm_u, hemb, sortFinEmbedding_toEmbedding]; rfl
    have hv_tr : ∀ r : Fin J₂.sz,
        (E₁.trunc J₂.sz J₂.sz_pos hsz_E₁).norm.v r = J₁.v (Fin.castLE hsz r) := fun r ↦ by
      let g : Fin (E₁.trunc J₂.sz J₂.sz_pos hsz_E₁).sz ↪o Fin q :=
        (Fin.castLEOrderEmb hsz).trans J₁.v
      have hemb : (E₁.trunc J₂.sz J₂.sz_pos hsz_E₁).v = g.toEmbedding := rfl
      rw [ArcElemSeq.norm_v, hemb, sortFinEmbedding_toEmbedding]; rfl
    refine pair_mem_bihomogPrecedingSpan_of_prefix_norm hlt_12 (maxElemOfMinor_norm J₁)
      hnot_gt hsz_E₁ hsz hu_tr hv_tr fun hlt_sz ↦ ?_
    rw [ArcElemSeq.wt_def, Finset.sum_eq_zero (f := (E₁.trunc J₂.sz J₂.sz_pos hsz_E₁).l)
      (fun _ _ ↦ rfl), add_zero]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    change (if (Fin.castLE hsz_E₁ y).1 = J₁.sz - 1 then J₁.wt else 0) = 0
    rw [ite_eq_right_iff]; intro h; have hy : y.1 < J₂.sz := y.2
    have hval : (Fin.castLE hsz_E₁ y).1 = y.1 := rfl; omega

/-- Two-factor straightening (Lemma 7.1): if $[J_1, J_2]$ is not standard, then $J_1 \cdot J_2 \in
\mathfrak{R}(J_1)$ over any commutative ring $R$. -/
theorem not_isStandardMinorWord_pair_mem_precedingMinorWordSpan (R : Type*) [CommRing R]
    {p q : ℕ} {J₁ J₂ : ArcMinorSeq p q} (hnot : ¬ IsStandardMinorWord [J₁, J₂]) :
    J₁.eval R * J₂.eval R ∈ precedingMinorWordSpan R [J₁] := by
  have hint := bihomogPrecedingSpan_le_precedingMinorWordSpan ℤ
    (J₁.sz + J₂.sz) (J₁.wt + J₂.wt) [J₁]
    (not_isStandardMinorWord_pair_mem_bihomogPrecedingSpan hnot)
  have hmap := map_mem_precedingMinorWordSpan (Int.castRingHom R) hint
  rwa [map_evalMinorWord, evalMinorWord_pair] at hmap

end SetPairSpecialization

end Papers.arxiv_2108_06864
