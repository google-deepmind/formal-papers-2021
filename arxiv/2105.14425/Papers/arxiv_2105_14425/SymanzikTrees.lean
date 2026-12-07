module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.SymanzikUnimodularity

import PaperLib.Combinatorics.Graph.Tree
import TauCeti.LinearAlgebra.Matrix.Divisibility

/-!
# First Symanzik Polynomial 1-Tree Equivalence and Rank-1 Matrix Determinant Lemma

Cauchy–Binet expansion for weighted Gram matrices `A * diagonal w * Aᵀ`, equivalence between the
determinantal and spanning 1-tree forms of the first Symanzik polynomial `symanzikU`
(`arXiv:2105.14425v2`, Section 2), and the rank-1 matrix determinant lemma `det (D + q qᵀ)`.

## Main declarations

- `Papers.arxiv_2105_14425.finEquivOfCard`
- `Papers.arxiv_2105_14425.det_submatrix_sq_eq_of_image_eq`
- `Papers.arxiv_2105_14425.det_mul_diagonal_mul_transpose`
- `Papers.arxiv_2105_14425.symanzikU_eq_symanzikUTree`
- `Papers.arxiv_2105_14425.det_add_vecMulVec`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 2 (``): equivalence of `` and ``
  (Eq. 284): `symanzikU_eq_symanzikUTree`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators Graph

namespace Papers.arxiv_2105_14425

section SymanzikOneTree

variable {n I : ℕ}

/-- Canonical equivalence `Fin m ≃ s` for any finite subset `s : Finset α` with `s.card = m`. -/
noncomputable def finEquivOfCard {α : Type*} (s : Finset α) {m : ℕ} (hs : s.card = m) :
    Fin m ≃ s :=
  Fintype.equivOfCardEq ((Fintype.card_fin m).trans ((Fintype.card_coe s).trans hs).symm)

/-- Invariance of the squared determinant of a column submatrix of `A` under injective
reparametrizations with identical image. -/
theorem det_submatrix_sq_eq_of_image_eq {m M : ℕ} (A : Matrix (Fin m) (Fin M) ℝ)
    {e₁ e₂ : Fin m → Fin M} (h₁ : Function.Injective e₁)
    (him : Finset.univ.image e₁ = Finset.univ.image e₂) :
    (A.submatrix id e₁).det ^ 2 = (A.submatrix id e₂).det ^ 2 := by
  classical
  have hex : ∀ k : Fin m, ∃ j : Fin m, e₂ j = e₁ k := fun k ↦ by
    have hk : e₁ k ∈ Finset.univ.image e₂ := him ▸ Finset.mem_image_of_mem e₁ (Finset.mem_univ k)
    rcases Finset.mem_image.mp hk with ⟨j, -, hj⟩
    exact ⟨j, hj⟩
  let g : Fin m → Fin m := fun k ↦ Classical.choose (hex k)
  have hg_spec : ∀ k : Fin m, e₂ (g k) = e₁ k := fun k ↦ Classical.choose_spec (hex k)
  have hg_inj : Function.Injective g := fun a b hab ↦
    h₁ ((hg_spec a).symm.trans (hab ▸ hg_spec b))
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  have hsub : A.submatrix id e₁ = (A.submatrix id e₂).submatrix id σ := by
    ext v k
    simp [σ, hg_spec]
  rw [hsub, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute σ,
    Matrix.det_transpose, mul_pow]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- Cauchy–Binet expansion for weighted Gram matrices `A * diagonal w * Aᵀ`:
`det (A * diagonal w * Aᵀ) = ∑_{|S| = m} (∏_{x ∈ S} w x) * (det (A_S))²`. -/
theorem det_mul_diagonal_mul_transpose {m M : ℕ} (A : Matrix (Fin m) (Fin M) ℝ)
    (w : Fin M → ℝ) :
    (A * Matrix.diagonal w * Aᵀ).det =
      ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard m,
        if hS : S.card = m then
          (∏ x ∈ S, w x) * (A.submatrix id (fun k ↦ (finEquivOfCard S hS k).1)).det ^ 2
        else 0 := by
  classical
  rw [Matrix.det_mul_eq_sum_prod_mul_det_submatrix,
    ← Finset.sum_subset (Finset.filter_subset Function.Injective Finset.univ) fun f _ hf ↦ by
      have hni : ¬ Function.Injective f := by simpa using hf
      rw [Function.not_injective_iff] at hni
      obtain ⟨a, b, hfeq, hab⟩ := hni
      have hrow : (Aᵀ.submatrix f id) a = (Aᵀ.submatrix f id) b := by
        ext k
        simp [hfeq]
      rw [Matrix.det_zero_of_row_eq hab hrow, mul_zero]]
  have hmaps : ∀ f ∈ Finset.univ.filter (Function.Injective : (Fin m → Fin M) → Prop),
      Finset.univ.image f ∈ (Finset.univ : Finset (Fin M)).powersetCard m := fun f hf ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2, Finset.card_univ,
        Fintype.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
  simp only [hScard, ↓reduceDIte]
  let φ : Fin m ≃ S := finEquivOfCard S hScard
  let e : Fin m → Fin M := fun k ↦ (φ k).1
  have hsum_eq :
      (∑ f ∈ (Finset.univ.filter (Function.Injective : (Fin m → Fin M) → Prop)).filter
          (fun f ↦ Finset.univ.image f = S),
            (∏ i : Fin m, (A * Matrix.diagonal w) i (f i)) * (Aᵀ.submatrix f id).det) =
        ∑ σ : Equiv.Perm (Fin m),
          (∏ i : Fin m, (A * Matrix.diagonal w) i (e (σ i))) * (Aᵀ.submatrix (e ∘ σ) id).det := by
    symm
    refine Finset.sum_bij (fun σ _ ↦ e ∘ σ) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro σ _
      rw [Finset.mem_filter, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, (Subtype.val_injective.comp φ.injective).comp σ.injective⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply, e]
      exact ⟨by rintro ⟨i, rfl⟩; exact (φ (σ i)).2, fun hx ↦ ⟨σ.symm (φ.symm ⟨x, hx⟩), by simp⟩⟩
    · intro σ₁ _ σ₂ _ h
      ext i
      exact congrArg Fin.val (φ.injective (Subtype.ext (congrFun h i)))
    · intro f hf
      rw [Finset.mem_filter, Finset.mem_filter] at hf
      let g : Fin m → Fin m := fun i ↦
        φ.symm ⟨f i, hf.2 ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)⟩
      have hginj : Function.Injective g :=
        fun i j h ↦ hf.1.2 (congrArg Subtype.val (φ.symm.injective h))
      exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), Finset.mem_univ _,
        funext fun i ↦ by simp [e, g]⟩
  rw [hsum_eq]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (∏ i : Fin m, (A * Matrix.diagonal w) i (e (σ i))) * (Aᵀ.submatrix (e ∘ σ) id).det =
        (∏ x ∈ S, w x) * (A.submatrix id e).det *
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, A i (e (σ i))) := fun σ ↦ by
    simp_rw [Matrix.mul_diagonal, Finset.prod_mul_distrib]
    have hw : (∏ i : Fin m, w (e (σ i))) = ∏ x ∈ S, w x := by
      rw [Equiv.prod_comp σ (fun i ↦ w (e i)), Equiv.prod_comp φ (fun x : S ↦ w x.1),
        Finset.prod_coe_sort]
    have hdetB : (Aᵀ.submatrix (e ∘ σ) id).det =
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * (A.submatrix id e).det := by
      rw [show Aᵀ.submatrix (e ∘ σ) id = (A.submatrix id e)ᵀ.submatrix σ id from rfl,
        Matrix.det_permute σ (A.submatrix id e)ᵀ, Matrix.det_transpose]
    rw [hw, hdetB]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hdetA :
      (∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, A i (e (σ i))) =
        (A.submatrix id e).det := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]; rfl
  rw [hdetA]
  ring

/-- **First Symanzik Polynomial 1-Tree Equivalence
(`` = ``)**:
for every oriented multigraph `G` and nonzero Schwinger parameters `u_i ≠ 0`,
`U(u) = ∑_{T ∈ 1-trees} ∏_{i ∉ T} u_i`. -/
theorem symanzikU_eq_symanzikUTree (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    {u : Fin I → ℝ} (hu : ∀ i, u i ≠ 0) :
    symanzikU G u = symanzikUTree G u := by
  classical
  rw [symanzikU_def, reducedLaplacian_eq_mul_diagonal,
    det_mul_diagonal_mul_transpose (reducedIncidence G) (fun i ↦ (u i)⁻¹), Finset.mul_sum]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin I)).powersetCard n,
      (∏ i : Fin I, u i) *
        (if hS : S.card = n then
          (∏ x ∈ S, (u x)⁻¹) *
            ((reducedIncidence G).submatrix id (fun k ↦ (finEquivOfCard S hS k).1)).det ^ 2
        else 0) =
      if S ∈ spanningTreeFinset G then ∏ i ∈ Finset.univ \ S, u i else 0 := by
    intro S hS
    have hScard : S.card = n := (Finset.mem_powersetCard.mp hS).2
    simp only [hScard, ↓reduceDIte]
    let φ : Fin n ≃ S := finEquivOfCard S hScard
    let e : Fin n → Fin I := fun k ↦ (φ k).1
    have he_inj : Function.Injective e := fun a b hab ↦ φ.injective (Subtype.ext hab)
    have he_img : Finset.univ.image e = S := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, e]
      exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (φ k).2, fun hx ↦ ⟨φ.symm ⟨x, hx⟩, by simp⟩⟩
    have hdet := det_submatrix_reducedIncidence_sq G e
    simp only [e] at hdet
    rw [hdet]
    have hprod_eq :
        (∏ i : Fin I, u i) * (∏ x ∈ S, (u x)⁻¹) = ∏ i ∈ Finset.univ \ S, u i := by
      have huniv : (Finset.univ : Finset (Fin I)) = (Finset.univ \ S) ∪ S := by
        ext i
        by_cases hi : i ∈ S <;> simp
      have hdisj : Disjoint (Finset.univ \ S) S := disjoint_sdiff_self_left
      have hprod_ne : (∏ x ∈ S, u x) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ hu x
      calc (∏ i : Fin I, u i) * (∏ x ∈ S, (u x)⁻¹)
          = ((∏ i ∈ Finset.univ \ S, u i) * (∏ x ∈ S, u x)) * (∏ x ∈ S, u x)⁻¹ := by
            rw [← Finset.prod_union hdisj, ← huniv, Finset.prod_inv_distrib]
        _ = ∏ i ∈ Finset.univ \ S, u i := mul_inv_cancel_right₀ hprod_ne _
    by_cases hT : (G.restrictGraph S).IsTree
    · have hSmem : S ∈ spanningTreeFinset G := (mem_spanningTreeFinset G S).mpr hT
      have hcond : Function.Injective (fun k : Fin n ↦ (φ k).1) ∧
          (G.restrictGraph (Finset.univ.image fun k : Fin n ↦ (φ k).1)).IsTree := by
        simpa [e, he_img] using ⟨he_inj, hT⟩
      simp only [hcond, and_self, ↓reduceIte, hSmem, mul_one, hprod_eq]
    · have hSmem : S ∉ spanningTreeFinset G := fun h ↦ hT ((mem_spanningTreeFinset G S).mp h)
      have hcond : ¬ (Function.Injective (fun k : Fin n ↦ (φ k).1) ∧
          (G.restrictGraph (Finset.univ.image fun k : Fin n ↦ (φ k).1)).IsTree) := by
        simpa [e, he_img] using fun _ ↦ hT
      simp only [hcond, ↓reduceIte, hSmem, mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, symanzikUTree_def]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext T
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    mem_spanningTreeFinset]
  refine ⟨And.right, fun hT ↦ ⟨?_, hT⟩⟩
  have hV : V(G.restrictGraph T).ncard = n + 1 := by
    rw [G.restrictGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
  have hE : E(G.restrictGraph T).ncard = T.card := by
    rw [G.restrictGraph_edgeSet, Set.ncard_coe_finset]
  have hid := hT.ncard_vertexSet_eq_ncard_edgeSet_add_one
  omega

private lemma det_updateRow_add_vecMulVec_aux {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (q r : Fin m → ℝ) (a : Fin m) (s : Finset (Fin m)) (ha : a ∉ s) :
    ((Matrix.of fun i j ↦ D i j + if i ∈ s then q i * r j else 0).updateRow a r).det =
      (D.updateRow a r).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (Matrix.of fun i j ↦ D i j + if i ∈ (∅ : Finset (Fin m)) then q i * r j else 0) =
        D := by
      ext i j
      simp
    rw [h0]
  | @insert b t hb ih =>
    have hab : a ≠ b := fun h ↦ ha (h ▸ Finset.mem_insert_self b t)
    have hat : a ∉ t := fun h ↦ ha (Finset.mem_insert_of_mem h)
    let Mt : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ D i j + if i ∈ t then q i * r j else 0
    have hupd :
        (Matrix.of fun i j ↦ D i j + if i ∈ insert b t then q i * r j else 0).updateRow a r =
          (Mt.updateRow a r).updateRow b ((Mt.updateRow a r) b + q b • r) := by
      ext i j
      by_cases hib : i = b
      · subst hib
        simp [Mt, hb, hab.symm]
      · by_cases hia : i = a
        · subst hia
          simp [Mt, hab]
        · simp [Mt, hib, hia]
    rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
    have hrow : ((Mt.updateRow a r).updateRow b r) b = ((Mt.updateRow a r).updateRow b r) a := by
      ext j
      simp [hab]
    have hzero : (((Mt.updateRow a r).updateRow b r)).det = 0 :=
      Matrix.det_zero_of_row_eq (Ne.symm hab) hrow
    rw [hzero, mul_zero, add_zero]
    exact ih hat

private lemma det_add_vecMulVec_finset {m : ℕ} (D : Matrix (Fin m) (Fin m) ℝ)
    (q r : Fin m → ℝ) (s : Finset (Fin m)) :
    (Matrix.of fun i j ↦ D i j + if i ∈ s then q i * r j else 0).det =
      D.det + ∑ i ∈ s, q i * (D.updateRow i r).det := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (Matrix.of fun i j ↦ D i j + if i ∈ (∅ : Finset (Fin m)) then q i * r j else 0) =
        D := by
      ext i j
      simp
    rw [h0]
    simp
  | @insert a t ha ih =>
    let Mt : Matrix (Fin m) (Fin m) ℝ :=
      Matrix.of fun i j ↦ D i j + if i ∈ t then q i * r j else 0
    have hupd :
        (Matrix.of fun i j ↦ D i j + if i ∈ insert a t then q i * r j else 0) =
          Mt.updateRow a (Mt a + q a • r) := by
      ext i j
      by_cases hia : i = a
      · subst hia
        simp [Mt, ha]
      · simp [Mt, hia]
    rw [hupd, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul,
      det_updateRow_add_vecMulVec_aux D q r a t ha, ih, Finset.sum_insert ha]
    ring

/-- Rank-1 matrix determinant lemma (`det(D + q qᵀ) = det D + qᵀ adjugate(D) q`). -/
theorem det_add_vecMulVec (D : Matrix (Fin n) (Fin n) ℝ) (q : Fin n → ℝ) :
    (D + Matrix.vecMulVec q q).det = D.det + dotProduct q (D.adjugate *ᵥ q) := by
  have huniv :
      D + Matrix.vecMulVec q q =
        Matrix.of fun i j ↦
          D i j + if i ∈ (Finset.univ : Finset (Fin n)) then q i * q j else 0 := by
    ext i j
    simp [Matrix.vecMulVec]
  rw [huniv, det_add_vecMulVec_finset D q q Finset.univ]
  congr 1
  calc ∑ i : Fin n, q i * (D.updateRow i q).det
      = ∑ i : Fin n, q i * ((D.adjugate)ᵀ *ᵥ q) i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
            Matrix.adjugate_transpose]
    _ = dotProduct q ((D.adjugate)ᵀ *ᵥ q) := rfl
    _ = dotProduct (q ᵥ* (D.adjugate)ᵀ) q := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (D.adjugate *ᵥ q) q := by rw [Matrix.vecMul_transpose]
    _ = dotProduct q (D.adjugate *ᵥ q) := dotProduct_comm _ _

end SymanzikOneTree

end Papers.arxiv_2105_14425
