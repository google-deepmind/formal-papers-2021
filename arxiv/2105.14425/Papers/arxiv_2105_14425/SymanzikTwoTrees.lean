module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Erich Cavalcanti, "Feynman Amplitudes in Periodically Compactified Spaces -- Spin 0",
arXiv:2105.14425 (v2), https://arxiv.org/abs/2105.14425, DOI: 10.1103/PhysRevD.104.085019.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2105_14425.SymanzikTrees

import PaperLib.Combinatorics.Graph.Tree
import Papers.arxiv_2105_14425.TwoTreeColDeterminant

/-!
# Second Symanzik Polynomial 2-Tree Equivalence

Adjugate quadratic form and spanning 2-tree equivalence for the second Symanzik polynomial `V(q; u)`
(`arXiv:2105.14425v2`, Section 2), deduced from the rank-1 matrix determinant lemma, Cauchy–Binet,
and `det_twoTree_col_sq`.

## Main declarations

- `Papers.arxiv_2105_14425.prod_mul_dotProduct_adjugate_eq_symanzikVTree`
- `Papers.arxiv_2105_14425.prod_mul_sum_inner_adjugate_eq_symanzikVTree`
- `Papers.arxiv_2105_14425.symanzikV_eq_prod_mul_sum_inner_adjugate`
- `Papers.arxiv_2105_14425.symanzikV_eq_symanzikVTree`

## Source correspondence

`CompactifiedParametricRepresentation.tex` (`arXiv:2105.14425v2`):
- Section 2 (``): equivalence of `` and ``
  (Eq. 285): `symanzikV_eq_symanzikVTree`.

## Formalization Notes

None.
-/

public section

open Matrix
open scoped BigOperators Graph

namespace Papers.arxiv_2105_14425

section SymanzikTwoTree

variable {n I : ℕ}

/-- **Scalar Adjugate 2-Tree Identity**: for every oriented multigraph `G`, nonzero Schwinger
parameters `u_i ≠ 0`, and scalar external momenta `q : Fin n → ℝ`,
`(∏ i, u_i) * (q ⬝ᵥ adjugate(d_G(u)) *ᵥ q) = symanzikVTree G u q`. -/
theorem prod_mul_dotProduct_adjugate_eq_symanzikVTree
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) {u : Fin I → ℝ} (hu : ∀ i, u i ≠ 0)
    (q : Fin n → ℝ) :
    (∏ i : Fin I, u i) * dotProduct q ((reducedLaplacian G u).adjugate *ᵥ q) =
      symanzikVTree G u q := by
  classical
  cases n with
  | zero =>
    have hdot : dotProduct q ((reducedLaplacian G u).adjugate *ᵥ q) = 0 := by
      simp [dotProduct]
    have h2 : twoTreeFinset G = ∅ := by
      ext K
      simp only [mem_twoTreeFinset, Finset.notMem_empty, iff_false, not_and]
      intro _
      have hconn : (G.restrictGraph K).Connected :=
        Graph.connected_iff_forall_reachable.mpr ⟨⟨0, Set.mem_univ _⟩, fun x y _ _ ↦ by
          have hxy : x = y := Fin.ext (by omega)
          subst hxy
          exact Graph.Reachable.refl (Set.mem_univ _)⟩
      have hc1 : (G.restrictGraph K).componentCount = 1 :=
        Graph.componentCount_eq_one_iff.mpr hconn
      omega
    rw [hdot, mul_zero, symanzikVTree_def, h2, Finset.sum_empty]
  | succ m =>
    let E_tilde : Matrix (Fin (m + 1)) (Fin (I + 1)) ℝ :=
      Matrix.of fun v j ↦ Fin.lastCases (q v) (fun i ↦ reducedIncidence G v i) j
    let w_tilde : Fin (I + 1) → ℝ := Fin.lastCases 1 (fun i ↦ (u i)⁻¹)
    have hmat : reducedLaplacian G u + Matrix.vecMulVec q q =
        E_tilde * Matrix.diagonal w_tilde * E_tildeᵀ := by
      ext v₁ v₂
      simp only [Matrix.add_apply, reducedLaplacian_apply, Matrix.vecMulVec, Matrix.of_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_castSucc, E_tilde, w_tilde,
        Fin.lastCases_castSucc, Fin.lastCases_last]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [div_eq_mul_inv]
        ring
      · ring
    have hdet_add := det_add_vecMulVec (reducedLaplacian G u) q
    rw [hmat, det_mul_diagonal_mul_transpose] at hdet_add
    let P := (Finset.univ : Finset (Fin (I + 1))).powersetCard (m + 1)
    rw [← Finset.sum_filter_add_sum_filter_not P (fun S ↦ Fin.last I ∈ S)] at hdet_add
    have hnot_last :
        (∑ S ∈ P.filter (fun S ↦ Fin.last I ∉ S),
          if hS : S.card = m + 1 then
            (∏ x ∈ S, w_tilde x) *
              (E_tilde.submatrix id (fun k ↦ (finEquivOfCard S hS k).1)).det ^ 2
          else 0) = (reducedLaplacian G u).det := by
      rw [reducedLaplacian_eq_mul_diagonal, det_mul_diagonal_mul_transpose]
      symm
      refine Finset.sum_bij (fun T _ ↦ T.image Fin.castSucc) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        have hTc : T.card = m + 1 := (Finset.mem_powersetCard.mp hT).2
        exact ⟨⟨Finset.subset_univ _,
          by rw [Finset.card_image_of_injective T (Fin.castSucc_injective I), hTc]⟩,
          by simp [Fin.castSucc_ne_last]⟩
      · intro T₁ _ T₂ _ h
        exact Finset.image_injective (Fin.castSucc_injective I) h
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        let T : Finset (Fin I) := S.preimage Fin.castSucc (fun a _ b _ h ↦ Fin.castSucc_inj.mp h)
        have hTim : T.image Fin.castSucc = S := by
          ext x
          rw [Finset.mem_image]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact Finset.mem_preimage.mp hi
          · intro hx
            obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (fun h ↦ hS.2 (h ▸ hx))
            exact ⟨i, Finset.mem_preimage.mpr hx, rfl⟩
        refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hTim⟩
        have hTc := Finset.card_image_of_injective T (Fin.castSucc_injective I)
        rw [hTim, hS.1.2] at hTc
        exact hTc.symm
      · intro T hT
        have hTc : T.card = m + 1 := (Finset.mem_powersetCard.mp hT).2
        have hSc : (T.image Fin.castSucc).card = m + 1 := by
          rw [Finset.card_image_of_injective T (Fin.castSucc_injective I), hTc]
        simp only [hTc, hSc, ↓reduceDIte]
        have hw_eq : (∏ x ∈ T.image Fin.castSucc, w_tilde x) = ∏ i ∈ T, (u i)⁻¹ := by
          rw [Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_inj.mp h)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          simp [w_tilde]
        let φT : Fin (m + 1) ≃ T := finEquivOfCard T hTc
        let φS : Fin (m + 1) ≃ T.image Fin.castSucc := finEquivOfCard (T.image Fin.castSucc) hSc
        let eT : Fin (m + 1) → Fin I := fun k ↦ (φT k).1
        let eS : Fin (m + 1) → Fin (I + 1) := fun k ↦ (φS k).1
        have heS_inj : Function.Injective eS := fun a b h ↦ φS.injective (Subtype.ext h)
        have heT_img : Finset.univ.image eT = T := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, eT]
          exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (φT k).2, fun hi ↦ ⟨φT.symm ⟨i, hi⟩, by simp⟩⟩
        have heS_img : Finset.univ.image eS = T.image Fin.castSucc := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, eS]
          exact ⟨fun ⟨k, hk⟩ ↦ by simpa [hk] using (φS k).2,
            fun hx ↦ ⟨φS.symm ⟨x, by simpa using hx⟩, by simp⟩⟩
        have hmin_eq :
            (E_tilde.submatrix id eS).det ^ 2 = ((reducedIncidence G).submatrix id eT).det ^ 2 := by
          have hsub : (reducedIncidence G).submatrix id eT =
              E_tilde.submatrix id (Fin.castSucc ∘ eT) := by
            ext v k
            simp [E_tilde]
          rw [hsub]
          refine det_submatrix_sq_eq_of_image_eq E_tilde heS_inj ?_
          rw [heS_img, Finset.image_comp, heT_img]
        rw [hw_eq, hmin_eq]
    have hlast_sum :
        (∑ S ∈ P.filter (fun S ↦ Fin.last I ∈ S),
          if hS : S.card = m + 1 then
            (∏ x ∈ S, w_tilde x) *
              (E_tilde.submatrix id (fun k ↦ (finEquivOfCard S hS k).1)).det ^ 2
          else 0) =
        ∑ K ∈ (Finset.univ : Finset (Fin I)).powersetCard m,
          (∏ i ∈ K, (u i)⁻¹) *
            (@ite ℝ (K ∈ twoTreeFinset G) (Classical.propDecidable _)
              (twoTreeMomentum G K q ^ 2) 0) := by
      have him_pre : ∀ S : Finset (Fin (I + 1)),
          ((S.erase (Fin.last I)).preimage Fin.castSucc
            (fun a _ b _ h ↦ Fin.castSucc_inj.mp h)).image Fin.castSucc = S.erase (Fin.last I) := by
        intro S
        ext x
        rw [Finset.mem_image]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact Finset.mem_preimage.mp hi
        · intro hx
          obtain ⟨hxne, hxS⟩ := Finset.mem_erase.mp hx
          obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hxne
          exact ⟨i, Finset.mem_preimage.mpr (Finset.mem_erase.mpr ⟨hxne, hxS⟩), rfl⟩
      refine Finset.sum_bij (fun S _ ↦
        (S.erase (Fin.last I)).preimage Fin.castSucc (fun a _ b _ h ↦ Fin.castSucc_inj.mp h))
        ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have hcard_im := Finset.card_image_of_injective
          ((S.erase (Fin.last I)).preimage Fin.castSucc (fun a _ b _ h ↦ Fin.castSucc_inj.mp h))
          (Fin.castSucc_injective I)
        rw [him_pre S, Finset.card_erase_of_mem hS.2, hS.1.2] at hcard_im
        exact hcard_im.symm
      · intro S₁ hS₁ S₂ hS₂ hpre
        rw [Finset.mem_filter] at hS₁ hS₂
        have herase : S₁.erase (Fin.last I) = S₂.erase (Fin.last I) := by
          rw [← him_pre S₁, ← him_pre S₂, hpre]
        rw [← Finset.insert_erase hS₁.2, ← Finset.insert_erase hS₂.2, herase]
      · intro K hK
        have hKc : K.card = m := (Finset.mem_powersetCard.mp hK).2
        let S : Finset (Fin (I + 1)) := insert (Fin.last I) (K.image Fin.castSucc)
        have hnot : Fin.last I ∉ K.image Fin.castSucc := by simp [Fin.castSucc_ne_last]
        have hSc : S.card = m + 1 := by
          rw [Finset.card_insert_of_notMem hnot,
            Finset.card_image_of_injective K (Fin.castSucc_injective I), hKc]
        refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩,
          Finset.mem_insert_self _ _⟩, ?_⟩
        ext i
        simp [S, Fin.castSucc_ne_last]
      · intro S hS
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
        have hSc : S.card = m + 1 := hS.1.2
        simp only [hSc, ↓reduceDIte]
        let K : Finset (Fin I) :=
          (S.erase (Fin.last I)).preimage Fin.castSucc (fun a _ b _ h ↦ Fin.castSucc_inj.mp h)
        have hKc : K.card = m := by
          have hc := Finset.card_image_of_injective K (Fin.castSucc_injective I)
          rw [him_pre S, Finset.card_erase_of_mem hS.2, hSc] at hc
          exact hc.symm
        have hS_ins : insert (Fin.last I) (K.image Fin.castSucc) = S := by
          rw [him_pre S, Finset.insert_erase hS.2]
        have hw_eq : (∏ x ∈ S, w_tilde x) = ∏ i ∈ K, (u i)⁻¹ := by
          rw [← hS_ins, Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
            Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_inj.mp h)]
          simp [w_tilde]
        let φK : Fin m ≃ K := finEquivOfCard K hKc
        let fK : Fin m → Fin I := fun j ↦ (φK j).1
        have hfK_inj : Function.Injective fK := fun a b h ↦ φK.injective (Subtype.ext h)
        have hfK_img : Finset.univ.image fK = K := by
          ext i
          simp only [Finset.mem_image, Finset.mem_univ, true_and, fK]
          exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (φK j).2, fun hi ↦ ⟨φK.symm ⟨i, hi⟩, by simp⟩⟩
        let e : Fin (m + 1) → Fin (I + 1) := snocCastSucc fK
        have he_img : Finset.univ.image e = S :=
          (image_snocCastSucc hfK_img).trans hS_ins
        let φS : Fin (m + 1) ≃ S := finEquivOfCard S hSc
        let eS : Fin (m + 1) → Fin (I + 1) := fun k ↦ (φS k).1
        have heS_inj : Function.Injective eS := fun a b h ↦ φS.injective (Subtype.ext h)
        have heS_img : Finset.univ.image eS = S := by
          ext x
          simp only [Finset.mem_image, Finset.mem_univ, true_and, eS]
          exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (φS k).2, fun hx ↦ ⟨φS.symm ⟨x, hx⟩, by simp⟩⟩
        have hmin_eq :
            (E_tilde.submatrix id eS).det ^ 2 = (E_tilde.submatrix id e).det ^ 2 :=
          det_submatrix_sq_eq_of_image_eq E_tilde heS_inj (heS_img.trans he_img.symm)
        have hsub_col :
            E_tilde.submatrix id e =
              Matrix.of fun (u : Fin (m + 1)) (k : Fin (m + 1)) ↦
                Fin.lastCases (q u) (fun j ↦ reducedIncidence G u (fK j)) k := by
          ext u k
          refine Fin.lastCases ?_ (fun j ↦ ?_) k <;> simp [e, E_tilde]
        rw [hw_eq, hmin_eq, hsub_col, det_twoTree_col_sq G K hKc fK hfK_inj hfK_img q]
    rw [hlast_sum, hnot_last, add_comm] at hdet_add
    have hdot_eq :
        dotProduct q ((reducedLaplacian G u).adjugate *ᵥ q) =
          ∑ K ∈ (Finset.univ : Finset (Fin I)).powersetCard m,
            (∏ i ∈ K, (u i)⁻¹) *
              (@ite ℝ (K ∈ twoTreeFinset G) (Classical.propDecidable _)
                (twoTreeMomentum G K q ^ 2) 0) :=
      (add_left_cancel hdet_add).symm
    rw [hdot_eq, Finset.mul_sum]
    have hterm :
        ∀ K ∈ (Finset.univ : Finset (Fin I)).powersetCard m,
          (∏ i : Fin I, u i) *
            ((∏ i ∈ K, (u i)⁻¹) *
              (@ite ℝ (K ∈ twoTreeFinset G) (Classical.propDecidable _)
                (twoTreeMomentum G K q ^ 2) 0)) =
            if K ∈ twoTreeFinset G then
              twoTreeMomentum G K q ^ 2 * ∏ i ∈ Finset.univ \ K, u i
            else 0 := by
      intro K _
      have hprod_eq :
          (∏ i : Fin I, u i) * (∏ i ∈ K, (u i)⁻¹) = ∏ i ∈ Finset.univ \ K, u i := by
        have huniv : (Finset.univ : Finset (Fin I)) = (Finset.univ \ K) ∪ K := by
          ext i
          by_cases hi : i ∈ K <;> simp
        have hdisj : Disjoint (Finset.univ \ K) K := disjoint_sdiff_self_left
        have hprod_ne : (∏ i ∈ K, u i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hu i
        calc (∏ i : Fin I, u i) * (∏ i ∈ K, (u i)⁻¹)
            = ((∏ i ∈ Finset.univ \ K, u i) * (∏ i ∈ K, u i)) * (∏ i ∈ K, u i)⁻¹ := by
              rw [← Finset.prod_union hdisj, ← huniv, Finset.prod_inv_distrib]
          _ = ∏ i ∈ Finset.univ \ K, u i := mul_inv_cancel_right₀ hprod_ne _
      by_cases hK2 : K ∈ twoTreeFinset G
      · simp only [hK2, ↓reduceIte]
        rw [← mul_assoc, hprod_eq, mul_comm]
      · simp only [hK2, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, symanzikVTree_def]
    refine Finset.sum_congr ?_ fun K _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    ext K
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      mem_twoTreeFinset]
    refine ⟨And.right, fun ⟨hHF, hHC⟩ ↦ ⟨?_, ⟨hHF, hHC⟩⟩⟩
    have hV : V(G.restrictGraph K).ncard = m + 2 := by
      rw [G.restrictGraph_vertexSet, Set.ncard_univ, Nat.card_fin]
    have hE : E(G.restrictGraph K).ncard = K.card := by
      rw [G.restrictGraph_edgeSet, Set.ncard_coe_finset]
    have hid := hHF.ncard_vertexSet_eq_ncard_edgeSet_add_componentCount
    omega

/-- **Adjugate 2-Tree Identity**: for every oriented multigraph `G`, nonzero Schwinger parameters
`u_i ≠ 0`, and external momenta `q : Fin n → E` in any real inner product space `E`,
`(∏ i, u_i) * ∑ v₁, ∑ v₂, ⟪q_{v₁}, q_{v₂}⟫ * adjugate(d_G(u))_{v₁, v₂} = symanzikVTree G u q`. -/
theorem prod_mul_sum_inner_adjugate_eq_symanzikVTree
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I)) {u : Fin I → ℝ} (hu : ∀ i, u i ≠ 0)
    (q : Fin n → E) :
    (∏ i : Fin I, u i) *
        ∑ v₁ : Fin n, ∑ v₂ : Fin n,
          inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u).adjugate v₁ v₂ =
      symanzikVTree G u q := by
  classical
  let S : Submodule ℝ E := Submodule.span ℝ (Set.range q)
  let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range q)
  let b := stdOrthonormalBasis ℝ S
  let d := Module.finrank ℝ S
  let qS : Fin n → S := fun v ↦ ⟨q v, Submodule.subset_span (Set.mem_range_self v)⟩
  let c : Fin d → Fin n → ℝ := fun α v ↦ b.repr (qS v) α
  have hinner : ∀ v₁ v₂ : Fin n,
      inner ℝ (q v₁) (q v₂) = ∑ α : Fin d, c α v₁ * c α v₂ := by
    intro v₁ v₂
    have h1 : inner ℝ (q v₁) (q v₂) = inner ℝ (qS v₁) (qS v₂) := rfl
    rw [h1, ← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, c]
    refine Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  have hnorm : ∀ K : Finset (Fin I),
      ‖twoTreeMomentum G K q‖ ^ 2 = ∑ α : Fin d, twoTreeMomentum G K (c α) ^ 2 := by
    intro K
    let wS : S := ∑ v ∈ twoTreeComponent G K, qS v
    have hw_coe : (wS : E) = twoTreeMomentum G K q := by
      simp [wS, twoTreeMomentum_def, qS]
    have hrepr : ∀ α : Fin d, b.repr wS α = twoTreeMomentum G K (c α) := fun α ↦ by
      simp [wS, map_sum, twoTreeMomentum_def, c]
    have hnorm_wS : ‖(wS : E)‖ = ‖wS‖ := rfl
    rw [← hw_coe, hnorm_wS, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hrepr α, Real.norm_eq_abs, sq_abs]
  have hLHS :
      (∏ i : Fin I, u i) *
          ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u).adjugate v₁ v₂ =
        ∑ α : Fin d,
          (∏ i : Fin I, u i) * dotProduct (c α) ((reducedLaplacian G u).adjugate *ᵥ c α) := by
    simp_rw [hinner, Finset.sum_mul]
    have hswap1 : ∀ v₁ : Fin n,
        (∑ v₂ : Fin n, ∑ α : Fin d,
          c α v₁ * c α v₂ * (reducedLaplacian G u).adjugate v₁ v₂) =
          ∑ α : Fin d, ∑ v₂ : Fin n,
            c α v₁ * c α v₂ * (reducedLaplacian G u).adjugate v₁ v₂ :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap1]
    rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset (Fin d))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ by ring
  have hRHS : symanzikVTree G u q = ∑ α : Fin d, symanzikVTree G u (c α) := by
    simp_rw [symanzikVTree_def, hnorm, Finset.sum_mul, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_comm
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  exact prod_mul_dotProduct_adjugate_eq_symanzikVTree G hu (c α)

/-- Equivalence between `symanzikV G u q` and the adjugate quadratic form whenever `G` contains a
spanning 1-tree and `∀ i, 0 < u i`. -/
theorem symanzikV_eq_prod_mul_sum_inner_adjugate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (hconn : (spanningTreeFinset G).Nonempty) {u : Fin I → ℝ} (hu : ∀ i, 0 < u i)
    (q : Fin n → E) :
    symanzikV G u q =
      (∏ i : Fin I, u i) *
        ∑ v₁ : Fin n, ∑ v₂ : Fin n,
          inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u).adjugate v₁ v₂ := by
  have hpos : (reducedLaplacian G u).PosDef := posDef_reducedLaplacian G hconn hu
  have hdet : (reducedLaplacian G u).det ≠ 0 := hpos.det_pos.ne'
  have hinv : (reducedLaplacian G u)⁻¹ =
      (reducedLaplacian G u).det⁻¹ • (reducedLaplacian G u).adjugate := by
    rw [Matrix.inv_def]
    simp [Ring.inverse, hdet]
  rw [symanzikV_def, symanzikU_def, hinv]
  have hsum :
      (∑ v₁ : Fin n, ∑ v₂ : Fin n,
          inner ℝ (q v₁) (q v₂) *
            ((reducedLaplacian G u).det⁻¹ • (reducedLaplacian G u).adjugate) v₁ v₂) =
        (reducedLaplacian G u).det⁻¹ *
          ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u).adjugate v₁ v₂ := by
    simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ by ring
  rw [hsum]
  calc ((∏ i : Fin I, u i) * (reducedLaplacian G u).det) *
        ((reducedLaplacian G u).det⁻¹ *
          ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u).adjugate v₁ v₂)
      = (∏ i : Fin I, u i) * ((reducedLaplacian G u).det * (reducedLaplacian G u).det⁻¹) *
          ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u).adjugate v₁ v₂ := by ring
    _ = (∏ i : Fin I, u i) *
          ∑ v₁ : Fin n, ∑ v₂ : Fin n,
            inner ℝ (q v₁) (q v₂) * (reducedLaplacian G u).adjugate v₁ v₂ := by
        rw [mul_inv_cancel₀ hdet, mul_one]

/-- **Second Symanzik Polynomial 2-Tree Equivalence
(`` = ``)**:
for every oriented multigraph `G` admitting a spanning 1-tree, strictly positive Schwinger
parameters `0 < u_i`, and external momenta `q : Fin n → E` in a real inner product space `E`,
`V(q; u) = ∑_{K ∈ 2-trees} ‖Q_K‖² ∏_{i ∉ K} u_i`. -/
theorem symanzikV_eq_symanzikVTree
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : DirectedMultigraph (Fin (n + 1)) (Fin I))
    (hconn : (spanningTreeFinset G).Nonempty) {u : Fin I → ℝ} (hu : ∀ i, 0 < u i)
    (q : Fin n → E) :
    symanzikV G u q = symanzikVTree G u q :=
  (symanzikV_eq_prod_mul_sum_inner_adjugate G hconn hu q).trans
    (prod_mul_sum_inner_adjugate_eq_symanzikVTree G (fun i ↦ (hu i).ne') q)

end SymanzikTwoTree

end Papers.arxiv_2105_14425
