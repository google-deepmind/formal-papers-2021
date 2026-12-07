module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michał Białończyk, Fernando Javier Gómez-Ruiz, Adolfo del Campo,
"Uhlmann Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite
Temperature: Exact Results", arXiv:2105.05055 (v2), https://arxiv.org/abs/2105.05055,
New J. Phys. 23, 093033 (2021), https://doi.org/10.1088/1367-2630/ac23f0.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05055.CARAlgebra
public import Papers.arxiv_2105_05055.XYGibbsState

/-!
# Fock Vacuum and Mode-Graded Fock Basis Unitaries

This module constructs unit Fock vacua for finite CAR families and the unitary mode-graded Fock
representations identifying the positive- and negative-parity momentum quadratic Hamiltonians with
`xyPosSectorHamiltonian` and `xyNegSectorHamiltonian` from Section 2 (``) and
Section 3 (``, Example 1) of Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann
Fidelity and Fidelity Susceptibility for Integrable Spin Chains at Finite Temperature: Exact
Results*, New J. Phys. 23, 093033 (2021) (`arXiv:2105.05055v2`).

## Main declarations

* `Papers.arxiv_2105_05055.IsCARFamily.exists_unit_vacuum_of_nonempty`,
  `Papers.arxiv_2105_05055.IsCARFamily.exists_unit_vacuum`: existence of a unit Fock vacuum
  annihilated by all mode operators of any finite CAR family.
* `Papers.arxiv_2105_05055.posFermionHamiltonian`,
  `Papers.arxiv_2105_05055.posFermionHamiltonian_eq_bogoliubov`,
  `Papers.arxiv_2105_05055.posFockUnitary`,
  `Papers.arxiv_2105_05055.posFockUnitary_unitary`,
  `Papers.arxiv_2105_05055.posFockUnitary_conj_carTotalParity`,
  `Papers.arxiv_2105_05055.posFockUnitary_conj_posFermionHamiltonian`: positive-sector
  momentum-space quadratic fermion Hamiltonian and Fock basis unitary.
* `Papers.arxiv_2105_05055.negFermionHamiltonian`,
  `Papers.arxiv_2105_05055.negFermionHamiltonian_eq_bogoliubov`,
  `Papers.arxiv_2105_05055.negFockUnitary`,
  `Papers.arxiv_2105_05055.negFockUnitary_unitary`,
  `Papers.arxiv_2105_05055.negFockUnitary_conj_carTotalParity`,
  `Papers.arxiv_2105_05055.negFockUnitary_conj_negFermionHamiltonian`: negative-sector
  momentum-space quadratic fermion Hamiltonian and Fock basis unitary.

## Source correspondence

* Section 2 (``) and Section 3 (``, Example 1):
  `IsCARFamily.exists_unit_vacuum`, `posFermionHamiltonian`, `posFermionHamiltonian_eq_bogoliubov`,
  `posFockUnitary`, `posFockUnitary_conj_carTotalParity`,
  `posFockUnitary_conj_posFermionHamiltonian`, `negFermionHamiltonian`,
  `negFermionHamiltonian_eq_bogoliubov`, `negFockUnitary`, `negFockUnitary_conj_carTotalParity`,
  `negFockUnitary_conj_negFermionHamiltonian`.

## Formalization Notes

None in this module (see `JordanWigner` for the real-space and momentum-space pairing sign errata).
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.arxiv_2105_05055

/-! ### 4. Fock Vacuum and Mode-Graded Fock Basis Unitaries -/

section FockBasis

private lemma normalize_unit_vec {n : Type*} [Fintype n] {v : n → ℂ} (hv : v ≠ 0) :
    ∃ Ω : n → ℂ, star Ω ⬝ᵥ Ω = 1 ∧ ∃ a : ℂ, Ω = a • v := by
  have hre_pos : 0 < (star v ⬝ᵥ v).re := by
    have hsum : (star v ⬝ᵥ v).re = ∑ x : n, Complex.normSq (v x) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
    rw [hsum]
    by_contra hle
    push Not at hle
    have h0 := le_antisymm hle (Finset.sum_nonneg fun x _ ↦ Complex.normSq_nonneg (v x))
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ Complex.normSq_nonneg (v x)).mp h0
    exact hv (funext fun x ↦ Complex.normSq_eq_zero.mp (hall x (Finset.mem_univ x)))
  have him0 : (star v ⬝ᵥ v).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum]
    exact Finset.sum_eq_zero fun x _ ↦ by rw [mul_comm, Complex.mul_conj, Complex.ofReal_im]
  have hdot_eq : star v ⬝ᵥ v = ((star v ⬝ᵥ v).re : ℂ) :=
    Complex.ext rfl (by rw [him0, Complex.ofReal_im])
  let r : ℝ := (Real.sqrt (star v ⬝ᵥ v).re)⁻¹
  refine ⟨(r : ℂ) • v, ?_, (r : ℂ), rfl⟩
  rw [star_smul, smul_dotProduct, dotProduct_smul, hdot_eq, Complex.star_def,
    Complex.conj_ofReal, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  have hr : r * r * (star v ⬝ᵥ v).re = 1 := by
    dsimp only [r]
    rw [← mul_inv, Real.mul_self_sqrt hre_pos.le, inv_mul_cancel₀ hre_pos.ne']
  exact_mod_cast hr

/-- Every finite CAR family `c : ι → Matrix n n ℂ` on a nonempty space `n` admits a unit Fock
vacuum vector `Ω : n → ℂ` satisfying `star Ω ⬝ᵥ Ω = 1` and `∀ i, c i *ᵥ Ω = 0`. -/
theorem IsCARFamily.exists_unit_vacuum_of_nonempty {n ι : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [Finite ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) :
    ∃ Ω : n → ℂ, star Ω ⬝ᵥ Ω = 1 ∧ ∀ i : ι, c i *ᵥ Ω = 0 := by
  let : Fintype ι := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, ∃ v : n → ℂ, v ≠ 0 ∧ ∀ i ∈ s, c i *ᵥ v = 0 by
    obtain ⟨v, hv0, hvac⟩ := this Finset.univ
    obtain ⟨Ω, hunit, a, rfl⟩ := normalize_unit_vec hv0
    exact ⟨a • v, hunit, fun i ↦ by
      rw [Matrix.mulVec_smul, hvac i (Finset.mem_univ i), smul_zero]⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
      let x₀ : n := Classical.arbitrary n
      refine ⟨Pi.single x₀ 1, ?_, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      intro h0
      have := congrFun h0 x₀
      simp at this
  | insert a s ha ih =>
      obtain ⟨v, hv0, hvs⟩ := ih
      by_cases hav : c a *ᵥ v = 0
      · exact ⟨v, hv0, fun i hi ↦ by
          rcases Finset.mem_insert.mp hi with rfl | his
          · exact hav
          · exact hvs i his⟩
      · refine ⟨c a *ᵥ v, hav, fun i hi ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · rw [Matrix.mulVec_mulVec, hc.mul_self i, Matrix.zero_mulVec]
        · rw [Matrix.mulVec_mulVec, hc.mul_eq_neg_mul i a, Matrix.neg_mulVec,
            ← Matrix.mulVec_mulVec, hvs i his, Matrix.mulVec_zero, neg_zero]

/-- Any `IsCARFamily c` on `n` with `Fintype.card n = 2 ^ Fintype.card ι` admits a unit Fock
vacuum vector `Ω : n → ℂ` satisfying `star Ω ⬝ᵥ Ω = 1` and `∀ i, c i *ᵥ Ω = 0`. -/
theorem IsCARFamily.exists_unit_vacuum {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ Fintype.card ι) :
    ∃ Ω : n → ℂ, star Ω ⬝ᵥ Ω = 1 ∧ ∀ i : ι, c i *ᵥ Ω = 0 := by
  have hne : Nonempty n := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  exact hc.exists_unit_vacuum_of_nonempty

private lemma conjTranspose_mulVec_dotProduct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : m → ℂ) (v : n → ℂ) :
    star (Aᴴ *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (A *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private lemma mulVec_dotProduct_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) :
    star u ⬝ᵥ (Aᴴ *ᵥ v) = star (A *ᵥ u) ⬝ᵥ v := by
  simpa only [Matrix.conjTranspose_conjTranspose] using
    (conjTranspose_mulVec_dotProduct Aᴴ u v).symm

private lemma unitary_of_orthonormal_rows {α n : Type*} [Fintype α] [DecidableEq α]
    [Fintype n] [DecidableEq n] (hcard : Fintype.card α = Fintype.card n)
    (basis : α → n → ℂ)
    (horth : ∀ x y : α, star (basis x) ⬝ᵥ basis y = if x = y then 1 else 0) :
    let U : Matrix α n ℂ := Matrix.of fun x a ↦ star (basis x a)
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 := by
  intro U
  have hUU : U * Uᴴ = 1 := by
    ext x y
    simp only [U, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_star,
      Matrix.one_apply]
    exact horth x y
  refine ⟨hUU, ?_⟩
  let e : α ≃ n := Fintype.equivOfCardEq hcard
  let A : Matrix n n ℂ := U.submatrix e.symm id
  let B : Matrix n n ℂ := Uᴴ.submatrix id e.symm
  have hAB : A * B = 1 := by
    ext a b
    have h := congr_fun₂ hUU (e.symm a) (e.symm b)
    simpa [A, B, Matrix.mul_apply, Matrix.one_apply, e.symm.injective.eq_iff] using h
  have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
  ext a b
  have h := congr_fun₂ hBA a b
  simp only [B, A, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h ⊢
  rw [← h]
  exact (Equiv.sum_comp e.symm fun x ↦ Uᴴ a x * U x b).symm

private lemma conj_eq_of_action_on_rows {α n : Type*} [Fintype α] [DecidableEq α] [Fintype n]
    (basis : α → n → ℂ) (U : Matrix α n ℂ) (hU_def : U = Matrix.of fun x a ↦ star (basis x a))
    (hUU : U * Uᴴ = 1) (H : Matrix n n ℂ) (M : Matrix α α ℂ)
    (hact : ∀ y : α, H *ᵥ basis y = ∑ x : α, M x y • basis x) :
    U * H * Uᴴ = M := by
  have hentry (x y : α) : (U * H * Uᴴ) x y = star (basis x) ⬝ᵥ (H *ᵥ basis y) := by
    simp only [hU_def, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_star,
      dotProduct, Pi.star_apply, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_assoc _ _ _
  have horth (x y : α) : star (basis x) ⬝ᵥ basis y = if x = y then 1 else 0 := by
    have h := congr_fun₂ hUU x y
    simpa [hU_def, Matrix.mul_apply, Matrix.one_apply, dotProduct] using h
  ext x y
  rw [hentry x y, hact y, dotProduct_sum]
  have hsum : (∑ z : α, star (basis x) ⬝ᵥ (M z y • basis z)) =
      ∑ z : α, if x = z then M z y else 0 :=
    Finset.sum_congr rfl fun z _ ↦ by
      rw [dotProduct_smul, horth x z, smul_eq_mul]
      split_ifs <;> simp
  rw [hsum, Finset.sum_ite_eq Finset.univ x]
  simp

private lemma carTotalParity_mulVec_vacuum {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    {Ω : n → ℂ} (hvac : ∀ i : ι, c i *ᵥ Ω = 0) :
    carTotalParity hc *ᵥ Ω = Ω := by
  rw [carTotalParity_def]
  suffices ∀ (s : Finset ι) (comm), s.noncommProd (carModeParity c) comm *ᵥ Ω = Ω from
    this Finset.univ _
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert a s ha ih =>
      intro comm
      rw [Finset.noncommProd_insert_of_notMem s a (carModeParity c) comm ha,
        ← Matrix.mulVec_mulVec, ih, carModeParity_def, Matrix.sub_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hvac a, Matrix.mulVec_zero, smul_zero,
        sub_zero]

/-! #### 4.1 Single-Mode and Pair-Mode Fock Building Blocks -/

private def pairModeCreator {n : Type*} [Fintype n] [DecidableEq n] (ck cmk : Matrix n n ℂ) :
    Fin 2 ⊕ Fin 2 → Matrix n n ℂ
  | Sum.inl i => if i = 0 then 1 else ckᴴ * cmkᴴ
  | Sum.inr i => if i = 0 then ckᴴ else cmkᴴ

private def singleModeCreator {n : Type*} [DecidableEq n] (c0 : Matrix n n ℂ) :
    Fin 1 ⊕ Fin 1 → Matrix n n ℂ
  | Sum.inl _ => 1
  | Sum.inr _ => c0ᴴ

private lemma pairModeCreator_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {ck cmk : Matrix n n ℂ}
    (hc : IsCARFamily (fun b : Fin 2 ↦ if b = 0 then ck else cmk))
    {u v : n → ℂ} (hck_u : ck *ᵥ u = 0) (hcmk_u : cmk *ᵥ u = 0)
    (hck_v : ck *ᵥ v = 0) (hcmk_v : cmk *ᵥ v = 0)
    (s t : Fin 2 ⊕ Fin 2) :
    star (pairModeCreator ck cmk s *ᵥ u) ⬝ᵥ (pairModeCreator ck cmk t *ᵥ v) =
      if s = t then star u ⬝ᵥ v else 0 := by
  have hcc1 : ck * ckᴴ = 1 - ckᴴ * ck :=
    eq_sub_of_add_eq (by simpa using hc.mul_conjTranspose_self 0)
  have hcc2 : cmk * cmkᴴ = 1 - cmkᴴ * cmk :=
    eq_sub_of_add_eq (by simpa using hc.mul_conjTranspose_self 1)
  have hcross1 : ck * cmkᴴ = -(cmkᴴ * ck) := by
    simpa using hc.mul_conjTranspose_of_ne (by decide : (0 : Fin 2) ≠ 1)
  have hcross2 : cmk * ckᴴ = -(ckᴴ * cmk) := by
    simpa using hc.mul_conjTranspose_of_ne (by decide : (1 : Fin 2) ≠ 0)
  have h1_ck : ck *ᵥ (ckᴴ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hcc1, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hck_v, Matrix.mulVec_zero, sub_zero]
  have h1_cmk : cmk *ᵥ (cmkᴴ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hcc2, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hcmk_v, Matrix.mulVec_zero, sub_zero]
  have hcross_ck : ck *ᵥ (cmkᴴ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hcross1, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hck_v,
      Matrix.mulVec_zero, neg_zero]
  have hcross_cmk : cmk *ᵥ (ckᴴ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hcross2, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hcmk_v,
      Matrix.mulVec_zero, neg_zero]
  have hpair_ck : ck *ᵥ ((ckᴴ * cmkᴴ) *ᵥ v) = cmkᴴ *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcc1, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hcross_ck, Matrix.mulVec_zero, sub_zero]
  have hpair_cmk : cmk *ᵥ ((ckᴴ * cmkᴴ) *ᵥ v) = -(ckᴴ *ᵥ v) := by
    rw [← Matrix.mulVec_mulVec v ckᴴ cmkᴴ, Matrix.mulVec_mulVec _ cmk ckᴴ, hcross2,
      Matrix.neg_mulVec, ← Matrix.mulVec_mulVec _ ckᴴ cmk, h1_cmk]
  rcases s with a | a <;> fin_cases a <;> rcases t with b | b <;> fin_cases b <;>
    simp only [pairModeCreator, Fin.zero_eta, Fin.mk_one, Fin.isValue, zero_ne_one, one_ne_zero,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Matrix.one_mulVec]
  · rw [← Matrix.mulVec_mulVec, mulVec_dotProduct_conjTranspose ck, hck_u, star_zero,
      zero_dotProduct]
  · rw [mulVec_dotProduct_conjTranspose ck, hck_u, star_zero, zero_dotProduct]
  · rw [mulVec_dotProduct_conjTranspose cmk, hcmk_u, star_zero, zero_dotProduct]
  · rw [← Matrix.mulVec_mulVec, conjTranspose_mulVec_dotProduct ck, hck_v, dotProduct_zero]
  · rw [← Matrix.mulVec_mulVec u ckᴴ cmkᴴ, conjTranspose_mulVec_dotProduct ck, hpair_ck,
      conjTranspose_mulVec_dotProduct cmk, h1_cmk]
  · rw [← Matrix.mulVec_mulVec u ckᴴ cmkᴴ, conjTranspose_mulVec_dotProduct ck, h1_ck,
      conjTranspose_mulVec_dotProduct cmk, hcmk_v, dotProduct_zero]
  · rw [← Matrix.mulVec_mulVec u ckᴴ cmkᴴ, conjTranspose_mulVec_dotProduct ck, hcross_ck,
      dotProduct_zero]
  · rw [conjTranspose_mulVec_dotProduct ck, hck_v, dotProduct_zero]
  · rw [conjTranspose_mulVec_dotProduct ck, hpair_ck, mulVec_dotProduct_conjTranspose cmk,
      hcmk_u, star_zero, zero_dotProduct]
  · rw [conjTranspose_mulVec_dotProduct ck, h1_ck]
  · rw [conjTranspose_mulVec_dotProduct ck, hcross_ck, dotProduct_zero]
  · rw [conjTranspose_mulVec_dotProduct cmk, hcmk_v, dotProduct_zero]
  · rw [conjTranspose_mulVec_dotProduct cmk, hpair_cmk, dotProduct_neg,
      mulVec_dotProduct_conjTranspose ck, hck_u, star_zero, zero_dotProduct, neg_zero]
  · rw [conjTranspose_mulVec_dotProduct cmk, hcross_cmk, dotProduct_zero]
  · rw [conjTranspose_mulVec_dotProduct cmk, h1_cmk]

private lemma singleModeCreator_dotProduct {n : Type*} [Fintype n] [DecidableEq n]
    {c0 : Matrix n n ℂ} (hc0 : c0 * c0ᴴ + c0ᴴ * c0 = 1)
    {u v : n → ℂ} (hu : c0 *ᵥ u = 0) (hv : c0 *ᵥ v = 0)
    (s t : Fin 1 ⊕ Fin 1) :
    star (singleModeCreator c0 s *ᵥ u) ⬝ᵥ (singleModeCreator c0 t *ᵥ v) =
      if s = t then star u ⬝ᵥ v else 0 := by
  have h1 : c0 *ᵥ (c0ᴴ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, eq_sub_of_add_eq hc0, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
  rcases s with a | a <;> fin_cases a <;> rcases t with b | b <;> fin_cases b <;>
    simp only [singleModeCreator, reduceCtorEq, ↓reduceIte, Matrix.one_mulVec]
  · rw [mulVec_dotProduct_conjTranspose c0, hu, star_zero, zero_dotProduct]
  · rw [conjTranspose_mulVec_dotProduct c0, hv, dotProduct_zero]
  · rw [conjTranspose_mulVec_dotProduct c0, h1]

private lemma carPairHamiltonian_commute_other_pair {n ι : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) {i₁ i₂ j₁ j₂ : ι}
    (h11 : i₁ ≠ j₁) (h12 : i₁ ≠ j₂) (h21 : i₂ ≠ j₁) (h22 : i₂ ≠ j₂)
    (γ g k : ℝ) (s : Fin 2 ⊕ Fin 2) :
    Commute (carPairHamiltonian γ g k (c i₁) (c i₂)) (pairModeCreator (c j₁) (c j₂) s) := by
  have hcomm_create (d : Matrix n n ℂ)
      (hd1 : c i₁ * d = -(d * c i₁)) (hd2 : c i₂ * d = -(d * c i₂))
      (hd1' : (c i₁)ᴴ * d = -(d * (c i₁)ᴴ)) (hd2' : (c i₂)ᴴ * d = -(d * (c i₂)ᴴ)) :
      Commute (carPairHamiltonian γ g k (c i₁) (c i₂)) d := by
    have hc1 : Commute ((c i₁)ᴴ * c i₁) d := by
      rw [Commute, SemiconjBy, Matrix.mul_assoc, hd1, Matrix.mul_neg, ← Matrix.mul_assoc,
        hd1', neg_mul, neg_neg, Matrix.mul_assoc]
    have hc2 : Commute (c i₂ * (c i₂)ᴴ) d := by
      rw [Commute, SemiconjBy, Matrix.mul_assoc, hd2', Matrix.mul_neg, ← Matrix.mul_assoc,
        hd2, neg_mul, neg_neg, Matrix.mul_assoc]
    have hc3 : Commute ((c i₁)ᴴ * (c i₂)ᴴ) d := by
      rw [Commute, SemiconjBy, Matrix.mul_assoc, hd2', Matrix.mul_neg, ← Matrix.mul_assoc,
        hd1', neg_mul, neg_neg, Matrix.mul_assoc]
    have hc4 : Commute (c i₂ * c i₁) d := by
      rw [Commute, SemiconjBy, Matrix.mul_assoc, hd1, Matrix.mul_neg, ← Matrix.mul_assoc,
        hd2, neg_mul, neg_neg, Matrix.mul_assoc]
    rw [carPairHamiltonian_def]
    exact ((hc1.sub_left hc2).smul_left _).add_left ((hc3.add_left hc4).smul_left _)
  have hc_j1 := hcomm_create (c j₁)ᴴ (hc.mul_conjTranspose_of_ne h11)
    (hc.mul_conjTranspose_of_ne h21) (hc.conjTranspose_mul_eq_neg i₁ j₁)
    (hc.conjTranspose_mul_eq_neg i₂ j₁)
  have hc_j2 := hcomm_create (c j₂)ᴴ (hc.mul_conjTranspose_of_ne h12)
    (hc.mul_conjTranspose_of_ne h22) (hc.conjTranspose_mul_eq_neg i₁ j₂)
    (hc.conjTranspose_mul_eq_neg i₂ j₂)
  rcases s with a | a <;> fin_cases a <;> simp only [pairModeCreator, Fin.zero_eta, Fin.mk_one,
    Fin.isValue, one_ne_zero, ↓reduceIte]
  · exact Commute.one_right _
  · exact hc_j1.mul_right hc_j2
  · exact hc_j1
  · exact hc_j2

private lemma carPairHamiltonian_commute_singleModeCreator {n ι : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) {i₁ i₂ j₀ : ι}
    (h1 : i₁ ≠ j₀) (h2 : i₂ ≠ j₀) (γ g k : ℝ) (s : Fin 1 ⊕ Fin 1) :
    Commute (carPairHamiltonian γ g k (c i₁) (c i₂)) (singleModeCreator (c j₀) s) := by
  have h := carPairHamiltonian_commute_other_pair hc h1 h1 h2 h2 γ g k
  rcases s with _ | _
  · exact Commute.one_right _
  · simpa [singleModeCreator, pairModeCreator] using h (Sum.inr 0)

private lemma carBoundaryHamiltonian_commute_singleModeCreator {n ι : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) {i₀ j₀ : ι}
    (hne : i₀ ≠ j₀) (ε : ℝ) (s : Fin 1 ⊕ Fin 1) :
    Commute (carBoundaryHamiltonian ε (c i₀)) (singleModeCreator (c j₀) s) := by
  rcases s with _ | _
  · exact Commute.one_right _
  · have hd : c i₀ * (c j₀)ᴴ = -((c j₀)ᴴ * c i₀) := hc.mul_conjTranspose_of_ne hne
    have hd' : (c i₀)ᴴ * (c j₀)ᴴ = -((c j₀)ᴴ * (c i₀)ᴴ) := hc.conjTranspose_mul_eq_neg i₀ j₀
    have hc1 : Commute ((c i₀)ᴴ * c i₀) ((c j₀)ᴴ) := by
      rw [Commute, SemiconjBy, Matrix.mul_assoc, hd, Matrix.mul_neg, ← Matrix.mul_assoc, hd',
        neg_mul, neg_neg, Matrix.mul_assoc]
    have hc2 : Commute (c i₀ * (c i₀)ᴴ) ((c j₀)ᴴ) := by
      rw [Commute, SemiconjBy, Matrix.mul_assoc, hd', Matrix.mul_neg, ← Matrix.mul_assoc, hd,
        neg_mul, neg_neg, Matrix.mul_assoc]
    rw [carBoundaryHamiltonian_def, singleModeCreator]
    exact (hc1.sub_left hc2).smul_left _

private lemma carPairHamiltonian_mulVec_pairModeCreator {n : Type*} [Fintype n] [DecidableEq n]
    {ck cmk : Matrix n n ℂ}
    (hc : IsCARFamily (fun b : Fin 2 ↦ if b = 0 then ck else cmk))
    {v : n → ℂ} (hck : ck *ᵥ v = 0) (hcmk : cmk *ᵥ v = 0)
    (γ g k : ℝ) (s : Fin 2 ⊕ Fin 2) :
    carPairHamiltonian γ g k ck cmk *ᵥ (pairModeCreator ck cmk s *ᵥ v) =
      ∑ t : Fin 2 ⊕ Fin 2,
        xyModeHamiltonian γ g k t s • (pairModeCreator ck cmk t *ᵥ v) := by
  have hck2' : ckᴴ * ckᴴ = 0 := by simpa using hc.conjTranspose_mul_conjTranspose_self 0
  have hcmk2' : cmkᴴ * cmkᴴ = 0 := by simpa using hc.conjTranspose_mul_conjTranspose_self 1
  have hantic' : cmkᴴ * ckᴴ = -(ckᴴ * cmkᴴ) := by simpa using hc.conjTranspose_mul_eq_neg 1 0
  have hcc1 : ck * ckᴴ = 1 - ckᴴ * ck :=
    eq_sub_of_add_eq (by simpa using hc.mul_conjTranspose_self 0)
  have hcc2 : cmk * cmkᴴ = 1 - cmkᴴ * cmk :=
    eq_sub_of_add_eq (by simpa using hc.mul_conjTranspose_self 1)
  have hcross1 : ck * cmkᴴ = -(cmkᴴ * ck) := by
    simpa using hc.mul_conjTranspose_of_ne (by decide : (0 : Fin 2) ≠ 1)
  have hcross2 : cmk * ckᴴ = -(ckᴴ * cmk) := by
    simpa using hc.mul_conjTranspose_of_ne (by decide : (1 : Fin 2) ≠ 0)
  have h1_ck : ck *ᵥ (ckᴴ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hcc1, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hck, Matrix.mulVec_zero, sub_zero]
  have h1_cmk : cmk *ᵥ (cmkᴴ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, hcc2, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      hcmk, Matrix.mulVec_zero, sub_zero]
  have hcross_ck : ck *ᵥ (cmkᴴ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hcross1, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hck,
      Matrix.mulVec_zero, neg_zero]
  have hcross_cmk : cmk *ᵥ (ckᴴ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hcross2, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hcmk,
      Matrix.mulVec_zero, neg_zero]
  have hpair_ck : ck *ᵥ ((ckᴴ * cmkᴴ) *ᵥ v) = cmkᴴ *ᵥ v := by
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcc1, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hcross_ck, Matrix.mulVec_zero, sub_zero]
  have hpair_ann : (cmk * ck) *ᵥ ((ckᴴ * cmkᴴ) *ᵥ v) = v := by
    rw [← Matrix.mulVec_mulVec, hpair_ck, h1_cmk]
  have hpair_cre : (ckᴴ * cmkᴴ) *ᵥ ((ckᴴ * cmkᴴ) *ᵥ v) = 0 := by
    have hmat : (ckᴴ * cmkᴴ) * (ckᴴ * cmkᴴ) = 0 := by
      calc (ckᴴ * cmkᴴ) * (ckᴴ * cmkᴴ)
          = ckᴴ * (cmkᴴ * ckᴴ) * cmkᴴ := by simp [Matrix.mul_assoc]
        _ = -((ckᴴ * ckᴴ) * cmkᴴ * cmkᴴ) := by rw [hantic']; simp [Matrix.mul_assoc]
        _ = 0 := by rw [hck2']; simp
    rw [Matrix.mulVec_mulVec, hmat, Matrix.zero_mulVec]
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two, carPairHamiltonian_def,
    xyModeHamiltonian_def]
  rcases s with a | a <;> fin_cases a
  · simp only [Fin.zero_eta, Fin.isValue, one_ne_zero, ↓reduceIte, pairModeCreator,
      Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, hck, h1_cmk, Matrix.mulVec_zero, zero_sub, add_zero,
      parityModeMatrix_apply_inl_inl, parityModeMatrix_apply_inr_inl,
      xyModeHamiltonianPosBlock_apply, zero_smul, smul_neg]
    ext b; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; push_cast; ring
  · have hcmk_cre : cmkᴴ *ᵥ ((ckᴴ * cmkᴴ) *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hantic', neg_mul, Matrix.mul_assoc, hcmk2',
        Matrix.mul_zero, neg_zero, Matrix.zero_mulVec]
    have hlhs1 : (ckᴴ * ck - cmk * cmkᴴ) *ᵥ ((ckᴴ * cmkᴴ) *ᵥ v) = (ckᴴ * cmkᴴ) *ᵥ v := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec _ ckᴴ ck, hpair_ck,
        ← Matrix.mulVec_mulVec _ cmk cmkᴴ, hcmk_cre, Matrix.mulVec_zero, sub_zero,
        Matrix.mulVec_mulVec]
    have hlhs2 : (ckᴴ * cmkᴴ + cmk * ck) *ᵥ ((ckᴴ * cmkᴴ) *ᵥ v) = v := by
      rw [Matrix.add_mulVec, hpair_cre, hpair_ann, zero_add]
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, pairModeCreator,
      Matrix.one_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, hlhs1, hlhs2,
      parityModeMatrix_apply_inl_inl, parityModeMatrix_apply_inr_inl,
      xyModeHamiltonianPosBlock_apply, zero_smul, add_zero]
    ext b; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  · have hcmk_ck : cmk *ᵥ (cmkᴴ *ᵥ (ckᴴ *ᵥ v)) = ckᴴ *ᵥ v := by
      rw [Matrix.mulVec_mulVec, hcc2, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
        hcross_cmk, Matrix.mulVec_zero, sub_zero]
    have hlhs1 : (ckᴴ * ck - cmk * cmkᴴ) *ᵥ (ckᴴ *ᵥ v) = 0 := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec _ ckᴴ ck, h1_ck,
        ← Matrix.mulVec_mulVec _ cmk cmkᴴ, hcmk_ck, sub_self]
    have hlhs2 : (ckᴴ * cmkᴴ + cmk * ck) *ᵥ (ckᴴ *ᵥ v) = 0 := by
      have hcre0 : (ckᴴ * cmkᴴ) *ᵥ (ckᴴ *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hantic', Matrix.mul_neg, ← Matrix.mul_assoc,
          hck2', Matrix.zero_mul, neg_zero, Matrix.zero_mulVec]
      rw [Matrix.add_mulVec, hcre0, ← Matrix.mulVec_mulVec _ cmk ck, h1_ck, hcmk, add_zero]
    simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, pairModeCreator, Matrix.add_mulVec,
      Matrix.smul_mulVec, hlhs1, hlhs2, smul_zero, add_zero, parityModeMatrix_apply_inl_inr,
      parityModeMatrix_apply_inr_inr, Matrix.zero_apply, zero_smul]
  · have hcmk2_v : (ckᴴ * cmkᴴ) *ᵥ (cmkᴴ *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hcmk2', Matrix.mul_zero, Matrix.zero_mulVec]
    have hlhs1 : (ckᴴ * ck - cmk * cmkᴴ) *ᵥ (cmkᴴ *ᵥ v) = 0 := by
      have hcmk_cre : cmkᴴ *ᵥ (cmkᴴ *ᵥ v) = 0 := by
        rw [Matrix.mulVec_mulVec, hcmk2', Matrix.zero_mulVec]
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec _ ckᴴ ck, hcross_ck, Matrix.mulVec_zero,
        ← Matrix.mulVec_mulVec _ cmk cmkᴴ, hcmk_cre, Matrix.mulVec_zero, sub_zero]
    have hlhs2 : (ckᴴ * cmkᴴ + cmk * ck) *ᵥ (cmkᴴ *ᵥ v) = 0 := by
      rw [Matrix.add_mulVec, hcmk2_v, ← Matrix.mulVec_mulVec _ cmk ck, hcross_ck,
        Matrix.mulVec_zero, add_zero]
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, pairModeCreator,
      Matrix.add_mulVec, Matrix.smul_mulVec, hlhs1, hlhs2, smul_zero, add_zero,
      parityModeMatrix_apply_inl_inr, parityModeMatrix_apply_inr_inr, Matrix.zero_apply,
      zero_smul]

private lemma carBoundaryHamiltonian_mulVec_singleModeCreator {n : Type*} [Fintype n]
    [DecidableEq n] {c0 : Matrix n n ℂ} (hc0 : c0 * c0ᴴ + c0ᴴ * c0 = 1) (hc02 : c0ᴴ * c0ᴴ = 0)
    {v : n → ℂ} (hv : c0 *ᵥ v = 0) (ε : ℝ) (s : Fin 1 ⊕ Fin 1) :
    carBoundaryHamiltonian ε c0 *ᵥ (singleModeCreator c0 s *ᵥ v) =
      ∑ t : Fin 1 ⊕ Fin 1,
        (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (-ε : ℂ)) 0 0
          (Matrix.of fun _ _ : Fin 1 ↦ (ε : ℂ))) t s • (singleModeCreator c0 t *ᵥ v) := by
  have h1 : c0 *ᵥ (c0ᴴ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, eq_sub_of_add_eq hc0, Matrix.sub_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, sub_zero]
  have hcre2 : c0ᴴ *ᵥ (c0ᴴ *ᵥ v) = 0 := by
    rw [Matrix.mulVec_mulVec, hc02, Matrix.zero_mulVec]
  rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one, carBoundaryHamiltonian_def]
  rcases s with a | a <;> fin_cases a
  · simp only [singleModeCreator, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, hv, h1, Matrix.mulVec_zero, zero_sub, smul_neg,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Matrix.zero_apply,
      zero_smul, add_zero, neg_smul]
  · simp only [singleModeCreator, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, h1, hcre2, Matrix.mulVec_zero, sub_zero,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.zero_apply,
      zero_smul, zero_add]

private lemma carTotalParity_mul_pairModeCreator {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c) (i₁ i₂ : ι)
    (s : Fin 2 ⊕ Fin 2) :
    carTotalParity hc * pairModeCreator (c i₁) (c i₂) s =
      (if s.isRight then (-1 : ℂ) else 1) •
        (pairModeCreator (c i₁) (c i₂) s * carTotalParity hc) := by
  rcases s with a | a <;> fin_cases a <;>
    simp only [pairModeCreator, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
      Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, one_smul, neg_smul]
  · rw [Matrix.mul_one, Matrix.one_mul]
  · calc carTotalParity hc * ((c i₁)ᴴ * (c i₂)ᴴ)
        = (carTotalParity hc * (c i₁)ᴴ) * (c i₂)ᴴ := by rw [Matrix.mul_assoc]
      _ = -((c i₁)ᴴ * (carTotalParity hc * (c i₂)ᴴ)) := by
            rw [hc.carTotalParity_mul_create, neg_mul, Matrix.mul_assoc]
      _ = ((c i₁)ᴴ * (c i₂)ᴴ) * carTotalParity hc := by
            rw [hc.carTotalParity_mul_create, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
  · exact hc.carTotalParity_mul_create i₁
  · exact hc.carTotalParity_mul_create i₂

private lemma carTotalParity_mul_singleModeCreator {n ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    (i : ι) (s : Fin 1 ⊕ Fin 1) :
    carTotalParity hc * singleModeCreator (c i) s =
      (if s.isRight then (-1 : ℂ) else 1) • (singleModeCreator (c i) s * carTotalParity hc) := by
  rcases s with a | a <;> fin_cases a <;>
    simp only [singleModeCreator, Sum.isRight_inl, Sum.isRight_inr, Bool.false_eq_true, ↓reduceIte,
      one_smul, neg_smul]
  · rw [Matrix.mul_one, Matrix.one_mul]
  · exact hc.carTotalParity_mul_create i

private lemma sum_subsystemLift_smul_eq_sum_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {V : Type*} [AddCommMonoid V] [Module ℂ V]
    (j : ι) (M : Matrix (α j) (α j) ℂ) (y : ∀ i, α i) (f : (∀ i, α i) → V) :
    ∑ x : ∀ i, α i, Matrix.subsystemLift j M x y • f x =
      ∑ t : α j, M t (y j) • f (Function.update y j t) := by
  rw [← Equiv.sum_comp (Matrix.piSplitRight j α).symm, Fintype.sum_prod_type]
  let τ₀ : ∀ r : {r : ι // r ≠ j}, α r := fun r ↦ y r.1
  have hsum : (∑ τ : ∀ r : {r : ι // r ≠ j}, α r, ∑ t : α j,
        Matrix.subsystemLift j M ((Matrix.piSplitRight j α).symm (τ, t)) y •
          f ((Matrix.piSplitRight j α).symm (τ, t))) =
      ∑ τ, if τ = τ₀ then ∑ t : α j, M t (y j) • f (Function.update y j t) else 0 := by
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    by_cases hτ : τ = τ₀
    · subst hτ
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hupd : (Matrix.piSplitRight j α).symm (τ₀, t) = Function.update y j t := by
        ext r
        by_cases hr : r = j
        · subst hr; simp [Function.update_self]
        · simp [hr, τ₀]
      rw [hupd, Matrix.subsystemLift_apply,
        ite_eq_left_iff.mpr fun h ↦ (h fun r hr ↦ Function.update_of_ne hr t y).elim,
        Function.update_self]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hτ h).elim]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : ¬∀ r, r ≠ j → (Matrix.piSplitRight j α).symm (τ, t) r = y r := by
        intro hall; apply hτ; ext r; simpa [r.2] using hall r.1 r.2
      rw [Matrix.subsystemLift_apply, ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_smul]
  rw [hsum, Finset.sum_ite_eq' Finset.univ τ₀]
  simp

/-! #### 4.2 Generic Pair-Stack Fock Words (Shared by Positive and Negative Sectors) -/

private def pairStackWord {M : ℕ} {n ι : Type*} [Fintype n] [DecidableEq n]
    (c : ι → Matrix n n ℂ) (idxL idxR : Fin M → ι) (x : Fin M → Fin 2 ⊕ Fin 2) :
    ∀ k : ℕ, k ≤ M → Matrix n n ℂ
  | 0, _ => 1
  | k + 1, hk =>
      pairModeCreator (c (idxL ⟨k, hk⟩)) (c (idxR ⟨k, hk⟩)) (x ⟨k, hk⟩) *
        pairStackWord c idxL idxR x k (Nat.le_of_succ_le hk)

private lemma pairStackWord_annihilate {M : ℕ} {n ι : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    (idxL idxR : Fin M → ι) {Ω : n → ℂ} (hvac : ∀ p : ι, c p *ᵥ Ω = 0)
    (x : Fin M → Fin 2 ⊕ Fin 2) (k : ℕ) (hk : k ≤ M) (p : ι)
    (hp : ∀ r : Fin k, p ≠ idxL ⟨r.1, r.2.trans_le hk⟩ ∧ p ≠ idxR ⟨r.1, r.2.trans_le hk⟩) :
    c p *ᵥ (pairStackWord c idxL idxR x k hk *ᵥ Ω) = 0 := by
  induction k with
  | zero =>
      simp only [pairStackWord, Matrix.one_mulVec]
      exact hvac p
  | succ k ih =>
      rw [pairStackWord, ← Matrix.mulVec_mulVec]
      obtain ⟨hne1, hne2⟩ := hp ⟨k, Nat.lt_succ_self k⟩
      have h1 := hc.mul_conjTranspose_of_ne hne1
      have h2 := hc.mul_conjTranspose_of_ne hne2
      have hih := ih (Nat.le_of_succ_le hk) fun r ↦ hp ⟨r.1, Nat.lt_succ_of_lt r.2⟩
      rcases x ⟨k, hk⟩ with a | a <;> fin_cases a <;>
        simp only [pairModeCreator, Fin.zero_eta, Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
          Matrix.one_mulVec]
      · exact hih
      · rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (c p), h1, Matrix.neg_mulVec,
          ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (c p), h2, Matrix.neg_mulVec,
          ← Matrix.mulVec_mulVec, hih, Matrix.mulVec_zero, neg_zero, Matrix.mulVec_zero, neg_zero]
      · rw [Matrix.mulVec_mulVec, h1, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hih,
          Matrix.mulVec_zero, neg_zero]
      · rw [Matrix.mulVec_mulVec, h2, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hih,
          Matrix.mulVec_zero, neg_zero]

private lemma pairStackWord_orthonormal {M : ℕ} {n ι : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    (idxL idxR : Fin M → ι)
    (hL : Function.Injective idxL) (hR : Function.Injective idxR) (hLR : ∀ a b, idxL a ≠ idxR b)
    {Ω : n → ℂ} (hunit : star Ω ⬝ᵥ Ω = 1) (hvac : ∀ p : ι, c p *ᵥ Ω = 0)
    (k : ℕ) (hk : k ≤ M) (x y : Fin M → Fin 2 ⊕ Fin 2) :
    star (pairStackWord c idxL idxR x k hk *ᵥ Ω) ⬝ᵥ (pairStackWord c idxL idxR y k hk *ᵥ Ω) =
      if ∀ r : Fin k, x ⟨r.1, r.2.trans_le hk⟩ = y ⟨r.1, r.2.trans_le hk⟩ then 1 else 0 := by
  induction k with
  | zero => simp [pairStackWord, hunit]
  | succ k ih =>
      rw [pairStackWord, pairStackWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hannL (z : Fin M → Fin 2 ⊕ Fin 2) :
          c (idxL ⟨k, hk⟩) *ᵥ (pairStackWord c idxL idxR z k (Nat.le_of_succ_le hk) *ᵥ Ω) = 0 :=
        pairStackWord_annihilate hc idxL idxR hvac z k (Nat.le_of_succ_le hk) _ fun r ↦
          ⟨fun h ↦ (Nat.ne_of_lt r.2) (Fin.ext_iff.mp (hL h)).symm, fun h ↦ hLR _ _ h⟩
      have hannR (z : Fin M → Fin 2 ⊕ Fin 2) :
          c (idxR ⟨k, hk⟩) *ᵥ (pairStackWord c idxL idxR z k (Nat.le_of_succ_le hk) *ᵥ Ω) = 0 :=
        pairStackWord_annihilate hc idxL idxR hvac z k (Nat.le_of_succ_le hk) _ fun r ↦
          ⟨fun h ↦ hLR _ _ h.symm, fun h ↦ (Nat.ne_of_lt r.2) (Fin.ext_iff.mp (hR h)).symm⟩
      rw [pairModeCreator_dotProduct (hc.pair_of_ne (hLR _ _)) (hannL x) (hannR x)
        (hannL y) (hannR y), ih (Nat.le_of_succ_le hk)]
      by_cases htop : x ⟨k, hk⟩ = y ⟨k, hk⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ (h htop).elim]
        by_cases hrest : ∀ r : Fin k, x ⟨r.1, r.2.trans_le (Nat.le_of_succ_le hk)⟩ =
            y ⟨r.1, r.2.trans_le (Nat.le_of_succ_le hk)⟩
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hrest).elim, ite_eq_left_iff.mpr]
          intro hnot
          refine (hnot fun r ↦ ?_).elim
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ r.2) with hr | hr
          · have hfin : (⟨r.1, r.2.trans_le hk⟩ : Fin M) = ⟨k, hk⟩ := Fin.ext hr
            simpa only [hfin] using htop
          · exact hrest ⟨r.1, hr⟩
        · rw [ite_eq_right_iff.mpr fun h ↦ (hrest h).elim, ite_eq_right_iff.mpr]
          intro hall; exact (hrest fun r ↦ hall ⟨r.1, Nat.lt_succ_of_lt r.2⟩).elim
      · rw [ite_eq_right_iff.mpr fun h ↦ (htop h).elim, ite_eq_right_iff.mpr]
        intro hall; exact (htop (hall ⟨k, Nat.lt_succ_self k⟩)).elim

private lemma carTotalParity_mulVec_pairStackWord {M : ℕ} {n ι : Type*} [Fintype n]
    [DecidableEq n] [Fintype ι] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    (idxL idxR : Fin M → ι) {Ω : n → ℂ} (hvac : ∀ p : ι, c p *ᵥ Ω = 0)
    (x : Fin M → Fin 2 ⊕ Fin 2) (k : ℕ) (hk : k ≤ M) :
    carTotalParity hc *ᵥ (pairStackWord c idxL idxR x k hk *ᵥ Ω) =
      (∏ r : Fin k, if (x ⟨r.1, r.2.trans_le hk⟩).isRight then (-1 : ℂ) else 1) •
        (pairStackWord c idxL idxR x k hk *ᵥ Ω) := by
  induction k with
  | zero =>
      simp only [pairStackWord, Matrix.one_mulVec, Finset.univ_eq_empty, Finset.prod_empty,
        one_smul]
      exact carTotalParity_mulVec_vacuum hc hvac
  | succ k ih =>
      rw [pairStackWord, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (carTotalParity hc),
        carTotalParity_mul_pairModeCreator hc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        ih (Nat.le_of_succ_le hk), Matrix.mulVec_smul, smul_smul, Fin.prod_univ_castSucc]
      congr 1
      simp only [Fin.val_castSucc, Fin.val_last]
      ring

private lemma pairStackWord_update_of_ge {M : ℕ} {n ι : Type*} [Fintype n] [DecidableEq n]
    (c : ι → Matrix n n ℂ) (idxL idxR : Fin M → ι) (y : Fin M → Fin 2 ⊕ Fin 2)
    (j : Fin M) (t : Fin 2 ⊕ Fin 2) (k : ℕ) (hk : k ≤ M) (hj : k ≤ j.1) :
    pairStackWord c idxL idxR (Function.update y j t) k hk = pairStackWord c idxL idxR y k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hne : (⟨k, hk⟩ : Fin M) ≠ j := fun h ↦ by
        have hk_eq : k = j.1 := congrArg Fin.val h
        omega
      rw [pairStackWord, pairStackWord, Function.update_of_ne hne,
        ih (Nat.le_of_succ_le hk) (by omega)]

private lemma carPairHamiltonian_mulVec_pairStackWord {M : ℕ} {n ι : Type*} [Fintype n]
    [DecidableEq n] [DecidableEq ι] {c : ι → Matrix n n ℂ} (hc : IsCARFamily c)
    (idxL idxR : Fin M → ι)
    (hL : Function.Injective idxL) (hR : Function.Injective idxR) (hLR : ∀ a b, idxL a ≠ idxR b)
    {Ω : n → ℂ} (hvac : ∀ p : ι, c p *ᵥ Ω = 0)
    (γ g κ : ℝ) (j : Fin M) (y : Fin M → Fin 2 ⊕ Fin 2) (k : ℕ) (hk : k ≤ M) (hj : j.1 < k) :
    carPairHamiltonian γ g κ (c (idxL j)) (c (idxR j)) *ᵥ
        (pairStackWord c idxL idxR y k hk *ᵥ Ω) =
      ∑ t : Fin 2 ⊕ Fin 2,
        xyModeHamiltonian γ g κ t (y j) •
          (pairStackWord c idxL idxR (Function.update y j t) k hk *ᵥ Ω) := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with hjk | hjk
      · have hj_eq : j = ⟨k, hk⟩ := Fin.ext hjk
        subst hj_eq
        rw [pairStackWord, ← Matrix.mulVec_mulVec]
        have hannL : c (idxL ⟨k, hk⟩) *ᵥ
            (pairStackWord c idxL idxR y k (Nat.le_of_succ_le hk) *ᵥ Ω) = 0 :=
          pairStackWord_annihilate hc idxL idxR hvac y k (Nat.le_of_succ_le hk) _ fun r ↦
            ⟨fun h ↦ (Nat.ne_of_lt r.2) (Fin.ext_iff.mp (hL h)).symm, fun h ↦ hLR _ _ h⟩
        have hannR : c (idxR ⟨k, hk⟩) *ᵥ
            (pairStackWord c idxL idxR y k (Nat.le_of_succ_le hk) *ᵥ Ω) = 0 :=
          pairStackWord_annihilate hc idxL idxR hvac y k (Nat.le_of_succ_le hk) _ fun r ↦
            ⟨fun h ↦ hLR _ _ h.symm, fun h ↦ (Nat.ne_of_lt r.2) (Fin.ext_iff.mp (hR h)).symm⟩
        rw [carPairHamiltonian_mulVec_pairModeCreator (hc.pair_of_ne (hLR _ _)) hannL hannR]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [pairStackWord, Function.update_self,
          pairStackWord_update_of_ge c idxL idxR y ⟨k, hk⟩ t k (Nat.le_of_succ_le hk) le_rfl,
          ← Matrix.mulVec_mulVec]
      · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ (Nat.ne_of_lt hjk) (Fin.ext_iff.mp h)
        have hcomm := carPairHamiltonian_commute_other_pair hc
          (fun h ↦ hne (hL h)) (hLR _ _) (fun h ↦ hLR _ _ h.symm) (fun h ↦ hne (hR h))
          γ g κ (y ⟨k, hk⟩)
        rw [pairStackWord, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm.eq,
          ← Matrix.mulVec_mulVec, ih (Nat.le_of_succ_le hk) hjk, Matrix.mulVec_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Matrix.mulVec_smul, pairStackWord, Function.update_of_ne hne.symm,
          ← Matrix.mulVec_mulVec]

/-! #### 4.3 Positive-Parity Momentum Quadratic Hamiltonian and Fock Basis Unitary -/

/-- Repaired Hermitian momentum-space quadratic fermion Hamiltonian on the positive-parity momentum
grid $\mathbf{k}^+$:
$H^+_{\mathrm{ferm}}(\gamma, g) = \sum_{j \in \mathrm{Fin}\,m} \mathrm{carPairHamiltonian}\;
\gamma\;g\;k_j\;c_{+k_j}\;c_{-k_j}$. -/
def posFermionHamiltonian (m : ℕ) {n : Type*} [Fintype n] (γ g : ℝ)
    (c : FullPosMomentumIdx m → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ j : Fin m, carPairHamiltonian γ g (posMomentum m j) (c (Sum.inl j)) (c (Sum.inr j))

/-- Definitional expansion of `posFermionHamiltonian`. -/
theorem posFermionHamiltonian_def (m : ℕ) {n : Type*} [Fintype n] (γ g : ℝ)
    (c : FullPosMomentumIdx m → Matrix n n ℂ) :
    posFermionHamiltonian m γ g c =
      ∑ j : Fin m, carPairHamiltonian γ g (posMomentum m j) (c (Sum.inl j)) (c (Sum.inr j)) := by
  rfl

/-- Bogoliubov quasiparticle form of `posFermionHamiltonian`. -/
theorem posFermionHamiltonian_eq_bogoliubov (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (γ g : ℝ) {c : FullPosMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c) :
    posFermionHamiltonian m γ g c =
      ∑ j : Fin m,
        let k := posMomentum m j
        let ϑ := xyBogoliubovAngle γ g k
        let γk := bogoliubovAnnihilatorPos ϑ (c (Sum.inl j)) (c (Sum.inr j))
        let γmk := bogoliubovAnnihilatorNeg ϑ (c (Sum.inl j)) (c (Sum.inr j))
        ((2 * xyModeEnergy γ g k : ℝ) : ℂ) • (γkᴴ * γk + γmkᴴ * γmk - 1) := by
  rw [posFermionHamiltonian_def]
  exact Finset.sum_congr rfl fun j _ ↦
    carPairHamiltonian_eq_bogoliubov
      (cos_xyBogoliubovAngle_mul_xyModeEnergy γ g (posMomentum m j))
      (sin_xyBogoliubovAngle_mul_xyModeEnergy γ g (posMomentum m j))
      (hc.pair_of_ne Sum.inl_ne_inr)

/-- Positive-sector Fock basis unitary constructed from an `IsCARFamily` on `FullPosMomentumIdx m`
when `Fintype.card n = 2 ^ (2 * m)`. -/
def posFockUnitary (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    {c : FullPosMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ (2 * m)) :
    Matrix (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2)) n ℂ :=
  let hcard' : Fintype.card n = 2 ^ Fintype.card (FullPosMomentumIdx m) := by
    rw [hcard, Fintype.card_sum, Fintype.card_fin, two_mul]
  let Ω : n → ℂ := (hc.exists_unit_vacuum hcard').choose
  Matrix.of fun x a ↦ star ((pairStackWord c Sum.inl Sum.inr x m le_rfl *ᵥ Ω) a)

/-- Unitarity (`U * Uᴴ = 1` and `Uᴴ * U = 1`) of `posFockUnitary m hc hcard`. -/
theorem posFockUnitary_unitary (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    {c : FullPosMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ (2 * m)) :
    posFockUnitary m hc hcard * (posFockUnitary m hc hcard)ᴴ = 1 ∧
      (posFockUnitary m hc hcard)ᴴ * posFockUnitary m hc hcard = 1 := by
  have hcard' : Fintype.card n = 2 ^ Fintype.card (FullPosMomentumIdx m) := by
    rw [hcard, Fintype.card_sum, Fintype.card_fin, two_mul]
  set Ω : n → ℂ := (hc.exists_unit_vacuum hcard').choose
  obtain ⟨hunit, hvac⟩ := (hc.exists_unit_vacuum hcard').choose_spec
  have hcard_idx :
      Fintype.card (ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2)) =
        Fintype.card n := by
    rw [hcard, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_fin, show (2 + 2 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  refine unitary_of_orthonormal_rows hcard_idx
    (fun x ↦ pairStackWord c Sum.inl Sum.inr x m le_rfl *ᵥ Ω) fun x y ↦ ?_
  rw [pairStackWord_orthonormal hc Sum.inl Sum.inr Sum.inl_injective Sum.inr_injective
    (fun _ _ ↦ Sum.inl_ne_inr) hunit hvac m le_rfl x y]
  have heq : (∀ r : Fin m, x ⟨r.1, r.2.trans_le le_rfl⟩ = y ⟨r.1, r.2.trans_le le_rfl⟩) ↔
      x = y := ⟨fun h ↦ funext fun r ↦ h r, fun h _ ↦ congrFun h _⟩
  simp [heq]

/-- Conjugating `carTotalParity hc` by `posFockUnitary m hc hcard` yields `totalParityGrading`. -/
theorem posFockUnitary_conj_carTotalParity (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    {c : FullPosMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ (2 * m)) :
    posFockUnitary m hc hcard * carTotalParity hc * (posFockUnitary m hc hcard)ᴴ =
      totalParityGrading := by
  have hcard' : Fintype.card n = 2 ^ Fintype.card (FullPosMomentumIdx m) := by
    rw [hcard, Fintype.card_sum, Fintype.card_fin, two_mul]
  let Ω : n → ℂ := (hc.exists_unit_vacuum hcard').choose
  have hvac : ∀ p : FullPosMomentumIdx m, c p *ᵥ Ω = 0 :=
    (hc.exists_unit_vacuum hcard').choose_spec.2
  refine conj_eq_of_action_on_rows (fun x ↦ pairStackWord c Sum.inl Sum.inr x m le_rfl *ᵥ Ω)
    (posFockUnitary m hc hcard) rfl (posFockUnitary_unitary m hc hcard).1
    (carTotalParity hc) totalParityGrading fun y ↦ ?_
  rw [carTotalParity_mulVec_pairStackWord hc Sum.inl Sum.inr hvac y m le_rfl]
  have hcongr : (∑ x : ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2),
        totalParityGrading x y • (pairStackWord c Sum.inl Sum.inr x m le_rfl *ᵥ Ω)) =
      ∑ x, if x = y then configParitySign y •
        (pairStackWord c Sum.inl Sum.inr y m le_rfl *ᵥ Ω) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases h : x = y <;> simp [totalParityGrading_apply, h]
  rw [hcongr, Finset.sum_ite_eq' Finset.univ y]
  simp [configParitySign_def]

/-- Conjugating `posFermionHamiltonian m γ g c` by `posFockUnitary m hc hcard` yields
`xyPosSectorHamiltonian m γ g`. -/
theorem posFockUnitary_conj_posFermionHamiltonian (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (γ g : ℝ) {c : FullPosMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ (2 * m)) :
    posFockUnitary m hc hcard * posFermionHamiltonian m γ g c * (posFockUnitary m hc hcard)ᴴ =
      xyPosSectorHamiltonian m γ g := by
  have hcard' : Fintype.card n = 2 ^ Fintype.card (FullPosMomentumIdx m) := by
    rw [hcard, Fintype.card_sum, Fintype.card_fin, two_mul]
  let Ω : n → ℂ := (hc.exists_unit_vacuum hcard').choose
  have hvac : ∀ p : FullPosMomentumIdx m, c p *ᵥ Ω = 0 :=
    (hc.exists_unit_vacuum hcard').choose_spec.2
  refine conj_eq_of_action_on_rows (fun x ↦ pairStackWord c Sum.inl Sum.inr x m le_rfl *ᵥ Ω)
    (posFockUnitary m hc hcard) rfl (posFockUnitary_unitary m hc hcard).1
    (posFermionHamiltonian m γ g c) (xyPosSectorHamiltonian m γ g) fun y ↦ ?_
  rw [posFermionHamiltonian_def, Matrix.sum_mulVec, xyPosSectorHamiltonian_def,
    Matrix.multiKroneckerSum_def]
  have hrhs : (∑ x : ParityTensorIdx (fun _ : Fin m ↦ Fin 2) (fun _ : Fin m ↦ Fin 2),
        (∑ j : Fin m, Matrix.subsystemLift j (xyModeHamiltonian γ g (posMomentum m j))) x y •
          (pairStackWord c Sum.inl Sum.inr x m le_rfl *ᵥ Ω)) =
      ∑ j : Fin m, ∑ x,
        Matrix.subsystemLift j (xyModeHamiltonian γ g (posMomentum m j)) x y •
          (pairStackWord c Sum.inl Sum.inr x m le_rfl *ᵥ Ω) := by
    simp_rw [Matrix.sum_apply, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [carPairHamiltonian_mulVec_pairStackWord hc Sum.inl Sum.inr Sum.inl_injective
      Sum.inr_injective (fun _ _ ↦ Sum.inl_ne_inr) hvac γ g (posMomentum m j) j y m le_rfl j.2,
    sum_subsystemLift_smul_eq_sum_update j _ y
      (fun x ↦ pairStackWord c Sum.inl Sum.inr x m le_rfl *ᵥ Ω)]

/-! #### 4.4 Negative-Parity Momentum Quadratic Hamiltonian and Fock Basis Unitary -/

/-- Repaired Hermitian momentum-space quadratic fermion Hamiltonian on the negative-parity
momentum set $\mathbf{K}^- = \mathbf{k}^- \cup (-\mathbf{k}^-) \cup \{0, \pi\}$. -/
def negFermionHamiltonian (m : ℕ) {n : Type*} [Fintype n] (γ g : ℝ)
    (c : FullNegMomentumIdx m → Matrix n n ℂ) : Matrix n n ℂ :=
  (∑ j : Fin (m - 1),
      carPairHamiltonian γ g (negMomentum m j)
        (c (Sum.inl (Sum.inl j))) (c (Sum.inl (Sum.inr j)))) +
    carBoundaryHamiltonian (g - 1) (c (Sum.inr false)) +
    carBoundaryHamiltonian (g + 1) (c (Sum.inr true))

/-- Definitional expansion of `negFermionHamiltonian`. -/
theorem negFermionHamiltonian_def (m : ℕ) {n : Type*} [Fintype n] (γ g : ℝ)
    (c : FullNegMomentumIdx m → Matrix n n ℂ) :
    negFermionHamiltonian m γ g c =
      (∑ j : Fin (m - 1),
          carPairHamiltonian γ g (negMomentum m j)
            (c (Sum.inl (Sum.inl j))) (c (Sum.inl (Sum.inr j)))) +
        carBoundaryHamiltonian (g - 1) (c (Sum.inr false)) +
        carBoundaryHamiltonian (g + 1) (c (Sum.inr true)) := by
  rfl

/-- Bogoliubov quasiparticle form of `negFermionHamiltonian`. -/
theorem negFermionHamiltonian_eq_bogoliubov (m : ℕ) {n : Type*} [Fintype n] [DecidableEq n]
    (γ g : ℝ) {c : FullNegMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c) :
    negFermionHamiltonian m γ g c =
      (∑ j : Fin (m - 1),
          let k := negMomentum m j
          let ϑ := xyBogoliubovAngle γ g k
          let γk := bogoliubovAnnihilatorPos ϑ
            (c (Sum.inl (Sum.inl j))) (c (Sum.inl (Sum.inr j)))
          let γmk := bogoliubovAnnihilatorNeg ϑ
            (c (Sum.inl (Sum.inl j))) (c (Sum.inl (Sum.inr j)))
          ((2 * xyModeEnergy γ g k : ℝ) : ℂ) • (γkᴴ * γk + γmkᴴ * γmk - 1)) +
        carBoundaryHamiltonian (g - 1) (c (Sum.inr false)) +
        carBoundaryHamiltonian (g + 1) (c (Sum.inr true)) := by
  rw [negFermionHamiltonian_def]
  congr 2
  exact Finset.sum_congr rfl fun j _ ↦
    carPairHamiltonian_eq_bogoliubov
      (cos_xyBogoliubovAngle_mul_xyModeEnergy γ g (negMomentum m j))
      (sin_xyBogoliubovAngle_mul_xyModeEnergy γ g (negMomentum m j))
      (hc.pair_of_ne (fun h ↦ Sum.inl_ne_inr (Sum.inl.inj h)))

private abbrev negIdxL (m : ℕ) (j : Fin (m - 1)) : FullNegMomentumIdx m := Sum.inl (Sum.inl j)
private abbrev negIdxR (m : ℕ) (j : Fin (m - 1)) : FullNegMomentumIdx m := Sum.inl (Sum.inr j)

private def negFullWord {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    (c : FullNegMomentumIdx m → Matrix n n ℂ)
    (x : ParityTensorIdx (NegModeDim m) (NegModeDim m)) : Matrix n n ℂ :=
  singleModeCreator (c (Sum.inr true)) (x (Sum.inr true)) *
    (singleModeCreator (c (Sum.inr false)) (x (Sum.inr false)) *
      pairStackWord c (negIdxL m) (negIdxR m) (fun j ↦ x (Sum.inl j)) (m - 1) le_rfl)

private lemma negIdxL_injective (m : ℕ) : Function.Injective (negIdxL m) :=
  fun _ _ h ↦ Sum.inl.inj (Sum.inl.inj h)

private lemma negIdxR_injective (m : ℕ) : Function.Injective (negIdxR m) :=
  fun _ _ h ↦ Sum.inr.inj (Sum.inl.inj h)

private lemma negIdxL_ne_negIdxR (m : ℕ) (a b : Fin (m - 1)) : negIdxL m a ≠ negIdxR m b :=
  fun h ↦ Sum.inl_ne_inr (Sum.inl.inj h)

private lemma negFullWord_orthonormal {m : ℕ} {n : Type*} [Fintype n] [DecidableEq n]
    {c : FullNegMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    {Ω : n → ℂ} (hunit : star Ω ⬝ᵥ Ω = 1) (hvac : ∀ p : FullNegMomentumIdx m, c p *ᵥ Ω = 0)
    (x y : ParityTensorIdx (NegModeDim m) (NegModeDim m)) :
    star (negFullWord c x *ᵥ Ω) ⬝ᵥ (negFullWord c y *ᵥ Ω) = if x = y then 1 else 0 := by
  have hann_bd (b : Bool) (z : ParityTensorIdx (NegModeDim m) (NegModeDim m)) :
      c (Sum.inr b) *ᵥ
        (pairStackWord c (negIdxL m) (negIdxR m) (fun j ↦ z (Sum.inl j)) (m - 1) le_rfl *ᵥ Ω) =
        0 :=
    pairStackWord_annihilate hc (negIdxL m) (negIdxR m) hvac (fun j ↦ z (Sum.inl j))
      (m - 1) le_rfl (Sum.inr b) fun _ ↦ ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
  have hann_true (z : ParityTensorIdx (NegModeDim m) (NegModeDim m)) :
      c (Sum.inr true) *ᵥ (singleModeCreator (c (Sum.inr false)) (z (Sum.inr false)) *ᵥ
        (pairStackWord c (negIdxL m) (negIdxR m) (fun j ↦ z (Sum.inl j)) (m - 1) le_rfl *ᵥ Ω)) =
        0 := by
    rcases z (Sum.inr false) with a | a <;> fin_cases a <;>
      simp only [singleModeCreator, Matrix.one_mulVec]
    · exact hann_bd true z
    · have htf : (Sum.inr true : FullNegMomentumIdx m) ≠ Sum.inr false :=
        fun h ↦ Bool.noConfusion (Sum.inr.inj h)
      rw [Matrix.mulVec_mulVec, hc.mul_conjTranspose_of_ne htf, Matrix.neg_mulVec,
        ← Matrix.mulVec_mulVec, hann_bd true z, Matrix.mulVec_zero, neg_zero]
  rw [negFullWord, negFullWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    singleModeCreator_dotProduct (hc.mul_conjTranspose_self _) (hann_true x) (hann_true y),
    singleModeCreator_dotProduct (hc.mul_conjTranspose_self _) (hann_bd false x) (hann_bd false y),
    pairStackWord_orthonormal hc (negIdxL m) (negIdxR m) (negIdxL_injective m)
      (negIdxR_injective m) (negIdxL_ne_negIdxR m) hunit hvac (m - 1) le_rfl]
  by_cases hxy : x = y
  · subst hxy; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (hxy h).elim]
    by_cases ht : x (Sum.inr true) = y (Sum.inr true)
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
      by_cases hf : x (Sum.inr false) = y (Sum.inr false)
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hf).elim, ite_eq_right_iff.mpr]
        intro hint; exfalso; apply hxy; funext i
        rcases i with j | (_ | _)
        · exact hint j
        · exact hf
        · exact ht
      · simp [hf]
    · simp [ht]

/-- Negative-sector Fock basis unitary constructed from an `IsCARFamily` on `FullNegMomentumIdx m`
for `0 < m` when `Fintype.card n = 2 ^ (2 * m)`. -/
def negFockUnitary (m : ℕ) (hm : 0 < m) {n : Type*} [Fintype n] [DecidableEq n]
    {c : FullNegMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ (2 * m)) :
    Matrix (ParityTensorIdx (NegModeDim m) (NegModeDim m)) n ℂ :=
  let hcard' : Fintype.card n = 2 ^ Fintype.card (FullNegMomentumIdx m) := by
    rw [hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    congr 1; omega
  let Ω : n → ℂ := (hc.exists_unit_vacuum hcard').choose
  Matrix.of fun x a ↦ star ((negFullWord c x *ᵥ Ω) a)

/-- Unitarity (`U * Uᴴ = 1` and `Uᴴ * U = 1`) of `negFockUnitary m hm hc hcard`. -/
theorem negFockUnitary_unitary (m : ℕ) (hm : 0 < m) {n : Type*} [Fintype n] [DecidableEq n]
    {c : FullNegMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ (2 * m)) :
    negFockUnitary m hm hc hcard * (negFockUnitary m hm hc hcard)ᴴ = 1 ∧
      (negFockUnitary m hm hc hcard)ᴴ * negFockUnitary m hm hc hcard = 1 := by
  have hcard' : Fintype.card n = 2 ^ Fintype.card (FullNegMomentumIdx m) := by
    rw [hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    congr 1; omega
  let Ω : n → ℂ := (hc.exists_unit_vacuum hcard').choose
  obtain ⟨hunit, hvac⟩ := (hc.exists_unit_vacuum hcard').choose_spec
  have hcard_idx :
      Fintype.card (ParityTensorIdx (NegModeDim m) (NegModeDim m)) = Fintype.card n := by
    rw [hcard, Fintype.card_pi, Fintype.prod_sum_type, Fintype.prod_bool]
    simp only [Fintype.card_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc (2 + 2) ^ (m - 1) * ((1 + 1) * (1 + 1))
        = (2 ^ 2) ^ (m - 1) * 2 ^ 2 := by norm_num
      _ = 2 ^ (2 * (m - 1) + 2) := by rw [← pow_mul, ← pow_add]
      _ = 2 ^ (2 * m) := by congr 1; omega
  exact unitary_of_orthonormal_rows hcard_idx (fun x ↦ negFullWord c x *ᵥ Ω)
    (negFullWord_orthonormal hc hunit hvac)

/-- Conjugating `carTotalParity hc` by `negFockUnitary m hm hc hcard` yields
`totalParityGrading`. -/
theorem negFockUnitary_conj_carTotalParity (m : ℕ) (hm : 0 < m) {n : Type*} [Fintype n]
    [DecidableEq n] {c : FullNegMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ (2 * m)) :
    negFockUnitary m hm hc hcard * carTotalParity hc * (negFockUnitary m hm hc hcard)ᴴ =
      totalParityGrading := by
  have hcard' : Fintype.card n = 2 ^ Fintype.card (FullNegMomentumIdx m) := by
    rw [hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    congr 1; omega
  let Ω : n → ℂ := (hc.exists_unit_vacuum hcard').choose
  have hvac : ∀ p : FullNegMomentumIdx m, c p *ᵥ Ω = 0 :=
    (hc.exists_unit_vacuum hcard').choose_spec.2
  refine conj_eq_of_action_on_rows (fun x ↦ negFullWord c x *ᵥ Ω)
    (negFockUnitary m hm hc hcard) rfl (negFockUnitary_unitary m hm hc hcard).1
    (carTotalParity hc) totalParityGrading fun y ↦ ?_
  have hact : carTotalParity hc *ᵥ (negFullWord c y *ᵥ Ω) =
      configParitySign y • (negFullWord c y *ᵥ Ω) := by
    rw [negFullWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ (carTotalParity hc), carTotalParity_mul_singleModeCreator hc,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec _ (carTotalParity hc),
      carTotalParity_mul_singleModeCreator hc, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      carTotalParity_mulVec_pairStackWord hc (negIdxL m) (negIdxR m) hvac
        (fun j ↦ y (Sum.inl j)) (m - 1) le_rfl,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, smul_smul, smul_smul]
    congr 1
    rw [configParitySign_def, Fintype.prod_sum_type, Fintype.prod_bool]
    ring
  rw [hact]
  have hcongr : (∑ x : ParityTensorIdx (NegModeDim m) (NegModeDim m),
        totalParityGrading x y • (negFullWord c x *ᵥ Ω)) =
      ∑ x, if x = y then configParitySign y • (negFullWord c y *ᵥ Ω) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by by_cases h : x = y <;> simp [totalParityGrading_apply, h]
  rw [hcongr, Finset.sum_ite_eq' Finset.univ y]
  simp

/-- Conjugating `negFermionHamiltonian m γ g c` by `negFockUnitary m hm hc hcard` yields
`xyNegSectorHamiltonian m γ g`. -/
theorem negFockUnitary_conj_negFermionHamiltonian (m : ℕ) (hm : 0 < m) {n : Type*} [Fintype n]
    [DecidableEq n] (γ g : ℝ) {c : FullNegMomentumIdx m → Matrix n n ℂ} (hc : IsCARFamily c)
    (hcard : Fintype.card n = 2 ^ (2 * m)) :
    negFockUnitary m hm hc hcard * negFermionHamiltonian m γ g c *
        (negFockUnitary m hm hc hcard)ᴴ =
      xyNegSectorHamiltonian m γ g := by
  have hcard' : Fintype.card n = 2 ^ Fintype.card (FullNegMomentumIdx m) := by
    rw [hcard, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    congr 1; omega
  let Ω : n → ℂ := (hc.exists_unit_vacuum hcard').choose
  have hvac : ∀ p : FullNegMomentumIdx m, c p *ᵥ Ω = 0 :=
    (hc.exists_unit_vacuum hcard').choose_spec.2
  have hft : (Sum.inr false : FullNegMomentumIdx m) ≠ Sum.inr true :=
    fun h ↦ Bool.noConfusion (Sum.inr.inj h)
  have htf : (Sum.inr true : FullNegMomentumIdx m) ≠ Sum.inr false := hft.symm
  have hft_m : (Sum.inr false : NegModeIdx m) ≠ Sum.inr true :=
    fun h ↦ Bool.noConfusion (Sum.inr.inj h)
  have htf_m : (Sum.inr true : NegModeIdx m) ≠ Sum.inr false := hft_m.symm
  refine conj_eq_of_action_on_rows (fun x ↦ negFullWord c x *ᵥ Ω)
    (negFockUnitary m hm hc hcard) rfl (negFockUnitary_unitary m hm hc hcard).1
    (negFermionHamiltonian m γ g c) (xyNegSectorHamiltonian m γ g) fun y ↦ ?_
  rw [negFermionHamiltonian_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.sum_mulVec,
    xyNegSectorHamiltonian_def, Matrix.multiKroneckerSum_def]
  have hrhs : (∑ x : ParityTensorIdx (NegModeDim m) (NegModeDim m),
        (∑ i : NegModeIdx m,
          Matrix.subsystemLift i (Matrix.fromBlocks
            (xyNegModeHamPosBlock m γ g i) 0 0 (xyNegModeHamNegBlock m g i))) x y •
          (negFullWord c x *ᵥ Ω)) =
      ∑ i : NegModeIdx m, ∑ x,
        Matrix.subsystemLift i (Matrix.fromBlocks
          (xyNegModeHamPosBlock m γ g i) 0 0 (xyNegModeHamNegBlock m g i)) x y •
          (negFullWord c x *ᵥ Ω) := by
    simp_rw [Matrix.sum_apply, Finset.sum_smul]
    exact Finset.sum_comm
  rw [hrhs, Fintype.sum_sum_type, Fintype.sum_bool, add_comm
    (∑ x, Matrix.subsystemLift (Sum.inr true) _ x y • _), ← add_assoc]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc_true := carPairHamiltonian_commute_singleModeCreator hc
        (i₁ := negIdxL m j) (i₂ := negIdxR m j) (j₀ := Sum.inr true)
        Sum.inl_ne_inr Sum.inl_ne_inr γ g (negMomentum m j) (y (Sum.inr true))
      have hc_false := carPairHamiltonian_commute_singleModeCreator hc
        (i₁ := negIdxL m j) (i₂ := negIdxR m j) (j₀ := Sum.inr false)
        Sum.inl_ne_inr Sum.inl_ne_inr γ g (negMomentum m j) (y (Sum.inr false))
      have hlhs : carPairHamiltonian γ g (negMomentum m j)
            (c (negIdxL m j)) (c (negIdxR m j)) *ᵥ (negFullWord c y *ᵥ Ω) =
          ∑ t : Fin 2 ⊕ Fin 2,
            singleModeCreator (c (Sum.inr true)) (y (Sum.inr true)) *ᵥ
              (singleModeCreator (c (Sum.inr false)) (y (Sum.inr false)) *ᵥ
                (xyModeHamiltonian γ g (negMomentum m j) t (y (Sum.inl j)) •
                  (pairStackWord c (negIdxL m) (negIdxR m)
                    (Function.update (fun r ↦ y (Sum.inl r)) j t) (m - 1) le_rfl *ᵥ Ω))) := by
        rw [negFullWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec _ _ (singleModeCreator (c (Sum.inr true)) _), hc_true.eq,
          ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec _ _ (singleModeCreator (c (Sum.inr false)) _), hc_false.eq,
          ← Matrix.mulVec_mulVec,
          carPairHamiltonian_mulVec_pairStackWord hc (negIdxL m) (negIdxR m)
            (negIdxL_injective m) (negIdxR_injective m) (negIdxL_ne_negIdxR m) hvac γ g
            (negMomentum m j) j (fun r ↦ y (Sum.inl r)) (m - 1) le_rfl j.2,
          Matrix.mulVec_sum, Matrix.mulVec_sum]
      rw [hlhs, sum_subsystemLift_smul_eq_sum_update (Sum.inl j) _ y
        (fun x ↦ negFullWord c x *ᵥ Ω)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hfun_upd : (fun r : Fin (m - 1) ↦ Function.update y (Sum.inl j) t (Sum.inl r)) =
          Function.update (fun r : Fin (m - 1) ↦ y (Sum.inl r)) j t := by
        funext r; by_cases hr : r = j
        · subst hr; simp [Function.update_self]
        · simp [Function.update_of_ne hr, Function.update_of_ne (fun h ↦ hr (Sum.inl.inj h))]
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, negFullWord, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec,
        Function.update_of_ne (Sum.inr_ne_inl : (Sum.inr true : NegModeIdx m) ≠ Sum.inl j),
        Function.update_of_ne (Sum.inr_ne_inl : (Sum.inr false : NegModeIdx m) ≠ Sum.inl j),
        hfun_upd]
      congr 1
      rw [xyNegModeHamPosBlock_inl, xyNegModeHamNegBlock_inl, ← parityModeMatrix_def,
        ← xyModeHamiltonian_def]
    · have hc_true := carBoundaryHamiltonian_commute_singleModeCreator hc hft (g - 1)
        (y (Sum.inr true))
      have hann : c (Sum.inr false) *ᵥ
          (pairStackWord c (negIdxL m) (negIdxR m) (fun r ↦ y (Sum.inl r)) (m - 1) le_rfl *ᵥ Ω) =
          0 :=
        pairStackWord_annihilate hc (negIdxL m) (negIdxR m) hvac (fun r ↦ y (Sum.inl r))
          (m - 1) le_rfl (Sum.inr false) fun _ ↦ ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
      have hlhs : carBoundaryHamiltonian (g - 1) (c (Sum.inr false)) *ᵥ (negFullWord c y *ᵥ Ω) =
          ∑ t : Fin 1 ⊕ Fin 1,
            singleModeCreator (c (Sum.inr true)) (y (Sum.inr true)) *ᵥ
              ((Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (-(g - 1 : ℝ) : ℂ)) 0 0
                (Matrix.of fun _ _ : Fin 1 ↦ ((g - 1 : ℝ) : ℂ))) t (y (Sum.inr false)) •
                (singleModeCreator (c (Sum.inr false)) t *ᵥ
                  (pairStackWord c (negIdxL m) (negIdxR m)
                    (fun r ↦ y (Sum.inl r)) (m - 1) le_rfl *ᵥ Ω))) := by
        rw [negFullWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec _ _ (singleModeCreator (c (Sum.inr true)) _), hc_true.eq,
          ← Matrix.mulVec_mulVec,
          carBoundaryHamiltonian_mulVec_singleModeCreator (hc.mul_conjTranspose_self _)
            (hc.conjTranspose_mul_conjTranspose_self _) hann (g - 1) (y (Sum.inr false)),
          Matrix.mulVec_sum]
      rw [hlhs, sum_subsystemLift_smul_eq_sum_update (Sum.inr false) _ y
        (fun x ↦ negFullWord c x *ᵥ Ω)]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hfun_eq : (fun r : Fin (m - 1) ↦ Function.update y (Sum.inr false) t (Sum.inl r)) =
          fun r : Fin (m - 1) ↦ y (Sum.inl r) :=
        funext fun r ↦ Function.update_of_ne
          (Sum.inl_ne_inr : (Sum.inl r : NegModeIdx m) ≠ Sum.inr false) t y
      rw [Matrix.mulVec_smul, negFullWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Function.update_of_ne htf_m, Function.update_self (Sum.inr false) t y, hfun_eq]
      congr 1
      have hblk : Matrix.of (fun _ _ : Fin 1 ↦ (-(g - 1 : ℝ) : ℂ)) =
          Matrix.of (fun _ _ : Fin 1 ↦ ((1 - g : ℝ) : ℂ)) := by
        ext; simp only [Matrix.of_apply]; push_cast; ring
      rw [xyNegModeHamPosBlock_inr_false, xyNegModeHamNegBlock_inr_false, hblk]
  · have hann0 : c (Sum.inr true) *ᵥ
        (pairStackWord c (negIdxL m) (negIdxR m) (fun r ↦ y (Sum.inl r)) (m - 1) le_rfl *ᵥ Ω) =
        0 :=
      pairStackWord_annihilate hc (negIdxL m) (negIdxR m) hvac (fun r ↦ y (Sum.inl r))
        (m - 1) le_rfl (Sum.inr true) fun _ ↦ ⟨Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    have hann : c (Sum.inr true) *ᵥ (singleModeCreator (c (Sum.inr false)) (y (Sum.inr false)) *ᵥ
        (pairStackWord c (negIdxL m) (negIdxR m) (fun r ↦ y (Sum.inl r)) (m - 1) le_rfl *ᵥ Ω)) =
        0 := by
      rcases y (Sum.inr false) with a | a <;> fin_cases a <;>
        simp only [singleModeCreator, Matrix.one_mulVec]
      · exact hann0
      · rw [Matrix.mulVec_mulVec, hc.mul_conjTranspose_of_ne htf, Matrix.neg_mulVec,
          ← Matrix.mulVec_mulVec, hann0, Matrix.mulVec_zero, neg_zero]
    have hlhs : carBoundaryHamiltonian (g + 1) (c (Sum.inr true)) *ᵥ (negFullWord c y *ᵥ Ω) =
        ∑ t : Fin 1 ⊕ Fin 1,
          (Matrix.fromBlocks (Matrix.of fun _ _ : Fin 1 ↦ (-(g + 1 : ℝ) : ℂ)) 0 0
            (Matrix.of fun _ _ : Fin 1 ↦ ((g + 1 : ℝ) : ℂ))) t (y (Sum.inr true)) •
            (singleModeCreator (c (Sum.inr true)) t *ᵥ
              (singleModeCreator (c (Sum.inr false)) (y (Sum.inr false)) *ᵥ
                (pairStackWord c (negIdxL m) (negIdxR m)
                  (fun r ↦ y (Sum.inl r)) (m - 1) le_rfl *ᵥ Ω))) := by
      rw [negFullWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        carBoundaryHamiltonian_mulVec_singleModeCreator (hc.mul_conjTranspose_self _)
          (hc.conjTranspose_mul_conjTranspose_self _) hann (g + 1) (y (Sum.inr true))]
    rw [hlhs, sum_subsystemLift_smul_eq_sum_update (Sum.inr true) _ y
      (fun x ↦ negFullWord c x *ᵥ Ω)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hfun_eq : (fun r : Fin (m - 1) ↦ Function.update y (Sum.inr true) t (Sum.inl r)) =
        fun r : Fin (m - 1) ↦ y (Sum.inl r) :=
      funext fun r ↦ Function.update_of_ne
        (Sum.inl_ne_inr : (Sum.inl r : NegModeIdx m) ≠ Sum.inr true) t y
    rw [negFullWord, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Function.update_self (Sum.inr true) t y, Function.update_of_ne hft_m, hfun_eq]
    congr 1
    have hblk1 : Matrix.of (fun _ _ : Fin 1 ↦ (-(g + 1 : ℝ) : ℂ)) =
        Matrix.of (fun _ _ : Fin 1 ↦ ((-1 - g : ℝ) : ℂ)) := by
      ext; simp only [Matrix.of_apply]; push_cast; ring
    have hblk2 : Matrix.of (fun _ _ : Fin 1 ↦ ((g + 1 : ℝ) : ℂ)) =
        Matrix.of (fun _ _ : Fin 1 ↦ ((1 + g : ℝ) : ℂ)) := by
      ext; simp only [Matrix.of_apply]; push_cast; ring
    rw [xyNegModeHamPosBlock_inr_true, xyNegModeHamNegBlock_inr_true, hblk1, hblk2]

end FockBasis

end Papers.arxiv_2105_05055

