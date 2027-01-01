module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter J. Cameron, Pallabi Manna, Ranjit
   Mehatari, "On finite groups whose power graph is a cograph", arXiv:2106.14217 (v3),
   https://arxiv.org/abs/2106.14217, DOI: https://doi.org/10.1016/j.jalgebra.2021.09.034.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14217.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup

import Papers.arxiv_2106_14217.EPPO
import Papers.arxiv_2106_14217.Examples
import Papers.arxiv_2106_14217.Minimal
import PaperLib.GroupTheory.SpecialLinearTwo.BorelSubgroups
import PaperLib.GroupTheory.SpecialLinearTwo.SemisimpleSubgroups
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# `PSL(2, q)` and `PSL(3, 4)` (`arXiv:2106.14217` §§5.1, 5.2)

This file gives complete proofs under standard Lean axioms of:

* `psl2_isPCG_iff` (§5.1): for any prime power `q = p ^ k ≥ 4`, `PSL(2, q)` is a power-cograph
  group if and only if `(q - 1) / d` and `(q + 1) / d` (where `d = gcd(q - 1, 2)`) are each `1`,
  a prime power, or a product of two distinct primes (`Group.IsPSL2CographParam p k`).
* `isEPPO_psl3_4` and `isPCG_psl3_4` (§5.2): `PSL(3, 4)` is an EPPO group (every non-identity
  element has order in `{2, 3, 4, 5, 7}`), hence a power-cograph group.
-/

public section

open scoped MatrixGroups
open OnePoint Subgroup

namespace Papers.arxiv_2106_14217

section PSL2

private lemma gcd_pow_sub_one_two {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    Nat.gcd (p ^ k - 1) 2 = Nat.gcd 2 (p - 1) := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · have h2k : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hnot2 : ¬ 2 ∣ 2 ^ k - 1 := by omega
    have hgcd1 : Nat.gcd (2 ^ k - 1) 2 = 1 :=
      (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_right (2 ^ k - 1) 2) |>.resolve_right fun h2 ↦
        hnot2 (by
          generalize 2 ^ k - 1 = m at h2 ⊢
          rw [← h2]
          exact Nat.gcd_dvd_left m 2)
    rw [hgcd1]
    decide
  · have hpodd : Odd p := Nat.odd_iff.mpr hodd
    have ⟨r, hr⟩ := hpodd
    have ⟨u, hu⟩ := Odd.pow hpodd (n := k)
    have h2sub : 2 ∣ p ^ k - 1 := ⟨u, by omega⟩
    have h2p : 2 ∣ p - 1 := ⟨r, by omega⟩
    rw [Nat.gcd_eq_right h2sub, Nat.gcd_eq_left h2p]

private lemma psl2_commute_upperRightHom_eq_upperRightHom {F : Type*} [Field F]
    {c : F} (hc : c ≠ 0) {v : PSL(2, F)}
    (hcomm : Commute (Matrix.ProjectiveSpecialLinearGroup.upperRightHom c) v) :
    ∃ y : F, v = Matrix.ProjectiveSpecialLinearGroup.upperRightHom y := by
  obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective v
  let U : SL(2, F) := ⟨!![1, c; 0, 1], by simp [Matrix.det_fin_two]⟩
  have hU_eq : (U : PSL(2, F)) = Matrix.ProjectiveSpecialLinearGroup.upperRightHom c := by
    have h := Matrix.ProjectiveSpecialLinearGroup.mk_eq_upperRightHom U (by simp [U]) (by simp [U])
    simpa [U] using h
  have hcomm' : ((U * M : SL(2, F)) : PSL(2, F)) = ((M * U : SL(2, F)) : PSL(2, F)) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hU_eq]
    exact hcomm.eq
  have hcase := Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hcomm'
  have hpos_case : U * M = M * U →
      ∃ y : F, (M : PSL(2, F)) = Matrix.ProjectiveSpecialLinearGroup.upperRightHom y := by
    intro heq
    have hmat : (U : Matrix (Fin 2) (Fin 2) F) * M = (M : Matrix (Fin 2) (Fin 2) F) * U := by
      simpa using congrArg Subtype.val heq
    have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F ↦ X 0 0) hmat
    have h01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F ↦ X 0 1) hmat
    simp only [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      one_mul, mul_one, mul_zero, add_zero] at h00 h01
    have h10 : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      have hcm : c * (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by linear_combination h00
      exact (mul_eq_zero.mp hcm).resolve_left hc
    have hdiag : (M : Matrix (Fin 2) (Fin 2) F) 0 0 = (M : Matrix (Fin 2) (Fin 2) F) 1 1 := by
      have hcm : c * ((M : Matrix (Fin 2) (Fin 2) F) 1 1 - (M : Matrix (Fin 2) (Fin 2) F) 0 0) =
          0 := by linear_combination h01
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hcm).resolve_left hc)).symm
    exact ⟨_, Matrix.ProjectiveSpecialLinearGroup.mk_eq_upperRightHom M h10 hdiag⟩
  rcases hcase with hpos | hneg
  · exact hpos_case hpos.symm
  · by_cases h2 : (2 : F) = 0
    · apply hpos_case
      apply Subtype.ext
      have hmat : (M : Matrix (Fin 2) (Fin 2) F) * U = -((U : Matrix (Fin 2) (Fin 2) F) * M) := by
        simpa using congrArg Subtype.val hneg
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hmat]
      ext i j
      simp only [Matrix.neg_apply]
      have hx : ∀ x : F, x = -x := fun x ↦ by
        have : (2 : F) * x = 0 := by rw [h2, zero_mul]
        linear_combination this
      exact hx _
    · exfalso
      have hmat : (M : Matrix (Fin 2) (Fin 2) F) * U = -((U : Matrix (Fin 2) (Fin 2) F) * M) := by
        simpa using congrArg Subtype.val hneg
      have h10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F ↦ X 1 0) hmat
      have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) F ↦ X 0 0) hmat
      simp only [U, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul, mul_one, zero_mul, mul_zero, add_zero, zero_add] at h10 h00
      have hM10 : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 :=
        (mul_eq_zero.mp (show (2 : F) * (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 by
          linear_combination h10)).resolve_left h2
      rw [hM10, mul_zero, add_zero] at h00
      have hM00 : (M : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 :=
        (mul_eq_zero.mp (show (2 : F) * (M : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 by
          linear_combination h00)).resolve_left h2
      have hdet := M.det_coe
      rw [Matrix.det_fin_two, hM00, hM10] at hdet
      norm_num at hdet

private lemma psl2_pow_char_eq_one_of_commute {F : Type*} [Field F] [Finite F]
    (p : ℕ) [hp : Fact p.Prime] [CharP F p] {u v : PSL(2, F)}
    (hu1 : u ≠ 1) (hup : u ^ p = 1) (hcomm : Commute u v) :
    v ^ p = 1 := by
  classical
  obtain ⟨x₀, hx₀, -⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.existsUnique_fixedPoint_of_pow_char_eq_one p hu1 hup
  obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq PSL(2, F) (∞ : OnePoint F) x₀
  let u' : PSL(2, F) := σ⁻¹ * u * σ
  let v' : PSL(2, F) := σ⁻¹ * v * σ
  have hu'1 : u' ≠ 1 := fun h ↦ hu1 <| by
    calc u = σ * u' * σ⁻¹ := by dsimp only [u']; group
      _ = 1 := by rw [h]; group
  have hu'p : u' ^ p = 1 := by
    have hconj : (MulAut.conj σ⁻¹ u) ^ p = 1 := by rw [← map_pow, hup, map_one]
    simpa [MulAut.conj_apply, u'] using hconj
  have hu'inf : u' • (∞ : OnePoint F) = ∞ := by
    dsimp only [u']
    rw [mul_smul, mul_smul, hσ, hx₀, ← hσ, inv_smul_smul]
  obtain ⟨c, hc0, huc⟩ :=
    Matrix.ProjectiveSpecialLinearGroup.exists_upperRightHom_of_pow_char_eq_one p hu'1 hu'p hu'inf
  have hcomm' : Commute (Matrix.ProjectiveSpecialLinearGroup.upperRightHom c) v' := by
    rw [← huc]
    change (σ⁻¹ * u * σ) * (σ⁻¹ * v * σ) = (σ⁻¹ * v * σ) * (σ⁻¹ * u * σ)
    calc (σ⁻¹ * u * σ) * (σ⁻¹ * v * σ) = σ⁻¹ * (u * v) * σ := by group
      _ = σ⁻¹ * (v * u) * σ := by rw [hcomm.eq]
      _ = (σ⁻¹ * v * σ) * (σ⁻¹ * u * σ) := by group
  obtain ⟨y, hy⟩ := psl2_commute_upperRightHom_eq_upperRightHom hc0 hcomm'
  have hv'p : v' ^ p = 1 := by
    rw [hy, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, CharP.cast_eq_zero F p, zero_mul,
      AddChar.map_zero_eq_one]
  have hconj_v : (MulAut.conj σ v') ^ p = 1 := by rw [← map_pow, hv'p, map_one]
  have hv_eq : MulAut.conj σ v' = v := by
    simp only [MulAut.conj_apply, v']
    group
  rwa [hv_eq] at hconj_v

private lemma isPrimePowOrSemiprime_orderOf_of_isPCG {G : Type*} [Group G] [Finite G]
    (hG : IsPCG G) (x : G) : (orderOf x).IsPrimePowOrSemiprime := by
  have hcyc : IsPCG (zpowers x) := hG.subgroup (zpowers x)
  have hcard := isPCG_of_isCyclic_iff.mp hcyc
  rwa [Nat.card_zpowers] at hcard

private lemma psl2_isPCG_of_param {p k : ℕ} [hp : Fact p.Prime]
    (hparam : Group.IsPSL2CographParam p k) :
    IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) := by
  classical
  let F := GaloisField p k
  have hk : 0 < k := hparam.right.left
  have hcard : Nat.card F = p ^ k := GaloisField.card p k hk.ne'
  have hd_eq : Nat.gcd (p ^ k - 1) 2 = Nat.gcd 2 (p - 1) := gcd_pow_sub_one_two hp.out hk
  set d := Nat.gcd 2 (p - 1)
  set m₁ := (p ^ k - 1) / d
  set m₂ := (p ^ k + 1) / d
  have hm₁_sp : m₁.IsPrimePowOrSemiprime := by
    simpa only [m₁, d, ← hd_eq] using hparam.right.right.right.left
  have hm₂_sp : m₂.IsPrimePowOrSemiprime := by
    simpa only [m₂, d, ← hd_eq] using hparam.right.right.right.right
  have hm₁_nz : NeZero m₁ := ⟨hm₁_sp.pos.ne'⟩
  have hm₂_nz : NeZero m₂ := ⟨hm₂_sp.pos.ne'⟩
  have hD1_pcg : IsPCG (DihedralGroup m₁) := (dihedral_isPCG_iff (m := m₁)).mpr hm₁_sp
  have hD2_pcg : IsPCG (DihedralGroup m₂) := (dihedral_isPCG_iff (m := m₂)).mpr hm₂_sp
  by_contra hnotPCG
  obtain ⟨g, h, p₁, q₁, r₁, hw⟩ := not_isPCG_iff_exists.mp hnotPCG
  let z : PSL(2, F) := g ^ r₁
  have hz_ord : orderOf z = p₁ := hw.orderOf_pow_r
  obtain ⟨hp₁, hq₁, -, -, -, hoh, hgh, -⟩ := isCographWitness_iff.mp hw
  have hz1 : z ≠ 1 := fun h1 ↦ hp₁.ne_one (by rw [← hz_ord, h1, orderOf_one])
  let H : Subgroup PSL(2, F) := Subgroup.closure {g, h}
  have hgH : g ∈ H := Subgroup.subset_closure (by simp)
  have hhH : h ∈ H := Subgroup.subset_closure (by simp)
  have hH_comm_z : ∀ x ∈ H, Commute z x := by
    intro x hx
    refine Subgroup.closure_induction (p := fun y _ ↦ Commute z y) ?_ (Commute.one_right z)
      (fun _ _ _ _ h1 h2 ↦ h1.mul_right h2) (fun _ _ h1 ↦ h1.inv_right) hx
    intro y hy
    rcases (by simpa using hy : y = g ∨ y = h) with hy_eq | hy_eq
    · rw [hy_eq]
      exact Commute.pow_left (Commute.refl g) r₁
    · rw [hy_eq]
      dsimp only [z]
      rw [hgh]
      exact Commute.pow_left (Commute.refl h) q₁
  by_cases hzp : z ^ p = 1
  · have hhp : h ^ p = 1 := psl2_pow_char_eq_one_of_commute p hz1 hzp (hH_comm_z h hhH)
    have hp₁_eq : p₁ = p := by
      have hdvd : p₁ ∣ p := hz_ord ▸ orderOf_dvd_of_pow_eq_one hzp
      exact (Nat.prime_dvd_prime_iff_eq hp₁ hp.out).mp hdvd
    have hh_dvd : p * q₁ ∣ p := by
      rw [← hp₁_eq, ← hoh]
      exact orderOf_dvd_of_pow_eq_one (hp₁_eq.symm ▸ hhp)
    have hq₁_le : q₁ ≤ 1 := by
      have hle := Nat.le_of_dvd hp.out.pos hh_dvd
      have hp_pos := hp.out.pos
      nlinarith
    exact absurd hq₁_le (by have := hq₁.two_le; omega)
  · let L := AlgebraicClosure F
    let ιPSL := TauCeti.SpecialLinear.projectiveMap 2 (algebraMap F L)
    have hfix_card : Nat.card (MulAction.fixedBy (OnePoint L) (ιPSL z)) = 2 :=
      (Matrix.ProjectiveSpecialLinearGroup.natCard_fixedBy_algClosure_of_charP p hz1).right hzp
    have hfix_fin : Finite (MulAction.fixedBy (OnePoint L) (ιPSL z)) :=
      Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype (MulAction.fixedBy (OnePoint L) (ιPSL z)) := Fintype.ofFinite _
    have hfix_fcard :
        (Finset.univ : Finset (MulAction.fixedBy (OnePoint L) (ιPSL z))).card = 2 := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact hfix_card
    obtain ⟨a₀, a₁, -, hpair⟩ := Finset.card_eq_two.mp hfix_fcard
    let x₀ : OnePoint L := a₀.val
    let x₁ : OnePoint L := a₁.val
    have hx₀_fix : ιPSL z • x₀ = x₀ := a₀.prop
    have hfix_iff : ∀ y : OnePoint L, ιPSL z • y = y → y = x₀ ∨ y = x₁ := by
      intro y hy
      have hmem : (⟨y, hy⟩ : MulAction.fixedBy (OnePoint L) (ιPSL z)) ∈ ({a₀, a₁} : Finset _) := by
        rw [← hpair]; exact Finset.mem_univ _
      rcases Finset.mem_insert.mp hmem with h0 | h1
      · exact Or.inl (congrArg Subtype.val h0)
      · exact Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h1))
    have hH_pres : ∀ u : H, ιPSL u.val • x₀ = x₀ ∨ ιPSL u.val • x₀ = x₁ := by
      intro u
      apply hfix_iff
      rw [← mul_smul, ← map_mul, (hH_comm_z u.val u.prop).eq, map_mul, mul_smul, hx₀_fix]
    let C : Subgroup H :=
      { carrier := {u : H | ιPSL u.val • x₀ = x₀}
        one_mem' := by simp
        mul_mem' := fun {u v} hu hv ↦ by
          change ιPSL (u * v).val • x₀ = x₀
          rw [Subgroup.coe_mul, map_mul, mul_smul, hv, hu]
        inv_mem' := fun {u} hu ↦ by
          change ιPSL u⁻¹.val • x₀ = x₀
          rw [Subgroup.coe_inv, map_inv, inv_smul_eq_iff, hu] }
    have hC_idx : C.index ≤ 2 := by
      by_cases htop : C = ⊤
      · rw [Subgroup.index_eq_one.mpr htop]; decide
      · have hex : ∃ τ : H, τ ∉ C := by
          by_contra hall
          push Not at hall
          exact htop (eq_top_iff.mpr fun u _ ↦ hall u)
        obtain ⟨τ, hτ⟩ := hex
        have hτ_eq : ιPSL τ.val • x₀ = x₁ := (hH_pres τ).resolve_left hτ
        have hcover : ∀ q : H ⧸ C, q = QuotientGroup.mk (1 : H) ∨ q = QuotientGroup.mk τ := by
          intro q
          obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
          rcases hH_pres u with hu0 | hu1
          · left
            rw [QuotientGroup.eq, mul_one]
            exact C.inv_mem hu0
          · right
            rw [QuotientGroup.eq]
            change ιPSL (u⁻¹ * τ).val • x₀ = x₀
            rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_smul, hτ_eq,
              inv_smul_eq_iff, hu1]
        have hle_card : Nat.card (H ⧸ C) ≤ 2 := by
          let f : H ⧸ C → Bool := fun q ↦ decide (q = QuotientGroup.mk (1 : H))
          have hf_inj : Function.Injective f := by
            intro q₁ q₂ hEq
            rcases hcover q₁ with rfl | rfl <;> rcases hcover q₂ with rfl | rfl
            · rfl
            · dsimp only [f] at hEq
              simp only [decide_true] at hEq
              exact (of_decide_eq_true hEq.symm).symm
            · dsimp only [f] at hEq
              simp only [decide_true] at hEq
              exact of_decide_eq_true hEq
            · rfl
          calc Nat.card (H ⧸ C) ≤ Nat.card Bool := Nat.card_le_card_of_injective f hf_inj
            _ = 2 := by rw [Nat.card_eq_fintype_card]; decide
        rwa [Subgroup.index_eq_card]
    have hpC : ¬ p ∣ Nat.card C := by
      intro hp_dvd
      obtain ⟨w, hw_ord⟩ := exists_prime_orderOf_dvd_card' (G := C) p hp_dvd
      let w0 : PSL(2, F) := w.val.val
      have hw0_ord : orderOf w0 = p := by
        dsimp only [w0]
        rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hw_ord]
      have hw0_ne1 : w0 ≠ 1 := fun h1 ↦ hp.out.ne_one (by rw [← hw0_ord, h1, orderOf_one])
      have hw0_pow : w0 ^ p = 1 :=
        (congrArg (w0 ^ ·) hw0_ord.symm).trans (pow_orderOf_eq_one w0)
      exact hzp (psl2_pow_char_eq_one_of_commute p hw0_ne1 hw0_pow
        (hH_comm_z w.val.val w.val.prop).symm)
    have hdih := Matrix.ProjectiveSpecialLinearGroup.exists_dihedral_of_stab_index_le_two_algClosure
      (k := F) p k hcard hC_idx hpC (fun u hu ↦ hu)
    have hH_pcg : IsPCG H := by
      rcases hdih with ⟨G₁, ⟨e₁⟩⟩ | ⟨G₂, ⟨e₂⟩⟩
      · exact isPCG_iff.mpr ((MulEquiv.isCograph_powerGraph_iff e₁).mpr
          (isPCG_iff.mp (hD1_pcg.subgroup G₁)))
      · exact isPCG_iff.mpr ((MulEquiv.isCograph_powerGraph_iff e₂).mpr
          (isPCG_iff.mp (hD2_pcg.subgroup G₂)))
    exact (hw.subgroup H hgH hhH).not_isPCG hH_pcg

private lemma psl2_exists_orderOf_sub_one_div {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) :
    ∃ a : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k),
      orderOf a = (p ^ k - 1) / Nat.gcd (p ^ k - 1) 2 := by
  classical
  let F := GaloisField p k
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  have hcard_u : Fintype.card Fˣ = p ^ k - 1 := by rw [Fintype.card_units, hcard]
  obtain ⟨ζ, hζ⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hζ_ord : orderOf ζ = p ^ k - 1 := by
    rw [← hcard_u, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hζ
  let M : SL(2, F) := ⟨!![(ζ : F), 0; 0, (ζ : F)⁻¹], by simp [Matrix.det_fin_two]⟩
  have hM_pow : ∀ n : ℕ, ((M ^ n : SL(2, F)) : Matrix (Fin 2) (Fin 2) F) =
      !![(ζ : F) ^ n, 0; 0, (ζ : F)⁻¹ ^ n] := by
    intro n
    induction n with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
  refine ⟨(M : PSL(2, F)), ?_⟩
  have hpow_eq_one_iff : ∀ n : ℕ, (M : PSL(2, F)) ^ n = 1 ↔ ζ ^ n = 1 ∨ ζ ^ n = -1 := by
    intro n
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    constructor
    · rintro (h1 | hneg)
      · left
        apply Units.ext
        have h00 := congrArg (fun X : SL(2, F) ↦ (X : Matrix (Fin 2) (Fin 2) F) 0 0) h1
        rw [hM_pow n] at h00
        simpa [Units.val_pow_eq_pow_val] using h00
      · right
        apply Units.ext
        have h00 := congrArg (fun X : SL(2, F) ↦ (X : Matrix (Fin 2) (Fin 2) F) 0 0) hneg
        rw [hM_pow n] at h00
        simpa [Units.val_pow_eq_pow_val] using h00
    · rintro (h1 | hneg)
      · left
        apply Subtype.ext
        rw [hM_pow n]
        have h1' : (ζ : F) ^ n = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
        have h1i : (ζ : F)⁻¹ ^ n = 1 := by rw [inv_pow, h1', inv_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp [h1', h1i]
      · right
        apply Subtype.ext
        rw [hM_pow n]
        have h1' : (ζ : F) ^ n = -1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hneg
        have h1i : (ζ : F)⁻¹ ^ n = -1 := by rw [inv_pow, h1', inv_neg, inv_one]
        ext i j; fin_cases i <;> fin_cases j <;> simp [h1', h1i]
  have hd_eq := gcd_pow_sub_one_two hp.out hk
  rcases hp.out.eq_two_or_odd with rfl | hodd
  · have hgcd : Nat.gcd (2 ^ k - 1) 2 = 1 := by rw [hd_eq]; decide
    rw [hgcd, Nat.div_one]
    have hneg1 : (-1 : Fˣ) = 1 := Units.ext (by simp [CharTwo.neg_eq])
    apply dvd_antisymm
    · exact orderOf_dvd_of_pow_eq_one ((hpow_eq_one_iff _).mpr
        (Or.inl (by rw [← hζ_ord, pow_orderOf_eq_one])))
    · rw [← hζ_ord]
      apply orderOf_dvd_of_pow_eq_one
      rcases (hpow_eq_one_iff (orderOf (M : PSL(2, F)))).mp (pow_orderOf_eq_one _) with h1 | h2
      · exact h1
      · rwa [hneg1] at h2
  · have hpodd : Odd p := Nat.odd_iff.mpr hodd
    have ⟨r, hr⟩ := hpodd
    have hgcd : Nat.gcd (p ^ k - 1) 2 = 2 := by rw [hd_eq]; exact Nat.gcd_eq_left ⟨r, by omega⟩
    have ⟨u, hu⟩ := Odd.pow hpodd (n := k)
    have heven : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by omega
    rw [hgcd]
    have hiff_sq : ∀ n : ℕ, (M : PSL(2, F)) ^ n = 1 ↔ (ζ ^ n) ^ 2 = 1 := by
      intro n
      rw [hpow_eq_one_iff]
      refine ⟨by rintro (h | h) <;> simp [h], fun h ↦ ?_⟩
      have h' : ((ζ ^ n : Fˣ) : F) ^ 2 = 1 := by
        simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
      rcases sq_eq_one_iff.mp h' with h1 | h2
      · exact Or.inl (Units.ext h1)
      · exact Or.inr (Units.ext h2)
    apply dvd_antisymm
    · apply orderOf_dvd_of_pow_eq_one
      rw [hiff_sq, ← pow_mul, mul_comm, heven, ← hζ_ord, pow_orderOf_eq_one]
    · have h2dvd : p ^ k - 1 ∣ 2 * orderOf (M : PSL(2, F)) := by
        rw [← hζ_ord]
        apply orderOf_dvd_of_pow_eq_one
        rw [mul_comm, pow_mul]
        exact (hiff_sq _).mp (pow_orderOf_eq_one _)
      rw [← heven] at h2dvd
      exact (Nat.mul_dvd_mul_iff_left zero_lt_two).mp h2dvd

private lemma psl2_exists_orderOf_add_one_div {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k)
    (hq : 4 ≤ p ^ k) :
    ∃ b : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k),
      orderOf b = (p ^ k + 1) / Nat.gcd (p ^ k - 1) 2 := by
  classical
  let E := GaloisField p (2 * k)
  let _ : Fintype E := Fintype.ofFinite E
  have h2k_ne : 2 * k ≠ 0 := by omega
  have hcardE : Fintype.card E = p ^ (2 * k) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * k) h2k_ne]
  have hcardEu : Fintype.card Eˣ = p ^ (2 * k) - 1 := by rw [Fintype.card_units, hcardE]
  have hq_pos : 0 < p ^ k := pow_pos hp.out.pos k
  have hsq : p ^ (2 * k) - 1 = (p ^ k - 1) * (p ^ k + 1) := by
    have hpow : p ^ (2 * k) = (p ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
    rw [hpow]
    have h1 : 1 ≤ (p ^ k) ^ 2 := Nat.one_le_pow 2 (p ^ k) hq_pos
    have h2 : 1 ≤ p ^ k := hq_pos
    zify [h1, h2]
    ring
  let K₀ : Subfield E :=
    { carrier := {x : E | x ^ (p ^ k) = x}
      zero_mem' := zero_pow hq_pos.ne'
      one_mem' := one_pow (p ^ k)
      add_mem' := fun {x y} hx hy ↦ by
        change (x + y) ^ (p ^ k) = x + y
        rw [add_pow_char_pow, hx, hy]
      neg_mem' := fun {x} hx ↦ by
        change (-x) ^ (p ^ k) = -x
        rcases hp.out.eq_two_or_odd with rfl | hodd
        · simp only [CharTwo.neg_eq]
          exact hx
        · rw [Odd.neg_pow (Odd.pow (Nat.odd_iff.mpr hodd)), hx]
      mul_mem' := fun {x y} hx hy ↦ by
        change (x * y) ^ (p ^ k) = x * y
        rw [mul_pow, hx, hy]
      inv_mem' := fun {x} hx ↦ by
        change (x⁻¹) ^ (p ^ k) = x⁻¹
        rw [inv_pow, hx] }
  let _ : Fintype K₀ := Fintype.ofFinite K₀
  obtain ⟨ω, hω⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hω_ord : orderOf ω = (p ^ k - 1) * (p ^ k + 1) := by
    rw [← hsq, ← hcardEu, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hω
  have hK₀_card : Fintype.card K₀ = p ^ k := by
    let P : Polynomial E := Polynomial.X ^ (p ^ k) - Polynomial.X
    have hP_ne : P ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun f : Polynomial E ↦ f.coeff (p ^ k)) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X,
        Polynomial.coeff_zero, ↓reduceIte] at hcoeff
      have hne1 : p ^ k ≠ 1 := by omega
      simp [hne1.symm] at hcoeff
    have hP_deg : P.natDegree ≤ p ^ k :=
      (Polynomial.natDegree_sub_le _ _).trans
        (max_le (Polynomial.natDegree_X_pow_le _) (by simpa using (by omega : 1 ≤ p ^ k)))
    have hle : Fintype.card K₀ ≤ p ^ k := by
      have hsub : Finset.univ.filter (fun x : E ↦ x ^ (p ^ k) = x) ⊆ P.roots.toFinset := by
        intro x hx
        rw [Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
        simp [P, sub_eq_zero.mpr hx.right]
      calc Fintype.card K₀ = (Finset.univ.filter fun x : E ↦ x ^ (p ^ k) = x).card := by
            rw [Fintype.card_subtype]; rfl
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ ≤ p ^ k := hP_deg
    let v : Eˣ := ω ^ (p ^ k + 1)
    have hv_ord : orderOf v = p ^ k - 1 := by
      dsimp only [v]
      rw [orderOf_pow, hω_ord, Nat.gcd_eq_right (dvd_mul_left _ _),
        Nat.mul_div_cancel _ (by omega)]
    let S : Subgroup Eˣ := zpowers v
    let _ : Fintype S := Fintype.ofFinite S
    have hS_card : Fintype.card S = p ^ k - 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, hv_ord]
    let f : Option S → K₀
      | Option.none => ⟨0, zero_mem _⟩
      | Option.some x => ⟨(x.val : E), by
          change ((x.val : Eˣ) : E) ^ (p ^ k) = (x.val : E)
          have hpow1 : x.val ^ (p ^ k - 1) = 1 := by
            have hord : orderOf x.val ∣ p ^ k - 1 := by
              rw [← hS_card, Subgroup.orderOf_coe]
              exact orderOf_dvd_card
            exact orderOf_dvd_iff_pow_eq_one.mp hord
          have hqk : p ^ k = (p ^ k - 1) + 1 := by omega
          rw [hqk, pow_succ, ← Units.val_pow_eq_pow_val, hpow1, Units.val_one, one_mul]⟩
    have hf_inj : Function.Injective f := by
      rintro (none | x) (none | y) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm y.val.ne_zero
      · exact absurd (congrArg Subtype.val h) x.val.ne_zero
      · congr 1; apply Subtype.ext; apply Units.ext; exact congrArg Subtype.val h
    have hge : p ^ k ≤ Fintype.card K₀ := by
      calc p ^ k = Fintype.card (Option S) := by rw [Fintype.card_option, hS_card]; omega
        _ ≤ Fintype.card K₀ := Fintype.card_le_of_injective f hf_inj
    exact le_antisymm hle hge
  let u : Eˣ := ω ^ (p ^ k - 1)
  have hu_ord : orderOf u = p ^ k + 1 := by
    dsimp only [u]
    rw [orderOf_pow, hω_ord, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by omega)]
  have hu_pow_q : (u : E) ^ (p ^ k) = (u : E)⁻¹ := by
    have h1 : (u : E) ^ (p ^ k + 1) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← hu_ord, pow_orderOf_eq_one, Units.val_one]
    apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ, h1, inv_mul_cancel₀ u.ne_zero]
  have ht_mem : (u : E) + (u : E)⁻¹ ∈ K₀ := by
    change ((u : E) + (u : E)⁻¹) ^ (p ^ k) = (u : E) + (u : E)⁻¹
    rw [add_pow_char_pow, hu_pow_q, inv_pow, hu_pow_q, inv_inv, add_comm]
  let t : K₀ := ⟨(u : E) + (u : E)⁻¹, ht_mem⟩
  let M : SL(2, K₀) := ⟨!![0, 1; -1, t], by simp [Matrix.det_fin_two]⟩
  have hM_mulVec : ∀ x : E, x ^ 2 - (t : E) * x + 1 = 0 →
      ∀ n : ℕ, ((Matrix.SpecialLinearGroup.map K₀.subtype (M ^ n) : SL(2, E)) :
        Matrix (Fin 2) (Fin 2) E).mulVec ![1, x] = x ^ n • ![1, x] := by
    intro x hx n
    have hmap_M : ((Matrix.SpecialLinearGroup.map K₀.subtype M : SL(2, E)) :
        Matrix (Fin 2) (Fin 2) E) = !![0, 1; -1, (t : E)] := by
      ext i j
      rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply]
      fin_cases i <;> fin_cases j <;> simp [M]
    have hstep : ((Matrix.SpecialLinearGroup.map K₀.subtype M : SL(2, E)) :
        Matrix (Fin 2) (Fin 2) E).mulVec ![1, x] = x • ![1, x] := by
      rw [hmap_M]
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Pi.smul_apply, smul_eq_mul, neg_mul, one_mul, Fin.mk_one, Fin.isValue]
        linear_combination -hx
    induction n with
    | zero =>
      simp
    | succ n ih =>
      rw [pow_succ', map_mul, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, ih,
        Matrix.mulVec_smul, hstep, smul_smul]
      exact congrArg (· • ![1, x]) (pow_succ x n).symm
  have hu_root : (u : E) ^ 2 - (t : E) * (u : E) + 1 = 0 := by
    change (u : E) ^ 2 - ((u : E) + (u : E)⁻¹) * (u : E) + 1 = 0
    rw [add_mul, inv_mul_cancel₀ u.ne_zero]
    ring
  have hui_root : (u : E)⁻¹ ^ 2 - (t : E) * (u : E)⁻¹ + 1 = 0 := by
    change (u : E)⁻¹ ^ 2 - ((u : E) + (u : E)⁻¹) * (u : E)⁻¹ + 1 = 0
    rw [add_mul, mul_inv_cancel₀ u.ne_zero]
    ring
  have hu_ne_inv : (u : E) ≠ (u : E)⁻¹ := by
    intro hEq
    have hsq1 : u ^ 2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, sq, Units.val_one]
      calc (u : E) * (u : E) = (u : E) * (u : E)⁻¹ := by nth_rw 2 [hEq]
        _ = 1 := mul_inv_cancel₀ u.ne_zero
    have hdvd2 : p ^ k + 1 ∣ 2 := hu_ord ▸ orderOf_dvd_of_pow_eq_one hsq1
    have hle2 := Nat.le_of_dvd zero_lt_two hdvd2
    omega
  have hM_pow_iff : ∀ n : ℕ, (M : PSL(2, K₀)) ^ n = 1 ↔ u ^ n = 1 ∨ u ^ n = -1 := by
    intro n
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff,
      Matrix.SpecialLinearGroup.mem_center_iff_eq_one_or_eq_neg_one]
    let A : Matrix (Fin 2) (Fin 2) E :=
      (Matrix.SpecialLinearGroup.map K₀.subtype (M ^ n) : SL(2, E))
    have hAu : A.mulVec ![1, (u : E)] = (u : E) ^ n • ![1, (u : E)] :=
      hM_mulVec (u : E) hu_root n
    have hAui : A.mulVec ![1, (u : E)⁻¹] = (u : E)⁻¹ ^ n • ![1, (u : E)⁻¹] :=
      hM_mulVec (u : E)⁻¹ hui_root n
    have hscalar : ∀ c : K₀, ((M ^ n : SL(2, K₀)) : Matrix (Fin 2) (Fin 2) K₀) =
        c • (1 : Matrix (Fin 2) (Fin 2) K₀) → (u : E) ^ n = (c : E) := by
      intro c hc
      have hA_eq : A = (c : E) • (1 : Matrix (Fin 2) (Fin 2) E) := by
        ext i j
        have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) K₀ ↦ ((X i j : K₀) : E)) hc
        dsimp only [A]
        rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Subfield.coe_subtype, hij]
        by_cases hij' : i = j <;> simp [hij']
      rw [hA_eq, Matrix.smul_mulVec, Matrix.one_mulVec] at hAu
      have h0 := congrFun hAu 0
      simpa using h0.symm
    have hof_scalar : ∀ c : E, (u : E) ^ n = c → (u : E)⁻¹ ^ n = c →
        A = c • (1 : Matrix (Fin 2) (Fin 2) E) := by
      intro c h1 h2
      rw [h1] at hAu
      rw [h2] at hAui
      have hdiff : ∀ i : Fin 2, A i 1 * ((u : E) - (u : E)⁻¹) = c * ((u : E) - (u : E)⁻¹) *
          (if i = 1 then 1 else 0) := by
        intro i
        have hi1 := congrFun hAu i
        have hi2 := congrFun hAui i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, Pi.smul_apply,
          smul_eq_mul] at hi1 hi2
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero,
            Matrix.cons_val_zero] at hi1 hi2 ⊢
          linear_combination hi1 - hi2
        · simp only [Fin.mk_one, Fin.isValue, ↓reduceIte, mul_one,
            Matrix.cons_val_one, Matrix.cons_val_zero] at hi1 hi2 ⊢
          linear_combination hi1 - hi2
      have hcol1 : ∀ i : Fin 2, A i 1 = if i = 1 then c else 0 := by
        intro i
        have hd := hdiff i
        have hsub : (u : E) - (u : E)⁻¹ ≠ 0 := sub_ne_zero.mpr hu_ne_inv
        apply mul_right_cancel₀ hsub
        fin_cases i <;> simpa [mul_comm, mul_assoc] using hd
      have hcol0 : ∀ i : Fin 2, A i 0 = if i = 0 then c else 0 := by
        intro i
        have hi1 := congrFun hAu i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, Pi.smul_apply, smul_eq_mul,
          hcol1 i] at hi1
        fin_cases i <;> simpa using hi1
      ext i j
      fin_cases j
      · simpa [Matrix.one_apply] using hcol0 i
      · simpa [Matrix.one_apply] using hcol1 i
    constructor
    · rintro (h1 | hneg)
      · left; apply Units.ext
        simpa [Units.val_pow_eq_pow_val] using hscalar 1 (by simpa using congrArg Subtype.val h1)
      · right; apply Units.ext
        simpa [Units.val_pow_eq_pow_val] using
          hscalar (-1) (by simpa using congrArg Subtype.val hneg)
    · rintro (h1 | hneg)
      · left
        have h1' : (u : E) ^ n = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
        have h1i : (u : E)⁻¹ ^ n = 1 := by rw [inv_pow, h1', inv_one]
        have hA1 := hof_scalar 1 h1' h1i
        apply Subtype.ext; ext i j
        have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) E ↦ X i j) hA1
        dsimp only [A] at hij
        rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Subfield.coe_subtype] at hij
        by_cases hij' : i = j <;> simpa [Matrix.one_apply, hij'] using hij
      · right
        have h1' : (u : E) ^ n = -1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hneg
        have h1i : (u : E)⁻¹ ^ n = -1 := by rw [inv_pow, h1', inv_neg, inv_one]
        have hA1 := hof_scalar (-1) h1' h1i
        apply Subtype.ext; ext i j
        have hij := congrArg (fun X : Matrix (Fin 2) (Fin 2) E ↦ X i j) hA1
        dsimp only [A] at hij
        rw [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, Subfield.coe_subtype] at hij
        by_cases hij' : i = j <;> simpa [Matrix.one_apply, hij'] using hij
  have hM_ord : orderOf (M : PSL(2, K₀)) = (p ^ k + 1) / Nat.gcd (p ^ k - 1) 2 := by
    have hd_eq := gcd_pow_sub_one_two hp.out hk
    rcases hp.out.eq_two_or_odd with rfl | hodd
    · have hgcd : Nat.gcd (2 ^ k - 1) 2 = 1 := by rw [hd_eq]; decide
      rw [hgcd, Nat.div_one]
      have hneg1 : (-1 : Eˣ) = 1 := Units.ext (by simp [CharTwo.neg_eq])
      apply dvd_antisymm
      · exact orderOf_dvd_of_pow_eq_one ((hM_pow_iff _).mpr
          (Or.inl (by rw [← hu_ord, pow_orderOf_eq_one])))
      · rw [← hu_ord]
        apply orderOf_dvd_of_pow_eq_one
        rcases (hM_pow_iff _).mp (pow_orderOf_eq_one (M : PSL(2, K₀))) with h1 | h2
        · exact h1
        · rwa [hneg1] at h2
    · have hpodd : Odd p := Nat.odd_iff.mpr hodd
      have ⟨r, hr⟩ := hpodd
      have hgcd : Nat.gcd (p ^ k - 1) 2 = 2 := by rw [hd_eq]; exact Nat.gcd_eq_left ⟨r, by omega⟩
      have ⟨v, hv⟩ := Odd.pow hpodd (n := k)
      have heven : 2 * ((p ^ k + 1) / 2) = p ^ k + 1 := by omega
      rw [hgcd]
      have hiff_sq : ∀ n : ℕ, (M : PSL(2, K₀)) ^ n = 1 ↔ (u ^ n) ^ 2 = 1 := by
        intro n
        rw [hM_pow_iff]
        refine ⟨by rintro (h | h) <;> simp [h], fun h ↦ ?_⟩
        have h' : ((u ^ n : Eˣ) : E) ^ 2 = 1 := by
          simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h
        rcases sq_eq_one_iff.mp h' with h1 | h2
        · exact Or.inl (Units.ext h1)
        · exact Or.inr (Units.ext h2)
      apply dvd_antisymm
      · apply orderOf_dvd_of_pow_eq_one
        rw [hiff_sq, ← pow_mul, mul_comm ((p ^ k + 1) / 2) 2, heven, ← hu_ord, pow_orderOf_eq_one]
      · have h2dvd : p ^ k + 1 ∣ 2 * orderOf (M : PSL(2, K₀)) := by
          rw [← hu_ord]
          apply orderOf_dvd_of_pow_eq_one
          rw [mul_comm 2 (orderOf (M : PSL(2, K₀))), pow_mul]
          exact (hiff_sq _).mp (pow_orderOf_eq_one _)
        rw [← heven] at h2dvd
        exact (Nat.mul_dvd_mul_iff_left zero_lt_two).mp h2dvd
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hcardF : Fintype.card (GaloisField p k) = p ^ k := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk.ne']
  let eField : K₀ ≃+* GaloisField p k := FiniteField.ringEquivOfCardEq (hK₀_card.trans hcardF.symm)
  let φ : PSL(2, K₀) →* PSL(2, GaloisField p k) :=
    TauCeti.SpecialLinear.projectiveMap 2 eField.toRingHom
  let ψ : PSL(2, GaloisField p k) →* PSL(2, K₀) :=
    TauCeti.SpecialLinear.projectiveMap 2 eField.symm.toRingHom
  have hφ_inj : Function.Injective φ := by
    refine Function.LeftInverse.injective (g := ψ) fun x ↦ ?_
    have hcomp : ψ.comp φ = MonoidHom.id _ := by
      dsimp only [φ, ψ]
      rw [TauCeti.SpecialLinear.projectiveMap_comp]
      have hring : eField.symm.toRingHom.comp eField.toRingHom = RingHom.id K₀ :=
        RingHom.ext fun a ↦ eField.symm_apply_apply a
      rw [hring, TauCeti.SpecialLinear.projectiveMap_id]
    exact DFunLike.congr_fun hcomp x
  refine ⟨φ (M : PSL(2, K₀)), ?_⟩
  rw [orderOf_injective φ hφ_inj, hM_ord]

/-- **Section 5.1 (`PSL(2, q)`)**: For any prime power `q = p ^ k ≥ 4`, the simple group
`PSL(2, q)` is a power-cograph group if and only if `(q - 1) / d` and `(q + 1) / d` (where
`d = gcd(q - 1, 2)`) are each `1`, a prime power, or a product of two distinct primes. -/
theorem psl2_isPCG_iff {p k : ℕ} [hp : Fact p.Prime] (hk : 0 < k) (hq : 4 ≤ p ^ k) :
    IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p k)) ↔
      Group.IsPSL2CographParam p k := by
  refine ⟨fun hPCG ↦ ?_, psl2_isPCG_of_param⟩
  obtain ⟨a, ha⟩ := psl2_exists_orderOf_sub_one_div (p := p) hk
  obtain ⟨b, hb⟩ := psl2_exists_orderOf_add_one_div (p := p) hk hq
  exact ⟨hp.out, hk, hq,
    ha ▸ isPrimePowOrSemiprime_orderOf_of_isPCG hPCG a,
    hb ▸ isPrimePowOrSemiprime_orderOf_of_isPCG hPCG b⟩

end PSL2

section PSL34

private lemma gf22_structure :
    ∃ ω : GaloisField 2 2, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 2 = ω + 1 ∧
      (∀ x : GaloisField 2 2, x = 0 ∨ x = 1 ∨ x = ω ∨ x = ω + 1) ∧
      (∀ x : GaloisField 2 2, x ≠ 0 → x ^ 3 = 1) := by
  classical
  let F := GaloisField 2 2
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    decide
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h01 : (0 : F) ≠ 1 := zero_ne_one
  have hcard_pair : ({(0 : F), 1} : Finset F).card = 2 := Finset.card_pair h01
  have hex : ∃ ω : F, ω ∉ ({(0 : F), 1} : Finset F) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset F) ⊆ {0, 1} := fun x _ ↦ h x
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, hcard, hcard_pair] at this
    omega
  obtain ⟨ω, hω⟩ := hex
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  obtain ⟨hω0, hω1⟩ := hω
  have hcube : ∀ x : F, x ≠ 0 → x ^ 3 = 1 := by
    intro x hx
    let u : Fˣ := Units.mk0 x hx
    have hu : u ^ Fintype.card Fˣ = 1 := pow_card_eq_one
    rw [Fintype.card_units, hcard] at hu
    simpa [u, Units.val_pow_eq_pow_val] using congrArg Units.val hu
  have hω3 : ω ^ 3 = 1 := hcube ω hω0
  have hωsq : ω ^ 2 = ω + 1 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
      have : (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      rw [this, hω3, sub_self]
    have hsum0 : ω ^ 2 + ω + 1 = 0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
    linear_combination hsum0 - (ω + 1) * htwo
  have hω1_ne0 : ω + 1 ≠ 0 := by
    intro h0
    apply hω1
    linear_combination h0 - 1 * htwo
  have hω1_ne1 : ω + 1 ≠ 1 := fun h1 ↦ hω0 (by simpa using h1)
  have hω1_neω : ω + 1 ≠ ω := fun h2 ↦ by simp at h2
  have hfour_card : ({(0 : F), 1, ω, ω + 1} : Finset F).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, Ne.symm hω0, hω1_ne0.symm]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hω1, hω1_ne1.symm]),
      Finset.card_pair hω1_neω.symm]
  have huniv : ({(0 : F), 1, ω, ω + 1} : Finset F) = Finset.univ :=
    Finset.eq_univ_of_card _ (hfour_card.trans hcard.symm)
  refine ⟨ω, hω0, hω1, hωsq, fun x ↦ ?_, hcube⟩
  have hx : x ∈ ({(0 : F), 1, ω, ω + 1} : Finset F) := by rw [huniv]; exact Finset.mem_univ x
  simpa [Finset.mem_insert, Finset.mem_singleton] using hx

private lemma gf22_cubic_dvd_pow_add_const (c₂ c₁ : GaloisField 2 2) :
    ∃ m : ℕ, (m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 7) ∧ ∃ c : GaloisField 2 2, c ≠ 0 ∧
      (Polynomial.X ^ 3 + Polynomial.C c₂ * Polynomial.X ^ 2 + Polynomial.C c₁ * Polynomial.X + 1) ∣
        (Polynomial.X ^ m + Polynomial.C c) := by
  let F := GaloisField 2 2
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have htwoP : (2 : Polynomial F) = 0 := by
    rw [← Polynomial.C_ofNat, htwo, map_zero]
  have hfourP : (4 : Polynomial F) = 0 := by
    rw [show (4 : Polynomial F) = 2 * 2 by norm_num, htwoP, mul_zero]
  obtain ⟨ω, hω0, hω1, hωsq, hall, -⟩ := gf22_structure
  have hω1_ne0 : ω + 1 ≠ 0 := fun h0 ↦ hω1 (by linear_combination h0 - 1 * htwo)
  have hPωsq : Polynomial.C ω ^ 2 = Polynomial.C ω + 1 := by
    rw [← map_pow, hωsq, map_add, map_one]
  rcases hall c₂ with hc₂ | hc₂ | hc₂ | hc₂ <;> rcases hall c₁ with hc₁ | hc₁ | hc₁ | hc₁ <;>
    rw [hc₂, hc₁]
  · refine ⟨3, Or.inl rfl, 1, one_ne_zero, ⟨1, by simp⟩⟩
  · refine ⟨7, Or.inr (Or.inr (Or.inr rfl)), 1, one_ne_zero,
      ⟨Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1, ?_⟩⟩
    simp only [map_zero, map_one]; ring_nf; simp [htwoP]
  · refine ⟨7, Or.inr (Or.inr (Or.inr rfl)), ω + 1, hω1_ne0,
      ⟨Polynomial.X ^ 4 + Polynomial.C ω * Polynomial.X ^ 2 +
        Polynomial.X + (Polynomial.C ω + 1), ?_⟩⟩
    simp only [map_zero, map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP]
  · refine ⟨7, Or.inr (Or.inr (Or.inr rfl)), ω, hω0,
      ⟨Polynomial.X ^ 4 + (Polynomial.C ω + 1) * Polynomial.X ^ 2 +
        Polynomial.X + Polynomial.C ω, ?_⟩⟩
    simp only [map_zero, map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf
    simp [htwoP, hfourP]
  · refine ⟨7, Or.inr (Or.inr (Or.inr rfl)), 1, one_ne_zero,
      ⟨Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1, ?_⟩⟩
    simp only [map_zero, map_one]; ring_nf; simp [htwoP]
  · refine ⟨4, Or.inr (Or.inl rfl), 1, one_ne_zero, ⟨Polynomial.X + 1, ?_⟩⟩
    simp only [map_one]; ring_nf; simp [htwoP]
  · refine ⟨5, Or.inr (Or.inr (Or.inl rfl)), ω + 1, hω1_ne0,
      ⟨Polynomial.X ^ 2 + Polynomial.X + (Polynomial.C ω + 1), ?_⟩⟩
    simp only [map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP]
  · refine ⟨5, Or.inr (Or.inr (Or.inl rfl)), ω, hω0,
      ⟨Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ω, ?_⟩⟩
    simp only [map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP]
  · refine ⟨7, Or.inr (Or.inr (Or.inr rfl)), ω, hω0,
      ⟨Polynomial.X ^ 4 + Polynomial.C ω * Polynomial.X ^ 3 +
        (Polynomial.C ω + 1) * Polynomial.X ^ 2 + Polynomial.C ω, ?_⟩⟩
    simp only [map_zero]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP]
  · refine ⟨5, Or.inr (Or.inr (Or.inl rfl)), ω, hω0,
      ⟨Polynomial.X ^ 2 + Polynomial.C ω * Polynomial.X + Polynomial.C ω, ?_⟩⟩
    simp only [map_one]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP]
  · refine ⟨5, Or.inr (Or.inr (Or.inl rfl)), 1, one_ne_zero,
      ⟨Polynomial.X ^ 2 + Polynomial.C ω * Polynomial.X + 1, ?_⟩⟩
    simp only [map_one]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP]
  · refine ⟨4, Or.inr (Or.inl rfl), ω, hω0, ⟨Polynomial.X + Polynomial.C ω, ?_⟩⟩
    simp only [map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP]
  · refine ⟨7, Or.inr (Or.inr (Or.inr rfl)), ω + 1, hω1_ne0,
      ⟨Polynomial.X ^ 4 + (Polynomial.C ω + 1) * Polynomial.X ^ 3 +
        Polynomial.C ω * Polynomial.X ^ 2 + (Polynomial.C ω + 1), ?_⟩⟩
    simp only [map_zero, map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf
    simp [htwoP, hfourP]
  · refine ⟨5, Or.inr (Or.inr (Or.inl rfl)), ω + 1, hω1_ne0,
      ⟨Polynomial.X ^ 2 + (Polynomial.C ω + 1) * Polynomial.X + (Polynomial.C ω + 1), ?_⟩⟩
    simp only [map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP, hfourP]
  · refine ⟨4, Or.inr (Or.inl rfl), ω + 1, hω1_ne0, ⟨Polynomial.X + Polynomial.C ω + 1, ?_⟩⟩
    simp only [map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP, hfourP]
  · refine ⟨5, Or.inr (Or.inr (Or.inl rfl)), 1, one_ne_zero,
      ⟨Polynomial.X ^ 2 + (Polynomial.C ω + 1) * Polynomial.X + 1, ?_⟩⟩
    simp only [map_one, map_add]; ring_nf; simp only [hPωsq]; ring_nf; simp [htwoP, hfourP]

/-- Every non-identity element of `PSL(3, 4)` has prime-power order (in `{2, 3, 4, 5, 7}`):
`PSL(3, 4)` is an EPPO group. -/
theorem isEPPO_psl3_4 :
    IsEPPO (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) := by
  let F := GaloisField 2 2
  have htwo : (2 : F) = 0 := CharP.cast_eq_zero F 2
  rw [isEPPO_iff]
  intro g hg1
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  let M : Matrix (Fin 3) (Fin 3) F := A
  let P : Polynomial F := M.charpoly
  have hdeg : P.natDegree = 3 := by simp [P]
  have hmonic : P.Monic := Matrix.charpoly_monic M
  have hc0 : P.coeff 0 = 1 := by
    have hdet := Matrix.det_eq_sign_charpoly_coeff M
    rw [A.det_coe, Fintype.card_fin] at hdet
    have hneg1 : (-1 : F) = 1 := by linear_combination -htwo
    simp only [hneg1, one_pow, one_mul] at hdet
    exact hdet.symm
  have hP_eq : P = Polynomial.X ^ 3 + Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 +
      Polynomial.C (P.coeff 1) * Polynomial.X + 1 := by
    rw [AddMonoidAlgebra.ext_iff]
    apply Finsupp.ext
    intro n
    rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 3 < n by omega) with rfl | rfl | rfl | rfl | hgt
    · simp [hc0]
    · simp [Polynomial.coeff_one]
    · simp [Polynomial.coeff_one]
    · have h3 : P.coeff 3 = 1 := by rw [← hdeg]; exact hmonic.leadingCoeff
      simp [h3, Polynomial.coeff_one]
    · have hgt' : P.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.symm ▸ hgt)
      rw [hgt', Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_one, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      simp
  obtain ⟨m, hm, c, -, hdvd⟩ := gf22_cubic_dvd_pow_add_const (P.coeff 2) (P.coeff 1)
  rw [← hP_eq] at hdvd
  obtain ⟨Q, hQ⟩ := hdvd
  have haeval : Polynomial.aeval M (Polynomial.X ^ m + Polynomial.C c) = 0 := by
    rw [hQ, map_mul, Matrix.aeval_self_charpoly M, zero_mul]
  have hMm : M ^ m = c • (1 : Matrix (Fin 3) (Fin 3) F) := by
    simp only [map_add, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at haeval
    ext i j
    have hij := congrArg (fun X : Matrix (Fin 3) (Fin 3) F ↦ X i j) haeval
    simp only [Matrix.add_apply, Matrix.zero_apply] at hij
    linear_combination hij - ((c • (1 : Matrix (Fin 3) (Fin 3) F)) i j) * htwo
  have hpow_one : (A : PSL(3, F)) ^ m = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    rw [Subgroup.mem_center_iff]
    intro B
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.coe_pow]
    change (B : Matrix (Fin 3) (Fin 3) F) * M ^ m = M ^ m * (B : Matrix (Fin 3) (Fin 3) F)
    rw [hMm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  have hord_dvd : orderOf (A : PSL(3, F)) ∣ m := orderOf_dvd_of_pow_eq_one hpow_one
  have hord_ne1 : orderOf (A : PSL(3, F)) ≠ 1 := fun h1 ↦ hg1 (orderOf_eq_one_iff.mp h1)
  rcases hm with rfl | rfl | rfl | rfl
  · have h3 : orderOf (A : PSL(3, F)) = 3 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hord_dvd).resolve_left hord_ne1
    rw [h3]; exact (by decide : Nat.Prime 3).isPrimePow
  · obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show orderOf (A : PSL(3, F)) ∣ 2 ^ 2
      from hord_dvd)
    rcases j with _ | j
    · exact absurd (by simpa using hj) hord_ne1
    · rw [hj]; exact Nat.prime_two.isPrimePow.pow (Nat.succ_ne_zero j)
  · have h5 : orderOf (A : PSL(3, F)) = 5 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 5)).mp hord_dvd).resolve_left hord_ne1
    rw [h5]; exact (by decide : Nat.Prime 5).isPrimePow
  · have h7 : orderOf (A : PSL(3, F)) = 7 :=
      ((Nat.dvd_prime (by decide : Nat.Prime 7)).mp hord_dvd).resolve_left hord_ne1
    rw [h7]; exact (by decide : Nat.Prime 7).isPrimePow

/-- **Section 5.2 (`PSL(3, 4)`)**: `PSL(3, 4)` is a power-cograph group (proved directly under
standard Lean axioms via `isEPPO_psl3_4` and Theorem 1.2). -/
theorem isPCG_psl3_4 :
    IsPCG (Matrix.ProjectiveSpecialLinearGroup (Fin 3) (GaloisField 2 2)) :=
  thm_1_2_pcg isEPPO_psl3_4

end PSL34

end Papers.arxiv_2106_14217
