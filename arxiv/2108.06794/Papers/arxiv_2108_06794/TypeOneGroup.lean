module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Aleksandr A. Pypka,
   Igor Ya. Subbotin, "On the automorphism groups of some Leibniz algebras", arXiv:2108.06794,
   https://arxiv.org/abs/2108.06794. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06794.TypeOne
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Semidirect Product Decomposition of `Aut_{[,]}(L)` in Type (I) (Corollary 2.10 & Theorem 2.11)

This module formalizes Corollary 2.10 and Theorem 2.11 (Theorem A) of Kurdachenko, Pypka, and
Subbotin (`arXiv:2108.06794`):
1. `typeIDiagSubgroup`, `typeIDiagEquivUnits`, `typeIUnipotentMatrixSubgroup`,
   `typeIUnitShiftEquivUnipotentMatrix`, and `typeISemidirectComplement` (Corollary 2.10):
   `Aut_{[,]}(L)` decomposes as an internal semidirect product `U ⋊ D` of the unit-shift normal
   subgroup `U ≃* UC(n)` and the diagonal subgroup `D ≃* Fˣ`.
2. `TruncatedPolyRing`, `oneUnitSubgroup`, `typeIUnitShiftEquivOneUnit`, and `theorem_A`
   (Theorem 2.11 / Theorem A): `U` is isomorphic to the subgroup `I(F[X] ⧸ (X ^ n))` of units with
   constant term `1`, so `Aut_{[,]}(L) ≃* I(F[X] ⧸ (X ^ n)) ⋊ Fˣ`.
-/

public section

namespace Papers.arxiv_2108_06794

open LeftLeibnizAlgebra LeftLeibnizIdeal Polynomial

universe u v

/-- The unipotent lower-triangular Toeplitz matrix subgroup `UC(n) ≤ GL_n(F)` consisting of
matrices `typeIMatrix n γ` with `γ 0 = 1` (Corollary 2.10). -/
def typeIUnipotentMatrixSubgroup (F : Type u) [Field F] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin n) F |
    ∃ γ : Fin n → F, (∀ hn0 : 0 < n, γ ⟨0, hn0⟩ = 1) ∧
      (g : Matrix (Fin n) (Fin n) F) = typeIMatrix n γ}
  one_mem' := by
    by_cases hn : 1 ≤ n
    · exact ⟨Pi.single ⟨0, hn⟩ 1, fun _ ↦ by simp, (typeIMatrix_one hn).symm⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨fun i ↦ Fin.elim0 i, fun h0 ↦ absurd h0 (by omega), Subsingleton.elim _ _⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨γ₁, h1, hg₁⟩ ⟨γ₂, h2, hg₂⟩
    by_cases hn : 1 ≤ n
    · have hn0 : 0 < n := by omega
      refine ⟨fun k ↦ ∑ r : Fin n, typeIMatrix n γ₁ k r * γ₂ r, fun _ ↦ ?_, ?_⟩
      · dsimp only
        rw [Finset.sum_eq_single (⟨0, hn0⟩ : Fin n)]
        · rw [typeIMatrix_zero_col hn, h1 hn0, h2 hn0, mul_one]
        · intro r _ hr
          have hrpos : (0 : ℕ) < (r : ℕ) := by
            have hv : (r : ℕ) ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
            omega
          rw [typeIMatrix_apply_of_lt _ hrpos, zero_mul]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · rw [Units.val_mul, hg₁, hg₂, typeIMatrix_mul hn]
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨fun i ↦ Fin.elim0 i, fun h0 ↦ absurd h0 (by omega), Subsingleton.elim _ _⟩
  inv_mem' := by
    rintro g ⟨γ, h1, hg⟩
    by_cases hn : 1 ≤ n
    · have hn0 : 0 < n := by omega
      have hmem : (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) ∈ typeIAutMatrixSubgroup F n :=
        (typeIAutMatrixSubgroup F n).inv_mem ⟨γ, hg⟩
      obtain ⟨lam, hlam⟩ := hmem
      refine ⟨lam, fun _ ↦ ?_, hlam⟩
      have hmul : (g : Matrix (Fin n) (Fin n) F) *
          (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F) = 1 := Units.mul_inv g
      rw [hg, hlam, typeIMatrix_mul hn] at hmul
      have h00 := congrFun (congrFun hmul ⟨0, hn0⟩) ⟨0, hn0⟩
      rw [Matrix.one_apply_eq, typeIMatrix_zero_col hn,
        Finset.sum_eq_single (⟨0, hn0⟩ : Fin n)] at h00
      · rw [typeIMatrix_zero_col hn, h1 hn0, one_mul] at h00
        exact h00
      · intro r _ hr
        have hrpos : (0 : ℕ) < (r : ℕ) := by
          have hv : (r : ℕ) ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
          omega
        rw [typeIMatrix_apply_of_lt _ hrpos, zero_mul]
      · intro hmem2; exact absurd (Finset.mem_univ _) hmem2
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨fun i ↦ Fin.elim0 i, fun h0 ↦ absurd h0 (by omega), Subsingleton.elim _ _⟩

/-- Truncated polynomial algebra `F[X] ⧸ (X ^ n)` (Section 2, line 421). -/
abbrev TruncatedPolyRing (F : Type u) [Field F] (n : ℕ) : Type u :=
  Polynomial F ⧸ Ideal.span {(Polynomial.X : Polynomial F) ^ n}

lemma truncPoly_eval_zero_mem (F : Type u) [Field F] {n : ℕ} (hn : 1 ≤ n) :
    ∀ a ∈ Ideal.span {(Polynomial.X : Polynomial F) ^ n}, Polynomial.evalRingHom (0 : F) a = 0 := by
  intro a ha
  rw [Ideal.mem_span_singleton] at ha
  obtain ⟨q, rfl⟩ := ha
  rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X, zero_pow (by omega),
    zero_mul]

/-- The normal subgroup `I(F[X] ⧸ (X ^ n))` of units with constant term `1` in
`F[X] ⧸ (X ^ n)` (Section 2, line 426). -/
noncomputable def oneUnitSubgroup (F : Type u) [Field F] (n : ℕ) (hn : 1 ≤ n) :
    Subgroup (TruncatedPolyRing F n)ˣ :=
  (Units.map (Ideal.Quotient.lift (Ideal.span {(Polynomial.X : Polynomial F) ^ n})
    (Polynomial.evalRingHom (0 : F)) (truncPoly_eval_zero_mem F hn)).toMonoidHom).ker

section TypeISemidirect

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

/-- The diagonal subgroup `D = {f ∈ Aut_{[,]}(L) | ∃ γ : Fˣ, f (b 0) = γ • b 0}` of a cyclic
Leibniz algebra of type (I) (Corollary 2.10). -/
@[expose] def typeIDiagSubgroup (h : IsCyclicLeibnizBasis b α) (_hI : IsTypeI h) :
    Subgroup (LeibnizEquiv F L L) where
  carrier := {f : LeibnizEquiv F L L | ∃ γ : Fˣ, f (b ⟨0, h.hn⟩) = (γ : F) • b ⟨0, h.hn⟩}
  one_mem' := ⟨1, by simp⟩
  mul_mem' := by
    rintro f g ⟨γ₁, hf⟩ ⟨γ₂, hg⟩
    refine ⟨γ₁ * γ₂, ?_⟩
    change f (g (b ⟨0, h.hn⟩)) = ((γ₁ * γ₂ : Fˣ) : F) • b ⟨0, h.hn⟩
    rw [hg, map_smul, hf, smul_smul, Units.val_mul, mul_comm]
  inv_mem' := by
    rintro f ⟨γ, hf⟩
    refine ⟨γ⁻¹, ?_⟩
    change f.symm (b ⟨0, h.hn⟩) = ((γ⁻¹ : Fˣ) : F) • b ⟨0, h.hn⟩
    apply f.injective
    have hsymm : (f : L ≃ₗ[F] L) (f.symm (b ⟨0, h.hn⟩)) = b ⟨0, h.hn⟩ := f.apply_symm_apply _
    have hf' : (f : L ≃ₗ[F] L) (b ⟨0, h.hn⟩) = (γ : F) • b ⟨0, h.hn⟩ := hf
    rw [hsymm, map_smul, hf', smul_smul, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ γ.ne_zero, one_smul]

/-- In type (I), any automorphism `f ∈ typeIDiagSubgroup` acts on `b i` by `(γ : F) ^ (i + 1)`. -/
theorem typeIDiagSubgroup_apply_basis (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h)
    {f : LeibnizEquiv F L L} {γ : Fˣ} (hf : f (b ⟨0, h.hn⟩) = (γ : F) • b ⟨0, h.hn⟩)
    (i : Fin n) :
    f (b i) = ((γ : F) ^ ((i : ℕ) + 1)) • b i := by
  have hmat := (isTypeI_end_iff h hI f.toLinearMap).mp f.map_lie
  have hcol : f (b i) =
      ∑ r : Fin n, typeIMatrix n (fun s ↦ b.repr (f (b ⟨0, h.hn⟩)) s) r i • b r := by
    calc f (b i) = ∑ r : Fin n, LinearMap.toMatrix b b f.toLinearMap r i • b r := by
          simp_rw [LinearMap.toMatrix_apply]
          exact (b.sum_repr (f (b i))).symm
      _ = _ := by rw [hmat]; rfl
  have hn0 : 0 < n := by have := h.hn; omega
  have hγ_coord : ∀ r : Fin n,
      b.repr (f (b ⟨0, h.hn⟩)) r = if r = (⟨0, h.hn⟩ : Fin n) then (γ : F) else 0 := by
    intro r
    rw [hf, map_smul, Finsupp.smul_apply, Module.Basis.repr_self]
    by_cases hr : r = ⟨0, h.hn⟩
    · subst hr; simp
    · simp [hr]
  rw [hcol, Finset.sum_eq_single i]
  · rw [typeIMatrix_apply_of_le _ le_rfl]
    simp only [hn0, ↓reduceDIte]
    have hsub : (⟨(i : ℕ) - (i : ℕ), by omega⟩ : Fin n) = ⟨0, h.hn⟩ := Fin.ext (by dsimp; omega)
    rw [hsub, hγ_coord ⟨0, h.hn⟩, ite_eq_left rfl, pow_succ', mul_comm]
  · intro r _ hr
    by_cases hir : (i : ℕ) ≤ (r : ℕ)
    · rw [typeIMatrix_apply_of_le _ hir]
      simp only [hn0, ↓reduceDIte, hγ_coord]
      have hne : (⟨(r : ℕ) - (i : ℕ), by omega⟩ : Fin n) ≠ ⟨0, h.hn⟩ := by
        intro h0
        have hv := congrArg Fin.val h0
        dsimp at hv
        exact hr (Fin.ext (by omega))
      rw [ite_eq_right hne, mul_zero, zero_smul]
    · rw [typeIMatrix_apply_of_lt _ (by omega), zero_smul]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Auxiliary inverse construction mapping `γ : Fˣ` to the diagonal type-(I) automorphism scaling
basis vector `b k` by `γ ^ (k + 1)`. -/
noncomputable def typeIDiagInvAux (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) (γ : Fˣ) :
    LeibnizEquiv F L L :=
  let M := typeIMatrix n (fun j : Fin n ↦ if j = (⟨0, h.hn⟩ : Fin n) then (γ : F) else 0)
  have hunit : IsUnit M := (isUnit_typeIMatrix_iff h.hn _).mpr (by simp [γ.ne_zero])
  (typeIAutMulEquiv h hI).symm
    ⟨hunit.unit, by
      change (hunit.unit : Matrix (Fin n) (Fin n) F) ∈ typeIEndMatrixSubmonoid F n
      rw [IsUnit.unit_spec]
      exact ⟨fun j : Fin n ↦ if j = (⟨0, h.hn⟩ : Fin n) then (γ : F) else 0, rfl⟩⟩

lemma typeIDiag_inv_basis0 (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) (γ : Fˣ) :
    typeIDiagInvAux h hI γ (b ⟨0, h.hn⟩) = (γ : F) • b ⟨0, h.hn⟩ := by
  let M := typeIMatrix n (fun j : Fin n ↦ if j = (⟨0, h.hn⟩ : Fin n) then (γ : F) else 0)
  have hunit : IsUnit M := (isUnit_typeIMatrix_iff h.hn _).mpr (by simp [γ.ne_zero])
  have he0 : typeIDiagInvAux h hI γ (b ⟨0, h.hn⟩) = ∑ r : Fin n, M r ⟨0, h.hn⟩ • b r := by
    change Matrix.toLin b b (hunit.unit : Matrix (Fin n) (Fin n) F) (b ⟨0, h.hn⟩) = _
    rw [IsUnit.unit_spec, Matrix.toLin_self]
  rw [he0, Finset.sum_eq_single ⟨0, h.hn⟩]
  · simp [M]
  · intro r _ hr
    simp [M, hr]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Group isomorphism `D ≃* Fˣ` (Corollary 2.10). -/
@[expose] noncomputable def typeIDiagEquivUnits (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    typeIDiagSubgroup h hI ≃* Fˣ where
  toFun f := leadCoeffHom h f.1
  invFun γ := ⟨typeIDiagInvAux h hI γ, ⟨γ, typeIDiag_inv_basis0 h hI γ⟩⟩
  left_inv f := by
    ext x
    obtain ⟨γ, hf⟩ := f.2
    have hlead : (fun g : typeIDiagSubgroup h hI ↦ leadCoeffHom h g.1) f = γ := by
      ext
      rw [leadCoeffHom_apply_val, hf, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, smul_eq_mul, mul_one]
    rw [hlead, ← b.sum_repr x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, typeIDiagSubgroup_apply_basis h hI hf i]
    dsimp only
    congr 1
    exact typeIDiagSubgroup_apply_basis h hI
      (f := typeIDiagInvAux h hI γ) (typeIDiag_inv_basis0 h hI γ) i
  right_inv γ := by
    ext
    rw [leadCoeffHom_apply_val, typeIDiag_inv_basis0 h hI γ, map_smul, Finsupp.smul_apply,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  map_mul' f g := map_mul (leadCoeffHom h) f.1 g.1

/-- Group isomorphism `U ≃* UC(n)` in type (I) (Corollary 2.10). -/
noncomputable def typeIUnitShiftEquivUnipotentMatrix (h : IsCyclicLeibnizBasis b α)
    (hI : IsTypeI h) :
    unitShiftSubgroup h ≃* typeIUnipotentMatrixSubgroup F n where
  toFun u :=
    ⟨((typeIAutMulEquiv h hI) u.1).1, by
      refine ⟨fun i ↦ b.repr (u.1 (b ⟨0, h.hn⟩)) i, fun _ ↦ ?_, ?_⟩
      · have hu := u.2
        change u.1 (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩ ∈ derivedIdeal F L at hu
        rw [IsCyclicLeibnizBasis.mem_derivedIdeal_iff h, map_sub, Finsupp.sub_apply,
          Module.Basis.repr_self, Finsupp.single_eq_same, sub_eq_zero] at hu
        exact hu
      · exact (isTypeI_end_iff h hI u.1.toLinearMap).mp u.1.map_lie⟩
  invFun g :=
    let e : LeibnizEquiv F L L := (typeIAutMulEquiv h hI).symm ⟨g.1, by
      obtain ⟨γ, _, hg⟩ := g.2
      exact ⟨γ, hg⟩⟩
    ⟨e, by
      obtain ⟨γ, hγ1, hg⟩ := g.2
      have hn0 : 0 < n := by have := h.hn; omega
      change e (b ⟨0, h.hn⟩) - b ⟨0, h.hn⟩ ∈ derivedIdeal F L
      rw [IsCyclicLeibnizBasis.mem_derivedIdeal_iff h, map_sub, Finsupp.sub_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, sub_eq_zero]
      have he0 : e (b ⟨0, h.hn⟩) =
          ∑ r : Fin n, (g.1 : Matrix (Fin n) (Fin n) F) r ⟨0, h.hn⟩ • b r := by
        change Matrix.toLin b b (g.1 : Matrix (Fin n) (Fin n) F) (b ⟨0, h.hn⟩) = _
        rw [Matrix.toLin_self]
      rw [he0, hg]
      change (Finsupp.applyAddHom ⟨0, h.hn⟩)
        (b.repr (∑ r : Fin n, typeIMatrix n γ r ⟨0, h.hn⟩ • b r)) = 1
      rw [map_sum, map_sum, Finset.sum_eq_single (⟨0, h.hn⟩ : Fin n)]
      · simp [Module.Basis.repr_self, hγ1 hn0]
      · intro r _ hr
        change (b.repr (typeIMatrix n γ r ⟨0, h.hn⟩ • b r)) ⟨0, h.hn⟩ = 0
        rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hr.symm, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem⟩
  left_inv u := by
    ext x
    exact DFunLike.congr_fun ((typeIAutMulEquiv h hI).symm_apply_apply u.1) x
  right_inv g := by
    ext i j
    exact congrFun (congrFun (congrArg (fun u : typeIAutMatrixSubgroup F n ↦
      (u.1 : Matrix (Fin n) (Fin n) F))
      ((typeIAutMulEquiv h hI).apply_symm_apply ⟨g.1, by
        obtain ⟨γ, _, hg⟩ := g.2
        exact ⟨γ, hg⟩⟩)) i) j
  map_mul' u₁ u₂ := by
    ext i j
    exact congrFun (congrFun (congrArg (fun u : typeIAutMatrixSubgroup F n ↦
      (u.1 : Matrix (Fin n) (Fin n) F))
      (map_mul (typeIAutMulEquiv h hI) u₁.1 u₂.1)) i) j

/-- In a cyclic Leibniz algebra of type (I), `unitShiftSubgroup h` and `typeIDiagSubgroup h hI` are
complementary subgroups (`U ∩ D = 1` and `U * D = Aut_{[,]}(L)`) (Corollary 2.10). -/
theorem typeISemidirectComplement (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    (unitShiftSubgroup h).IsComplement' (typeIDiagSubgroup h hI) := by
  refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
  · rw [Subgroup.disjoint_def]
    intro f hfU hfD
    obtain ⟨γ, hfγ⟩ := hfD
    have hγ1 : γ = 1 := by
      have hlead : f ∈ (leadCoeffHom h).ker := unitShiftSubgroup_eq_ker h ▸ hfU
      rw [MonoidHom.mem_ker, Units.ext_iff, leadCoeffHom_apply_val, Units.val_one, hfγ,
        map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hlead
      exact Units.ext hlead
    subst hγ1
    ext x
    change f x = x
    rw [← b.sum_repr x, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, typeIDiagSubgroup_apply_basis h hI hfγ i]
    simp
  · rw [Set.eq_univ_iff_forall]
    intro f
    refine ⟨f * ((typeIDiagEquivUnits h hI).symm (leadCoeffHom h f)).1⁻¹, ?_,
      ((typeIDiagEquivUnits h hI).symm (leadCoeffHom h f)).1,
      ((typeIDiagEquivUnits h hI).symm (leadCoeffHom h f)).2, inv_mul_cancel_right f _⟩
    rw [unitShiftSubgroup_eq_ker h]
    change f * ((typeIDiagEquivUnits h hI).symm (leadCoeffHom h f)).1⁻¹ ∈ (leadCoeffHom h).ker
    rw [MonoidHom.mem_ker, map_mul, map_inv]
    have hlead_d : leadCoeffHom h ((typeIDiagEquivUnits h hI).symm (leadCoeffHom h f)).1 =
        leadCoeffHom h f :=
      (typeIDiagEquivUnits h hI).apply_symm_apply _
    rw [hlead_d, mul_inv_cancel]

/-- Cauchy product coefficient at degree `k` in the truncated polynomial ring `F[X] ⧸ (X ^ n)`. -/
def truncMulCoeff {n : ℕ} (γ lam : Fin n → F) (k : Fin n) : F :=
  ∑ r ∈ (Finset.range ((k : ℕ) + 1)).attach,
    γ ⟨r.1, lt_of_lt_of_le (Finset.mem_range.mp r.2) (Nat.succ_le_of_lt k.2)⟩ *
      lam ⟨(k : ℕ) - r.1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩

private lemma truncMulCoeff_eq_typeIMatrix_mul {n : ℕ} (hn : 1 ≤ n)
    (γ₁ γ₂ : Fin n → F) (h1 : γ₁ ⟨0, hn⟩ = 1) :
    truncMulCoeff γ₁ γ₂ = fun k ↦ (typeIMatrix n γ₁ * typeIMatrix n γ₂) k ⟨0, hn⟩ := by
  ext k
  dsimp [truncMulCoeff]
  rw [typeIMatrix_mul hn, typeIMatrix_zero_col hn]
  refine Finset.sum_bij_ne_zero
    (fun r _ _ ↦ (⟨(k : ℕ) - r.1, by have := k.2; omega⟩ : Fin n))
    ?_ ?_ ?_ ?_
  · intro r _ _; exact Finset.mem_univ _
  · intro r₁ _ _ r₂ _ _ hv
    have h1' := Finset.mem_range.mp r₁.2
    have h2' := Finset.mem_range.mp r₂.2
    have heq := congrArg Fin.val hv
    simp only at heq
    exact Subtype.ext (by omega)
  · intro r _ hr
    have hrk : (r : ℕ) ≤ (k : ℕ) := by
      by_contra hlt
      have : typeIMatrix n γ₁ k r = 0 := typeIMatrix_apply_of_lt _ (by omega)
      exact hr (by simp [this])
    have hrm : (k : ℕ) - (r : ℕ) ∈ Finset.range ((k : ℕ) + 1) :=
      Finset.mem_range.mpr (by omega)
    have hfin : (⟨(k : ℕ) - ((k : ℕ) - (r : ℕ)), by have := k.2; omega⟩ : Fin n) = r :=
      Fin.ext (by simp only; omega)
    refine ⟨⟨(k : ℕ) - (r : ℕ), hrm⟩, Finset.mem_univ _, ?_, hfin⟩
    intro hz
    apply hr
    rw [typeIMatrix_apply_of_le _ hrk]
    simp only [Nat.lt_of_succ_le hn, ↓reduceDIte, h1, one_pow, one_mul]
    rw [hfin] at hz
    exact hz
  · intro r _ _
    have hr := Finset.mem_range.mp r.2
    have hrk : (k : ℕ) - r.1 ≤ (k : ℕ) := by omega
    have hsub : (⟨(k : ℕ) - ((k : ℕ) - r.1), by have := k.2; omega⟩ : Fin n) =
        ⟨r.1, by have := k.2; omega⟩ := Fin.ext (by simp only; omega)
    rw [typeIMatrix_apply_of_le _ hrk]
    simp only [Nat.lt_of_succ_le hn, ↓reduceDIte, h1, one_pow, one_mul, hsub]

/-- Group isomorphism `UC(n) ≃* I(F[X] ⧸ (X ^ n))` identifying unipotent lower-triangular
Toeplitz matrices with units of constant term `1` in `F[X] ⧸ (X ^ n)` (Theorem 2.11 / Theorem A). -/
noncomputable def typeIUnitShiftEquivOneUnit (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    unitShiftSubgroup h ≃* oneUnitSubgroup F n h.hn := by
  have hn0 : 0 < n := by have := h.hn; omega
  let I : Ideal (Polynomial F) := Ideal.span {(Polynomial.X : Polynomial F) ^ n}
  let mkQ : Polynomial F →+* TruncatedPolyRing F n := Ideal.Quotient.mk I
  let toPoly : (Fin n → F) → Polynomial F := fun γ ↦
    ∑ k : Fin n, Polynomial.C (γ k) * Polynomial.X ^ (k : ℕ)
  have htoPoly_coeff : ∀ (γ : Fin n → F) (k : Fin n), (toPoly γ).coeff (k : ℕ) = γ k := by
    intro γ k
    dsimp [toPoly]
    change (Polynomial.lcoeff F (k : ℕ))
      (∑ j : Fin n, Polynomial.C (γ j) * Polynomial.X ^ (j : ℕ)) = γ k
    rw [map_sum, Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      have hne : (j : ℕ) ≠ (k : ℕ) := fun hv ↦ hj (Fin.ext hv)
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have htoPoly_deg : ∀ γ : Fin n → F, (toPoly γ).natDegree < n := by
    intro γ
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
    change (Finset.univ.sup fun k : Fin n ↦
      (Polynomial.C (γ k) * Polynomial.X ^ (k : ℕ)).natDegree) < n
    rw [Finset.sup_lt_iff hn0]
    intro k _
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    rw [Polynomial.natDegree_X_pow]
    exact k.2
  have hquot_eq : ∀ p : Polynomial F,
      mkQ p = mkQ (toPoly fun k : Fin n ↦ p.coeff (k : ℕ)) := by
    intro p
    rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
      Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [Polynomial.coeff_sub, htoPoly_coeff _ ⟨d, hd⟩, sub_self]
  have hmul_poly : ∀ (γ lam : Fin n → F),
      mkQ (toPoly γ * toPoly lam) = mkQ (toPoly (truncMulCoeff γ lam)) := by
    intro γ lam
    rw [hquot_eq (toPoly γ * toPoly lam)]
    congr 2
    ext k
    dsimp [truncMulCoeff]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      ← Finset.sum_attach]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only
    rw [htoPoly_coeff _ ⟨r.1, _⟩, htoPoly_coeff _ ⟨(k : ℕ) - r.1, _⟩]
  have hval_inv_one : ∀ g : typeIUnipotentMatrixSubgroup F n,
      mkQ (toPoly fun i ↦ (g.1 : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩) *
        mkQ (toPoly fun i ↦ (g.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 i ⟨0, h.hn⟩) =
        1 := by
    intro g
    let γ : Fin n → F := fun i ↦ (g.1 : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩
    let γinv : Fin n → F :=
      fun i ↦ (g.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 i ⟨0, h.hn⟩
    rw [← map_mul, hmul_poly]
    rcases g.2 with ⟨γ₀, hγ₀1, hg⟩
    rcases (typeIUnipotentMatrixSubgroup F n).inv_mem g.2 with ⟨γ₁, _, hginv⟩
    have hγ_eq : γ = γ₀ := funext fun i ↦ by dsimp [γ]; rw [hg, typeIMatrix_zero_col h.hn]
    have hγinv_eq : γinv = γ₁ := funext fun i ↦ by
      dsimp [γinv]; rw [hginv, typeIMatrix_zero_col h.hn]
    have h1 : toPoly (truncMulCoeff γ γinv) = 1 := by
      ext d
      by_cases hd : d < n
      · have hk : (⟨d, hd⟩ : Fin n).1 = d := rfl
        rw [← hk, htoPoly_coeff _ ⟨d, hd⟩, Polynomial.coeff_one,
          truncMulCoeff_eq_typeIMatrix_mul h.hn γ γinv (by rw [hγ_eq]; exact hγ₀1 hn0)]
        have hmul_val : (g.1 : Matrix (Fin n) (Fin n) F) *
            (g.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 = 1 := Units.mul_inv g.1
        have hmat := congrFun (congrFun hmul_val ⟨d, hd⟩) ⟨0, h.hn⟩
        rw [← hγ_eq] at hg
        rw [← hγinv_eq] at hginv
        rw [← hg, ← hginv]
        dsimp only
        rw [hmat, Matrix.one_apply]
        by_cases hd0 : d = 0
        · subst hd0; simp
        · have hne : (⟨d, hd⟩ : Fin n) ≠ ⟨0, h.hn⟩ := Fin.ne_of_val_ne hd0
          simp [hd0, hne]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (htoPoly_deg _) (by omega)),
          Polynomial.coeff_one, ite_eq_right (by omega)]
    rw [h1, map_one]
  let toQuot : typeIUnipotentMatrixSubgroup F n →* oneUnitSubgroup F n h.hn :=
    { toFun := fun g ↦
        ⟨{ val := mkQ (toPoly fun i ↦ (g.1 : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩)
           inv := mkQ (toPoly fun i ↦
             (g.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 i ⟨0, h.hn⟩)
           val_inv := hval_inv_one g
           inv_val := by rw [mul_comm]; exact hval_inv_one g },
         by
           dsimp only [oneUnitSubgroup]
           rw [MonoidHom.mem_ker, Units.ext_iff, Units.coe_map, Units.val_one]
           change Ideal.Quotient.lift I (Polynomial.evalRingHom (0 : F))
             (truncPoly_eval_zero_mem F h.hn) (mkQ (toPoly _)) = 1
           rw [Ideal.Quotient.lift_mk, Polynomial.coe_evalRingHom,
             ← Polynomial.coeff_zero_eq_eval_zero, htoPoly_coeff _ ⟨0, h.hn⟩]
           rcases g.2 with ⟨γ₀, h1, hg⟩
           rw [hg, typeIMatrix_zero_col h.hn, h1 hn0]⟩
      map_one' := by
        apply Subtype.ext
        apply Units.ext
        dsimp [toPoly]
        rw [Finset.sum_eq_single (⟨0, h.hn⟩ : Fin n)]
        · simp
        · intro k _ hk
          rw [Matrix.one_apply_ne hk]
          simp
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      map_mul' := fun g₁ g₂ ↦ by
        apply Subtype.ext
        apply Units.ext
        rcases g₁.2 with ⟨γ₁, h1, hg₁⟩
        rcases g₂.2 with ⟨γ₂, h2, hg₂⟩
        have hcol1 : (fun i ↦ (g₁.1 : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩) = γ₁ :=
          funext fun i ↦ by rw [hg₁, typeIMatrix_zero_col h.hn]
        have hcol2 : (fun i ↦ (g₂.1 : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩) = γ₂ :=
          funext fun i ↦ by rw [hg₂, typeIMatrix_zero_col h.hn]
        have hcol12 : (fun i ↦ ((g₁ * g₂).1 : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩) =
            truncMulCoeff γ₁ γ₂ := by
          rw [truncMulCoeff_eq_typeIMatrix_mul h.hn γ₁ γ₂ (h1 hn0)]
          ext k
          simp [Units.val_mul, hg₁, hg₂]
        change mkQ (toPoly _) = mkQ (toPoly _) * mkQ (toPoly _)
        rw [hcol1, hcol2, hcol12, ← map_mul, hmul_poly] }
  have hbij : Function.Bijective toQuot := by
    refine ⟨?_, ?_⟩
    · rw [injective_iff_map_eq_one]
      intro g hg
      have hg_val := congrArg (fun u : oneUnitSubgroup F n h.hn ↦ (u.1 : TruncatedPolyRing F n)) hg
      rw [OneMemClass.coe_one, Units.val_one] at hg_val
      obtain ⟨γ, h1, hmat⟩ := g.2
      have hcol : (fun i ↦ (g.1 : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩) = γ :=
        funext fun i ↦ by rw [hmat, typeIMatrix_zero_col h.hn]
      change mkQ (toPoly _) = 1 at hg_val
      rw [hcol, ← map_one mkQ, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem,
        Ideal.mem_span_singleton, Polynomial.X_pow_dvd_iff] at hg_val
      have hγ_eq : γ = Pi.single ⟨0, h.hn⟩ 1 := by
        ext k
        have hk := hg_val k.1 k.2
        rw [Polynomial.coeff_sub, htoPoly_coeff, sub_eq_zero, Polynomial.coeff_one] at hk
        by_cases hk0 : (k : ℕ) = 0
        · have heq : k = ⟨0, h.hn⟩ := Fin.ext hk0
          subst heq
          simp [h1 hn0]
        · have hne : k ≠ ⟨0, h.hn⟩ := Fin.ne_of_val_ne hk0
          rw [hk, Pi.single_eq_of_ne hne]
          simp [hk0]
      ext i j
      rw [hmat, hγ_eq, typeIMatrix_one h.hn]
      rfl
    · intro u
      obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (u.1 : TruncatedPolyRing F n)
      let γ : Fin n → F := fun k ↦ p.coeff (k : ℕ)
      have hγ0 : γ ⟨0, h.hn⟩ = 1 := by
        have hu := u.2
        change Units.map (Ideal.Quotient.lift I (Polynomial.evalRingHom (0 : F))
          (truncPoly_eval_zero_mem F h.hn)).toMonoidHom u.1 = 1 at hu
        rw [Units.ext_iff, Units.coe_map, Units.val_one, ← hp] at hu
        change Ideal.Quotient.lift I (Polynomial.evalRingHom (0 : F)) _ (mkQ p) = 1 at hu
        rw [Ideal.Quotient.lift_mk, Polynomial.coe_evalRingHom,
          ← Polynomial.coeff_zero_eq_eval_zero] at hu
        exact hu
      have hunit : IsUnit (typeIMatrix n γ) := (isUnit_typeIMatrix_iff h.hn γ).mpr (by simp [hγ0])
      let g : typeIUnipotentMatrixSubgroup F n :=
        ⟨hunit.unit, ⟨γ, fun _ ↦ hγ0, IsUnit.unit_spec hunit⟩⟩
      refine ⟨g, ?_⟩
      apply Subtype.ext
      apply Units.ext
      change mkQ (toPoly fun i ↦ (hunit.unit : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩) =
        (u.1 : TruncatedPolyRing F n)
      have hcol : (fun i ↦ (hunit.unit : Matrix (Fin n) (Fin n) F) i ⟨0, h.hn⟩) = γ :=
        funext fun i ↦ by rw [IsUnit.unit_spec, typeIMatrix_zero_col h.hn]
      rw [hcol, ← hquot_eq p, hp]
  exact (typeIUnitShiftEquivUnipotentMatrix h hI).trans (MulEquiv.ofBijective toQuot hbij)

lemma typeIDiag_le_normalizer_unitShift (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    typeIDiagSubgroup h hI ≤ Subgroup.normalizer (unitShiftSubgroup h) := by
  intro x _
  rw [Subgroup.mem_normalizer_iff]
  intro m
  refine ⟨fun hm ↦ (unitShiftSubgroup_normal h).conj_mem m hm x, fun hm ↦ ?_⟩
  have hconj := (unitShiftSubgroup_normal h).conj_mem (x * m * x⁻¹) hm x⁻¹
  simpa [mul_assoc] using hconj

/-- The conjugation action `Fˣ →* MulAut (oneUnitSubgroup F n h.hn)` transported along
`D ≃* Fˣ` and `U ≃* I(F[X] ⧸ (X ^ n))`. -/
noncomputable def typeIActionHom (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    Fˣ →* MulAut (oneUnitSubgroup F n h.hn) :=
  (MulAut.congr (typeIUnitShiftEquivOneUnit h hI)).toMonoidHom.comp
    (((unitShiftSubgroup h).normalizerMonoidHom.comp
      (Subgroup.inclusion (typeIDiag_le_normalizer_unitShift h hI))).comp
      (typeIDiagEquivUnits h hI).symm.toMonoidHom)

/-- **Theorem A** (Theorem 2.11, `main.tex:429-431`): The automorphism group `Aut_{[,]}(L)` of a
finite-dimensional cyclic left Leibniz algebra `L` of type (I) over a field `F` is isomorphic to a
semidirect product `I(F[X] ⧸ (X ^ n)) ⋊ Fˣ`. -/
theorem theorem_A (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    Nonempty (LeibnizEquiv F L L ≃*
      oneUnitSubgroup F n h.hn ⋊[typeIActionHom h hI] Fˣ) := by
  refine ⟨(SemidirectProduct.mulEquivSubgroup (typeISemidirectComplement h hI)).symm.trans
    (SemidirectProduct.congr (typeIUnitShiftEquivOneUnit h hI) (typeIDiagEquivUnits h hI) ?_)⟩
  intro g
  ext x
  simp [typeIActionHom]

end TypeISemidirect

end Papers.arxiv_2108_06794

end
