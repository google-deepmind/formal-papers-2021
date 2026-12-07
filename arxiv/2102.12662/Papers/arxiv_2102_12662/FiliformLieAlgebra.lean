module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "A sandwich in thin Lie
   algebras", arXiv:2102.12662 (v2), https://arxiv.org/abs/2102.12662 (Proc. Edinb. Math. Soc.,
   II. Ser. 65 (2022), 136-145). Original paper copyright (c) 2021 Sandro Mattarei, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Basic
public import Papers.arxiv_2102_12662.SandwichTheory

import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Standard Filiform Graded Lie Algebra of Maximal Class

Over an arbitrary field `F`, this module constructs the standard infinite-dimensional positively
$\mathbb{N}$-graded metabelian filiform Lie algebra $\mathfrak{m}_0(F) = F x \ltimes
\bigoplus_{k \ge 1} F u_k$ and proves under standard Lean axioms that it is an
infinite-dimensional graded Lie algebra of maximal class (`IsMaximalClassGradedLieAlgebra`),
instantiating the maximal-class sandwich theorems while confirming that graded Lie algebras of
maximal class are not thin (`¬ IsThinLieAlgebra`).

## Main declarations

- `FiliformLieAlgebra`: the Lie algebra $\mathfrak{m}_0(R)$ with degree-$1$ derivation generator
  `FiliformLieAlgebra.genX` and abelian basis `FiliformLieAlgebra.basisU` (with
  `FiliformLieAlgebra.genY = FiliformLieAlgebra.basisU R 0`).
- `FiliformLieAlgebra.grade`, `FiliformLieAlgebra.instGradedLieAlgebra`,
  `FiliformLieAlgebra.instIsPosGradedLieAlgebra`, `FiliformLieAlgebra.instHasCoveringProperty`,
  `FiliformLieAlgebra.instIsThinCoveringLieAlgebra`,
  `FiliformLieAlgebra.instIsMaximalClassGradedLieAlgebra`: positive $\mathbb{N}$-grading, covering
  property, and maximal-class instance over any field `F`.
- `FiliformLieAlgebra.span_genY_eq_gradedCentralizer`,
  `FiliformLieAlgebra.isAdSquareZero_genY`,
  `FiliformLieAlgebra.isSandwich_genY_of_two_ne_zero`,
  `FiliformLieAlgebra.isSandwich_genY_rat`, and
  `FiliformLieAlgebra.not_isThinLieAlgebra`: centralizer identification, square-zero adjoint and
  sandwich witnesses on `FiliformLieAlgebra`, and exclusion from `IsThinLieAlgebra`.

## Source correspondence

- Sections 1 and 2 (`Sandwiches.tex`,
  `arXiv:2102.12662v2`, lines 129–131 and 190–197): infinite-dimensional graded Lie algebras of
  maximal class, exclusion from thin Lie algebras, and the sandwich property of a generator $y$ of
  $C_{L_1}(L_2)$.
-/

public section

open scoped DirectSum

namespace Papers.arxiv_2102_12662

open LieAlgebra

/-- The standard infinite-dimensional filiform Lie algebra $\mathfrak{m}_0(R) = R x \ltimes
\bigoplus_{j \ge 0} R u_{j+1}$, represented by the scalar coefficient of $x$ together with a
finitely supported sequence of coefficients along $(u_{j+1})_{j \ge 0}$. -/
@[ext]
structure FiliformLieAlgebra (R : Type*) [Zero R] where
  /-- Coordinate along the degree-$1$ derivation generator $x$. -/
  coeffX : R
  /-- Finitely supported coordinates along the abelian basis $(u_{j+1})_{j \ge 0}$. -/
  seq : ℕ →₀ R

namespace FiliformLieAlgebra

section RingStructure

variable {R : Type*} [CommRing R]

/-- Zero element of `FiliformLieAlgebra R`. -/
instance instZero : Zero (FiliformLieAlgebra R) := ⟨⟨0, 0⟩⟩

/-- Addition on `FiliformLieAlgebra R`. -/
noncomputable instance instAdd : Add (FiliformLieAlgebra R) :=
  ⟨fun u v ↦ ⟨u.coeffX + v.coeffX, u.seq + v.seq⟩⟩

/-- Negation on `FiliformLieAlgebra R`. -/
noncomputable instance instNeg : Neg (FiliformLieAlgebra R) :=
  ⟨fun u ↦ ⟨-u.coeffX, -u.seq⟩⟩

/-- Subtraction on `FiliformLieAlgebra R`. -/
noncomputable instance instSub : Sub (FiliformLieAlgebra R) :=
  ⟨fun u v ↦ ⟨u.coeffX - v.coeffX, u.seq - v.seq⟩⟩

/-- Scalar multiplication by `S` on `FiliformLieAlgebra R`. -/
noncomputable instance instSMul {S : Type*} [Monoid S] [DistribMulAction S R] :
    SMul S (FiliformLieAlgebra R) :=
  ⟨fun c u ↦ ⟨c • u.coeffX, c • u.seq⟩⟩

@[simp] theorem zero_coeffX : (0 : FiliformLieAlgebra R).coeffX = 0 := by rfl
@[simp] theorem zero_seq : (0 : FiliformLieAlgebra R).seq = 0 := by rfl
@[simp] theorem add_coeffX (u v : FiliformLieAlgebra R) :
    (u + v).coeffX = u.coeffX + v.coeffX := by rfl
@[simp] theorem add_seq (u v : FiliformLieAlgebra R) : (u + v).seq = u.seq + v.seq := by rfl
@[simp] theorem neg_coeffX (u : FiliformLieAlgebra R) : (-u).coeffX = -u.coeffX := by rfl
@[simp] theorem neg_seq (u : FiliformLieAlgebra R) : (-u).seq = -u.seq := by rfl
@[simp] theorem sub_coeffX (u v : FiliformLieAlgebra R) :
    (u - v).coeffX = u.coeffX - v.coeffX := by rfl
@[simp] theorem sub_seq (u v : FiliformLieAlgebra R) : (u - v).seq = u.seq - v.seq := by rfl

@[simp] theorem smul_coeffX {S : Type*} [Monoid S] [DistribMulAction S R]
    (c : S) (u : FiliformLieAlgebra R) : (c • u).coeffX = c • u.coeffX := by rfl

@[simp] theorem smul_seq {S : Type*} [Monoid S] [DistribMulAction S R]
    (c : S) (u : FiliformLieAlgebra R) : (c • u).seq = c • u.seq := by rfl

/-- Additive commutative group structure on `FiliformLieAlgebra R`. -/
noncomputable instance instAddCommGroup : AddCommGroup (FiliformLieAlgebra R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  add_comm a b := by ext <;> simp [add_comm]

/-- `R`-module structure on `FiliformLieAlgebra R`. -/
noncomputable instance instModule : Module R (FiliformLieAlgebra R) where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp [mul_smul, mul_assoc]
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp [smul_add, mul_add]
  add_smul r s a := by ext <;> simp [add_smul, add_mul]
  zero_smul a := by ext <;> simp

/-- Lie bracket on `FiliformLieAlgebra R`, determined by $\llbracket u_{j+1}, x \rrbracket =
u_{j+2}$ and $\llbracket u_i, u_j \rrbracket = 0$. -/
noncomputable instance instBracket : Bracket (FiliformLieAlgebra R) (FiliformLieAlgebra R) where
  bracket u v :=
    ⟨0, v.coeffX • Finsupp.lmapDomain R R Nat.succ u.seq -
      u.coeffX • Finsupp.lmapDomain R R Nat.succ v.seq⟩

@[simp]
theorem lie_coeffX (u v : FiliformLieAlgebra R) : ⁅u, v⁆.coeffX = 0 := by rfl

@[simp]
theorem lie_seq (u v : FiliformLieAlgebra R) :
    ⁅u, v⁆.seq =
      v.coeffX • u.seq.mapDomain Nat.succ - u.coeffX • v.seq.mapDomain Nat.succ := by rfl

private lemma lie_seq_lmapDomain (u v : FiliformLieAlgebra R) :
    ⁅u, v⁆.seq =
      v.coeffX • Finsupp.lmapDomain R R Nat.succ u.seq -
        u.coeffX • Finsupp.lmapDomain R R Nat.succ v.seq := rfl

/-- Lie ring structure on `FiliformLieAlgebra R`. -/
noncomputable instance instLieRing : LieRing (FiliformLieAlgebra R) where
  add_lie u v w := by
    apply FiliformLieAlgebra.ext (by simp)
    simp only [lie_seq_lmapDomain, add_coeffX, add_seq, map_add]
    module
  lie_add u v w := by
    apply FiliformLieAlgebra.ext (by simp)
    simp only [lie_seq_lmapDomain, add_coeffX, add_seq, map_add]
    module
  lie_self u := by
    apply FiliformLieAlgebra.ext (by simp)
    simp only [lie_seq_lmapDomain, sub_self, zero_seq]
  leibniz_lie u v w := by
    apply FiliformLieAlgebra.ext (by simp)
    simp only [lie_seq_lmapDomain, lie_coeffX, add_seq, map_sub, map_smul, zero_smul, zero_sub,
      sub_zero]
    module

/-- `R`-Lie algebra structure on `FiliformLieAlgebra R`. -/
noncomputable instance instLieAlgebra : LieAlgebra R (FiliformLieAlgebra R) where
  lie_smul c u v := by
    apply FiliformLieAlgebra.ext (by simp)
    simp only [lie_seq_lmapDomain, smul_coeffX, smul_seq, map_smul, smul_eq_mul]
    module

variable (R)

/-- The degree-$1$ derivation generator $x = (1, 0)$ of `FiliformLieAlgebra R`. -/
def genX : FiliformLieAlgebra R := ⟨1, 0⟩

/-- The $(j + 1)$-st abelian basis element $u_{j+1}$ of `FiliformLieAlgebra R` ($j \ge 0$). -/
noncomputable def basisU (j : ℕ) : FiliformLieAlgebra R := ⟨0, Finsupp.single j 1⟩

/-- The degree-$1$ generator $y = u_1$ spanning $C_{L_1}(L_2)$ in `FiliformLieAlgebra R`. -/
noncomputable def genY : FiliformLieAlgebra R := basisU R 0

variable {R}

/-- Definitional equality `genY R = basisU R 0`. -/
theorem genY_def : genY R = basisU R 0 := by rfl

@[simp] theorem genX_coeffX : (genX R).coeffX = 1 := by rfl
@[simp] theorem genX_seq : (genX R).seq = 0 := by rfl
@[simp] theorem basisU_coeffX (j : ℕ) : (basisU R j).coeffX = 0 := by rfl
@[simp] theorem basisU_seq (j : ℕ) : (basisU R j).seq = Finsupp.single j 1 := by rfl
@[simp] theorem genY_coeffX : (genY R).coeffX = 0 := by rfl
@[simp] theorem genY_seq : (genY R).seq = Finsupp.single 0 1 := by rfl

/-- Over a nontrivial commutative ring, `genX R` is nonzero. -/
theorem genX_ne_zero [Nontrivial R] : genX R ≠ 0 := by
  intro h
  have hx := congrArg coeffX h
  simp at hx

/-- Over a nontrivial commutative ring, each `basisU R j` is nonzero. -/
theorem basisU_ne_zero [Nontrivial R] (j : ℕ) : basisU R j ≠ 0 := by
  intro h
  have hj := congrFun (congrArg DFunLike.coe (congrArg seq h)) j
  simp at hj

/-- Over a nontrivial commutative ring, `genY R` is nonzero. -/
theorem genY_ne_zero [Nontrivial R] : genY R ≠ 0 :=
  basisU_ne_zero 0

/-- Bracketing $u_{j+1}$ on the right with $x$ shifts the index to $u_{j+2}$. -/
@[simp]
theorem lie_basisU_genX (j : ℕ) : ⁅basisU R j, genX R⁆ = basisU R (j + 1) := by
  ext <;> simp [Finsupp.mapDomain_single]

/-- Bracketing $x$ with $u_{j+1}$ yields $-u_{j+2}$. -/
@[simp]
theorem lie_genX_basisU (j : ℕ) : ⁅genX R, basisU R j⁆ = -basisU R (j + 1) := by
  rw [← lie_skew, lie_basisU_genX]

/-- The elements $u_{i+1}$ and $u_{j+1}$ commute for all $i, j \in \mathbb{N}$. -/
@[simp]
theorem lie_basisU_basisU (i j : ℕ) : ⁅basisU R i, basisU R j⁆ = 0 := by
  ext <;> simp

/-- Bracketing $y = u_1$ on the right with $x$ yields $u_2$. -/
@[simp]
theorem lie_genY_genX : ⁅genY R, genX R⁆ = basisU R 1 := by
  rw [genY_def, lie_basisU_genX]

/-- Bracketing $x$ with $y = u_1$ yields $-u_2$. -/
@[simp]
theorem lie_genX_genY : ⁅genX R, genY R⁆ = -basisU R 1 := by
  rw [genY_def, lie_genX_basisU]

/-! ### Positive $\mathbb{N}$-grading -/

variable (R)

/-- The positive $\mathbb{N}$-grading on `FiliformLieAlgebra R`: degree $0$ is $\bot$, degree $1$
is spanned by `genX R` and `genY R`, and degree $k + 2$ is spanned by `basisU R (k + 1)`. -/
def grade (n : ℕ) : Submodule R (FiliformLieAlgebra R) where
  carrier := {u | (n ≠ 1 → u.coeffX = 0) ∧ ∀ j : ℕ, j + 1 ≠ n → u.seq j = 0}
  zero_mem' := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  add_mem' ha hb :=
    ⟨fun hn ↦ by simp [ha.1 hn, hb.1 hn], fun j hj ↦ by simp [ha.2 j hj, hb.2 j hj]⟩
  smul_mem' c u hu :=
    ⟨fun hn ↦ by simp [hu.1 hn], fun j hj ↦ by simp [hu.2 j hj]⟩

variable {R}

/-- Carrier characterization of `FiliformLieAlgebra.grade`. -/
theorem grade_def (n : ℕ) :
    (grade R n : Set (FiliformLieAlgebra R)) =
      {u | (n ≠ 1 → u.coeffX = 0) ∧ ∀ j : ℕ, j + 1 ≠ n → u.seq j = 0} := by
  rfl

/-- Membership characterization for `FiliformLieAlgebra.grade`. -/
@[simp, grind =]
theorem mem_grade_iff {n : ℕ} {u : FiliformLieAlgebra R} :
    u ∈ grade R n ↔ (n ≠ 1 → u.coeffX = 0) ∧ ∀ j : ℕ, j + 1 ≠ n → u.seq j = 0 := by
  rfl

/-- The degree-$0$ component of `FiliformLieAlgebra R` vanishes. -/
@[simp]
theorem grade_zero : grade R 0 = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  rw [Submodule.mem_bot]
  rcases mem_grade_iff.mp hu with ⟨hx, hs⟩
  ext j
  · exact hx (by decide)
  · exact hs j (Nat.succ_ne_zero j)

/-- The generator `genX R` lies in degree $1$. -/
theorem genX_mem_grade_one : genX R ∈ grade R 1 :=
  ⟨fun h ↦ (h rfl).elim, fun _ _ ↦ rfl⟩

/-- Each basis element `basisU R j` lies in degree $j + 1$. -/
theorem basisU_mem_grade (j : ℕ) : basisU R j ∈ grade R (j + 1) :=
  ⟨fun _ ↦ rfl, fun i hi ↦ Finsupp.single_eq_of_ne (by omega : i ≠ j)⟩

/-- The generator `genY R` lies in degree $1$. -/
theorem genY_mem_grade_one : genY R ∈ grade R 1 :=
  basisU_mem_grade 0

/-- Every element of `grade R 1` decomposes as `u.coeffX • genX R + u.seq 0 • genY R`. -/
theorem eq_smul_genX_add_smul_genY_of_mem_grade_one {u : FiliformLieAlgebra R}
    (hu : u ∈ grade R 1) :
    u = u.coeffX • genX R + u.seq 0 • genY R := by
  ext j
  · simp
  · by_cases hj : j = 0
    · subst hj
      simp
    · have h0 : u.seq j = 0 := (mem_grade_iff.mp hu).2 j (by omega)
      simp [h0, Finsupp.single_eq_of_ne hj]

/-- Every element of `grade R (k + 2)` equals `u.seq (k + 1) • basisU R (k + 1)`. -/
theorem eq_smul_basisU_of_mem_grade_succ_succ {k : ℕ} {u : FiliformLieAlgebra R}
    (hu : u ∈ grade R (k + 2)) :
    u = u.seq (k + 1) • basisU R (k + 1) := by
  rcases mem_grade_iff.mp hu with ⟨hx, hs⟩
  ext j
  · simp [hx (by omega)]
  · by_cases hj : j = k + 1
    · subst hj
      simp
    · simp [hs j (by omega), Finsupp.single_eq_of_ne hj]

/-- `genX R` and `genY R` span `grade R 1`. -/
theorem span_genX_genY :
    Submodule.span R ({genX R, genY R} : Set (FiliformLieAlgebra R)) = grade R 1 := by
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rw [Submodule.span_le]
    rintro v (rfl | rfl)
    · exact genX_mem_grade_one
    · exact genY_mem_grade_one
  · rw [eq_smul_genX_add_smul_genY_of_mem_grade_one hu, Submodule.mem_span_pair]
    exact ⟨u.coeffX, u.seq 0, rfl⟩

/-- For every $k \ge 0$, `basisU R (k + 1)` spans `grade R (k + 2)`. -/
theorem span_basisU_succ (k : ℕ) :
    Submodule.span R {basisU R (k + 1)} = grade R (k + 2) := by
  refine le_antisymm
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (basisU_mem_grade (k + 1))))
    fun u hu ↦ ?_
  rw [eq_smul_basisU_of_mem_grade_succ_succ hu, Submodule.mem_span_singleton]
  exact ⟨u.seq (k + 1), rfl⟩

/-- Internal direct-sum decomposition of `FiliformLieAlgebra R` into `grade R n`. -/
noncomputable instance instDecompositionGrade : DirectSum.Decomposition (grade R) :=
  let projCoeffX : FiliformLieAlgebra R →ₗ[R] R :=
    { toFun := fun u ↦ u.coeffX
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let projSeq : FiliformLieAlgebra R →ₗ[R] (ℕ →₀ R) :=
    { toFun := fun u ↦ u.seq
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let includeSeq : (ℕ →₀ R) →ₗ[R] FiliformLieAlgebra R :=
    { toFun := fun f ↦ ⟨0, f⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let xMap : R →ₗ[R] ⨁ n : ℕ, grade R n :=
    LinearMap.toSpanSingleton R _
      (DirectSum.lof R ℕ (fun n ↦ grade R n) 1 ⟨genX R, genX_mem_grade_one⟩)
  let uMap : ℕ → R →ₗ[R] ⨁ n : ℕ, grade R n := fun j ↦
    LinearMap.toSpanSingleton R _
      (DirectSum.lof R ℕ (fun n ↦ grade R n) (j + 1) ⟨basisU R j, basisU_mem_grade j⟩)
  let decomposeGradeMap : FiliformLieAlgebra R →ₗ[R] ⨁ n : ℕ, grade R n :=
    xMap.comp projCoeffX + (Finsupp.lsum R uMap).comp projSeq
  DirectSum.Decomposition.ofLinearMap (grade R) decomposeGradeMap
    (LinearMap.ext fun u ↦ by
      have hcoe_lsum :
          (DirectSum.coeLinearMap (grade R)).comp (Finsupp.lsum R uMap) = includeSeq := by
        refine Finsupp.lhom_ext' fun j ↦ LinearMap.ext fun c ↦ ?_
        simp only [uMap, includeSeq, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        ext <;> simp
      have hseq := LinearMap.congr_fun hcoe_lsum u.seq
      simp only [LinearMap.comp_apply] at hseq
      simp only [decomposeGradeMap, xMap, projCoeffX, projSeq, includeSeq, LinearMap.comp_apply,
        LinearMap.add_apply, map_add, hseq, LinearMap.coe_mk, AddHom.coe_mk,
        LinearMap.toSpanSingleton_apply, map_smul, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      ext <;> simp)
    (DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof, LinearMap.id_apply]
      match n with
      | 0 =>
        have hv0 : v.1 = 0 := by simpa only [grade_zero, Submodule.mem_bot] using v.2
        have hv : v = 0 := Subtype.ext hv0
        simp [hv]
      | 1 =>
        have hf : v.1.seq = Finsupp.single 0 (v.1.seq 0) := by
          ext j
          by_cases hj : j = 0
          · subst hj; simp
          · simp [(mem_grade_iff.mp v.2).2 j (by omega), Finsupp.single_eq_of_ne hj]
        have hv_eq : (⟨v.1.coeffX • genX R, Submodule.smul_mem _ _ genX_mem_grade_one⟩ :
              grade R 1) +
            ⟨v.1.seq 0 • genY R, Submodule.smul_mem _ _ genY_mem_grade_one⟩ = v :=
          Subtype.ext (eq_smul_genX_add_smul_genY_of_mem_grade_one v.2).symm
        dsimp only [decomposeGradeMap, xMap, uMap, projCoeffX, projSeq, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [LinearMap.toSpanSingleton_apply, hf, Finsupp.lsum_single,
          LinearMap.toSpanSingleton_apply, ← map_smul, ← map_smul, ← map_add]
        exact congrArg (DirectSum.lof R ℕ (fun n ↦ grade R n) 1) hv_eq
      | k + 2 =>
        have hx0 : v.1.coeffX = 0 := (mem_grade_iff.mp v.2).1 (by omega)
        have hf : v.1.seq = Finsupp.single (k + 1) (v.1.seq (k + 1)) := by
          ext j
          by_cases hj : j = k + 1
          · subst hj; simp
          · simp [(mem_grade_iff.mp v.2).2 j (by omega), Finsupp.single_eq_of_ne hj]
        have hv_eq : (⟨v.1.seq (k + 1) • basisU R (k + 1),
              Submodule.smul_mem _ _ (basisU_mem_grade (k + 1))⟩ : grade R (k + 2)) = v :=
          Subtype.ext (eq_smul_basisU_of_mem_grade_succ_succ v.2).symm
        dsimp only [decomposeGradeMap, xMap, uMap, projCoeffX, projSeq, LinearMap.add_apply,
          LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
        rw [hx0, hf, map_zero, zero_add, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
          ← map_smul]
        exact congrArg (DirectSum.lof R ℕ (fun n ↦ grade R n) (k + 2)) hv_eq)

private lemma mapDomain_succ_zero (f : ℕ →₀ R) : f.mapDomain Nat.succ 0 = 0 := by
  rw [Finsupp.mapDomain_of_notMem_range]
  rintro ⟨k, hk⟩
  exact Nat.succ_ne_zero k hk

private lemma mapDomain_succ_succ (f : ℕ →₀ R) (i : ℕ) : f.mapDomain Nat.succ (i + 1) = f i :=
  Finsupp.mapDomain_apply' Set.univ f (Set.subset_univ _) Nat.succ_injective.injOn trivial

/-- `FiliformLieAlgebra.grade R` makes `FiliformLieAlgebra R` an $\mathbb{N}$-graded Lie
algebra. -/
noncomputable instance instGradedLieAlgebra : GradedLieAlgebra (grade R) where
  bracket_mem {m n u v} hu hv := by
    rw [mem_grade_iff] at hu hv ⊢
    refine ⟨fun _ ↦ rfl, fun j hj ↦ ?_⟩
    rw [vadd_eq_add] at hj
    cases j with
    | zero =>
      rw [lie_seq, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        mapDomain_succ_zero, mapDomain_succ_zero, smul_zero, smul_zero, sub_self]
    | succ i =>
      rw [lie_seq, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, mapDomain_succ_succ, mapDomain_succ_succ]
      have h1 : v.coeffX * u.seq i = 0 := by
        by_cases hn : n = 1
        · subst hn
          rw [hu.2 i (by omega), mul_zero]
        · rw [hv.1 hn, zero_mul]
      have h2 : u.coeffX * v.seq i = 0 := by
        by_cases hm : m = 1
        · subst hm
          rw [hv.2 i (by omega), mul_zero]
        · rw [hu.1 hm, zero_mul]
      rw [h1, h2, sub_zero]
  toDecomposition := instDecompositionGrade

end RingStructure

/-- Linear equivalence identifying `grade R 1` with `R × R`. -/
noncomputable def gradeOneEquiv (R : Type*) [CommRing R] : grade R 1 ≃ₗ[R] R × R where
  toFun u := (u.1.coeffX, u.1.seq 0)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1 • genX R + p.2 • genY R,
    Submodule.add_mem _ (Submodule.smul_mem _ _ genX_mem_grade_one)
      (Submodule.smul_mem _ _ genY_mem_grade_one)⟩
  left_inv u := Subtype.ext (eq_smul_genX_add_smul_genY_of_mem_grade_one u.2).symm
  right_inv p := by ext <;> simp

/-! ### Maximal-class structure and sandwich witnesses over a field -/

section FieldStructure

variable (F : Type*) [Field F]

/-- Over a field `F`, `grade F 1` has dimension $2$. -/
theorem finrank_grade_one : Module.finrank F (grade F 1) = 2 :=
  (gradeOneEquiv F).finrank_eq.trans (by simp)

/-- Over a field `F`, `grade F (k + 2)` has dimension $1$ for every $k \in \mathbb{N}$. -/
theorem finrank_grade_succ_succ (k : ℕ) : Module.finrank F (grade F (k + 2)) = 1 := by
  rw [← span_basisU_succ, finrank_span_singleton (basisU_ne_zero (k + 1))]

/-- `FiliformLieAlgebra F` is positively $\mathbb{N}$-graded. -/
instance instIsPosGradedLieAlgebra :
    IsPosGradedLieAlgebra F (FiliformLieAlgebra F) (grade F) where
  zero_eq_bot := grade_zero

/-- `FiliformLieAlgebra F` satisfies the covering property $[z L_1] = L_{i+1}$ for all $i \ge 1$
and nonzero $z \in L_i$. -/
instance instHasCoveringProperty : HasCoveringProperty F (FiliformLieAlgebra F) (grade F) where
  covering i hi z hz hz0 := by
    refine le_antisymm (bracketRightSubmodule_le_graded hz le_rfl) ?_
    match i with
    | 0 => exact absurd hi (by decide)
    | 1 =>
      rw [← span_basisU_succ 0, Submodule.span_le, Set.singleton_subset_iff]
      let a := z.coeffX
      let b := z.seq 0
      have hz_eq : z = a • genX F + b • genY F := eq_smul_genX_add_smul_genY_of_mem_grade_one hz
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun hb0 ↦ hz0 (by rw [hz_eq, ha, hb0, zero_smul, zero_smul, add_zero])
        refine mem_bracketRightSubmodule_iff.mpr ⟨(-b⁻¹) • genX F,
          Submodule.smul_mem _ _ genX_mem_grade_one, ?_⟩
        rw [hz_eq, ha, zero_smul, zero_add, neg_smul, neg_lie, smul_lie, lie_smul, lie_genX_genY,
          smul_neg, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hb, one_smul]
      · refine mem_bracketRightSubmodule_iff.mpr ⟨a⁻¹ • genY F,
          Submodule.smul_mem _ _ genY_mem_grade_one, ?_⟩
        rw [hz_eq, lie_add, smul_lie, smul_lie, lie_smul, lie_smul, lie_self, smul_zero,
          smul_zero, add_zero, lie_genY_genX, smul_smul, inv_mul_cancel₀ ha, one_smul]
    | k + 2 =>
      rw [← span_basisU_succ (k + 1), Submodule.span_le, Set.singleton_subset_iff]
      let c := z.seq (k + 1)
      have hz_eq : z = c • basisU F (k + 1) := eq_smul_basisU_of_mem_grade_succ_succ hz
      have hc : c ≠ 0 := fun hc0 ↦ hz0 (by rw [hz_eq, hc0, zero_smul])
      refine mem_bracketRightSubmodule_iff.mpr ⟨(-c⁻¹) • genX F,
        Submodule.smul_mem _ _ genX_mem_grade_one, ?_⟩
      rw [hz_eq, neg_smul, neg_lie, smul_lie, lie_smul, lie_genX_basisU (k + 1), smul_neg,
        smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The degree-$1$ homogeneous component generates `FiliformLieAlgebra F` as a Lie algebra. -/
theorem lieSpan_grade_one :
    LieSubalgebra.lieSpan F (FiliformLieAlgebra F) (grade F 1 : Set (FiliformLieAlgebra F)) =
      ⊤ := by
  let K := LieSubalgebra.lieSpan F (FiliformLieAlgebra F) (grade F 1 : Set (FiliformLieAlgebra F))
  have hx : genX F ∈ K := LieSubalgebra.subset_lieSpan genX_mem_grade_one
  have hu : ∀ j : ℕ, basisU F j ∈ K := by
    intro j
    induction j with
    | zero => exact LieSubalgebra.subset_lieSpan genY_mem_grade_one
    | succ j ih =>
      rw [← lie_basisU_genX j]
      exact K.lie_mem ih hx
  have hmem : ∀ z : FiliformLieAlgebra F, z ∈ K := fun z ↦ by
    induction z using DirectSum.Decomposition.inductionOn (grade F) with
    | zero => exact K.zero_mem
    | @homogeneous n v =>
      match n with
      | 0 =>
        have hv0 : (v : FiliformLieAlgebra F) = 0 := by
          simpa only [grade_zero, Submodule.mem_bot] using v.2
        rw [hv0]
        exact K.zero_mem
      | 1 => exact LieSubalgebra.subset_lieSpan v.2
      | k + 2 =>
        rw [eq_smul_basisU_of_mem_grade_succ_succ v.2]
        exact K.smul_mem _ (hu (k + 1))
    | add a b ha hb => exact K.add_mem ha hb
  exact eq_top_iff.mpr fun z _ ↦ hmem z

/-- `FiliformLieAlgebra F` is infinite-dimensional over `F`. -/
theorem not_finiteDimensional : ¬ FiniteDimensional F (FiliformLieAlgebra F) := by
  let evalSeq (m : ℕ) : FiliformLieAlgebra F →+ F :=
    { toFun := fun u ↦ u.seq m
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have heval (m : ℕ) (u : FiliformLieAlgebra F) : evalSeq m u = u.seq m := rfl
  have hv_lin : LinearIndependent F (basisU F) := by
    rw [linearIndependent_iff']
    intro s c hsum m hm
    have hseq : evalSeq m (∑ j ∈ s, c j • basisU F j) = 0 := by rw [hsum, map_zero]
    rw [map_sum] at hseq
    rw [Finset.sum_eq_single m
      (fun j _ hjm ↦ by simp [heval, Finsupp.single_eq_of_ne hjm.symm])
      (fun h ↦ (h hm).elim)] at hseq
    simpa [heval] using hseq
  intro hfin
  exact (Module.rank_lt_aleph0 F (FiliformLieAlgebra F)).not_ge hv_lin.aleph0_le_rank

/-- `FiliformLieAlgebra F` is a positively graded covering Lie algebra generated in degree $1$
with $\dim_F L_1 = 2$ and infinite dimension. -/
instance instIsThinCoveringLieAlgebra :
    IsThinCoveringLieAlgebra F (FiliformLieAlgebra F) (grade F) where
  finrank_one := finrank_grade_one F
  lieSpan_one := lieSpan_grade_one F
  infinite_dimensional := not_finiteDimensional F

/-- `FiliformLieAlgebra F` is an infinite-dimensional graded Lie algebra of maximal class over any
field `F`. -/
instance instIsMaximalClassGradedLieAlgebra :
    IsMaximalClassGradedLieAlgebra F (FiliformLieAlgebra F) (grade F) where
  not_isDiamond k hk := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    rw [isDiamond_iff, finrank_grade_succ_succ F m]
    decide

/-- `FiliformLieAlgebra F` is not a thin Lie algebra (since graded Lie algebras of maximal class
have no diamonds past degree $1$). -/
theorem not_isThinLieAlgebra : ¬ IsThinLieAlgebra F (FiliformLieAlgebra F) (grade F) := by
  intro h
  obtain ⟨k, hk1, hk2⟩ := h.exists_diamond
  exact IsMaximalClassGradedLieAlgebra.not_isDiamond (ℒ := grade F) k hk1 (isDiamond_iff.mpr hk2)

/-- The generator `genY F` spans the graded centralizer $C_{L_1}(L_2)$ in
`FiliformLieAlgebra F`. -/
theorem span_genY_eq_gradedCentralizer :
    Submodule.span F {genY F} = gradedCentralizer F (FiliformLieAlgebra F) (grade F) 1 2 := by
  refine IsThinCoveringLieAlgebra.span_eq_gradedCentralizer_one_two (grade F) genY_ne_zero ?_
  refine mem_gradedCentralizer_iff.mpr ⟨genY_mem_grade_one, fun v hv ↦ ?_⟩
  rw [eq_smul_basisU_of_mem_grade_succ_succ hv, lie_smul, genY_def, lie_basisU_basisU, smul_zero]

/-- Over any field `F`, `genY F` has square-zero adjoint action in `FiliformLieAlgebra F`,
instantiating `IsMaximalClassGradedLieAlgebra.isAdSquareZero_of_span_gradedCentralizer`. -/
theorem isAdSquareZero_genY : IsAdSquareZero F (FiliformLieAlgebra F) (genY F) :=
  IsMaximalClassGradedLieAlgebra.isAdSquareZero_of_span_gradedCentralizer
    (span_genY_eq_gradedCentralizer F)

end FieldStructure

/-- Over any field `F` with `(2 : F) ≠ 0`, `genY F` is a sandwich element of
`FiliformLieAlgebra F`, instantiating
`IsMaximalClassGradedLieAlgebra.isSandwich_of_two_ne_zero`. -/
theorem isSandwich_genY_of_two_ne_zero {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsSandwich F (FiliformLieAlgebra F) (genY F) :=
  IsMaximalClassGradedLieAlgebra.isSandwich_of_two_ne_zero h2 (span_genY_eq_gradedCentralizer F)

/-- Over $\mathbb{Q}$, `genY ℚ` is a sandwich element of `FiliformLieAlgebra ℚ`. -/
theorem isSandwich_genY_rat : IsSandwich ℚ (FiliformLieAlgebra ℚ) (genY ℚ) :=
  isSandwich_genY_of_two_ne_zero (by norm_num)

end FiliformLieAlgebra

end Papers.arxiv_2102_12662
