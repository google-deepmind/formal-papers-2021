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
public import Papers.arxiv_2105_05055.XYSpinChain

/-!
# Jordan–Wigner Fermion Operators and Real-Space XY Hamiltonian

This module formalizes the Jordan–Wigner transformation on the $2^N$-dimensional spin-chain
Hilbert space `Fin N → Fin 2` and the exact real-space fermionic representation of the periodic XY
Hamiltonian `xySpinHamiltonian` from Section 2 (``, ``) of
Białończyk, Gómez-Ruiz, and del Campo, *Uhlmann Fidelity and Fidelity Susceptibility for Integrable
Spin Chains at Finite Temperature: Exact Results*, New J. Phys. 23, 093033 (2021)
(`arXiv:2105.05055v2`), together with a formal counterexample to the literal boundary pairing term
in ``. (Sector Fourier transforms and parity-sector diagonalization live in
`SectorFourier` and `SectorDiagonalization`.)

## Main declarations

* `Papers.arxiv_2105_05055.singleSiteAnnihilator`,
  `Papers.arxiv_2105_05055.jwString`,
  `Papers.arxiv_2105_05055.jwFermion`,
  `Papers.arxiv_2105_05055.isCARFamily_jwFermion`: Jordan–Wigner fermion operators on
  `Fin N → Fin 2` and proof that they form a canonical anticommutation relation (`IsCARFamily`)
  family, recovering `pauliX`, `pauliY`, `pauliZ`, and `spinChainParity`.
* `Papers.arxiv_2105_05055.xySpinHamiltonian_eq_jwFermion`,
  `Papers.arxiv_2105_05055.jwRealSpaceLiteral`,
  `Papers.arxiv_2105_05055.jwRealSpaceLiteral_ne_xySpinHamiltonian`: exact real-space fermionic
  XY Hamiltonian (`` with repaired boundary pairing `c_N^\dagger c_1^\dagger +
  c_1 c_N`) and disproof of the literal vanishing boundary term `c_N c_1 + c_1 c_N`.

## Source correspondence

* Section 2 (``), Jordan–Wigner operators (lines 124–129):
  `singleSiteAnnihilator`, `jwString`, `jwFermion`, `isCARFamily_jwFermion`,
  `carModeParity_jwFermion`, `carTotalParity_jwFermion`, `subsystemLift_pauliX_eq_jwFermion`,
  `subsystemLift_pauliY_eq_jwFermion`.
* Section 2 (``), real-space Hamiltonian: `xySpinHamiltonian_eq_jwFermion`,
  `jwRealSpaceLiteral`, `jwRealSpaceLiteral_ne_xySpinHamiltonian`.

## Formalization Notes

* In ``, the boundary pairing term is printed as $\gamma(c_N c_1 + c_1 c_N)$,
  which vanishes identically since $\{c_N, c_1\} = 0$. The Jordan–Wigner transformation of
  $-\frac{1+\gamma}{2}\sigma_N^x\sigma_1^x - \frac{1-\gamma}{2}\sigma_N^y\sigma_1^y$ instead gives
  $+P(c_N^\dagger c_1 + c_1^\dagger c_N + \gamma(c_N^\dagger c_1^\dagger + c_1 c_N))$
  (`xySpinHamiltonian_eq_jwFermion`, disproved in `jwRealSpaceLiteral_ne_xySpinHamiltonian`).
-/

public section
noncomputable section

open scoped Matrix

namespace Papers.arxiv_2105_05055

/-! ### 1. Jordan–Wigner Fermion Operators on `Fin N → Fin 2` -/

section JordanWignerOperators

/-- Single-qubit annihilation matrix $c = E_{0,1} = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$
on `Fin 2`. -/
def singleSiteAnnihilator : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0

/-- Definitional expansion of `singleSiteAnnihilator`. -/
theorem singleSiteAnnihilator_def :
    singleSiteAnnihilator = Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0 := by rfl

@[simp, grind =]
theorem singleSiteAnnihilator_apply (a b : Fin 2) :
    singleSiteAnnihilator a b = if a = 0 ∧ b = 1 then 1 else 0 := by rfl

@[simp]
theorem singleSiteAnnihilator_mul_self :
    singleSiteAnnihilator * singleSiteAnnihilator = 0 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

@[simp]
theorem singleSiteAnnihilator_mul_conjTranspose_add :
    singleSiteAnnihilator * singleSiteAnnihilatorᴴ +
      singleSiteAnnihilatorᴴ * singleSiteAnnihilator = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

/-- Single-site mode parity $1 - 2 c^\dagger c = \sigma^z$. -/
@[simp]
theorem one_sub_two_smul_singleSiteAnnihilator_numberOp :
    1 - (2 : ℂ) • (singleSiteAnnihilatorᴴ * singleSiteAnnihilator) = pauliZ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]; norm_num

/-- Single-site Pauli-$X$ recovery $c + c^\dagger = \sigma^x$. -/
@[simp]
theorem singleSiteAnnihilator_add_conjTranspose :
    singleSiteAnnihilator + singleSiteAnnihilatorᴴ = pauliX := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Single-site Pauli-$Y$ recovery $-\mathrm{i}(c - c^\dagger) = \sigma^y$. -/
theorem neg_I_smul_singleSiteAnnihilator_sub_conjTranspose :
    (-Complex.I) • (singleSiteAnnihilator - singleSiteAnnihilatorᴴ) = pauliY := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Single-site Pauli-$Z$ anticommutation $\sigma^z c = c$. -/
@[simp]
theorem pauliZ_mul_singleSiteAnnihilator :
    pauliZ * singleSiteAnnihilator = singleSiteAnnihilator := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

/-- Single-site Pauli-$Z$ anticommutation $c \sigma^z = -c$. -/
@[simp]
theorem singleSiteAnnihilator_mul_pauliZ :
    singleSiteAnnihilator * pauliZ = -singleSiteAnnihilator := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

/-- Single-site Pauli-$Z$ anticommutation $\sigma^z c^\dagger = -c^\dagger$. -/
@[simp]
theorem pauliZ_mul_singleSiteAnnihilator_conjTranspose :
    pauliZ * singleSiteAnnihilatorᴴ = -singleSiteAnnihilatorᴴ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

/-- Single-site Pauli-$Z$ anticommutation $c^\dagger \sigma^z = c^\dagger$. -/
@[simp]
theorem singleSiteAnnihilator_conjTranspose_mul_pauliZ :
    singleSiteAnnihilatorᴴ * pauliZ = singleSiteAnnihilatorᴴ := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]

private lemma commute_subsystemLift_pauliZ (N : ℕ) (i j : Fin N) :
    Commute (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ)
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · exact Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) hij pauliZ pauliZ

/-- Jordan–Wigner parity string $\prod_{j < i} \sigma_j^z$ on `Fin N → Fin 2`. -/
def jwString (N : ℕ) (i : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  (Finset.univ.filter (· < i)).noncommProd
    (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ)
    (fun a _ b _ _ ↦ if h : a = b then h ▸ Commute.refl _
      else Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) h pauliZ pauliZ)

/-- Definitional expansion of `jwString`. -/
theorem jwString_def (N : ℕ) (i : Fin N) :
    jwString N i =
      (Finset.univ.filter (· < i)).noncommProd
        (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ)
        (fun a _ b _ _ ↦ if h : a = b then h ▸ Commute.refl _
          else Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) h pauliZ pauliZ) := by rfl

private lemma subsystemLift_pauliZ_mul_self (N : ℕ) (j : Fin N) :
    Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ *
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ = 1 := by
  rw [← Matrix.subsystemLift_mul, pauliZ_mul_self, Matrix.subsystemLift_one]

private lemma isHermitian_jwString (N : ℕ) (i : Fin N) : (jwString N i).IsHermitian := by
  rw [jwString_def]
  suffices ∀ (s : Finset (Fin N)) (comm),
      (s.noncommProd (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ)
        comm).IsHermitian from
    this _ _
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [Matrix.isHermitian_one]
  | @insert a s ha ih =>
      intro comm
      rw [Finset.noncommProd_insert_of_notMem s a _ comm ha, Matrix.IsHermitian,
        Matrix.conjTranspose_mul]
      set Ps := s.noncommProd (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ)
        (comm.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)
      have hcomm_a : Commute (Matrix.subsystemLift (α := fun _ ↦ Fin 2) a pauliZ) Ps :=
        Finset.noncommProd_commute s _ _ _ fun j _ ↦ commute_subsystemLift_pauliZ N a j
      rw [hcomm_a.eq, (ih _).eq, (Matrix.IsHermitian.subsystemLift a isHermitian_pauliZ).eq]

@[simp]
theorem jwString_conjTranspose (N : ℕ) (i : Fin N) : (jwString N i)ᴴ = jwString N i :=
  (isHermitian_jwString N i).eq

@[simp]
theorem jwString_mul_self (N : ℕ) (i : Fin N) : jwString N i * jwString N i = 1 := by
  rw [jwString_def]
  suffices ∀ (s : Finset (Fin N)) (comm),
      s.noncommProd (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) comm *
        s.noncommProd (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) comm = 1 from
    this _ _
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | @insert a s ha ih =>
      intro comm
      rw [Finset.noncommProd_insert_of_notMem s a _ comm ha]
      set Ps := s.noncommProd (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ)
        (comm.mono fun _ hx ↦ Finset.mem_insert_of_mem hx)
      have hcomm : Commute Ps (Matrix.subsystemLift (α := fun _ ↦ Fin 2) a pauliZ) :=
        (Finset.noncommProd_commute s _ _ _ fun j _ ↦ commute_subsystemLift_pauliZ N a j).symm
      calc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) a pauliZ * Ps) *
            (Matrix.subsystemLift (α := fun _ ↦ Fin 2) a pauliZ * Ps)
          = (Matrix.subsystemLift (α := fun _ ↦ Fin 2) a pauliZ *
              Matrix.subsystemLift (α := fun _ ↦ Fin 2) a pauliZ) * (Ps * Ps) := by
              rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ps, hcomm.eq, Matrix.mul_assoc,
                ← Matrix.mul_assoc]
        _ = 1 := by rw [subsystemLift_pauliZ_mul_self, ih, Matrix.one_mul]

private lemma commute_jwString_subsystemLift_of_le (N : ℕ) {i k : Fin N} (hik : i ≤ k)
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (jwString N i) (Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A) := by
  rw [jwString_def]
  refine (Finset.noncommProd_commute (Finset.univ.filter (· < i)) _ _ _ fun j hj ↦ ?_).symm
  have hji : j < i := (Finset.mem_filter.mp hj).2
  exact (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2)
    (ne_of_lt (lt_of_lt_of_le hji hik)) pauliZ A).symm

private lemma jwString_mul_subsystemLift_of_lt (N : ℕ) {i k : Fin N} (hki : k < i)
    {A : Matrix (Fin 2) (Fin 2) ℂ} (hanti : pauliZ * A = -(A * pauliZ)) :
    jwString N i * Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A =
      -(Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A * jwString N i) := by
  rw [jwString_def]
  have hk_mem : k ∈ Finset.univ.filter (· < i) := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hki⟩
  set s := (Finset.univ.filter (· < i)).erase k
  have hsub : Finset.univ.filter (· < i) = insert k s := (Finset.insert_erase hk_mem).symm
  have hp0 : (↑(Finset.univ.filter (· < i)) : Set (Fin N)).Pairwise
      (Function.onFun Commute fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) :=
    fun a _ b _ _ ↦ commute_subsystemLift_pauliZ N a b
  have hp : (↑(insert k s) : Set (Fin N)).Pairwise
      (Function.onFun Commute fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) :=
    fun a _ b _ _ ↦ commute_subsystemLift_pauliZ N a b
  have hins : (Finset.univ.filter (· < i)).noncommProd
        (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) hp0 =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) k pauliZ *
        s.noncommProd (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ)
          (hp.mono fun _ ↦ Finset.mem_insert_of_mem) := by
    rw [Finset.noncommProd_congr hsub (fun _ _ ↦ rfl) hp0,
      Finset.noncommProd_insert_of_notMem s k _ hp (Finset.notMem_erase k _)]
  rw [hins]
  set Prest := s.noncommProd (fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ)
    (hp.mono fun _ ↦ Finset.mem_insert_of_mem)
  have hcomm : Commute Prest (Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A) :=
    (Finset.noncommProd_commute s _ _ _ fun j hj ↦
      Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2)
        (Finset.ne_of_mem_erase hj).symm A pauliZ).symm
  calc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) k pauliZ * Prest) *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A
      = (Matrix.subsystemLift (α := fun _ ↦ Fin 2) k pauliZ *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A) * Prest := by
          rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc]
    _ = -((Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) k pauliZ) * Prest) := by
          rw [← Matrix.subsystemLift_mul, hanti, Matrix.subsystemLift_neg, Matrix.subsystemLift_mul,
            neg_mul]
    _ = -(Matrix.subsystemLift (α := fun _ ↦ Fin 2) k A *
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) k pauliZ * Prest)) := by
          rw [Matrix.mul_assoc]

/-- Jordan–Wigner fermion operator $c_i = \sigma_i^- \prod_{j < i} \sigma_j^z$ on `Fin N → Fin 2`.
-/
def jwFermion (N : ℕ) (i : Fin N) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilator * jwString N i

/-- Definitional expansion of `jwFermion`. -/
theorem jwFermion_def (N : ℕ) (i : Fin N) :
    jwFermion N i = Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilator *
      jwString N i := by rfl

private lemma jwFermion_conjTranspose (N : ℕ) (i : Fin N) :
    (jwFermion N i)ᴴ =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilatorᴴ * jwString N i := by
  have hc := commute_jwString_subsystemLift_of_le N (le_refl i) singleSiteAnnihilatorᴴ
  rw [jwFermion_def, Matrix.conjTranspose_mul, jwString_conjTranspose,
    ← Matrix.subsystemLift_conjTranspose, hc.symm.eq]

private lemma commute_jwString_jwString (N : ℕ) (i j : Fin N) :
    Commute (jwString N i) (jwString N j) := by
  rw [jwString_def, jwString_def]
  refine Finset.noncommProd_commute _ _ _ _ fun b _ ↦ ?_
  exact (Finset.noncommProd_commute _ _ _ _ fun a _ ↦ commute_subsystemLift_pauliZ N b a).symm

private lemma jwFermion_op_anticommute_of_lt {N : ℕ} {i j : Fin N} (hij : i < j)
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (hanti : pauliZ * A = -(A * pauliZ)) :
    (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i) *
        (Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B * jwString N j) +
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B * jwString N j) *
        (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i) = 0 := by
  have hc_j := commute_jwString_subsystemLift_of_le N hij.le B
  have hc_l := Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) hij.ne A B
  have ha := jwString_mul_subsystemLift_of_lt N hij hanti
  have h1 : (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i) *
        (Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B * jwString N j) =
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B) * (jwString N i * jwString N j) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (jwString N i), hc_j.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc]
  have h2 : (Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B * jwString N j) *
        (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i) =
      -((Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B) * (jwString N i * jwString N j)) := by
    calc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B * jwString N j) *
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i)
        = Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B *
            (jwString N j * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A) * jwString N i := by
            simp only [Matrix.mul_assoc]
      _ = -((Matrix.subsystemLift (α := fun _ ↦ Fin 2) j B *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A) * (jwString N j * jwString N i)) := by
            rw [ha]; simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by
            rw [hc_l.symm.eq, (commute_jwString_jwString N j i).eq]
  rw [h1, h2, add_neg_cancel]

private lemma jwFermion_same_site_mul {N : ℕ} (i : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i) *
        (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i B * jwString N i) =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i (A * B) := by
  have hc := commute_jwString_subsystemLift_of_le N (le_refl i) B
  calc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i) *
        (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i B * jwString N i)
      = Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
          (jwString N i * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i B) * jwString N i := by
          simp only [Matrix.mul_assoc]
    _ = (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) i B) * (jwString N i * jwString N i) := by
          rw [hc.eq]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [jwString_mul_self, Matrix.mul_one, Matrix.subsystemLift_mul]

/-- The Jordan–Wigner fermion operators `jwFermion N` form a canonical anticommutation relation
(`IsCARFamily`) family on `Fin N → Fin 2`. -/
theorem isCARFamily_jwFermion (N : ℕ) : IsCARFamily (jwFermion N) := by
  have hanti : pauliZ * singleSiteAnnihilator = -(singleSiteAnnihilator * pauliZ) := by
    rw [pauliZ_mul_singleSiteAnnihilator, singleSiteAnnihilator_mul_pauliZ, neg_neg]
  have hanti' : pauliZ * singleSiteAnnihilatorᴴ = -(singleSiteAnnihilatorᴴ * pauliZ) := by
    rw [pauliZ_mul_singleSiteAnnihilator_conjTranspose,
      singleSiteAnnihilator_conjTranspose_mul_pauliZ]
  rw [isCARFamily_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rcases lt_trichotomy i j with hij | rfl | hji
    · simpa only [jwFermion_def] using jwFermion_op_anticommute_of_lt hij hanti
    · rw [jwFermion_def, jwFermion_same_site_mul, singleSiteAnnihilator_mul_self,
        Matrix.subsystemLift_zero, add_zero]
    · rw [add_comm]
      simpa only [jwFermion_def] using jwFermion_op_anticommute_of_lt hji hanti
  · rcases lt_trichotomy i j with hij | rfl | hji
    · rw [ite_eq_right_iff.mpr fun h ↦ (hij.ne h).elim, jwFermion_def, jwFermion_conjTranspose]
      exact jwFermion_op_anticommute_of_lt hij hanti
    · rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      calc jwFermion N i * (jwFermion N i)ᴴ + (jwFermion N i)ᴴ * jwFermion N i
          = Matrix.subsystemLift (α := fun _ ↦ Fin 2) i
              (singleSiteAnnihilator * singleSiteAnnihilatorᴴ) +
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) i
              (singleSiteAnnihilatorᴴ * singleSiteAnnihilator) := by
              rw [jwFermion_conjTranspose, jwFermion_def, jwFermion_same_site_mul,
                jwFermion_same_site_mul]
        _ = 1 := by
              rw [← Matrix.subsystemLift_add, singleSiteAnnihilator_mul_conjTranspose_add,
                Matrix.subsystemLift_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hji.ne' h).elim, add_comm, jwFermion_conjTranspose,
        jwFermion_def]
      exact jwFermion_op_anticommute_of_lt hji hanti'

/-- Mode parity recovery: `carModeParity (jwFermion N) i = subsystemLift i pauliZ`. -/
@[simp]
theorem carModeParity_jwFermion (N : ℕ) (i : Fin N) :
    carModeParity (jwFermion N) i = Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ := by
  rw [carModeParity_def, jwFermion_conjTranspose, jwFermion_def, jwFermion_same_site_mul,
    ← Matrix.subsystemLift_smul, ← Matrix.subsystemLift_one, ← Matrix.subsystemLift_sub,
    one_sub_two_smul_singleSiteAnnihilator_numberOp]

/-- Total parity recovery: `carTotalParity (isCARFamily_jwFermion N) = spinChainParity N`. -/
theorem carTotalParity_jwFermion (N : ℕ) :
    carTotalParity (isCARFamily_jwFermion N) = spinChainParity N := by
  rw [carTotalParity_def]
  have hcongr : Finset.univ.noncommProd (carModeParity (jwFermion N))
        (fun i _ j _ _ ↦ (isCARFamily_jwFermion N).commute_carModeParity i j) =
      Finset.univ.noncommProd (fun i ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ)
        (fun a _ b _ _ ↦ commute_subsystemLift_pauliZ N a b) :=
    Finset.noncommProd_congr rfl (fun i _ ↦ carModeParity_jwFermion N i) _
  rw [hcongr]
  suffices ∀ (s : Finset (Fin N)) (comm),
      s.noncommProd (fun i ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ) comm =
        Matrix.piKronecker (fun i : Fin N ↦ if i ∈ s then pauliZ else 1) by
    rw [this Finset.univ (fun a _ b _ _ ↦ commute_subsystemLift_pauliZ N a b), spinChainParity_def]
    congr 1; funext i; simp
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; simp [Matrix.piKronecker_one]
  | @insert a s ha ih =>
      intro comm
      rw [Finset.noncommProd_insert_of_notMem s a _ comm ha, ih]
      have hlift : Matrix.subsystemLift (α := fun _ ↦ Fin 2) a pauliZ =
          Matrix.piKronecker (fun i : Fin N ↦ if i = a then pauliZ else 1) := by
        ext x y
        rw [Matrix.subsystemLift_apply, Matrix.piKronecker_apply]
        split_ifs with hall
        · rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
          simp only [↓reduceIte]
          have hrest : ∏ j ∈ Finset.univ.erase a,
              (if j = a then pauliZ else (1 : Matrix (Fin 2) (Fin 2) ℂ)) (x j) (y j) = 1 :=
            Finset.prod_eq_one fun j hj ↦ by
              have hja : j ≠ a := Finset.ne_of_mem_erase hj
              simp [hja, hall j hja, Matrix.one_apply]
          rw [hrest, mul_one]
        · push Not at hall
          obtain ⟨j, hja, hjne⟩ := hall
          exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hja, hjne])).symm
      rw [hlift, Matrix.piKronecker_mul]
      congr 1; funext i
      by_cases hia : i = a
      · subst hia; simp [ha]
      · simp [hia]

/-- Pauli-$X$ recovery: $\sigma_i^x = (c_i + c_i^\dagger) \prod_{j < i} \sigma_j^z$. -/
theorem subsystemLift_pauliX_eq_jwFermion (N : ℕ) (i : Fin N) :
    Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliX =
      (jwFermion N i + (jwFermion N i)ᴴ) * jwString N i := by
  have hc' := commute_jwString_subsystemLift_of_le N (le_refl i) singleSiteAnnihilatorᴴ
  have hc_dag : (jwFermion N i)ᴴ =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilatorᴴ * jwString N i := by
    rw [jwFermion_def, Matrix.conjTranspose_mul, jwString_conjTranspose,
      ← Matrix.subsystemLift_conjTranspose, hc'.symm.eq]
  rw [hc_dag, jwFermion_def, ← Matrix.add_mul, Matrix.mul_assoc, jwString_mul_self,
    Matrix.mul_one, ← Matrix.subsystemLift_add, singleSiteAnnihilator_add_conjTranspose]

/-- Pauli-$Y$ recovery: $\sigma_i^y = -\mathrm{i}(c_i - c_i^\dagger) \prod_{j < i} \sigma_j^z$. -/
theorem subsystemLift_pauliY_eq_jwFermion (N : ℕ) (i : Fin N) :
    Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliY =
      ((-Complex.I) • (jwFermion N i - (jwFermion N i)ᴴ)) * jwString N i := by
  have hc' := commute_jwString_subsystemLift_of_le N (le_refl i) singleSiteAnnihilatorᴴ
  have hc_dag : (jwFermion N i)ᴴ =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilatorᴴ * jwString N i := by
    rw [jwFermion_def, Matrix.conjTranspose_mul, jwString_conjTranspose,
      ← Matrix.subsystemLift_conjTranspose, hc'.symm.eq]
  rw [hc_dag, jwFermion_def, ← Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, jwString_mul_self,
    Matrix.mul_one, ← Matrix.subsystemLift_sub, ← Matrix.subsystemLift_smul,
    neg_I_smul_singleSiteAnnihilator_sub_conjTranspose]

end JordanWignerOperators

/-! ### 2. Real-Space Fermionic XY Hamiltonian and Boundary Erratum -/

section RealSpaceHamiltonian

private lemma jwString_succ_eq {N : ℕ} (r : Fin (N - 1)) :
    let i : Fin N := ⟨r.1, by omega⟩
    let i1 : Fin N := ⟨r.1 + 1, by omega⟩
    jwString N i1 = jwString N i * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ := by
  intro i i1
  rw [jwString_def, jwString_def]
  have hsub : Finset.univ.filter (· < i1) = insert i (Finset.univ.filter (· < i)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.lt_def,
      Fin.ext_iff]
    dsimp only [i, i1]
    omega
  have hnot : i ∉ Finset.univ.filter (· < i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false, not_false_eq_true]
  have hp0 : (↑(Finset.univ.filter (· < i1)) : Set (Fin N)).Pairwise
      (Function.onFun Commute fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) :=
    fun a _ b _ _ ↦ commute_subsystemLift_pauliZ N a b
  have hp : (↑(insert i (Finset.univ.filter (· < i))) : Set (Fin N)).Pairwise
      (Function.onFun Commute fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) :=
    fun a _ b _ _ ↦ commute_subsystemLift_pauliZ N a b
  rw [Finset.noncommProd_congr hsub (fun _ _ ↦ rfl) hp0,
    Finset.noncommProd_insert_of_notMem (Finset.univ.filter (· < i)) i _ hp hnot]
  exact (Finset.noncommProd_commute (Finset.univ.filter (· < i)) _ _ _ fun j _ ↦
    commute_subsystemLift_pauliZ N i j).eq

private lemma jwString_last_mul_pauliZ {N : ℕ} [NeZero N] :
    jwString N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2)
          ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ pauliZ =
      spinChainParity N := by
  have hNpos : 0 < N := NeZero.pos N
  let iN : Fin N := ⟨N - 1, Nat.sub_lt hNpos Nat.one_pos⟩
  have hfull : insert iN (Finset.univ.filter (· < iN)) = Finset.univ := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
      Fin.lt_def, iN]
    exact iff_true_intro (by
      have h1 : N - 1 < N := Nat.sub_lt hNpos Nat.one_pos
      have h2 := j.isLt
      omega)
  have hnot : iN ∉ Finset.univ.filter (· < iN) := by simp
  have hcomm : Commute (jwString N iN) (Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN pauliZ) :=
    commute_jwString_subsystemLift_of_le N (le_refl iN) pauliZ
  have hp : (↑(insert iN (Finset.univ.filter (· < iN))) : Set (Fin N)).Pairwise
      (Function.onFun Commute fun j ↦ Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliZ) :=
    fun a _ b _ _ ↦ commute_subsystemLift_pauliZ N a b
  rw [hcomm.eq, jwString_def, ← Finset.noncommProd_insert_of_notMem _ iN _ hp hnot,
    Finset.noncommProd_congr hfull (fun _ _ ↦ rfl) _]
  have hcar := carTotalParity_jwFermion N
  rw [carTotalParity_def] at hcar
  rw [← hcar]
  exact Finset.noncommProd_congr rfl (fun j _ ↦ (carModeParity_jwFermion N j).symm) _

private lemma jwString_zero (N : ℕ) [NeZero N] : jwString N ⟨0, NeZero.pos N⟩ = 1 := by
  rw [jwString_def]
  have hempty : Finset.univ.filter (· < (⟨0, NeZero.pos N⟩ : Fin N)) = ∅ := by
    ext j; simp
  exact (Finset.noncommProd_congr hempty (fun _ _ ↦ rfl) _).trans (Finset.noncommProd_empty _ _)

private lemma xy_pair_coupling_identity {N : ℕ} (γ : ℝ) (i j : Fin N) (hij : i ≠ j) :
    (((1 + γ) / 2 : ℝ) : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliX *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliX) +
      (((1 - γ) / 2 : ℝ) : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliY *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliY) =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilatorᴴ *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) j singleSiteAnnihilator +
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) j singleSiteAnnihilatorᴴ *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilator +
        (γ : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilatorᴴ *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) j singleSiteAnnihilatorᴴ +
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) j singleSiteAnnihilator *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilator) := by
  set ci := Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilator
  set cj := Matrix.subsystemLift (α := fun _ ↦ Fin 2) j singleSiteAnnihilator
  set ci' := Matrix.subsystemLift (α := fun _ ↦ Fin 2) i singleSiteAnnihilatorᴴ
  set cj' := Matrix.subsystemLift (α := fun _ ↦ Fin 2) j singleSiteAnnihilatorᴴ
  have hx : pauliX = singleSiteAnnihilator + singleSiteAnnihilatorᴴ :=
    singleSiteAnnihilator_add_conjTranspose.symm
  have hy : pauliY = (-Complex.I) • (singleSiteAnnihilator - singleSiteAnnihilatorᴴ) :=
    neg_I_smul_singleSiteAnnihilator_sub_conjTranspose.symm
  have h1 : Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliX *
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliX =
      ci * cj + ci * cj' + ci' * cj + ci' * cj' := by
    rw [hx, Matrix.subsystemLift_add, Matrix.subsystemLift_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    abel
  have h2 : Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliY *
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) j pauliY =
      -(ci * cj) + ci * cj' + ci' * cj - ci' * cj' := by
    rw [hy, Matrix.subsystemLift_smul, Matrix.subsystemLift_sub, Matrix.subsystemLift_smul,
      Matrix.subsystemLift_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hI : (-Complex.I) * (-Complex.I) = (-1 : ℂ) := by
      rw [neg_mul_neg, Complex.I_mul_I]
    rw [hI, neg_one_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    abel
  have hcomm_cc : Commute ci cj := Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) hij _ _
  have hcomm_cd : Commute ci cj' := Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) hij _ _
  rw [h1, h2]
  set αp : ℂ := (((1 + γ) / 2 : ℝ) : ℂ)
  set αm : ℂ := (((1 - γ) / 2 : ℝ) : ℂ)
  have hc1 : αp + αm = 1 := by dsimp only [αp, αm]; push_cast; ring
  have hc2 : αp - αm = (γ : ℂ) := by dsimp only [αp, αm]; push_cast; ring
  calc αp • (ci * cj + ci * cj' + ci' * cj + ci' * cj') +
        αm • (-(ci * cj) + ci * cj' + ci' * cj - ci' * cj')
      = (αp + αm) • (ci' * cj) + (αp + αm) • (cj' * ci) +
          (αp - αm) • (ci' * cj') + (αp - αm) • (cj * ci) := by
          rw [hcomm_cd.eq, hcomm_cc.eq]
          simp only [smul_add, smul_sub, smul_neg, add_smul, sub_smul]
          abel
    _ = ci' * cj + cj' * ci + (γ : ℂ) • (ci' * cj' + cj * ci) := by
          rw [hc1, hc2, one_smul, one_smul, smul_add, add_assoc]

private lemma jw_nearest_neighbor_term {N : ℕ} (γ : ℝ) (r : Fin (N - 1)) :
    let i : Fin N := ⟨r.1, by omega⟩
    let i1 : Fin N := ⟨r.1 + 1, by omega⟩
    (((1 + γ) / 2 : ℝ) : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliX *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 pauliX) +
      (((1 - γ) / 2 : ℝ) : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliY *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 pauliY) =
      (jwFermion N i)ᴴ * jwFermion N i1 + (jwFermion N i1)ᴴ * jwFermion N i +
        (γ : ℂ) • ((jwFermion N i)ᴴ * (jwFermion N i1)ᴴ + jwFermion N i1 * jwFermion N i) := by
  intro i i1
  have hij : i ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i, i1] at this; omega
  have hid := xy_pair_coupling_identity γ i i1 hij
  have hi1_lt : i < i1 := by simp [Fin.lt_def, i, i1]
  have hstr : jwString N i1 = jwString N i * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ :=
    jwString_succ_eq r
  have hpair_LR (A B : Matrix (Fin 2) (Fin 2) ℂ)
      (hAz : A * pauliZ = A) :
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i) *
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 B * jwString N i1) =
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 B := by
    have hcz := commute_jwString_subsystemLift_of_le N hi1_lt.le B
    have hci := Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) hij pauliZ B
    rw [hstr]
    calc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A * jwString N i) *
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 B *
            (jwString N i * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ))
        = Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
            (jwString N i * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 B) *
            (jwString N i * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 B := by
            rw [hcz.eq]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (jwString N i), jwString_mul_self, Matrix.one_mul,
              hci.symm.eq, ← Matrix.mul_assoc]
      _ = _ := by rw [← Matrix.subsystemLift_mul, hAz]
  have hpair_RL (A B : Matrix (Fin 2) (Fin 2) ℂ)
      (hzB : pauliZ * B = B) :
      (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 A * jwString N i1) *
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i B * jwString N i) =
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 A *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) i B := by
    have hczi := commute_jwString_subsystemLift_of_le N (le_refl i) pauliZ
    have hczb := commute_jwString_subsystemLift_of_le N (le_refl i) B
    rw [hstr]
    calc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 A *
            (jwString N i * Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ)) *
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i B * jwString N i)
        = Matrix.subsystemLift (α := fun _ ↦ Fin 2) i1 A *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) i B *
            (jwString N i * jwString N i) := by
            rw [hczi.eq]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (jwString N i), hczb.eq]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [jwString_mul_self, Matrix.mul_one, Matrix.mul_assoc,
            ← Matrix.subsystemLift_mul, hzB]
  rw [hid, jwFermion_conjTranspose, jwFermion_conjTranspose, jwFermion_def, jwFermion_def,
    hpair_LR _ _ singleSiteAnnihilator_conjTranspose_mul_pauliZ,
    hpair_RL _ _ pauliZ_mul_singleSiteAnnihilator,
    hpair_LR _ _ singleSiteAnnihilator_conjTranspose_mul_pauliZ,
    hpair_RL _ _ pauliZ_mul_singleSiteAnnihilator]

private lemma jw_boundary_term {N : ℕ} [NeZero N] (hN : 2 ≤ N) (γ : ℝ) :
    let iN : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩;
    let i0 : Fin N := ⟨0, NeZero.pos N⟩;
    -((((1 + γ) / 2 : ℝ) : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN pauliX *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) i0 pauliX) +
        (((1 - γ) / 2 : ℝ) : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN pauliY *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) i0 pauliY)) =
      spinChainParity N *
        ((jwFermion N iN)ᴴ * jwFermion N i0 + (jwFermion N i0)ᴴ * jwFermion N iN +
          (γ : ℂ) • ((jwFermion N iN)ᴴ * (jwFermion N i0)ᴴ +
            jwFermion N i0 * jwFermion N iN)) := by
  intro iN i0
  have hne : iN ≠ i0 := fun h ↦ by have := congrArg Fin.val h; dsimp [iN, i0] at this; omega
  have hid := xy_pair_coupling_identity γ iN i0 hne
  have hc := isCARFamily_jwFermion N
  have hP_anti (k : Fin N) : spinChainParity N * jwFermion N k =
      -(jwFermion N k * spinChainParity N) := by
    rw [← carTotalParity_jwFermion N]; exact hc.carTotalParity_mul_annihilate k
  have hP_anti' (k : Fin N) : spinChainParity N * (jwFermion N k)ᴴ =
      -((jwFermion N k)ᴴ * spinChainParity N) := by
    rw [← carTotalParity_jwFermion N]; exact hc.carTotalParity_mul_create k
  have hstrN := jwString_last_mul_pauliZ (N := N)
  have hc0 : jwFermion N i0 =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i0 singleSiteAnnihilator := by
    rw [jwFermion_def, jwString_zero N, Matrix.mul_one]
  have hc0' : (jwFermion N i0)ᴴ =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) i0 singleSiteAnnihilatorᴴ := by
    rw [hc0, Matrix.subsystemLift_conjTranspose]
  have hcomm_zN := commute_jwString_subsystemLift_of_le N (le_refl iN) pauliZ
  have hP_mul_op (A : Matrix (Fin 2) (Fin 2) ℂ) :
      spinChainParity N * (Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN A * jwString N iN) =
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN (pauliZ * A) := by
    have hcA := commute_jwString_subsystemLift_of_le N (le_refl iN) A
    rw [← hstrN, hcomm_zN.eq, hcA.symm.eq]
    calc (Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN pauliZ * jwString N iN) *
          (jwString N iN * Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN A)
        = Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN pauliZ *
            (jwString N iN * jwString N iN) * Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN A := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [jwString_mul_self, Matrix.mul_one, Matrix.subsystemLift_mul]
  have hP_cN : spinChainParity N * jwFermion N iN =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN singleSiteAnnihilator := by
    rw [jwFermion_def, hP_mul_op, pauliZ_mul_singleSiteAnnihilator]
  have hP_cN' : spinChainParity N * (jwFermion N iN)ᴴ =
      -Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN singleSiteAnnihilatorᴴ := by
    rw [jwFermion_conjTranspose, hP_mul_op, pauliZ_mul_singleSiteAnnihilator_conjTranspose,
      Matrix.subsystemLift_neg]
  have ht1 : spinChainParity N * ((jwFermion N iN)ᴴ * jwFermion N i0) =
      -(Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN singleSiteAnnihilatorᴴ *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) i0 singleSiteAnnihilator) := by
    rw [← Matrix.mul_assoc, hP_cN', hc0, neg_mul]
  have ht2 : spinChainParity N * ((jwFermion N i0)ᴴ * jwFermion N iN) =
      -(Matrix.subsystemLift (α := fun _ ↦ Fin 2) i0 singleSiteAnnihilatorᴴ *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN singleSiteAnnihilator) := by
    rw [← Matrix.mul_assoc, hP_anti' i0, Matrix.neg_mul, Matrix.mul_assoc, hP_cN, hc0']
  have ht3 : spinChainParity N * ((jwFermion N iN)ᴴ * (jwFermion N i0)ᴴ) =
      -(Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN singleSiteAnnihilatorᴴ *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) i0 singleSiteAnnihilatorᴴ) := by
    rw [← Matrix.mul_assoc, hP_cN', hc0', neg_mul]
  have ht4 : spinChainParity N * (jwFermion N i0 * jwFermion N iN) =
      -(Matrix.subsystemLift (α := fun _ ↦ Fin 2) i0 singleSiteAnnihilator *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) iN singleSiteAnnihilator) := by
    rw [← Matrix.mul_assoc, hP_anti i0, Matrix.neg_mul, Matrix.mul_assoc, hP_cN, hc0]
  rw [hid, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_add, ht1, ht2, ht3, ht4]
  simp only [smul_add, smul_neg]
  abel

/-- Exact Jordan–Wigner representation (`` with repaired boundary pairing
$c_N^\dagger c_1^\dagger + c_1 c_N$) of `xySpinHamiltonian N γ g` for `2 ≤ N`. -/
theorem xySpinHamiltonian_eq_jwFermion (N : ℕ) [NeZero N] (hN : 2 ≤ N) (γ g : ℝ) :
    xySpinHamiltonian N γ g =
      -(∑ r : Fin (N - 1),
          let i : Fin N := ⟨r.1, by omega⟩
          let i1 : Fin N := ⟨r.1 + 1, by omega⟩
          (jwFermion N i)ᴴ * jwFermion N i1 + (jwFermion N i1)ᴴ * jwFermion N i +
            (γ : ℂ) • ((jwFermion N i)ᴴ * (jwFermion N i1)ᴴ + jwFermion N i1 * jwFermion N i)) +
        spinChainParity N *
          ((jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ *
              jwFermion N ⟨0, NeZero.pos N⟩ +
            (jwFermion N ⟨0, NeZero.pos N⟩)ᴴ *
              jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ +
            (γ : ℂ) • ((jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ *
                (jwFermion N ⟨0, NeZero.pos N⟩)ᴴ +
              jwFermion N ⟨0, NeZero.pos N⟩ *
                jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)) -
        (g : ℂ) • ∑ i : Fin N, (1 - (2 : ℂ) • ((jwFermion N i)ᴴ * jwFermion N i)) := by
  let bond (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) (i : Fin N) :
      Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
    (c : ℂ) • (Matrix.subsystemLift (α := fun _ ↦ Fin 2) i A *
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) (i + 1) A)
  have hsplit (A : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) :
      ∑ i : Fin N, bond A c i =
        (∑ r : Fin (N - 1), bond A c ⟨r.1, by omega⟩) +
          bond A c ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ := by
    have hcast := Fin.sum_univ_castSucc (n := N - 1)
      (fun k : Fin ((N - 1) + 1) ↦ bond A c ⟨k.1, by omega⟩)
    have heq : (∑ i : Fin N, bond A c i) =
        ∑ k : Fin ((N - 1) + 1), bond A c ⟨k.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega : N = (N - 1) + 1)) _ _ fun _ ↦ rfl
    rw [heq, hcast]
    congr 1
  have hlast_succ : (⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ : Fin N) + 1 =
      ⟨0, NeZero.pos N⟩ := by
    ext
    change ((N - 1) + 1 % N) % N = 0
    have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    have hsum : N - 1 + 1 = N := by omega
    rw [h1, hsum, Nat.mod_self]
  have hr_succ (r : Fin (N - 1)) :
      (⟨r.1, Nat.lt_of_lt_of_le r.isLt (Nat.sub_le N 1)⟩ : Fin N) + 1 =
        ⟨r.1 + 1, by have := r.isLt; omega⟩ := by
    ext
    change (r.1 + 1 % N) % N = r.1 + 1
    have h1 : 1 % N = 1 := Nat.mod_eq_of_lt (by omega)
    have hlt : r.1 + 1 < N := by have := r.isLt; omega
    rw [h1, Nat.mod_eq_of_lt hlt]
  have hbulk : -((∑ r : Fin (N - 1), bond pauliX ((1 + γ) / 2) ⟨r.1, by omega⟩) +
        ∑ r : Fin (N - 1), bond pauliY ((1 - γ) / 2) ⟨r.1, by omega⟩) =
      -(∑ r : Fin (N - 1),
          let i : Fin N := ⟨r.1, by omega⟩
          let i1 : Fin N := ⟨r.1 + 1, by omega⟩
          (jwFermion N i)ᴴ * jwFermion N i1 + (jwFermion N i1)ᴴ * jwFermion N i +
            (γ : ℂ) • ((jwFermion N i)ᴴ * (jwFermion N i1)ᴴ + jwFermion N i1 * jwFermion N i)) := by
    rw [← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [bond]
    rw [hr_succ r]
    exact jw_nearest_neighbor_term γ r
  have hbd : -(bond pauliX ((1 + γ) / 2) ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ +
        bond pauliY ((1 - γ) / 2) ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) =
      spinChainParity N *
        ((jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ *
            jwFermion N ⟨0, NeZero.pos N⟩ +
          (jwFermion N ⟨0, NeZero.pos N⟩)ᴴ *
            jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ +
          (γ : ℂ) • ((jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ *
              (jwFermion N ⟨0, NeZero.pos N⟩)ᴴ +
            jwFermion N ⟨0, NeZero.pos N⟩ *
              jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)) := by
    dsimp only [bond]
    rw [hlast_succ]
    exact jw_boundary_term hN γ
  have hz : ∑ i : Fin N, Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ =
      ∑ i : Fin N, (1 - (2 : ℂ) • ((jwFermion N i)ᴴ * jwFermion N i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← carModeParity_jwFermion N i, carModeParity_def]
  rw [xySpinHamiltonian_def]
  change -(∑ i : Fin N, bond pauliX ((1 + γ) / 2) i) -
      ∑ i : Fin N, bond pauliY ((1 - γ) / 2) i -
      (g : ℂ) • ∑ i : Fin N, Matrix.subsystemLift (α := fun _ ↦ Fin 2) i pauliZ = _
  rw [hsplit pauliX ((1 + γ) / 2), hsplit pauliY ((1 - γ) / 2), hz]
  have hrearr : -((∑ r : Fin (N - 1), bond pauliX ((1 + γ) / 2) ⟨r.1, by omega⟩) +
          bond pauliX ((1 + γ) / 2) ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) -
        ((∑ r : Fin (N - 1), bond pauliY ((1 - γ) / 2) ⟨r.1, by omega⟩) +
          bond pauliY ((1 - γ) / 2) ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) =
      -((∑ r : Fin (N - 1), bond pauliX ((1 + γ) / 2) ⟨r.1, by omega⟩) +
          ∑ r : Fin (N - 1), bond pauliY ((1 - γ) / 2) ⟨r.1, by omega⟩) +
        -(bond pauliX ((1 + γ) / 2) ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ +
          bond pauliY ((1 - γ) / 2) ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩) := by
    abel
  rw [hrearr, hbulk, hbd]

/-- Literal real-space fermionic expression from `` with the printed boundary
pairing term $\gamma(c_N c_1 + c_1 c_N)$ (which vanishes identically since $\{c_N, c_1\} = 0$). -/
def jwRealSpaceLiteral (N : ℕ) [NeZero N] (γ g : ℝ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  -(∑ r : Fin (N - 1),
      let i : Fin N := ⟨r.1, by omega⟩
      let i1 : Fin N := ⟨r.1 + 1, by omega⟩
      (jwFermion N i)ᴴ * jwFermion N i1 + (jwFermion N i1)ᴴ * jwFermion N i +
        (γ : ℂ) • ((jwFermion N i)ᴴ * (jwFermion N i1)ᴴ + jwFermion N i1 * jwFermion N i)) +
    spinChainParity N *
      ((jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)ᴴ *
          jwFermion N ⟨0, NeZero.pos N⟩ +
        (jwFermion N ⟨0, NeZero.pos N⟩)ᴴ *
          jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ +
        (γ : ℂ) • (jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩ *
            jwFermion N ⟨0, NeZero.pos N⟩ +
          jwFermion N ⟨0, NeZero.pos N⟩ *
            jwFermion N ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)) -
    (g : ℂ) • ∑ i : Fin N, (1 - (2 : ℂ) • ((jwFermion N i)ᴴ * jwFermion N i))

/-- Counterexample showing that ``'s literal boundary term
$\gamma(c_N c_1 + c_1 c_N)$ differs from `xySpinHamiltonian` at $N = 2, \gamma = 1, g = 0$. -/
theorem jwRealSpaceLiteral_ne_xySpinHamiltonian :
    jwRealSpaceLiteral 2 1 0 ≠ xySpinHamiltonian 2 1 0 := by
  intro heq
  let x0 : Fin 2 → Fin 2 := fun _ ↦ 0
  let x1 : Fin 2 → Fin 2 := fun _ ↦ 1
  have hvanish : jwFermion 2 1 * jwFermion 2 0 + jwFermion 2 0 * jwFermion 2 1 = 0 :=
    ((isCARFamily_iff.mp (isCARFamily_jwFermion 2)).1) 1 0
  have hlit_eq : jwRealSpaceLiteral 2 1 0 =
      -(Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliX *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) (1 : Fin 2) pauliX) +
        spinChainParity 2 *
          ((jwFermion 2 1)ᴴ * jwFermion 2 0 + (jwFermion 2 0)ᴴ * jwFermion 2 1) := by
    have hnn : (((1 + 1 : ℝ) / 2 : ℝ) : ℂ) •
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliX *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) (1 : Fin 2) pauliX) +
        (((1 - 1 : ℝ) / 2 : ℝ) : ℂ) •
          (Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliY *
            Matrix.subsystemLift (α := fun _ ↦ Fin 2) (1 : Fin 2) pauliY) =
        (jwFermion 2 0)ᴴ * jwFermion 2 1 + (jwFermion 2 1)ᴴ * jwFermion 2 0 +
          ((1 : ℝ) : ℂ) • ((jwFermion 2 0)ᴴ * (jwFermion 2 1)ᴴ + jwFermion 2 1 * jwFermion 2 0) :=
      jw_nearest_neighbor_term (N := 2) 1 0
    have hlit0 : jwRealSpaceLiteral 2 1 0 =
        -((jwFermion 2 0)ᴴ * jwFermion 2 1 + (jwFermion 2 1)ᴴ * jwFermion 2 0 +
            ((1 : ℝ) : ℂ) • ((jwFermion 2 0)ᴴ * (jwFermion 2 1)ᴴ + jwFermion 2 1 * jwFermion 2 0)) +
          spinChainParity 2 *
            ((jwFermion 2 1)ᴴ * jwFermion 2 0 + (jwFermion 2 0)ᴴ * jwFermion 2 1) := by
      rw [jwRealSpaceLiteral, Fin.sum_univ_one]
      have hidx0 : (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
      have hidx1 : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
      have hlast : (⟨2 - 1, Nat.sub_lt (NeZero.pos 2) Nat.one_pos⟩ : Fin 2) = 1 := rfl
      have hfst : (⟨0, NeZero.pos 2⟩ : Fin 2) = 0 := rfl
      simp only [hidx0, hidx1, hlast, hfst]
      rw [hvanish, smul_zero, add_zero, Complex.ofReal_zero, zero_smul, sub_zero]
    rw [hlit0, ← hnn]
    simp only [Complex.ofReal_one, show (1 + (1 : ℝ)) / 2 = 1 by norm_num,
      show (1 - (1 : ℝ)) / 2 = 0 by norm_num, Complex.ofReal_zero, zero_smul, add_zero, one_smul]
  have hxy_eq : xySpinHamiltonian 2 1 0 =
      -(Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliX *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) (1 : Fin 2) pauliX +
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) (1 : Fin 2) pauliX *
          Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliX) := by
    rw [xySpinHamiltonian_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero, Complex.ofReal_one,
      show (1 - (1 : ℝ)) / 2 = 0 by norm_num, show (1 + (1 : ℝ)) / 2 = 1 by norm_num,
      one_smul, add_zero]
    have h01 : (0 : Fin 2) + 1 = 1 := rfl
    have h11 : (1 : Fin 2) + 1 = 0 := rfl
    rw [h01, h11]
  have hdag_x0 (k : Fin 2) (y : Fin 2 → Fin 2) : ((jwFermion 2 k)ᴴ) x0 y = 0 := by
    rw [Matrix.conjTranspose_apply, jwFermion_def, Matrix.mul_apply]
    have hzero : ∀ z : Fin 2 → Fin 2,
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) k singleSiteAnnihilator y z *
          jwString 2 k z x0 = 0 := by
      intro z
      by_cases hzx0 : z = x0
      · subst hzx0
        have hmul : Matrix.subsystemLift (α := fun _ ↦ Fin 2) k singleSiteAnnihilator y x0 = 0 := by
          rw [Matrix.subsystemLift_apply]; split_ifs <;> simp [x0]
        rw [hmul, zero_mul]
      · have hs : jwString 2 k z x0 = 0 := by
          fin_cases k
          · have h0 : jwString 2 (⟨0, by decide⟩ : Fin 2) = 1 := jwString_zero 2
            change jwString 2 (⟨0, by decide⟩ : Fin 2) z x0 = 0
            rw [h0]; simp [hzx0]
          · have hstep : jwString 2 (1 : Fin 2) =
                Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliZ := by
              have h := jwString_succ_eq (N := 2) 0
              have hi0 : (⟨(0 : Fin 1).1, by omega⟩ : Fin 2) = 0 := rfl
              have hi1 : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 2) = 1 := rfl
              dsimp only at h
              rw [hi0, hi1] at h
              change jwString 2 1 = jwString 2 (⟨0, by decide⟩ : Fin 2) *
                Matrix.subsystemLift (α := fun _ ↦ Fin 2) 0 pauliZ at h
              rwa [jwString_zero 2, Matrix.one_mul] at h
            change jwString 2 1 z x0 = 0
            rw [hstep, Matrix.subsystemLift_apply]
            split_ifs with hall
            · have hz0 : z 0 ≠ x0 0 := fun h0 ↦ hzx0 (funext fun r ↦ by
                fin_cases r
                · exact h0
                · exact hall 1 (by decide))
              simp [pauliZ_apply, hz0]
            · rfl
        rw [hs, mul_zero]
    rw [Finset.sum_eq_zero fun z _ ↦ hzero z, star_zero]
  have hc01_0 : ((jwFermion 2 1)ᴴ * jwFermion 2 0) x0 x1 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by rw [hdag_x0 1 y, zero_mul]
  have hc10_0 : ((jwFermion 2 0)ᴴ * jwFermion 2 1) x0 x1 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun y _ ↦ by rw [hdag_x0 0 y, zero_mul]
  have hP_entry : (spinChainParity 2 *
      ((jwFermion 2 1)ᴴ * jwFermion 2 0 + (jwFermion 2 0)ᴴ * jwFermion 2 1)) x0 x1 = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    by_cases hy : y = x0
    · subst hy; simp [hc01_0, hc10_0]
    · simp [spinChainParity_apply, Ne.symm hy]
  have hXX01 : (Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliX *
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) (1 : Fin 2) pauliX) x0 x1 = 1 := by
    let y01 : Fin 2 → Fin 2 := fun i ↦ if i = 0 then 1 else 0
    rw [Matrix.mul_apply, Finset.sum_eq_single y01]
    · have h1 : ∀ j : Fin 2, j ≠ 0 → x0 j = y01 j := fun j hj ↦ by
        fin_cases j <;> simp_all [x0, y01]
      have h2 : ∀ j : Fin 2, j ≠ 1 → y01 j = x1 j := fun j hj ↦ by
        fin_cases j <;> simp_all [x1, y01]
      rw [Matrix.subsystemLift_apply, Matrix.subsystemLift_apply, ite_eq_left h1, ite_eq_left h2]
      simp [x0, y01, x1]
    · intro y _ hy
      by_cases h1 : ∀ j : Fin 2, j ≠ 0 → x0 j = y j
      · have hy0 : y 0 ≠ 1 := fun h0 ↦ hy (funext fun j ↦ by
          fin_cases j
          · simp [y01, h0]
          · simpa [y01, x0] using (h1 1 (by decide)).symm)
        have h2 : ¬∀ j : Fin 2, j ≠ 1 → y j = x1 j :=
          fun h ↦ hy0 (by simpa [x1] using h 0 (by decide))
        rw [Matrix.subsystemLift_apply, Matrix.subsystemLift_apply]
        simp [h2]
      · rw [Matrix.subsystemLift_apply]
        simp [h1]
    · simp
  have hcomm_01 : Matrix.subsystemLift (α := fun _ ↦ Fin 2) (1 : Fin 2) pauliX *
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliX =
      Matrix.subsystemLift (α := fun _ ↦ Fin 2) (0 : Fin 2) pauliX *
        Matrix.subsystemLift (α := fun _ ↦ Fin 2) (1 : Fin 2) pauliX :=
    (Matrix.commute_subsystemLift_of_ne (α := fun _ ↦ Fin 2) (by decide : (0 : Fin 2) ≠ 1)
      pauliX pauliX).symm.eq
  have hentry := congr_fun₂ heq x0 x1
  rw [hlit_eq, hxy_eq, hcomm_01] at hentry
  simp only [Matrix.add_apply, Matrix.neg_apply, hP_entry, hXX01, add_zero] at hentry
  norm_num at hentry

end RealSpaceHamiltonian

end Papers.arxiv_2105_05055
