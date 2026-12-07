module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Bombar, Alain Couvreur, "Right-hand
   side decoding of Gabidulin code and applications", arXiv:2112.07322 (v2),
   https://arxiv.org/abs/2112.07322. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_07322.Defs

import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Full-Length Right-Hand Side Decoding of Gabidulin Codes ($n = m$)

Formalizes Section 2.1 of Maxime Bombar and Alain Couvreur, *Right-hand side decoding of
Gabidulin code and applications* (`arXiv:2112.07322v2`):
* `exists_monic_range_eq_subspace`: existence of a monic $q$-polynomial of $q$-degree $m - d$
  whose image equals a prescribed $d$-dimensional $K$-subspace of $L$.
* `exists_unique_rightAnnihilator`: Proposition 1 (`prop:right_annihilator`), existence and
  uniqueness of the monic right annihilator $\Lambda$ of $q$-degree $\le t$ for a $q$-polynomial
  $E$ of rank $t$.
* `rightWBNL_to_rightWBSL` and `rightWBSL_eq_mul_of_le_half_dist`: Proposition 2, equivalence
  between the nonlinear system `(1)` and nonzero solutions of the linearized system `(2)` up to
  the unique decoding radius $t \le \lfloor \frac{n-k}{2} \rfloor$.
* `right_wb_fullLength_decoding`: recovery of the message polynomial $C$ and codeword $\mathbf{c}$
  via right Euclidean division of $N$ by $\Lambda$.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension RankMetric

namespace Papers.arxiv_2112_07322

section FullLength

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] [FiniteDimensional K L]

omit [Fintype K] in
/-- Helper: trace-form orthogonal complement of `⊤` is `⊥`. -/
private lemma traceForm_orthogonal_top [Finite K] :
    LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) ⊤ = ⊥ := by
  have : Fintype K := Fintype.ofFinite K
  have : Fintype L := Module.fintypeOfFintype (Module.finBasis K L)
  have hnd := traceForm_nondegenerate K L
  ext x
  simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_top, forall_true_left,
    Submodule.mem_bot]
  exact ⟨fun h ↦ hnd.2 x h, fun hx y ↦ by subst hx; simp⟩

/-- Helper: the Ore polynomial $X^m - 1$ (representing $X^{q^m} - X$) is monic of $q$-degree
$m = [L:K]$ and vanishes identically under `evalQPoly K L`. -/
private lemma monic_X_pow_finrank_sub_one :
    let m := Module.finrank K L
    (X ^ m - 1 : QPoly K L).leadingCoeff = 1 ∧ (X ^ m - 1 : QPoly K L).natDegree = m ∧
      evalQPoly K L (X ^ m - 1) = 0 := by
  have : Fintype L := Module.fintypeOfFintype (Module.finBasis K L)
  let m := Module.finrank K L
  have hm_pos : 0 < m := Module.finrank_pos
  have hXm : (X ^ m : QPoly K L) = monomial m 1 := X_pow_eq_monomial m
  have h1 : (1 : QPoly K L) = monomial 0 1 := by simp [← C_one, monomial_zero_left]
  have hdeg : (X ^ m - 1 : QPoly K L).natDegree = m := by
    refine le_antisymm ?_ ?_
    · refine natDegree_le_iff.mpr fun j hj ↦ ?_
      rw [coeff_sub, hXm, h1, coeff_monomial, coeff_monomial,
        ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
    · refine le_natDegree_of_ne_zero ?_
      rw [coeff_sub, hXm, h1, coeff_monomial, coeff_monomial,
        ite_eq_left rfl, ite_eq_right (by omega), sub_zero]
      exact one_ne_zero
  have hmonic : (X ^ m - 1 : QPoly K L).leadingCoeff = 1 := by
    rw [leadingCoeff_def, hdeg, coeff_sub, hXm, h1, coeff_monomial, coeff_monomial,
      ite_eq_left rfl, ite_eq_right (by omega), sub_zero]
  have hev : evalQPoly K L (X ^ m - 1) = 0 := by
    have hσ_order : (FiniteField.frobeniusAlgHom K L) ^ m = 1 := by
      dsimp [m]
      rw [← FiniteField.orderOf_frobeniusAlgHom K L]
      exact pow_orderOf_eq_one _
    ext x
    simp only [map_sub, LinearMap.sub_apply, evalQPoly_X_pow, LinearMap.zero_apply]
    have hx : (FiniteField.frobeniusAlgHom K L : L → L)^[m] x = x := by
      have := congrArg (fun f : L →ₐ[K] L ↦ f x) hσ_order
      simpa [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate] using this
    have h1x : evalQPoly K L 1 x = x := by
      rw [map_one]
      rfl
    rw [hx, h1x, sub_self]
  exact ⟨hmonic, hdeg, hev⟩

/-- Helper: right-scaling a nonzero linearized polynomial $\Lambda_0$ by $\sigma^{-d}(\ell^{-1})$
yields a monic linearized polynomial $\Lambda$ of the same $q$-degree and identical $K$-linear
image. -/
private lemma exists_monic_right_scale {Λ₀ : QPoly K L} (hΛ₀ : Λ₀ ≠ 0) :
    ∃ Λ : QPoly K L, Λ.leadingCoeff = 1 ∧ Λ.natDegree = Λ₀.natDegree ∧
      LinearMap.range (evalQPoly K L Λ) = LinearMap.range (evalQPoly K L Λ₀) := by
  have hσ_inj : Function.Injective (FiniteField.frobeniusAlgHom K L) :=
    (FiniteField.frobeniusAlgHom K L).injective
  let d := Λ₀.natDegree
  let e := FiniteField.frobeniusAlgEquivOfAlgebraic K L
  have he_coe : ∀ z : L, e z = FiniteField.frobeniusAlgHom K L z := fun _ ↦ rfl
  have hlc : Λ₀.leadingCoeff ≠ 0 := leadingCoeff_eq_zero.not.mpr hΛ₀
  let c : L := (e.symm.toEquiv^[d]) Λ₀.leadingCoeff⁻¹
  have hiter_cancel : ∀ (r : ℕ) (z : L),
      (FiniteField.frobeniusAlgHom K L : L → L)^[r] ((e.symm.toEquiv^[r]) z) = z := by
    intro r z
    induction r generalizing z with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ← he_coe, ih]
      exact e.apply_symm_apply z
  have hc_pow : (FiniteField.frobeniusAlgHom K L : L → L)^[d] c = Λ₀.leadingCoeff⁻¹ :=
    hiter_cancel d Λ₀.leadingCoeff⁻¹
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, iterate_map_zero] at hc_pow
    exact inv_ne_zero hlc hc_pow.symm
  let Λ : QPoly K L := Λ₀ * C c
  have hCc_ne : (C c : QPoly K L) ≠ 0 :=
    fun h0 ↦ hc_ne (by simpa using congrArg (fun P ↦ coeff P 0) h0)
  have hΛ_deg : Λ.natDegree = d := by
    have hmul := natDegree_mul hσ_inj hΛ₀ hCc_ne
    simpa [Λ, d] using hmul
  have hΛ_monic : Λ.leadingCoeff = 1 := by
    rw [leadingCoeff_def, hΛ_deg]
    have hCc_deg : (C c : QPoly K L).natDegree ≤ 0 := by simp
    have hcoeff : coeff Λ d = coeff Λ₀ d * (FiniteField.frobeniusAlgHom K L : L → L)^[d] c := by
      have hmul := coeff_mul_add_eq_of_natDegree_le (le_rfl : Λ₀.natDegree ≤ d) hCc_deg
      simpa [Λ, d, coeff_C] using hmul
    rw [hcoeff, ← leadingCoeff_def, hc_pow, mul_inv_cancel₀ hlc]
  have hrng : LinearMap.range (evalQPoly K L Λ) = LinearMap.range (evalQPoly K L Λ₀) := by
    ext z
    simp only [Λ, map_mul, LinearMap.mem_range, mul_apply_eq_comp, evalQPoly_C]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨c * x, rfl⟩
    · rintro ⟨y, rfl⟩
      refine ⟨c⁻¹ * y, ?_⟩
      rw [← mul_assoc, mul_inv_cancel₀ hc_ne, one_mul]
  exact ⟨Λ, hΛ_monic, hΛ_deg, hrng⟩

/-- Existence of a monic $q$-polynomial $\Lambda \in \mathcal{L}$ of $q$-degree $m - d$ whose
image $\mathrm{Im}(\mathrm{ev}(\Lambda))$ equals a given $K$-subspace $W \le L$ of dimension $d$. -/
theorem exists_monic_range_eq_subspace (W : Submodule K L) :
    ∃ Λ : QPoly K L, Λ.leadingCoeff = 1 ∧ Λ.natDegree = Module.finrank K L - Module.finrank K W ∧
      LinearMap.range (evalQPoly K L Λ) = W := by
  have : Fintype L := Module.fintypeOfFintype (Module.finBasis K L)
  let m := Module.finrank K L
  let d := Module.finrank K W
  let t := m - d
  have hd_le_m : d ≤ m := Submodule.finrank_le W
  by_cases hd0 : d = 0
  · obtain ⟨hmonic, hdeg, hev⟩ := monic_X_pow_finrank_sub_one K L
    have hW_bot : W = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      by_contra hx0
      have hle := LinearMap.finrank_le_finrank_of_injective
        (Submodule.inclusion_injective ((Submodule.span_singleton_le_iff_mem x W).mpr hx))
      rw [finrank_span_singleton hx0] at hle
      omega
    have hrng : LinearMap.range (evalQPoly K L (X ^ m - 1)) = W := by
      rw [hev, LinearMap.range_zero, hW_bot]
    refine ⟨X ^ m - 1, hmonic, ?_, hrng⟩
    rw [hdeg]
    omega
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hrefl : (Algebra.traceForm K L).IsRefl := by
    intro x y h
    rw [Algebra.traceForm_apply, mul_comm, ← Algebra.traceForm_apply] at h
    exact h
  let U := LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) W
  have hU_dim : Module.finrank K U = t := by
    have horth := (Algebra.traceForm K L).finrank_add_finrank_orthogonal hrefl W
    rw [traceForm_orthogonal_top K L, inf_bot_eq, finrank_bot, add_zero] at horth
    change Module.finrank K W + Module.finrank K U = Module.finrank K L at horth
    dsimp [t, m, d]
    omega
  let u : Module.Basis (Fin t) K U := Module.finBasisOfFinrankEq K U hU_dim
  let idx : Fin (t + 1) → ℕ := fun r ↦ if r.1 = 0 then 0 else m - t + (r.1 - 1)
  have hidx_lt_m : ∀ r : Fin (t + 1), idx r < m := by
    intro r
    dsimp [idx]
    split_ifs with hr0
    · exact Module.finrank_pos
    · omega
  have hidx_adj_le : ∀ r : Fin (t + 1), (m - (idx r) % m) % m ≤ t := by
    intro r
    dsimp [idx]
    split_ifs with hr0
    · simp
    · have hilt : m - t + (r.1 - 1) < m := by omega
      have hpos : 1 ≤ m - t + (r.1 - 1) := by omega
      rw [Nat.mod_eq_of_lt hilt, Nat.mod_eq_of_lt (by omega)]
      omega
  have hidx_inj : Function.Injective idx := by
    intro r₁ r₂ h
    ext
    dsimp [idx] at h
    split_ifs at h with h1 h2 h2
    · omega
    · omega
    · omega
    · omega
  let Φ : (Fin (t + 1) → L) →ₗ[L] QPoly K L :=
    { toFun := fun c ↦ ∑ r : Fin (t + 1), monomial (idx r) (c r)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        ext j
        simp [coeff_monomial] }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    ext r
    have hcoeff := congrArg (fun P ↦ coeff P (idx r)) hc
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_monomial,
      coeff_zero] at hcoeff
    rw [Finset.sum_eq_single r] at hcoeff
    · simpa using hcoeff
    · intro s _ hsr
      have hne : idx s ≠ idx r := fun heq ↦ hsr (hidx_inj heq)
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  let evU : (Fin (t + 1) → L) →ₗ[L] (Fin t → L) :=
    { toFun := fun c j ↦ evalQPoly K L (Φ c) (u j).1
      map_add' := fun c₁ c₂ ↦ by ext j; simp
      map_smul' := fun a c ↦ by ext j; simp }
  have hker_pos : 0 < Module.finrank L (LinearMap.ker evU) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evU
    have hle_rng := Submodule.finrank_le (LinearMap.range evU)
    have hdom : Module.finrank L (Fin (t + 1) → L) = t + 1 := by
      rw [Module.finrank_pi, Fintype.card_fin]
    have hcod : Module.finrank L (Fin t → L) = t := by
      rw [Module.finrank_pi, Fintype.card_fin]
    omega
  have hker_ne_bot : LinearMap.ker evU ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    omega
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ := (Submodule.ne_bot_iff _).mp hker_ne_bot
  rw [LinearMap.mem_ker, funext_iff] at hc₀_ker
  let Q : QPoly K L := Φ c₀
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hc₀_ne (hΦ_inj (h0.trans (map_zero Φ).symm))
  let Λ₀ : QPoly K L := qPolyAdjoint K L Q
  have hΛ₀_deg : Λ₀.natDegree ≤ t := by
    refine natDegree_le_iff.mpr fun j hj ↦ ?_
    dsimp [Λ₀]
    rw [qPolyAdjoint_def]
    simp only [finsetSum_coeff]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hci : coeff Q i ≠ 0 := by simpa [coeff_def] using Finsupp.mem_support_iff.mp hi
    have hex_r : ∃ r : Fin (t + 1), idx r = i := by
      by_contra hno
      push Not at hno
      have h0 : coeff Q i = 0 := by
        simp only [Q, Φ, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_monomial]
        exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (hno r)
      exact hci h0
    rcases hex_r with ⟨r, rfl⟩
    have hadj := hidx_adj_le r
    dsimp [m] at hadj
    rw [coeff_monomial, ite_eq_right (by omega)]
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    have hex_r : ∃ r : Fin (t + 1), c₀ r ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hc₀_ne (funext hall)
    rcases hex_r with ⟨r₀, hr₀⟩
    let s₀ := (m - (idx r₀) % m) % m
    have hcr₀ : coeff Q (idx r₀) = c₀ r₀ := by
      simp only [Q, Φ, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro r _ hrr₀
        exact ite_eq_right fun heq ↦ hrr₀ (hidx_inj heq)
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hcoeff_s₀ : coeff Λ₀ s₀ ≠ 0 := by
      dsimp [Λ₀]
      rw [qPolyAdjoint_def]
      simp only [finsetSum_coeff]
      have hmem_supp : idx r₀ ∈ Q.toFinsupp.support := by
        rw [Finsupp.mem_support_iff, ← coeff_def, hcr₀]
        exact hr₀
      rw [Finset.sum_eq_single (idx r₀)]
      · rw [coeff_monomial, ite_eq_left rfl, hcr₀]
        have hσ_inj := (FiniteField.frobeniusAlgHom K L).injective
        exact fun h0 ↦ hr₀ ((hσ_inj.iterate s₀).eq_iff.mp (h0.trans (iterate_map_zero _ s₀).symm))
      · intro i hi hi_ne
        have hex_r : ∃ r : Fin (t + 1), idx r = i := by
          rw [Finsupp.mem_support_iff, ← coeff_def] at hi
          by_contra hno
          push Not at hno
          apply hi
          simp only [Q, Φ, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_monomial]
          exact Finset.sum_eq_zero fun r _ ↦ ite_eq_right (hno r)
        rcases hex_r with ⟨r, rfl⟩
        have hrr₀ : r ≠ r₀ := fun heq ↦ hi_ne (congrArg idx heq)
        have hne_s : (m - (idx r) % m) % m ≠ s₀ := by
          intro heq
          have hi1 := hidx_lt_m r
          have hi2 := hidx_lt_m r₀
          dsimp [s₀] at heq
          by_cases h1 : idx r = 0 <;> by_cases h2 : idx r₀ = 0
          · exact hrr₀ (hidx_inj (h1.trans h2.symm))
          · rw [h1, Nat.zero_mod, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt hi2, Nat.mod_eq_of_lt (by omega)] at heq
            omega
          · rw [h2, Nat.zero_mod, Nat.sub_zero, Nat.mod_self,
              Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt (by omega)] at heq
            omega
          · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hi2,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq
            exact hrr₀ (hidx_inj (by omega))
        rw [coeff_monomial, ite_eq_right hne_s]
      · intro hnot
        exact (hnot hmem_supp).elim
    exact fun h0 ↦ hcoeff_s₀ (by simp [h0])
  have hU_le_ker : U ≤ LinearMap.ker (evalQPoly K L Q) := by
    have htop : (⊤ : Submodule K U).map (Submodule.subtype U) ≤
        LinearMap.ker (evalQPoly K L Q) := by
      rw [← u.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact hc₀_ker j
    intro x hx
    exact htop ⟨⟨x, hx⟩, Submodule.mem_top, rfl⟩
  have hW_eq_orthU : W = LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) U := by
    have hle : W ≤ LinearMap.BilinForm.orthogonal (Algebra.traceForm K L) U := by
      intro w hw x hx
      exact hrefl w x (hx w hw)
    have horthU := (Algebra.traceForm K L).finrank_add_finrank_orthogonal hrefl U
    rw [traceForm_orthogonal_top K L, inf_bot_eq, finrank_bot, add_zero] at horthU
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    omega
  have hrng_le_W : LinearMap.range (evalQPoly K L Λ₀) ≤ W := by
    rw [range_evalQPoly_qPolyAdjoint, hW_eq_orthU]
    intro y hy x hx
    exact hy x (hU_le_ker hx)
  have hrn_Λ₀ := LinearMap.finrank_range_add_finrank_ker (evalQPoly K L Λ₀)
  have hker_Λ₀_le := finrank_ker_evalQPoly_le K L hΛ₀_ne
  have hrng_Λ₀_le : Module.finrank K (LinearMap.range (evalQPoly K L Λ₀)) ≤ d :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hrng_le_W)
  have hΛ₀_deg_eq : Λ₀.natDegree = t := by omega
  have hrng_Λ₀_eq : LinearMap.range (evalQPoly K L Λ₀) = W :=
    Submodule.eq_of_le_of_finrank_eq hrng_le_W (by omega)
  obtain ⟨Λ, hΛ_monic, hΛ_deg, hΛ_rng⟩ := exists_monic_right_scale K L hΛ₀_ne
  exact ⟨Λ, hΛ_monic, hΛ_deg.trans hΛ₀_deg_eq, hΛ_rng.trans hrng_Λ₀_eq⟩

/-- **Proposition 1 (`prop:right_annihilator`, `main.tex:333-336`)**:
Let $E \in \mathcal{L}$ be a $q$-polynomial of rank $t = \mathrm{rk}_K(E)$. There exists a unique
monic $q$-polynomial $\Lambda \in \mathcal{L}$ such that $\deg_q(\Lambda) \le t$ and
$E \circ \Lambda \equiv 0 \pmod{X^{q^m}-X}$ (`evalQPoly K L (E * Λ) = 0`). Moreover,
$\deg_q(\Lambda) = t$ and $\mathrm{Im}(\mathrm{ev}(\Lambda)) = \ker(\mathrm{ev}(E))$. -/
theorem exists_unique_rightAnnihilator (E : QPoly K L) :
    ∃! Λ : QPoly K L, IsRightAnnihilator K L E (qPolyRank K L E) Λ := by
  have hrnE := qPolyRank_add_finrank_ker K L E
  have hkerE_dim : Module.finrank K (LinearMap.ker (evalQPoly K L E)) =
      Module.finrank K L - qPolyRank K L E := by omega
  obtain ⟨Λ, hΛ_monic, hΛ_deg, hΛ_rng⟩ :=
    exists_monic_range_eq_subspace K L (LinearMap.ker (evalQPoly K L E))
  have hΛ_deg_t : Λ.natDegree = qPolyRank K L E := by omega
  have hΛ_ann : IsRightAnnihilator K L E (qPolyRank K L E) Λ := by
    refine ⟨hΛ_monic, ?_, ?_⟩
    · rw [mem_qPolyLE_iff]; omega
    · rw [evalQPoly_mul_eq_zero_iff, hΛ_rng]
  refine ⟨Λ, hΛ_ann, ?_⟩
  rintro Λ' ⟨hΛ'_monic, hΛ'_le, hΛ'_zero⟩
  have hrng'_le : LinearMap.range (evalQPoly K L Λ') ≤ LinearMap.ker (evalQPoly K L E) :=
    (evalQPoly_mul_eq_zero_iff K L E Λ').mp hΛ'_zero
  have hrng'_dim_le : Module.finrank K (LinearMap.range (evalQPoly K L Λ')) ≤
      Module.finrank K L - qPolyRank K L E := by
    have hle := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hrng'_le)
    omega
  have hΛ'_ne : Λ' ≠ 0 := fun h0 ↦ by simp [h0] at hΛ'_monic
  have hrn' := LinearMap.finrank_range_add_finrank_ker (evalQPoly K L Λ')
  have hker'_le := finrank_ker_evalQPoly_le K L hΛ'_ne
  have hΛ'_deg_t : Λ'.natDegree = qPolyRank K L E := by
    rw [mem_qPolyLE_iff] at hΛ'_le
    omega
  by_contra hne
  have hpos_rk : 0 < qPolyRank K L E := by
    by_contra hrk0
    have h0' : Λ'.natDegree = 0 := by omega
    have h0 : Λ.natDegree = 0 := by omega
    apply hne
    ext j
    cases j with
    | zero =>
      rw [← h0', ← leadingCoeff_def, hΛ'_monic, h0', ← h0, ← leadingCoeff_def, hΛ_monic]
    | succ j =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  let Δ := Λ' - Λ
  have hΔ_ne : Δ ≠ 0 := sub_ne_zero.mpr hne
  have hΔ_deg_lt : Δ.natDegree < qPolyRank K L E := by
    have hΔ_le : Δ.natDegree ≤ qPolyRank K L E - 1 := by
      refine natDegree_le_iff.mpr fun j hj ↦ ?_
      by_cases hjt : j = qPolyRank K L E
      · subst hjt
        rw [coeff_sub, ← hΛ'_deg_t, ← leadingCoeff_def, hΛ'_monic,
          hΛ'_deg_t, ← hΛ_deg_t, ← leadingCoeff_def, hΛ_monic, sub_self]
      · have hgt : qPolyRank K L E < j := by omega
        rw [coeff_sub,
          coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hΛ'_deg_t hgt),
          coeff_eq_zero_of_natDegree_lt (lt_of_eq_of_lt hΛ_deg_t hgt),
          sub_self]
    omega
  have hrngΔ_le : LinearMap.range (evalQPoly K L Δ) ≤ LinearMap.ker (evalQPoly K L E) := by
    rintro _ ⟨x, rfl⟩
    simp only [Δ, map_sub, LinearMap.sub_apply]
    exact Submodule.sub_mem _ (hrng'_le ⟨x, rfl⟩) (hΛ_rng ▸ ⟨x, rfl⟩)
  have hrnΔ := LinearMap.finrank_range_add_finrank_ker (evalQPoly K L Δ)
  have hkerΔ_le := finrank_ker_evalQPoly_le K L hΔ_ne
  have hrngΔ_dim_le :=
    LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hrngΔ_le)
  omega

omit [FiniteDimensional K L] in
/-- **Proposition 2, Part 1 (`main.tex:361-362`)**:
Any solution $(\Lambda, C)$ of the nonlinear right-hand side Welch--Berlekamp system `(1)`
gives a solution $(\Lambda, N = C \circ \Lambda)$ of the linearized system `(2)`. -/
theorem rightWBNL_to_rightWBSL {n : ℕ} {g : Fin n → L} {Y : QPoly K L} {t k : ℕ}
    {Λ C : QPoly K L} (hsol : IsRightWBNLSolution K L g Y t k Λ C) :
    IsRightWBSLSolution K L g Y t k Λ (C * Λ) := by
  rcases hsol with ⟨heq, hΛ, hC⟩
  refine ⟨heq, hΛ, ?_⟩
  rw [mem_qPolyLT_iff] at hC ⊢
  intro i hi
  by_cases hk0 : k = 0
  · subst hk0
    have hC0 : C = 0 := TauCeti.OreExtension.ext fun j ↦ by rw [hC j (Nat.zero_le j), coeff_zero]
    simp [hC0]
  · have hC_deg : C.natDegree ≤ k - 1 := natDegree_le_iff.mpr fun j hj ↦ hC j (by omega)
    rw [mem_qPolyLE_iff] at hΛ
    have hmul_deg : (C * Λ).natDegree ≤ (k - 1) + t :=
      (natDegree_mul_le C Λ).trans (Nat.add_le_add hC_deg hΛ)
    exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- **Proposition 2, Part 2 (`main.tex:363-367`)**:
Assume $n = m = [L:K]$, $k \le n$, $g = (g_1, \dots, g_n) \in L^n$ is $K$-linearly independent,
$Y = C + E$ with $C \in \mathcal{L}_{< k}$ and $\mathrm{rk}_K(E) = t \le \lfloor (n-k)/2 \rfloor$
(i.e. $2 t \le n - k$). If $(\Lambda, N)$ is a nonzero solution of `(2)`, then
$N = C \circ \Lambda$ and $\Lambda \neq 0$. -/
theorem rightWBSL_eq_mul_of_le_half_dist {n k : ℕ} (hk : k ≤ n) (hn : n = Module.finrank K L)
    {g : Fin n → L} (hg : LinearIndependent K g)
    {Y C E : QPoly K L} (hY : Y = C + E) (hC : C ∈ qPolyLT K L k)
    {t : ℕ} (htE : qPolyRank K L E = t) (ht_rad : 2 * t ≤ n - k)
    {Λ N : QPoly K L} (hsol : IsRightWBSLSolution K L g Y t k Λ N)
    (hne : Λ ≠ 0 ∨ N ≠ 0) :
    N = C * Λ ∧ Λ ≠ 0 := by
  rcases hsol with ⟨heval, hΛ_le, hN_lt⟩
  have hspan_top : colSupport K L g = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hg).trans (by simp [hn]))
  have hev_eq : evalQPoly K L (Y * Λ) = evalQPoly K L N := by
    ext x
    have hx_mem : x ∈ Submodule.span K (Set.range g) := by
      rw [← colSupport_def, hspan_top]
      exact Submodule.mem_top
    induction hx_mem using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      exact heval i
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, map_add, hu, hv]
    | smul a u _ hu => rw [map_smul, map_smul, hu]
  have hEΛ_eq : evalQPoly K L (E * Λ) = evalQPoly K L (N - C * Λ) := by
    rw [hY, add_mul, map_add, add_comm] at hev_eq
    rw [map_sub, ← hev_eq, add_sub_cancel_right]
  have hdiff_lt : N - C * Λ ∈ qPolyLT K L (k + t) := by
    refine Submodule.sub_mem _ hN_lt ?_
    have hnl : IsRightWBNLSolution K L g C t k Λ C := ⟨fun _ ↦ rfl, hΛ_le, hC⟩
    exact (rightWBNL_to_rightWBSL K L hnl).2.2
  have hN_eq : N = C * Λ := by
    by_contra hdiff_ne
    have hsub_ne : N - C * Λ ≠ 0 := sub_ne_zero.mpr hdiff_ne
    have hkt_pos : 0 < k + t := by
      by_contra h0
      have hkt0 : k + t = 0 := by omega
      rw [hkt0, qPolyLT_zero, Submodule.mem_bot] at hdiff_lt
      exact hsub_ne hdiff_lt
    have hdeg_lt : (N - C * Λ).natDegree < k + t :=
      (mem_qPolyLT_iff_natDegree_lt K L hkt_pos).mp hdiff_lt
    have hker_le := finrank_ker_evalQPoly_le K L hsub_ne
    have hrn_diff := qPolyRank_add_finrank_ker K L (N - C * Λ)
    have hrk_eq : qPolyRank K L (E * Λ) = qPolyRank K L (N - C * Λ) := by
      rw [qPolyRank_def, qPolyRank_def, hEΛ_eq]
    rw [← hn, ← hrk_eq] at hrn_diff
    have hrng_le : LinearMap.range (evalQPoly K L (E * Λ)) ≤ LinearMap.range (evalQPoly K L E) := by
      rintro _ ⟨x, rfl⟩
      rw [map_mul, mul_apply_eq_comp]
      exact ⟨evalQPoly K L Λ x, rfl⟩
    have hrk_le_t : qPolyRank K L (E * Λ) ≤ t := by
      rw [← htE, qPolyRank_def, qPolyRank_def]
      exact LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hrng_le)
    omega
  refine ⟨hN_eq, ?_⟩
  intro hΛ0
  rcases hne with h1 | h2
  · exact h1 hΛ0
  · rw [hΛ0, mul_zero] at hN_eq
    exact h2 hN_eq

/-- Existence of a nonzero solution $(\Lambda, N)$ to the linearized Welch--Berlekamp system `(2)`
for a received word $Y = C + E$ with $\mathrm{rk}_K(E) = t$. -/
theorem exists_nonzero_rightWBSLSolution {n k : ℕ} {g : Fin n → L}
    {Y C E : QPoly K L} (hY : Y = C + E) (hC : C ∈ qPolyLT K L k)
    {t : ℕ} (htE : qPolyRank K L E = t) :
    ∃ Λ N : QPoly K L, IsRightWBSLSolution K L g Y t k Λ N ∧ Λ ≠ 0 := by
  obtain ⟨Λ, ⟨hΛ_monic, hΛ_le, hEΛ⟩, _⟩ := exists_unique_rightAnnihilator K L E
  rw [htE] at hΛ_le
  have hnl : IsRightWBNLSolution K L g Y t k Λ C := by
    refine ⟨fun i ↦ ?_, hΛ_le, hC⟩
    rw [hY, add_mul, map_add, LinearMap.add_apply, hEΛ, LinearMap.zero_apply, add_zero]
  have hΛ_ne : Λ ≠ 0 := fun h0 ↦ by simp [h0] at hΛ_monic
  exact ⟨Λ, C * Λ, rightWBNL_to_rightWBSL K L hnl, hΛ_ne⟩

/-- **Full-Length Right-Hand Side Decoding (`main.tex:370-373`)**:
For $n = m = [L:K]$, $k \le n$, $K$-linearly independent $g \in L^n$, received word $Y = C + E$
with $C \in \mathcal{L}_{< k}$ and $\mathrm{rk}_K(E) = t \le \lfloor \frac{n-k}{2} \rfloor$, any
nonzero solution $(\Lambda, N)$ of `(2)` satisfies $\Lambda \neq 0$, and right Euclidean division
of $N$ by $\Lambda$ yields remainder $0$ and quotient $C$. -/
theorem right_wb_fullLength_decoding {n k : ℕ} (hk : k ≤ n) (hn : n = Module.finrank K L)
    {g : Fin n → L} (hg : LinearIndependent K g)
    {Y C E : QPoly K L} (hY : Y = C + E) (hC : C ∈ qPolyLT K L k)
    {t : ℕ} (htE : qPolyRank K L E = t) (ht_rad : 2 * t ≤ n - k)
    {Λ N : QPoly K L} (hsol : IsRightWBSLSolution K L g Y t k Λ N)
    (hne : Λ ≠ 0 ∨ N ≠ 0) :
    Λ ≠ 0 ∧ ∀ Q R : QPoly K L, N = Q * Λ + R →
      (R = 0 ∨ R.natDegree < Λ.natDegree) → Q = C ∧ R = 0 := by
  obtain ⟨hN_eq, hΛ_ne⟩ :=
    rightWBSL_eq_mul_of_le_half_dist K L hk hn hg hY hC htE ht_rad hsol hne
  refine ⟨hΛ_ne, fun Q R hdecomp hR ↦ ?_⟩
  have heq : Q * Λ + R = C * Λ + 0 := by rw [← hdecomp, hN_eq, add_zero]
  exact rightDivMod_unique K L hΛ_ne heq hR (Or.inl rfl)

end FullLength

end Papers.arxiv_2112_07322
