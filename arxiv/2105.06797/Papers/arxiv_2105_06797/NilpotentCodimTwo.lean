module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Ceballos, David A. Towers, "Abelian
   subalgebras and ideals of maximal dimension in Leibniz algebras", arXiv:2105.06797 (v1),
   https://arxiv.org/abs/2105.06797. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_06797.CodimOne
public import Papers.arxiv_2105_06797.Nilradical
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

/-!
# Abelian Subalgebras and Ideals of Codimension Two in Nilpotent Leibniz Algebras

This module formalizes shared codimension-two structural helpers and Proposition 3.2 of Ceballos
and Towers (`arXiv:2105.06797v1`) for nilpotent right Leibniz algebras over fields of
characteristic different from `2`, under standard Lean axioms:

- For every finite-dimensional nilpotent right Leibniz algebra `L` over a field `F` with
  `(2 : F) ≠ 0`, `α(L) = dim L - 2` implies `β(L) = dim L - 2`
  (`beta_eq_of_isNilpotent_of_alpha_codim_two`, `nilpcodim2`).

## Main declarations

- `Papers.arxiv_2105_06797.beta_eq_of_isNilpotent_of_alpha_codim_two`,
  `Papers.arxiv_2105_06797.nilpcodim2`: Proposition 3.2 (``).

## Source correspondence

- `main.tex` (`arXiv:2105.06797v1`), Section 3
  (``, lines 210--231): `beta_eq_of_isNilpotent_of_alpha_codim_two`,
  `nilpcodim2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_06797

universe u v

/-! ### 1. Shared codimension-two helpers and nilpotent algebras -/

section NilpotentCodimTwo

variable {F : Type u} {L : Type v} [Field F] [RightLeibnizRing L] [RightLeibnizAlgebra F L]

/-- Every proper subalgebra `S ≠ ⊤` of a finite-dimensional right Leibniz algebra is contained in a
maximal subalgebra `M` (`IsCoatom M`). -/
theorem exists_le_isCoatom_of_ne_top [FiniteDimensional F L] {S : Subalgebra F L}
    (hS : S ≠ ⊤) : ∃ M : Subalgebra F L, S ≤ M ∧ IsCoatom M := by
  let D : Set ℕ := {d : ℕ | ∃ M : Subalgebra F L, S ≤ M ∧ M ≠ ⊤ ∧
    Module.finrank F ↥M.toSubmodule = d}
  have hne : D.Nonempty := ⟨Module.finrank F ↥S.toSubmodule, S, le_rfl, hS, rfl⟩
  have hbdd : BddAbove D := ⟨Module.finrank F L, fun _ ⟨M, _, _, hd⟩ ↦
    hd ▸ Submodule.finrank_le M.toSubmodule⟩
  obtain ⟨M, hSM, hMne, hMdim⟩ := Nat.sSup_mem hne hbdd
  refine ⟨M, hSM, hMne, fun K hMK ↦ ?_⟩
  by_contra hKne
  have hlt := Submodule.finrank_lt_finrank_of_lt (Subalgebra.toSubmodule_lt_toSubmodule.mpr hMK)
  have hle : Module.finrank F ↥K.toSubmodule ≤ sSup D :=
    le_csSup hbdd ⟨K, le_trans hSM hMK.le, hKne, rfl⟩
  omega

/-- If `leibnizKernel F L ≤ M`, then `leibnizKernel F L ⊔ idealCenter M` is an abelian ideal of
`L`. -/
theorem isAbelian_sup_idealCenter_of_leibnizKernel_le {M : Ideal F L}
    (hIM : leibnizKernel F L ≤ M) : (leibnizKernel F L ⊔ idealCenter M).IsAbelian := by
  rw [Ideal.isAbelian_iff]
  intro x hx y hy
  rw [← Ideal.mem_toSubmodule, Ideal.sup_toSubmodule] at hx hy
  obtain ⟨i₁, hi₁, z₁, hz₁, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨i₂, hi₂, z₂, hz₂, rfl⟩ := Submodule.mem_sup.mp hy
  rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
    lie_eq_zero_of_mem_leibnizKernel hi₂ i₁, lie_eq_zero_of_mem_leibnizKernel hi₂ z₁,
    (hz₂.2 i₁ (hIM hi₁)).2, (hz₂.2 z₁ hz₁.1).2, add_zero, add_zero]

/-- Every codimension-one ideal `M` of a finite-dimensional right Leibniz algebra contains
`leibnizKernel F L`. -/
theorem leibnizKernel_le_of_codim_one [FiniteDimensional F L] {M : Ideal F L}
    (hcodim : Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L) :
    leibnizKernel F L ≤ M := by
  have hq : Module.finrank F (L ⧸ M.toSubmodule) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank M.toSubmodule; omega
  let bQ := Module.finBasisOfFinrankEq F (L ⧸ M.toSubmodule) hq
  let c : F := bQ.repr ⁅bQ 0, bQ 0⁆ 0
  have hrep : ⁅bQ 0, bQ 0⁆ = c • bQ 0 := by
    have h := bQ.sum_repr ⁅bQ 0, bQ 0⁆; rw [Fin.sum_univ_one] at h; exact h.symm
  have hqq : ⁅bQ 0, bQ 0⁆ = 0 := by
    have h0 : ⁅bQ 0, c • bQ 0⁆ = 0 := hrep ▸ RightLeibnizRing.lie_lie_self (bQ 0) (bQ 0)
    rw [RightLeibnizAlgebra.lie_smul, hrep, smul_smul] at h0
    rw [hrep, mul_self_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right (bQ.ne_zero 0)), zero_smul]
  rw [leibnizKernel_le_iff]
  intro x
  rw [← M.mkQ_eq_zero_iff, M.mkQ.map_lie]
  have hx := bQ.sum_repr (M.mkQ x); rw [Fin.sum_univ_one] at hx
  rw [← hx, RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, hqq, smul_zero, smul_zero]

/-- A codimension-one submodule inclusion `U ≤ W` splits as `W = U ⊔ (F ∙ e)` for some `e ∈ W \ U`.
-/
theorem sup_span_eq_of_codim_one [FiniteDimensional F L] {U W : Submodule F L}
    (hUW : U ≤ W) (hdim : Module.finrank F ↥U + 1 = Module.finrank F ↥W) :
    ∃ e ∈ W, e ∉ U ∧ U ⊔ (F ∙ e) = W := by
  have hnot : ¬ (W ≤ U) := fun hle ↦ by
    have heq := le_antisymm hUW hle; rw [heq] at hdim; omega
  obtain ⟨e, heW, heU⟩ := Set.not_subset.mp hnot
  refine ⟨e, heW, heU, ?_⟩
  have hle : U ⊔ (F ∙ e) ≤ W := sup_le hUW ((Submodule.span_singleton_le_iff_mem _ _).mpr heW)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have he0 : e ≠ 0 := fun h ↦ heU (h ▸ U.zero_mem)
  have hdisj : U ⊓ (F ∙ e) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvU, hve⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hve
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hr] using U.smul_mem r⁻¹ hvU) heU
  have hd := Submodule.finrank_sup_add_finrank_inf_eq U (F ∙ e)
  rw [hdisj, finrank_bot, add_zero, finrank_span_singleton he0] at hd
  omega

private theorem minimal_ideal_le_centerIdeal_of_isNilpotent {Q : Type v} [RightLeibnizRing Q]
    [RightLeibnizAlgebra F Q] (hnil : RightLeibnizAlgebra.IsNilpotent F Q)
    {J : Ideal F Q} (hmin : J.IsMinimal) : J ≤ centerIdeal F Q := by
  obtain ⟨m, hm⟩ := hnil
  have h0 : J ⊓ lowerCentralSeriesIdeal F Q 0 ≠ ⊥ := by
    have heq : lowerCentralSeriesIdeal F Q 0 = ⊤ :=
      Ideal.toSubmodule_inj.mp RightLeibnizAlgebra.lowerCentralSeries_zero
    rw [heq, inf_top_eq]; exact hmin.1
  have hex : ∀ r : ℕ, J ⊓ lowerCentralSeriesIdeal F Q r = ⊥ →
      ∃ k : ℕ, J ⊓ lowerCentralSeriesIdeal F Q k ≠ ⊥ ∧
        J ⊓ lowerCentralSeriesIdeal F Q (k + 1) = ⊥ := fun r hr ↦ by
    induction r with
    | zero => exact absurd hr h0
    | succ r ih =>
      by_cases hprev : J ⊓ lowerCentralSeriesIdeal F Q r = ⊥
      · exact ih hprev
      · exact ⟨r, hprev, hr⟩
  have hm_bot : J ⊓ lowerCentralSeriesIdeal F Q m = ⊥ := by
    rw [← Ideal.toSubmodule_inj, Ideal.inf_toSubmodule, lowerCentralSeriesIdeal_toSubmodule,
      hm, inf_bot_eq, Ideal.bot_toSubmodule]
  obtain ⟨k, hk_ne, hk_bot⟩ := hex m hm_bot
  have hJ_le : J ≤ lowerCentralSeriesIdeal F Q k := by
    rcases hmin.eq_bot_or_eq (inf_le_left : J ⊓ lowerCentralSeriesIdeal F Q k ≤ J) with hb | heq
    · exact absurd hb hk_ne
    · exact heq ▸ inf_le_right
  intro x hx
  rw [mem_centerIdeal_iff]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
  · have hmem : ⁅x, y⁆ ∈ J ⊓ lowerCentralSeriesIdeal F Q (k + 1) :=
      ⟨J.lie_mem_left hx, RightLeibnizAlgebra.lie_mem_bracketSubmodule (hJ_le hx) trivial⟩
    exact Ideal.mem_bot.mp (hk_bot ▸ hmem)
  · have hle := RightLeibnizAlgebra.bracketSubmodule_lowerCentralSeries_le (R := F) (A := Q) 0 k
    rw [Nat.zero_add] at hle
    have hmem : ⁅y, x⁆ ∈ J ⊓ lowerCentralSeriesIdeal F Q (k + 1) :=
      ⟨J.lie_mem_right hx, hle (RightLeibnizAlgebra.lie_mem_bracketSubmodule trivial (hJ_le hx))⟩
    exact Ideal.mem_bot.mp (hk_bot ▸ hmem)

private theorem exists_ideal_finrank_eq_succ_of_isNilpotent [FiniteDimensional F L]
    (hnil : RightLeibnizAlgebra.IsNilpotent F L) {J K : Ideal F L} (hJK : J < K) :
    ∃ C : Ideal F L, J < C ∧ C ≤ K ∧
      Module.finrank F ↥C.toSubmodule = Module.finrank F ↥J.toSubmodule + 1 := by
  let Q := L ⧸ J.toSubmodule
  have hnilQ : RightLeibnizAlgebra.IsNilpotent F Q := by
    obtain ⟨m, hm⟩ := hnil
    exact ⟨m, by rw [← map_lowerCentralSeries_of_surjective J.mkQ_surjective m, hm,
      Submodule.map_bot]⟩
  have hKbar_ne : K.map J.mkQ ≠ ⊥ := by
    rw [Ne, Ideal.map_mkQ_eq_bot_iff]; exact not_le_of_gt hJK
  obtain ⟨I_Q, hIQ_le, hIQ_min⟩ := exists_isMinimal_ideal_le_of_ne_bot hKbar_ne
  have hIQ_Z : I_Q ≤ centerIdeal F Q := minimal_ideal_le_centerIdeal_of_isNilpotent hnilQ hIQ_min
  have hnt : Nontrivial ↥I_Q.toSubmodule :=
    (Submodule.nontrivial_iff_ne_bot).mpr fun h ↦ hIQ_min.1 (Ideal.toSubmodule_inj.mp h)
  obtain ⟨⟨q₀, hq₀⟩, hq₀_ne⟩ := exists_ne (0 : ↥I_Q.toSubmodule)
  have hq₀0 : q₀ ≠ 0 := fun h ↦ hq₀_ne (Subtype.ext h)
  let SpanQ : Ideal F Q :=
    { toSubmodule := F ∙ q₀
      lie_mem_left' := fun {u z} hu ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [RightLeibnizAlgebra.smul_lie, (mem_centerIdeal_iff.mp (hIQ_Z hq₀)).1 z, smul_zero]
        exact Submodule.zero_mem _
      lie_mem_right' := fun {z u} hu ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
        rw [RightLeibnizAlgebra.lie_smul, (mem_centerIdeal_iff.mp (hIQ_Z hq₀)).2 z, smul_zero]
        exact Submodule.zero_mem _ }
  have hSpanQ_ne : SpanQ ≠ ⊥ := fun h ↦ by
    have hmem : q₀ ∈ SpanQ := Submodule.mem_span_singleton_self q₀
    exact hq₀0 (Ideal.mem_bot.mp (h ▸ hmem))
  have hSpanQ_eq : SpanQ = I_Q :=
    (hIQ_min.eq_bot_or_eq ((Submodule.span_singleton_le_iff_mem _ _).mpr hq₀)).resolve_left
      hSpanQ_ne
  let C : Ideal F L := I_Q.comap J.mkQ
  have hJC : J < C := by
    refine lt_of_le_of_ne (fun x hx ↦ ?_) fun heq ↦ hIQ_min.1 ?_
    · change J.mkQ x ∈ I_Q; rw [J.mkQ_eq_zero_iff.mpr hx]; exact zero_mem I_Q
    · rw [← Ideal.map_mkQ_comap_mkQ J I_Q]
      change C.map J.mkQ = ⊥
      rw [← heq, Ideal.map_mkQ_eq_bot_iff]
  have hCK : C ≤ K := by
    rw [← Ideal.map_mkQ_le_map_mkQ_iff hJC.le hJK.le, Ideal.map_mkQ_comap_mkQ]; exact hIQ_le
  obtain ⟨c₀, hc₀q⟩ := J.mkQ_surjective q₀
  have hc₀C : c₀ ∈ C := by change J.mkQ c₀ ∈ I_Q; rw [hc₀q]; exact hq₀
  have hc₀J : c₀ ∉ J := fun hcJ ↦ hq₀0 (hc₀q.symm.trans (J.mkQ_eq_zero_iff.mpr hcJ))
  have hC_eq : J.toSubmodule ⊔ (F ∙ c₀) = C.toSubmodule := by
    refine le_antisymm (sup_le hJC.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hc₀C))
      fun y hy ↦ ?_
    have hyq : J.mkQ y ∈ F ∙ q₀ := by
      change J.mkQ y ∈ SpanQ.toSubmodule; rw [hSpanQ_eq]; exact hy
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hyq
    have hdiff : y - r • c₀ ∈ J := by
      rw [← J.mkQ_eq_zero_iff, map_sub, map_smul, hc₀q, ← hr, sub_self]
    rw [(sub_add_cancel y (r • c₀)).symm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
      (Submodule.mem_sup_right (Submodule.smul_mem _ r (Submodule.mem_span_singleton_self c₀)))
  have hdisj : J.toSubmodule ⊓ (F ∙ c₀) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvJ, hvc⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvc
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hr] using J.smul_mem r⁻¹ hvJ) hc₀J
  have hc₀0 : c₀ ≠ 0 := fun h ↦ hc₀J (h ▸ zero_mem J)
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq J.toSubmodule (F ∙ c₀)
  rw [hC_eq, hdisj, finrank_bot, add_zero, finrank_span_singleton hc₀0] at hdim
  exact ⟨C, hJC, hCK, hdim⟩

/-- Shared key lemma for nilpotent and supersolvable codimension-two right Leibniz algebras: if `M`
is a codimension-one non-abelian ideal (`L = M + F x`), `A` is a codimension-one abelian ideal of
`M` not invariant under `x`, `(2 : F) ≠ 0`, and `leibnizKernel F L ≤ idealCenter M`, then every
ideal `C` of `L` with `idealCenter M < C ≤ M` and `dim C = dim Z(M) + 1` is abelian. -/
theorem isAbelian_of_idealCenter_lt_of_codim2 [FiniteDimensional F L]
    (hchar : (2 : F) ≠ 0) {M : Ideal F L} {A : Subalgebra F L} {e₀ x : L}
    (hA : A.IsAbelian) (hAidealM : ∀ m ∈ M, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A)
    (hL : M.toSubmodule ⊔ (F ∙ x) = ⊤) (hM : A.toSubmodule ⊔ (F ∙ e₀) = M.toSubmodule)
    (hnot : ¬ ∀ a ∈ A, ⁅x, a⁆ ∈ A ∧ ⁅a, x⁆ ∈ A) (hMnot : ¬ M.IsAbelian)
    (hker : leibnizKernel F L ≤ idealCenter M)
    {C : Ideal F L} (hZC : idealCenter M < C) (hCM : C ≤ M)
    (hCdim : Module.finrank F ↥C.toSubmodule =
      Module.finrank F ↥(idealCenter M).toSubmodule + 1) :
    C.IsAbelian := by
  by_cases hCA : C.toSubmodule ≤ A.toSubmodule
  · exact Ideal.isAbelian_iff.mpr fun u hu v hv ↦
      Subalgebra.isAbelian_iff.mp hA u (hCA hu) v (hCA hv)
  · obtain ⟨e₁, e₂, B, he₁M, he₂A, he₁eq, he₁A, hM₁, hB_le, hBe₂, _, _⟩ :=
      codim2_structure hA hAidealM hM hnot
    obtain ⟨hZM_A, _, _, _, _⟩ := codim2_finrank_of_not_isAbelian hA hAidealM hL hM hnot hMnot
    have he₂M : e₂ ∈ M := (hM₁ ▸ Submodule.mem_sup_left he₂A : e₂ ∈ M.toSubmodule)
    have hZM_sup : (idealCenter M).toSubmodule ⊔ (F ∙ e₂) = A.toSubmodule := by
      refine le_antisymm (sup_le hZM_A ((Submodule.span_singleton_le_iff_mem _ _).mpr he₂A)) ?_
      rw [← hBe₂]; exact sup_le (le_trans hB_le (le_trans inf_le_right le_sup_left)) le_sup_right
    obtain ⟨c₀, hc₀C, hc₀A⟩ := Set.not_subset.mp hCA
    have hc₀M : c₀ ∈ M.toSubmodule := hCM hc₀C
    rw [← hM₁, Submodule.mem_sup] at hc₀M
    obtain ⟨a₀, ha₀A, u₁, hu₁, ha₀u₁⟩ := hc₀M
    obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    have hlam0 : lam ≠ 0 := fun h0 ↦ hc₀A (by simpa [h0, ← ha₀u₁] using ha₀A)
    rw [← hZM_sup, Submodule.mem_sup] at ha₀A
    obtain ⟨z₀, hz₀Z, u₂, hu₂, hz₀u₂⟩ := ha₀A
    obtain ⟨mu, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
    let nu : F := lam⁻¹ * mu
    let w : L := e₁ + nu • e₂
    have hw_eq : w = lam⁻¹ • (c₀ - z₀) := by
      have hcz : c₀ - z₀ = lam • e₁ + mu • e₂ := by
        rw [← ha₀u₁, ← hz₀u₂]; abel
      rw [hcz, smul_add, smul_smul, inv_mul_cancel₀ hlam0, one_smul, smul_smul]
    have hwC : w ∈ C := hw_eq ▸ C.smul_mem lam⁻¹ (C.sub_mem hc₀C (hZC.le hz₀Z))
    have hw_not_Z : w ∉ idealCenter M := fun hwZ ↦ he₁A (by
      have he₁_eq' : e₁ = w - nu • e₂ := by simp [w]
      rw [he₁_eq']
      exact A.sub_mem (hZM_A hwZ) (A.smul_mem nu he₂A))
    have hC_sup : (idealCenter M).toSubmodule ⊔ (F ∙ w) = C.toSubmodule := by
      have hle : (idealCenter M).toSubmodule ⊔ (F ∙ w) ≤ C.toSubmodule :=
        sup_le hZC.le ((Submodule.span_singleton_le_iff_mem _ _).mpr hwC)
      apply Submodule.eq_of_le_of_finrank_eq hle
      have hw0 : w ≠ 0 := fun h ↦ hw_not_Z (h ▸ zero_mem (idealCenter M))
      have hdisj : (idealCenter M).toSubmodule ⊓ (F ∙ w) = ⊥ := by
        rw [eq_bot_iff]; intro v ⟨hvZ, hvw⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvw
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · have hsm := (idealCenter M).smul_mem r⁻¹ hvZ
          rw [smul_smul, inv_mul_cancel₀ hr, one_smul] at hsm
          exact absurd hsm hw_not_Z
      have hd := Submodule.finrank_sup_add_finrank_inf_eq (idealCenter M).toSubmodule (F ∙ w)
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hw0] at hd
      omega
    have he₁x_decomp : ∃ (δ ε : F) (z : L), z ∈ idealCenter M ∧
        ⁅e₁, x⁆ = δ • e₁ + ε • e₂ + z := by
      have hm : ⁅e₁, x⁆ ∈ M.toSubmodule := M.lie_mem_left he₁M
      rw [← hM₁, Submodule.mem_sup] at hm
      obtain ⟨a₁, ha₁A, v₁, hv₁, ha₁v₁⟩ := hm
      obtain ⟨δ, rfl⟩ := Submodule.mem_span_singleton.mp hv₁
      rw [← hZM_sup, Submodule.mem_sup] at ha₁A
      obtain ⟨z, hzZ, v₂, hv₂, hzv₂⟩ := ha₁A
      obtain ⟨ε, rfl⟩ := Submodule.mem_span_singleton.mp hv₂
      exact ⟨δ, ε, z, hzZ, by rw [← ha₁v₁, ← hzv₂]; abel⟩
    obtain ⟨δ, ε, z, hzZ, he₁x⟩ := he₁x_decomp
    have he₂0 : ⁅e₂, e₂⁆ = 0 := Subalgebra.isAbelian_iff.mp hA e₂ he₂A e₂ he₂A
    have hswap : ⁅e₁, e₂⁆ + ⁅e₂, e₁⁆ = 0 :=
      lie_add_swap_eq_zero_of_leibnizKernel_le_idealCenter he₂M he₂0 he₁eq hker
    have he₁x_e₂ : ⁅⁅e₁, x⁆, e₂⁆ = δ • ⁅e₁, e₂⁆ := by
      rw [he₁x, RightLeibnizRing.add_lie, RightLeibnizRing.add_lie,
        RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.smul_lie,
        he₂0, (hzZ.2 e₂ he₂M).1, smul_zero, add_zero, add_zero]
    have he₂_e₁x : ⁅e₂, ⁅e₁, x⁆⁆ = δ • ⁅e₂, e₁⁆ := by
      rw [he₁x, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
        RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.lie_smul,
        he₂0, (hzZ.2 e₂ he₂M).2, smul_zero, add_zero, add_zero]
    have hsum_zero : ⁅e₁, ⁅e₂, x⁆⁆ + ⁅⁅e₂, x⁆, e₁⁆ = 0 := by
      have h0 : ⁅⁅e₁, e₂⁆ + ⁅e₂, e₁⁆, x⁆ = 0 := by rw [hswap, RightLeibnizRing.zero_lie]
      rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_right_leibniz e₁ e₂ x,
        RightLeibnizRing.lie_right_leibniz e₂ e₁ x, he₁x_e₂, he₂_e₁x] at h0
      have hδ0 : δ • ⁅e₁, e₂⁆ + δ • ⁅e₂, e₁⁆ = 0 := by rw [← smul_add, hswap, smul_zero]
      have hrearr : (δ • ⁅e₁, e₂⁆ + ⁅e₁, ⁅e₂, x⁆⁆) + (⁅⁅e₂, x⁆, e₁⁆ + δ • ⁅e₂, e₁⁆) =
          (δ • ⁅e₁, e₂⁆ + δ • ⁅e₂, e₁⁆) + (⁅e₁, ⁅e₂, x⁆⁆ + ⁅⁅e₂, x⁆, e₁⁆) := by abel
      rw [hrearr, hδ0, zero_add] at h0
      exact h0
    have he₁_sq : ⁅e₁, e₁⁆ = 0 := by
      rcases he₁eq with he₁x_e₂_eq | he₁e₂_x_eq
      · let k : L := ⁅x, e₂⁆ + ⁅e₂, x⁆
        have hkZ : k ∈ idealCenter M := hker (lie_add_swap_mem_leibnizKernel x e₂)
        have he₂x_eq : ⁅e₂, x⁆ = k - e₁ := by simp [k, he₁x_e₂_eq]
        rw [he₂x_eq, RightLeibnizRing.lie_sub, RightLeibnizRing.sub_lie,
          (hkZ.2 e₁ he₁M).2, (hkZ.2 e₁ he₁M).1, zero_sub, ← neg_add, neg_eq_zero,
          ← two_smul F] at hsum_zero
        exact (smul_eq_zero.mp hsum_zero).resolve_left hchar
      · rw [← he₁e₂_x_eq, ← two_smul F] at hsum_zero
        exact (smul_eq_zero.mp hsum_zero).resolve_left hchar
    have hww : ⁅w, w⁆ = 0 := by
      change ⁅e₁ + nu • e₂, e₁ + nu • e₂⁆ = 0
      rw [RightLeibnizRing.add_lie, RightLeibnizRing.lie_add, RightLeibnizRing.lie_add,
        RightLeibnizAlgebra.smul_lie, RightLeibnizAlgebra.lie_smul, RightLeibnizAlgebra.lie_smul,
        RightLeibnizAlgebra.smul_lie, smul_smul, he₁_sq, he₂0, smul_zero, zero_add, add_zero,
        ← smul_add, hswap, smul_zero]
    rw [Ideal.isAbelian_iff]
    intro u hu v hv
    rw [← Ideal.mem_toSubmodule, ← hC_sup, Submodule.mem_sup] at hu hv
    obtain ⟨z₁, hz₁, w₁, hw₁, rfl⟩ := hu
    obtain ⟨z₂, hz₂, w₂, hw₂, rfl⟩ := hv
    obtain ⟨r₁, rfl⟩ := Submodule.mem_span_singleton.mp hw₁
    obtain ⟨r₂, rfl⟩ := Submodule.mem_span_singleton.mp hw₂
    have hwM : w ∈ M := hCM hwC
    rw [RightLeibnizRing.add_lie, (hz₁.2 (z₂ + r₂ • w) (M.add_mem hz₂.1 (M.smul_mem r₂ hwM))).1,
      zero_add, RightLeibnizAlgebra.smul_lie, RightLeibnizRing.lie_add,
      (hz₂.2 w hwM).2, zero_add, RightLeibnizAlgebra.lie_smul, hww, smul_zero, smul_zero]

/-- Helper replacing a codimension-one abelian subalgebra `A₀ ≤ M` of a subalgebra `M`
(`(2 : F) ≠ 0`) by an abelian subalgebra `A ≤ M` of the same dimension that is an ideal of `M`. -/
theorem exists_isAbelian_ideal_of_subalgebra_codim_one [FiniteDimensional F L]
    (hchar : (2 : F) ≠ 0) {M : Subalgebra F L} {A₀ : Subalgebra F L}
    (hA₀ : A₀.IsAbelian) (hA₀M : A₀ ≤ M)
    (hcodim : Module.finrank F ↥A₀.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule) :
    ∃ A : Subalgebra F L, A.IsAbelian ∧ A.toSubmodule ≤ M.toSubmodule ∧
      (∀ m ∈ M, ∀ a ∈ A, ⁅m, a⁆ ∈ A ∧ ⁅a, m⁆ ∈ A) ∧
      Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule := by
  have hfdM : FiniteDimensional F ↥M := by
    change FiniteDimensional F ↥M.toSubmodule; infer_instance
  let A_in_M : Subalgebra F ↥M := A₀.comap M.incl
  have hA_in_M_ab : A_in_M.IsAbelian := Subalgebra.isAbelian_iff.mpr fun u hu v hv ↦
    Subtype.ext (Subalgebra.isAbelian_iff.mp hA₀ u.1 hu v.1 hv)
  have hA_in_M_map : A_in_M.toSubmodule.map M.incl.toLinearMap = A₀.toSubmodule := by
    ext y; simp only [Submodule.mem_map, Subalgebra.toLinearMap_incl]
    exact ⟨fun ⟨u, hu, huy⟩ ↦ huy ▸ hu, fun hy ↦ ⟨⟨y, hA₀M hy⟩, hy, rfl⟩⟩
  have hA_in_M_dim : Module.finrank F ↥A_in_M.toSubmodule + 1 = Module.finrank F ↥M := by
    have hinj := (A_in_M.toSubmodule.equivMapOfInjective _ M.incl_injective).finrank_eq
    rw [hA_in_M_map] at hinj
    change Module.finrank F ↥A_in_M.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule
    omega
  obtain ⟨K_M, hKM_ab, hKM_codim⟩ :=
    exists_isAbelian_ideal_codim_one_of_subalgebra hchar hA_in_M_ab hA_in_M_dim
  let A : Subalgebra F L := K_M.toSubalgebra.map M.incl
  have hA_ab : A.IsAbelian := hKM_ab.map M.incl
  obtain ⟨hAM, hAidealM⟩ := Subalgebra.map_incl_lie_mem_of_ideal K_M
  have hAdim : Module.finrank F ↥A.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule := by
    have hinj := (K_M.toSubmodule.equivMapOfInjective _ M.incl_injective).finrank_eq
    change Module.finrank F ↥K_M.toSubmodule = Module.finrank F ↥A.toSubmodule at hinj
    change Module.finrank F ↥K_M.toSubmodule + 1 = Module.finrank F ↥M.toSubmodule at hKM_codim
    omega
  exact ⟨A, hA_ab, hAM, hAidealM, hAdim⟩

/-- Over a field of characteristic different from `2`, every finite-dimensional nilpotent right
Leibniz algebra satisfying `α(L) + 2 = dim L` also satisfies `β(L) + 2 = dim L`. -/
theorem beta_eq_of_isNilpotent_of_alpha_codim_two [FiniteDimensional F L]
    (hnil : RightLeibnizAlgebra.IsNilpotent F L) (hchar : (2 : F) ≠ 0)
    (hα : alpha F L + 2 = Module.finrank F L) :
    beta F L + 2 = Module.finrank F L := by
  have hbeta_le : beta F L ≤ alpha F L := beta_le_alpha
  suffices hex : ∃ B : Ideal F L, B.IsAbelian ∧
      Module.finrank F L ≤ Module.finrank F ↥B.toSubmodule + 2 by
    obtain ⟨B, hBab, hBdim⟩ := hex
    have hle := finrank_le_beta_of_isAbelian hBab
    omega
  obtain ⟨A₀, hA₀ab, hA₀dim⟩ := exists_isAbelian_subalgebra_finrank_eq_alpha (F := F) (L := L)
  have hA₀_codim : Module.finrank F ↥A₀.toSubmodule + 2 = Module.finrank F L := by omega
  have hA₀_ne_top : A₀ ≠ ⊤ := fun htop ↦ by
    rw [htop, Subalgebra.top_toSubmodule, finrank_top] at hA₀_codim; omega
  obtain ⟨M₀, hA₀M₀, hM₀max⟩ := exists_le_isCoatom_of_ne_top hA₀_ne_top
  have hM₀_codim : Module.finrank F ↥M₀.toSubmodule + 1 = Module.finrank F L :=
    barnes_finrank_of_isNilpotent_of_isCoatom hnil hM₀max
  obtain ⟨M, rfl, hM_codim⟩ : ∃ M : Ideal F L, M.toSubalgebra = M₀ ∧
      Module.finrank F ↥M.toSubmodule + 1 = Module.finrank F L :=
    ⟨barnesIdealOfIsNilpotentOfIsCoatom hnil hM₀max, rfl, hM₀_codim⟩
  obtain ⟨A, hA_ab, hAM, hAidealM, hAdim⟩ :=
    exists_isAbelian_ideal_of_subalgebra_codim_one hchar hA₀ab hA₀M₀ (M := M.toSubalgebra)
      (by rw [Ideal.toSubalgebra_toSubmodule]; omega)
  rw [Ideal.toSubalgebra_toSubmodule] at hAM hAdim
  by_cases hMab : M.IsAbelian
  · exact ⟨M, hMab, by omega⟩
  · have hnot_M_le_A : ¬ (M.toSubmodule ≤ A.toSubmodule) := fun hle ↦ by
      have heq := le_antisymm hAM hle
      rw [heq] at hAdim; omega
    obtain ⟨e₀, he₀M, he₀A⟩ := Set.not_subset.mp hnot_M_le_A
    have hM_sup : A.toSubmodule ⊔ (F ∙ e₀) = M.toSubmodule := by
      have hle : A.toSubmodule ⊔ (F ∙ e₀) ≤ M.toSubmodule :=
        sup_le hAM ((Submodule.span_singleton_le_iff_mem _ _).mpr he₀M)
      apply Submodule.eq_of_le_of_finrank_eq hle
      have he₀0 : e₀ ≠ 0 := fun h ↦ he₀A (h ▸ zero_mem A)
      have hdisj : A.toSubmodule ⊓ (F ∙ e₀) = ⊥ := by
        rw [eq_bot_iff]; intro v ⟨hvA, hve⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hve
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hr] using A.smul_mem r⁻¹ hvA) he₀A
      have hd := Submodule.finrank_sup_add_finrank_inf_eq A.toSubmodule (F ∙ e₀)
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton he₀0] at hd
      omega
    have hnot_top_le_M : ¬ ((⊤ : Submodule F L) ≤ M.toSubmodule) := fun hle ↦ by
      have heq : M.toSubmodule = ⊤ := top_le_iff.mp hle
      rw [heq, finrank_top] at hM_codim; omega
    obtain ⟨x, _, hxM⟩ := Set.not_subset.mp hnot_top_le_M
    have hL_sup : M.toSubmodule ⊔ (F ∙ x) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hx0 : x ≠ 0 := fun h ↦ hxM (h ▸ zero_mem M)
      have hdisj : M.toSubmodule ⊓ (F ∙ x) = ⊥ := by
        rw [eq_bot_iff]; intro v ⟨hvM, hvx⟩
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hvx
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hr] using M.smul_mem r⁻¹ hvM) hxM
      have hd := Submodule.finrank_sup_add_finrank_inf_eq M.toSubmodule (F ∙ x)
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hx0] at hd
      omega
    by_cases hinv : ∀ a ∈ A, ⁅x, a⁆ ∈ A ∧ ⁅a, x⁆ ∈ A
    · let B : Ideal F L :=
        { toSubmodule := A.toSubmodule
          lie_mem_left' := fun {a z} ha ↦ by
            obtain ⟨m, hm, u, hu, rfl⟩ :=
              Submodule.mem_sup.mp (hL_sup ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
            rw [RightLeibnizRing.lie_add, RightLeibnizAlgebra.lie_smul]
            exact A.add_mem (hAidealM m hm a ha).2 (A.smul_mem r (hinv a ha).2)
          lie_mem_right' := fun {z a} ha ↦ by
            obtain ⟨m, hm, u, hu, rfl⟩ :=
              Submodule.mem_sup.mp (hL_sup ▸ Submodule.mem_top : z ∈ _)
            obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
            rw [RightLeibnizRing.add_lie, RightLeibnizAlgebra.smul_lie]
            exact A.add_mem (hAidealM m hm a ha).1 (A.smul_mem r (hinv a ha).1) }
      exact ⟨B, hA_ab, by change Module.finrank F L ≤ Module.finrank F ↥A.toSubmodule + 2; omega⟩
    · obtain ⟨_, hZM_dim, _, _, hZM3⟩ :=
        codim2_finrank_of_not_isAbelian hA_ab hAidealM hL_sup hM_sup hinv hMab
      have hIM : leibnizKernel F L ≤ M := leibnizKernel_le_of_codim_one hM_codim
      by_cases hIZ : leibnizKernel F L ≤ idealCenter M
      · have hZM_lt_M : idealCenter M < M := by
          refine lt_of_le_of_ne (idealCenter_le M) fun heq ↦ ?_
          rw [heq] at hZM3; omega
        obtain ⟨C, hZC, hCM, hCdim⟩ := exists_ideal_finrank_eq_succ_of_isNilpotent hnil hZM_lt_M
        have hCab := isAbelian_of_idealCenter_lt_of_codim2 hchar hA_ab hAidealM hL_sup hM_sup
          hinv hMab hIZ hZC hCM hCdim
        exact ⟨C, hCab, by omega⟩
      · let B : Ideal F L := leibnizKernel F L ⊔ idealCenter M
        have hBab : B.IsAbelian := isAbelian_sup_idealCenter_of_leibnizKernel_le hIM
        have hlt : (idealCenter M).toSubmodule < B.toSubmodule :=
          lt_of_le_of_ne le_sup_right fun heq ↦
            hIZ (Ideal.toSubmodule_le_toSubmodule.mp (heq ▸ le_sup_left))
        have hgt := Submodule.finrank_lt_finrank_of_lt hlt
        have hBdim : Module.finrank F ↥(idealCenter M).toSubmodule <
            Module.finrank F ↥B.toSubmodule := hgt
        exact ⟨B, hBab, by omega⟩

/-- Subtraction spelling of `beta_eq_of_isNilpotent_of_alpha_codim_two`: if `2 ≤ dim L` and
`α(L) = dim L - 2` for a finite-dimensional nilpotent right Leibniz algebra `L` over a field `F`
with `(2 : F) ≠ 0`, then `β(L) = dim L - 2`. -/
theorem nilpcodim2 [FiniteDimensional F L]
    (hnil : RightLeibnizAlgebra.IsNilpotent F L) (hchar : (2 : F) ≠ 0)
    (hn : 2 ≤ Module.finrank F L) (hα : alpha F L = Module.finrank F L - 2) :
    beta F L = Module.finrank F L - 2 := by
  have hnt : Nontrivial L := Module.nontrivial_of_finrank_pos (R := F) (by omega)
  have h1 : 1 ≤ alpha F L := one_le_alpha_of_nontrivial
  have hbeta := beta_eq_of_isNilpotent_of_alpha_codim_two hnil hchar (by omega)
  omega

end NilpotentCodimTwo

end Papers.arxiv_2105_06797
