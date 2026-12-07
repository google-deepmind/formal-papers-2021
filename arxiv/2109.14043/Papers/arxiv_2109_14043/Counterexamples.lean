module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Beachy, Mauricio Medina-Bárcenas,
   "The nilpotency of the prime radical of a Goldie module", arXiv:2109.14043,
   https://arxiv.org/abs/2109.14043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2109_14043.Defs
public import Papers.arxiv_2109_14043.LanskiCounterRing
import Mathlib.Tactic.Abel

/-!
# Counterexamples for `arxiv-2109.14043`

Using the Lanski algebra `LanskiAlg`, its unitization `LanskiRing`, and the triangular matrix ring
`TriRing` from `Papers.arxiv_2109_14043.LanskiCounterRing`, this module constructs the
projective `TriRing`-module `CounterModule` and its fully invariant cyclic submodule
`CounterSubmodule`, providing genuine-carrier counterexamples under standard Lean axioms to the
unamended forms of Proposition 3.10 Part 2 (`Lfiyrad`), Corollary 3.11 (`Lsp`), Corollary 3.13
(`nesL`), and Proposition 4.4 (`accnillocnil`). It also constructs a `ℤ`-module counterexample to
the unamended form of Lemma 4.7 (`rannintersection`).
-/

public section

namespace Papers.arxiv_2109_14043

/-! ### Part 1: Projective `TriRing`-Module `CounterModule` -/

/-- The projective left `TriRing`-module `M = T e₂₂ ≅ R_A × R_A`. -/
@[ext]
structure CounterModule where
  /-- First coordinate in `LanskiRing`. -/
  fst : LanskiRing
  /-- Second coordinate in `LanskiRing`. -/
  snd : LanskiRing

namespace CounterModule

noncomputable instance : AddCommGroup CounterModule where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul z x := ⟨z • x.fst, z • x.snd⟩
  add_assoc x y z := by apply CounterModule.ext <;> exact add_assoc _ _ _
  zero_add x := by apply CounterModule.ext <;> exact zero_add _
  add_zero x := by apply CounterModule.ext <;> exact add_zero _
  nsmul_zero x := by apply CounterModule.ext <;> exact zero_smul ℕ _
  nsmul_succ n x := by apply CounterModule.ext <;> exact succ_nsmul _ _
  zsmul_zero' x := by apply CounterModule.ext <;> exact zero_smul ℤ _
  zsmul_succ' n x := by
    apply CounterModule.ext
    · exact SubNegMonoid.zsmul_succ' n x.fst
    · exact SubNegMonoid.zsmul_succ' n x.snd
  zsmul_neg' n x := by
    apply CounterModule.ext
    · exact SubNegMonoid.zsmul_neg' n x.fst
    · exact SubNegMonoid.zsmul_neg' n x.snd
  sub_eq_add_neg x y := by apply CounterModule.ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel x := by apply CounterModule.ext <;> exact neg_add_cancel _
  add_comm x y := by apply CounterModule.ext <;> exact add_comm _ _

@[simp]
theorem zero_fst : (0 : CounterModule).fst = 0 := rfl

@[simp]
theorem zero_snd : (0 : CounterModule).snd = 0 := rfl

@[simp]
theorem add_fst (x y : CounterModule) : (x + y).fst = x.fst + y.fst := by
  rfl

@[simp]
theorem add_snd (x y : CounterModule) : (x + y).snd = x.snd + y.snd := by
  rfl

@[simp]
theorem neg_fst (x : CounterModule) : (-x).fst = -x.fst := rfl

@[simp]
theorem neg_snd (x : CounterModule) : (-x).snd = -x.snd := rfl

@[simp]
theorem sub_fst (x y : CounterModule) : (x - y).fst = x.fst - y.fst := by
  rfl

@[simp]
theorem sub_snd (x y : CounterModule) : (x - y).snd = x.snd - y.snd := by
  rfl

noncomputable instance : SMul TriRing CounterModule where
  smul t m :=
    ⟨t.r11 * m.fst + t.r12 * m.snd, LanskiRing.ofAlg t.a21 * m.fst + t.r22 * m.snd⟩

@[simp]
theorem smul_fst (t : TriRing) (m : CounterModule) :
    (t • m).fst = t.r11 * m.fst + t.r12 * m.snd := rfl

@[simp]
theorem smul_snd (t : TriRing) (m : CounterModule) :
    (t • m).snd = LanskiRing.ofAlg t.a21 * m.fst + t.r22 * m.snd := rfl

noncomputable instance : Module TriRing CounterModule where
  one_smul m := by
    apply CounterModule.ext <;> simp
  mul_smul t u m := by
    apply CounterModule.ext
    · simp only [smul_fst, smul_snd, TriRing.mul_r11, TriRing.mul_r12, mul_add, add_mul, mul_assoc]
      abel
    · simp only [smul_fst, smul_snd, TriRing.mul_a21_ofAlg, TriRing.mul_r22, mul_add, add_mul,
        mul_assoc]
      abel
  smul_zero t := by
    apply CounterModule.ext <;> simp
  smul_add t m n := by
    apply CounterModule.ext
    · simp only [smul_fst, add_fst, add_snd, mul_add]
      abel
    · simp only [smul_snd, add_fst, add_snd, mul_add]
      abel
  add_smul t u m := by
    apply CounterModule.ext
    · simp only [smul_fst, TriRing.add_r11, TriRing.add_r12, add_fst, add_mul]
      abel
    · simp only [smul_snd, TriRing.add_a21, TriRing.add_r22, LanskiRing.ofAlg_add, add_snd, add_mul]
      abel
  zero_smul m := by
    apply CounterModule.ext <;> simp

/-- `CounterModule` is a projective `TriRing`-module (a direct summand of `TriRing`). -/
noncomputable instance instProjective : Module.Projective TriRing CounterModule := by
  let s : CounterModule →ₗ[TriRing] TriRing :=
    { toFun := fun m ↦ ⟨0, m.fst, 0, m.snd⟩
      map_add' := fun m n ↦ by apply TriRing.ext <;> simp
      map_smul' := fun t m ↦ by
        apply TriRing.ext_ofAlg
        · simp [smul_eq_mul]
        · simp [smul_eq_mul]
        · simp [smul_eq_mul]
        · simp [smul_eq_mul] }
  let p : TriRing →ₗ[TriRing] CounterModule :=
    { toFun := fun t ↦ ⟨t.r12, t.r22⟩
      map_add' := fun t u ↦ by apply CounterModule.ext <;> simp
      map_smul' := fun t u ↦ by apply CounterModule.ext <;> simp [smul_eq_mul] }
  have hps : p.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro m
    apply CounterModule.ext <;> rfl
  exact Module.Projective.of_split s p hps

/-- Right multiplication by `s : LanskiRing` as an endomorphism of `CounterModule`. -/
private noncomputable def rightMul (s : LanskiRing) : Module.End TriRing CounterModule where
  toFun m := ⟨m.fst * s, m.snd * s⟩
  map_add' m n := by apply CounterModule.ext <;> exact add_mul _ _ _
  map_smul' t m := by
    apply CounterModule.ext
    · simp only [smul_fst, RingHom.id_apply, add_mul, mul_assoc]
    · simp only [smul_snd, RingHom.id_apply, add_mul, mul_assoc]

private theorem rightMul_apply (s : LanskiRing) (m : CounterModule) :
    rightMul s m = ⟨m.fst * s, m.snd * s⟩ := by
  rfl

private theorem end_eq_rightMul (f : Module.End TriRing CounterModule) :
    f = rightMul (f ⟨0, 1⟩).snd := by
  let s : LanskiRing := (f ⟨0, 1⟩).snd
  have hf01 : f ⟨0, 1⟩ = ⟨0, s⟩ := by
    have he : (⟨0, 0, 0, 1⟩ : TriRing) • (⟨0, 1⟩ : CounterModule) = ⟨0, 1⟩ := by
      apply CounterModule.ext <;> simp
    have h1 := congrArg f he
    rw [map_smul] at h1
    apply CounterModule.ext
    · have h2 := congrArg CounterModule.fst h1
      simpa using h2.symm
    · rfl
  apply LinearMap.ext
  intro m
  have hm : (⟨0, m.fst, 0, m.snd⟩ : TriRing) • (⟨0, 1⟩ : CounterModule) = m := by
    apply CounterModule.ext <;> simp
  have h1 := congrArg f hm
  rw [map_smul, hf01] at h1
  apply CounterModule.ext
  · have h2 := congrArg CounterModule.fst h1
    simpa [rightMul_apply] using h2.symm
  · have h2 := congrArg CounterModule.snd h1
    simpa [rightMul_apply] using h2.symm

private theorem rightMul_pow (s : LanskiRing) :
    ∀ k : ℕ, (rightMul s) ^ k = rightMul (s ^ k)
  | 0 => by
      apply LinearMap.ext
      intro m
      apply CounterModule.ext <;> simp [rightMul_apply]
  | k + 1 => by
      rw [pow_succ, pow_succ', rightMul_pow s k]
      apply LinearMap.ext
      intro m
      apply CounterModule.ext <;> simp [rightMul_apply, mul_assoc]

end CounterModule

/-- `CounterModule` is `M^(Λ)`-projective for every index set `Λ`. -/
theorem isCoprodProjective_counterModule :
    IsCoprodProjective TriRing CounterModule := by
  exact IsCoprodProjective.of_projective

/-! ### Part 2: ACC on Annihilators for `CounterModule` -/

private noncomputable def annSub (n : ℕ) : Submodule TriRing CounterModule :=
  LinearMap.ker (CounterModule.rightMul (LanskiRing.ofAlg (LanskiAlg.single (BWord.single n) 1)))

private theorem single_support_eq (u : BWord) :
    (LanskiAlg.single u 1).toFinsupp.support = {u} := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rw [LanskiAlg.single_toFinsupp]
  exact Finsupp.support_single u h1

private theorem mem_annSub_iff {n : ℕ} {m : CounterModule} :
    m ∈ annSub n ↔
      (m.fst.scalar = 0 ∧ ∀ u ∈ m.fst.alg.toFinsupp.support, n ≤ u.last) ∧
      (m.snd.scalar = 0 ∧ ∀ u ∈ m.snd.alg.toFinsupp.support, n ≤ u.last) := by
  let x := LanskiRing.ofAlg (LanskiAlg.single (BWord.single n) 1)
  have hx0 : x.scalar = 0 := LanskiRing.ofAlg_scalar _
  have hxne : x ≠ 0 := by
    intro h0
    have h1 := congrArg (fun r : LanskiRing ↦ r.alg.toFinsupp (BWord.single n)) h0
    simp only [x, LanskiRing.ofAlg_alg, LanskiAlg.single_toFinsupp, Finsupp.single_eq_same,
      LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp, Finsupp.zero_apply] at h1
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  have hsup : x.alg.toFinsupp.support.sup BWord.head = n := by
    simp [x]
  change CounterModule.rightMul x m = 0 ↔ _
  rw [CounterModule.ext_iff]
  simp only [CounterModule.rightMul_apply, CounterModule.zero_fst, CounterModule.zero_snd,
    LanskiRing.mul_eq_zero_iff_of_scalar_eq_zero hx0 hxne, hsup]

private theorem annSub_le_iff {n m : ℕ} :
    annSub n ≤ annSub m ↔ m ≤ n := by
  constructor
  · intro hle
    let w : CounterModule := ⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.single n) 1), 0⟩
    have hw : w ∈ annSub n := by
      rw [mem_annSub_iff]
      refine ⟨⟨LanskiRing.ofAlg_scalar _, fun u hu ↦ ?_⟩,
        ⟨LanskiRing.zero_scalar, fun u hu ↦ by simp [w] at hu⟩⟩
      simp only [w, LanskiRing.ofAlg_alg, single_support_eq, Finset.mem_singleton] at hu
      subst hu
      simp
    have hwm := (mem_annSub_iff.mp (hle hw)).1.2 (BWord.single n) (by simp [w])
    simpa using hwm
  · intro hmn x hx
    rw [mem_annSub_iff] at hx ⊢
    exact ⟨⟨hx.1.1, fun u hu ↦ le_trans hmn (hx.1.2 u hu)⟩,
      ⟨hx.2.1, fun u hu ↦ le_trans hmn (hx.2.2 u hu)⟩⟩

private theorem annSub_ne_top (n : ℕ) : annSub n ≠ ⊤ := by
  intro htop
  have hmem : (⟨1, 0⟩ : CounterModule) ∈ annSub n := by rw [htop]; trivial
  have h1 := (mem_annSub_iff.mp hmem).1.1
  simp only [LanskiRing.one_scalar] at h1
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

private theorem annSub_ne_bot (n : ℕ) : annSub n ≠ ⊥ := by
  intro hbot
  let w : CounterModule := ⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.single n) 1), 0⟩
  have hw : w ∈ annSub n := by
    rw [mem_annSub_iff]
    refine ⟨⟨LanskiRing.ofAlg_scalar _, fun u hu ↦ ?_⟩,
      ⟨LanskiRing.zero_scalar, fun u hu ↦ by simp [w] at hu⟩⟩
    simp only [w, LanskiRing.ofAlg_alg, single_support_eq, Finset.mem_singleton] at hu
    subst hu
    simp
  rw [hbot, Submodule.mem_bot] at hw
  have h1 := congrArg (fun m : CounterModule ↦ m.fst.alg.toFinsupp (BWord.single n)) hw
  simp only [w, LanskiRing.ofAlg_alg, LanskiAlg.single_toFinsupp, Finsupp.single_eq_same,
    CounterModule.zero_fst, LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp, Finsupp.zero_apply] at h1
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

private theorem isAnnihilatorSubmodule_cases {A : Submodule TriRing CounterModule}
    (hA : IsAnnihilatorSubmodule A) :
    A = ⊤ ∨ A = ⊥ ∨ ∃ n : ℕ, A = annSub n := by
  classical
  rcases (isAnnihilatorSubmodule_iff A).mp hA with ⟨Y, rfl⟩
  let S : Set LanskiRing := (fun f : Module.End TriRing CounterModule ↦ (f ⟨0, 1⟩).snd) '' Y
  have hmemA : ∀ m : CounterModule,
      m ∈ (⨅ f ∈ Y, LinearMap.ker f) ↔ ∀ s ∈ S, m.fst * s = 0 ∧ m.snd * s = 0 := by
    intro m
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, S, Set.mem_image]
    constructor
    · rintro h s ⟨f, hfY, rfl⟩
      have hf := h f hfY
      rw [CounterModule.end_eq_rightMul f, CounterModule.rightMul_apply,
        CounterModule.ext_iff] at hf
      exact hf
    · intro h f hfY
      rw [CounterModule.end_eq_rightMul f, CounterModule.rightMul_apply, CounterModule.ext_iff]
      exact h _ ⟨f, hfY, rfl⟩
  by_cases hzero : ∀ s ∈ S, s = 0
  · left
    ext m
    simp only [hmemA, Submodule.mem_top, iff_true]
    intro s hs
    simp [hzero s hs]
  · push Not at hzero
    by_cases hunit : ∃ s ∈ S, s.scalar ≠ 0
    · right; left
      rcases hunit with ⟨s, hsS, hs1⟩
      have hs_eq : s.scalar = 1 :=
        (LanskiAlg.zmod2_eq_zero_or_one s.scalar).resolve_left hs1
      obtain ⟨u, hu⟩ := LanskiRing.isUnit_of_scalar_eq_one hs_eq
      ext m
      simp only [hmemA, Submodule.mem_bot]
      refine ⟨fun h ↦ ?_, fun h s _ ↦ by simp [h]⟩
      obtain ⟨h1, h2⟩ := h s hsS
      apply CounterModule.ext
      · have h1' := congrArg (· * (↑u⁻¹ : LanskiRing)) h1
        rw [mul_assoc, ← hu, Units.mul_inv, mul_one, zero_mul] at h1'
        exact h1'
      · have h2' := congrArg (· * (↑u⁻¹ : LanskiRing)) h2
        rw [mul_assoc, ← hu, Units.mul_inv, mul_one, zero_mul] at h2'
        exact h2'
    · push Not at hunit
      let Hset : Set ℕ := {n | ∃ s ∈ S, s ≠ 0 ∧ s.alg.toFinsupp.support.sup BWord.head = n}
      by_cases hbdd : ∃ M : ℕ, ∀ n ∈ Hset, n ≤ M
      · right; right
        rcases hbdd with ⟨M, hM⟩
        let F : Finset ℕ := (Finset.range (M + 1)).filter (· ∈ Hset)
        have hF : F.Nonempty := by
          rcases hzero with ⟨s, hsS, hsne⟩
          let n := s.alg.toFinsupp.support.sup BWord.head
          have hn : n ∈ Hset := ⟨s, hsS, hsne, rfl⟩
          exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hM n hn)), hn⟩⟩
        let N := F.max' hF
        have hN_mem : N ∈ Hset := (Finset.mem_filter.mp (Finset.max'_mem F hF)).2
        have hN_ge : ∀ n ∈ Hset, n ≤ N := fun n hn ↦
          Finset.le_max' F n
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hM n hn)), hn⟩)
        refine ⟨N, ?_⟩
        ext m
        rw [hmemA, mem_annSub_iff]
        constructor
        · intro h
          rcases hN_mem with ⟨s, hsS, hsne, hsN⟩
          obtain ⟨h1, h2⟩ := h s hsS
          rw [LanskiRing.mul_eq_zero_iff_of_scalar_eq_zero (hunit s hsS) hsne, hsN] at h1 h2
          exact ⟨h1, h2⟩
        · rintro ⟨⟨hm1s, hm1u⟩, ⟨hm2s, hm2u⟩⟩ s hsS
          by_cases hs0 : s = 0
          · simp [hs0]
          · have hsH : s.alg.toFinsupp.support.sup BWord.head ≤ N :=
              hN_ge _ ⟨s, hsS, hs0, rfl⟩
            rw [LanskiRing.mul_eq_zero_iff_of_scalar_eq_zero (hunit s hsS) hs0,
              LanskiRing.mul_eq_zero_iff_of_scalar_eq_zero (hunit s hsS) hs0]
            exact ⟨⟨hm1s, fun u hu ↦ le_trans hsH (hm1u u hu)⟩,
              ⟨hm2s, fun u hu ↦ le_trans hsH (hm2u u hu)⟩⟩
      · right; left
        push Not at hbdd
        ext m
        simp only [hmemA, Submodule.mem_bot]
        refine ⟨fun h ↦ ?_, fun h s _ ↦ by simp [h]⟩
        rcases hzero with ⟨s₀, hs₀S, hs₀ne⟩
        obtain ⟨h1₀, h2₀⟩ := h s₀ hs₀S
        rw [LanskiRing.mul_eq_zero_iff_of_scalar_eq_zero (hunit s₀ hs₀S) hs₀ne] at h1₀ h2₀
        apply CounterModule.ext
        · apply LanskiRing.ext
          · simp [h1₀.1]
          · apply LanskiAlg.ext
            apply Finsupp.ext
            intro u
            rw [CounterModule.zero_fst, LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp,
              Finsupp.zero_apply]
            by_contra hu
            obtain ⟨n, ⟨s, hsS, hsne, hsN⟩, hlt⟩ := hbdd u.last
            obtain ⟨h1, _⟩ := h s hsS
            rw [LanskiRing.mul_eq_zero_iff_of_scalar_eq_zero (hunit s hsS) hsne, hsN] at h1
            exact not_le_of_gt hlt (h1.2 u (Finsupp.mem_support_iff.mpr hu))
        · apply LanskiRing.ext
          · simp [h2₀.1]
          · apply LanskiAlg.ext
            apply Finsupp.ext
            intro u
            rw [CounterModule.zero_snd, LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp,
              Finsupp.zero_apply]
            by_contra hu
            obtain ⟨n, ⟨s, hsS, hsne, hsN⟩, hlt⟩ := hbdd u.last
            obtain ⟨_, h2⟩ := h s hsS
            rw [LanskiRing.mul_eq_zero_iff_of_scalar_eq_zero (hunit s hsS) hsne, hsN] at h2
            exact not_le_of_gt hlt (h2.2 u (Finsupp.mem_support_iff.mpr hu))

/-- `CounterModule` satisfies ACC on annihilator submodules. -/
theorem hasAnnihilatorACC_counterModule :
    HasAnnihilatorACC TriRing CounterModule := by
  classical
  let rank : {A : Submodule TriRing CounterModule // IsAnnihilatorSubmodule A} → WithTop ℕ :=
    fun A ↦
      if A.1 = ⊤ then (0 : WithTop ℕ)
      else if h : ∃ n : ℕ, A.1 = annSub n then ((Classical.choose h + 1 : ℕ) : WithTop ℕ)
      else ⊤
  have hanti : ∀ {A B : {A : Submodule TriRing CounterModule // IsAnnihilatorSubmodule A}},
      A < B → rank B < rank A := by
    intro A B hAB
    have hlt : A.1 < B.1 := hAB
    rcases isAnnihilatorSubmodule_cases B.2 with hBtop | hBbot | ⟨m, hBm⟩
    · have hAtop : A.1 ≠ ⊤ := ne_of_lt (hBtop ▸ hlt)
      simp only [rank, hBtop, ite_true, hAtop, ite_false]
      split_ifs with hA
      · exact WithTop.coe_lt_coe.mpr (Nat.succ_pos _)
      · exact WithTop.coe_lt_top 0
    · exact (not_lt_bot (hBbot ▸ hlt)).elim
    · have hBtop : B.1 ≠ ⊤ := hBm ▸ annSub_ne_top m
      have hBex : ∃ n : ℕ, B.1 = annSub n := ⟨m, hBm⟩
      have hm_eq : Classical.choose hBex = m := by
        have hch : annSub m = annSub (Classical.choose hBex) :=
          hBm.symm.trans (Classical.choose_spec hBex)
        exact le_antisymm (annSub_le_iff.mp hch.le) (annSub_le_iff.mp hch.ge)
      have hAtop : A.1 ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hlt le_top)
      simp only [rank, hBtop, hAtop, ite_false, hBex, ↓reduceDIte, hm_eq]
      split_ifs with hAex
      · have hch := Classical.choose_spec hAex
        have hle : m ≤ Classical.choose hAex := annSub_le_iff.mp (hch ▸ hBm ▸ hlt.le)
        have hne : m ≠ Classical.choose hAex := by
          intro heq
          exact hlt.ne (by rw [hch, hBm, heq])
        exact WithTop.coe_lt_coe.mpr (Nat.succ_lt_succ (lt_of_le_of_ne hle hne))
      · exact WithTop.coe_lt_top (m + 1)
  rw [hasAnnihilatorACC_iff]
  exact ⟨(Subrelation.wf (fun h ↦ hanti h) (InvImage.wf rank wellFounded_lt)).apply⟩

/-! ### Part 3: `CounterSubmodule`, `counterAA`, `levitzkiRadical`, and `primeRadical` -/

/-- The fully invariant cyclic nil-submodule `N = R_A × A` of `CounterModule`. -/
def CounterSubmodule : Submodule TriRing CounterModule where
  carrier := {m : CounterModule | m.snd.scalar = 0}
  add_mem' := fun ha hb ↦ by
    simp only [Set.mem_ofPred_eq, CounterModule.add_snd, LanskiRing.add_scalar] at ha hb ⊢
    rw [ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' := fun t m hm ↦ by
    simp only [Set.mem_ofPred_eq, CounterModule.smul_snd, LanskiRing.add_scalar,
      LanskiRing.mul_scalar, LanskiRing.ofAlg_scalar, zero_mul, zero_add] at hm ⊢
    rw [hm, mul_zero]

@[simp]
theorem mem_counterSubmodule_iff {m : CounterModule} :
    m ∈ CounterSubmodule ↔ m.snd.scalar = 0 := by
  rfl

theorem counterSubmodule_lt_top : CounterSubmodule < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  have hmem : (⟨0, 1⟩ : CounterModule) ∈ CounterSubmodule := by rw [htop]; trivial
  rw [mem_counterSubmodule_iff, LanskiRing.one_scalar] at hmem
  exact (by decide : (1 : ZMod 2) ≠ 0) hmem

theorem counterSubmodule_isFullyInvariant : CounterSubmodule.IsFullyInvariant := by
  intro f m hm
  rw [Submodule.mem_comap, CounterModule.end_eq_rightMul f, mem_counterSubmodule_iff]
  change (m.snd * (f ⟨0, 1⟩).snd).scalar = 0
  rw [LanskiRing.mul_scalar, mem_counterSubmodule_iff.mp hm, zero_mul]

theorem counterSubmodule_cyclic :
    CounterSubmodule = Submodule.span TriRing {(⟨1, 0⟩ : CounterModule)} := by
  apply le_antisymm
  · intro m hm
    rw [Submodule.mem_span_singleton]
    refine ⟨⟨m.fst, 0, m.snd.alg, 0⟩, ?_⟩
    apply CounterModule.ext
    · simp
    · simp [LanskiRing.ofAlg_eq_self (mem_counterSubmodule_iff.mp hm)]
  · rw [Submodule.span_singleton_le_iff_mem, mem_counterSubmodule_iff, LanskiRing.zero_scalar]

theorem counterSubmodule_isNilSubmodule : IsNilSubmodule CounterSubmodule := by
  rw [isNilSubmodule_iff]
  intro n hn f hf
  rw [CounterModule.end_eq_rightMul f]
  have hs_mem : f ⟨0, 1⟩ ∈ CounterSubmodule :=
    ((Submodule.span_singleton_le_iff_mem n CounterSubmodule).mpr hn)
      (hf (LinearMap.mem_range_self f ⟨0, 1⟩))
  obtain ⟨k, hk⟩ := LanskiRing.isNilpotent_of_scalar_eq_zero (mem_counterSubmodule_iff.mp hs_mem)
  refine ⟨k, ?_⟩
  rw [CounterModule.rightMul_pow, hk]
  apply LinearMap.ext
  intro m
  apply CounterModule.ext <;> simp [CounterModule.rightMul_apply]

private theorem incWord_mem_counterSubmodule_pow :
    ∀ k : ℕ, (⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord k) 1), 0⟩ : CounterModule) ∈
      submodulePow CounterSubmodule (k + 2)
  | 0 => by
      let s := LanskiRing.ofAlg (LanskiAlg.single (BWord.single 0) 1)
      have hf : LinearMap.range (CounterModule.rightMul s) ≤ CounterSubmodule := by
        rintro _ ⟨m, rfl⟩
        rw [mem_counterSubmodule_iff, CounterModule.rightMul_apply]
        simp [s]
      have h10 : (⟨1, 0⟩ : CounterModule) ∈ CounterSubmodule := by simp
      have hmem := apply_mem_submoduleProd hf h10
      rw [submodulePow_succ_succ, submodulePow_one]
      simpa [CounterModule.rightMul_apply, s] using hmem
  | k + 1 => by
      let s := LanskiRing.ofAlg (LanskiAlg.single (BWord.single (k + 1)) 1)
      have hf : LinearMap.range (CounterModule.rightMul s) ≤ CounterSubmodule := by
        rintro _ ⟨m, rfl⟩
        rw [mem_counterSubmodule_iff, CounterModule.rightMul_apply]
        simp [s]
      have hprev := incWord_mem_counterSubmodule_pow k
      have hmem := apply_mem_submoduleProd hf hprev
      have hlt : (BWord.incWord k).last < (BWord.single (k + 1)).head := by simp
      have hmul :
          LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord k) 1) * s =
            LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord (k + 1)) 1) := by
        rw [LanskiRing.ofAlg_mul_ofAlg, LanskiAlg.single_mul_single]
        simp only [hlt, ↓reduceDIte, mul_one, BWord.incWord_append_single]
      have heq : CounterModule.rightMul s
          ⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord k) 1), 0⟩ =
          ⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord (k + 1)) 1), 0⟩ := by
        apply CounterModule.ext <;> simp [CounterModule.rightMul_apply, hmul]
      rw [heq] at hmem
      rw [submodulePow_succ_succ]
      exact hmem

theorem counterSubmodule_pow_ne_bot (l : ℕ) (hl : 0 < l) :
    submodulePow CounterSubmodule l ≠ ⊥ := by
  rcases l with _ | _ | k
  · exact (Nat.not_lt_zero 0 hl).elim
  · intro hbot
    have hmem : (⟨1, 0⟩ : CounterModule) ∈ submodulePow CounterSubmodule 1 := by
      rw [submodulePow_one]
      simp
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun m : CounterModule ↦ m.fst.scalar) hmem
    simp only [CounterModule.zero_fst, LanskiRing.one_scalar, LanskiRing.zero_scalar] at h1
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  · intro hbot
    have hmem := incWord_mem_counterSubmodule_pow k
    rw [hbot, Submodule.mem_bot] at hmem
    have h1 := congrArg (fun m : CounterModule ↦ m.fst.alg.toFinsupp (BWord.incWord k)) hmem
    simp only [LanskiRing.ofAlg_alg, LanskiAlg.single_toFinsupp, Finsupp.single_eq_same,
      CounterModule.zero_fst, LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp,
      Finsupp.zero_apply] at h1
    exact (by decide : (1 : ZMod 2) ≠ 0) h1

private theorem submoduleListProd_replicate {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (A : Submodule R M) :
    ∀ {l : ℕ}, 0 < l → submoduleListProd (List.replicate l A) = submodulePow A l
  | 1, _ => by
      rw [List.replicate_one, submoduleListProd_cons, List.foldl_nil, submodulePow_one]
  | l + 2, _ => by
      have hrep : List.replicate (l + 2) A = List.replicate (l + 1) A ++ [A] := by
        rw [List.replicate_succ', List.replicate_succ]
      have hfold : ∀ (B : Submodule R M) (xs : List (Submodule R M)),
          List.foldl submoduleProd B (xs ++ [A]) =
            submoduleProd (List.foldl submoduleProd B xs) A :=
        fun B xs ↦ by simp [List.foldl_append]
      rw [hrep]
      have hcons : List.replicate (l + 1) A = A :: List.replicate l A := rfl
      rw [hcons, List.cons_append, submoduleListProd_cons, hfold]
      have ih := submoduleListProd_replicate A (Nat.succ_pos l)
      rw [hcons, submoduleListProd_cons] at ih
      rw [ih, submodulePow_succ_succ]

theorem counterSubmodule_not_isLocallyNilpotent :
    ¬ IsLocallyNilpotentSubmodule CounterSubmodule := by
  intro hloc
  let F : Finset CounterModule := {⟨1, 0⟩}
  have hF : (↑F : Set CounterModule) ⊆ (CounterSubmodule : Set CounterModule) := by
    intro x hx
    simp only [F, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    simp
  obtain ⟨l, hl, hL⟩ := (isLocallyNilpotentSubmodule_iff _).mp hloc F hF
  let L : List CounterModule := List.replicate l ⟨1, 0⟩
  have hlen : L.length = l := List.length_replicate
  have hmem : ∀ x ∈ L, x ∈ F := by
    intro x hx
    rw [(List.mem_replicate.mp hx).2]
    exact Finset.mem_singleton_self _
  have hzero := hL L hlen hmem
  have hmap : L.map (fun x ↦ Submodule.span TriRing {x}) = List.replicate l CounterSubmodule := by
    simp [L, List.map_replicate, counterSubmodule_cyclic]
  rw [hmap, submoduleListProd_replicate CounterSubmodule hl] at hzero
  exact counterSubmodule_pow_ne_bot l hl hzero

/-- The submodule `A × A` of `CounterModule`, which equals
`levitzkiRadical TriRing CounterModule`. -/
def counterAA : Submodule TriRing CounterModule where
  carrier := {m : CounterModule | m.fst.scalar = 0 ∧ m.snd.scalar = 0}
  add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' := fun t m hm ↦ ⟨by simp [hm.1, hm.2], by simp [hm.1, hm.2]⟩

@[simp]
theorem mem_counterAA_iff {m : CounterModule} :
    m ∈ counterAA ↔ m.fst.scalar = 0 ∧ m.snd.scalar = 0 := by
  rfl

private theorem counterAA_isFullyInvariant : counterAA.IsFullyInvariant := by
  intro f m hm
  rw [Submodule.mem_comap, CounterModule.end_eq_rightMul f, mem_counterAA_iff]
  exact ⟨by simp [CounterModule.rightMul_apply, hm.1],
    by simp [CounterModule.rightMul_apply, hm.2]⟩

private theorem smul_alg_support_bound {r x : LanskiRing} {D k : ℕ}
    (hx0 : x.scalar = 0)
    (hx : ∀ w ∈ x.alg.toFinsupp.support, k ≤ w.len ∧ w.last ≤ D) :
    (r * x).scalar = 0 ∧ ∀ w ∈ (r * x).alg.toFinsupp.support, k ≤ w.len ∧ w.last ≤ D := by
  refine ⟨by simp [hx0], fun w hw ↦ ?_⟩
  have halg : (r * x).alg = r.scalar • x.alg + r.alg * x.alg := by simp [hx0]
  rw [halg, LanskiAlg.add_toFinsupp] at hw
  rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
  · have h1' : w ∈ x.alg.toFinsupp.support := by
      rw [LanskiAlg.smul_toFinsupp] at h1
      exact Finsupp.support_smul h1
    exact hx w h1'
  · obtain ⟨u, _, v, hv, _, rfl⟩ := LanskiAlg.mem_support_mul_elim h2
    obtain ⟨hvlen, hvlast⟩ := hx v hv
    exact ⟨by simp; omega, by simpa using hvlast⟩

private def boundedLen (D k : ℕ) : Submodule TriRing CounterModule where
  carrier := {m : CounterModule |
    m.fst.scalar = 0 ∧ m.snd.scalar = 0 ∧
    (∀ w ∈ m.fst.alg.toFinsupp.support, k ≤ w.len ∧ w.last ≤ D) ∧
    (∀ w ∈ m.snd.alg.toFinsupp.support, k ≤ w.len ∧ w.last ≤ D)}
  zero_mem' := ⟨LanskiRing.zero_scalar, LanskiRing.zero_scalar,
    fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  add_mem' := fun ha hb ↦ by
    refine ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · simp only [CounterModule.add_fst, LanskiRing.add_alg, LanskiAlg.add_toFinsupp] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
      · exact ha.2.2.1 w h1
      · exact hb.2.2.1 w h2
    · simp only [CounterModule.add_snd, LanskiRing.add_alg, LanskiAlg.add_toFinsupp] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
      · exact ha.2.2.2 w h1
      · exact hb.2.2.2 w h2
  smul_mem' := fun t m hm ↦ by
    have h11 := smul_alg_support_bound (r := t.r11) hm.1 hm.2.2.1
    have h12 := smul_alg_support_bound (r := t.r12) hm.2.1 hm.2.2.2
    have h21 := smul_alg_support_bound (r := LanskiRing.ofAlg t.a21) hm.1 hm.2.2.1
    have h22 := smul_alg_support_bound (r := t.r22) hm.2.1 hm.2.2.2
    refine ⟨by simp [h11.1, h12.1], by simp [h21.1, h22.1], fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · simp only [CounterModule.smul_fst, LanskiRing.add_alg, LanskiAlg.add_toFinsupp] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
      · exact h11.2 w h1
      · exact h12.2 w h2
    · simp only [CounterModule.smul_snd, LanskiRing.add_alg, LanskiAlg.add_toFinsupp] at hw
      rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
      · exact h21.2 w h1
      · exact h22.2 w h2

private theorem submoduleProd_boundedLen_le (D k₁ k₂ : ℕ) :
    submoduleProd (boundedLen D k₁) (boundedLen D k₂) ≤ boundedLen D (k₁ + k₂) := by
  rw [submoduleProd_le_iff]
  intro f hf
  rintro _ ⟨m, hm, rfl⟩
  have hs : f ⟨0, 1⟩ ∈ boundedLen D k₂ := hf (LinearMap.mem_range_self f ⟨0, 1⟩)
  rw [CounterModule.end_eq_rightMul f]
  set s := (f ⟨0, 1⟩).snd
  have hs0 : s.scalar = 0 := hs.2.1
  have hsw : ∀ v ∈ s.alg.toFinsupp.support, k₂ ≤ v.len ∧ v.last ≤ D := hs.2.2.2
  refine ⟨by simp [CounterModule.rightMul_apply, hm.1, hs0],
    by simp [CounterModule.rightMul_apply, hm.2.1, hs0], fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · have halg : (m.fst * s).alg = m.fst.alg * s.alg := by simp [hm.1, hs0]
    rw [CounterModule.rightMul_apply, halg] at hw
    obtain ⟨u, hu, v, hv, _, rfl⟩ := LanskiAlg.mem_support_mul_elim hw
    exact ⟨by simp; have := (hm.2.2.1 u hu).1; have := (hsw v hv).1; omega,
      by simpa using (hsw v hv).2⟩
  · have halg : (m.snd * s).alg = m.snd.alg * s.alg := by simp [hm.2.1, hs0]
    rw [CounterModule.rightMul_apply, halg] at hw
    obtain ⟨u, hu, v, hv, _, rfl⟩ := LanskiAlg.mem_support_mul_elim hw
    exact ⟨by simp; have := (hm.2.2.2 u hu).1; have := (hsw v hv).1; omega,
      by simpa using (hsw v hv).2⟩

private theorem boundedLen_eq_bot (D : ℕ) : boundedLen D (D + 2) = ⊥ := by
  ext m
  simp only [Submodule.mem_bot]
  refine ⟨fun hm ↦ ?_, fun hm ↦ hm ▸ Submodule.zero_mem _⟩
  apply CounterModule.ext
  · apply LanskiRing.ext
    · simp [hm.1]
    · apply LanskiAlg.ext
      apply Finsupp.ext
      intro w
      rw [CounterModule.zero_fst, LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp, Finsupp.zero_apply]
      by_contra hw
      obtain ⟨hlen, hlast⟩ := hm.2.2.1 w (Finsupp.mem_support_iff.mpr hw)
      have hbound := w.len_le_last_add_one
      omega
  · apply LanskiRing.ext
    · simp [hm.2.1]
    · apply LanskiAlg.ext
      apply Finsupp.ext
      intro w
      rw [CounterModule.zero_snd, LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp, Finsupp.zero_apply]
      by_contra hw
      obtain ⟨hlen, hlast⟩ := hm.2.2.2 w (Finsupp.mem_support_iff.mpr hw)
      have hbound := w.len_le_last_add_one
      omega

private theorem foldl_submoduleProd_le_boundedLen (D : ℕ) :
    ∀ (xs : List CounterModule) (A : Submodule TriRing CounterModule) (k : ℕ),
      A ≤ boundedLen D k →
      (∀ x ∈ xs, Submodule.span TriRing {x} ≤ boundedLen D 1) →
      List.foldl submoduleProd A (xs.map (fun x ↦ Submodule.span TriRing {x})) ≤
        boundedLen D (k + xs.length)
  | [], A, k, hA, _ => by simpa using hA
  | x :: xs, A, k, hA, hxs => by
      simp only [List.map_cons, List.foldl_cons, List.length_cons]
      have hstep : submoduleProd A (Submodule.span TriRing {x}) ≤ boundedLen D (k + 1) :=
        (submoduleProd_mono hA (hxs x List.mem_cons_self)).trans
          (submoduleProd_boundedLen_le D k 1)
      have ih := foldl_submoduleProd_le_boundedLen D xs
        (submoduleProd A (Submodule.span TriRing {x})) (k + 1) hstep
        (fun y hy ↦ hxs y (List.mem_cons_of_mem x hy))
      have heq : k + 1 + xs.length = k + (xs.length + 1) := by omega
      rwa [heq] at ih

theorem isLocallyNilpotentSubmodule_counterAA :
    IsLocallyNilpotentSubmodule counterAA := by
  rw [isLocallyNilpotentSubmodule_iff]
  intro F hF
  let maxLast : CounterModule → ℕ := fun m ↦
    max (m.fst.alg.toFinsupp.support.sup BWord.last) (m.snd.alg.toFinsupp.support.sup BWord.last)
  let D : ℕ := F.sup maxLast
  refine ⟨D + 2, Nat.succ_pos _, fun L hlen hL ↦ ?_⟩
  rcases L with _ | ⟨x, xs⟩
  · simp at hlen
  · have hmemB : ∀ y ∈ F, Submodule.span TriRing {y} ≤ boundedLen D 1 := by
      intro y hyF
      rw [Submodule.span_singleton_le_iff_mem]
      have hyAA := hF hyF
      have hyD : maxLast y ≤ D := Finset.le_sup (f := maxLast) hyF
      refine ⟨hyAA.1, hyAA.2, fun w hw ↦ ⟨w.len_pos, ?_⟩, fun w hw ↦ ⟨w.len_pos, ?_⟩⟩
      · exact le_trans (Finset.le_sup (f := BWord.last) hw) (le_trans (le_max_left _ _) hyD)
      · exact le_trans (Finset.le_sup (f := BWord.last) hw) (le_trans (le_max_right _ _) hyD)
    have hle := foldl_submoduleProd_le_boundedLen D xs (Submodule.span TriRing {x}) 1
      (hmemB x (hL x List.mem_cons_self))
      (fun y hy ↦ hmemB y (hL y (List.mem_cons_of_mem x hy)))
    simp only [List.length_cons] at hlen
    have hlen' : 1 + xs.length = D + 2 := by omega
    rw [hlen', boundedLen_eq_bot] at hle
    rw [List.map_cons, submoduleListProd_cons]
    exact le_bot_iff.mp hle

private theorem pow_mem_submodulePow_span (m : CounterModule) :
    ∀ k : ℕ, ((CounterModule.rightMul m.snd) ^ k) m ∈
      submodulePow (Submodule.span TriRing {m}) (k + 1)
  | 0 => by
      rw [submodulePow_one]
      simp
  | k + 1 => by
      have hrange : LinearMap.range (CounterModule.rightMul m.snd) ≤
          Submodule.span TriRing {m} := by
        rintro _ ⟨x, rfl⟩
        rw [Submodule.mem_span_singleton]
        refine ⟨⟨0, x.fst, 0, x.snd⟩, ?_⟩
        apply CounterModule.ext <;> simp [CounterModule.rightMul_apply]
      have hprev := pow_mem_submodulePow_span m k
      have hmem := apply_mem_submoduleProd hrange hprev
      have hpow : (CounterModule.rightMul m.snd) ((CounterModule.rightMul m.snd ^ k) m) =
          ((CounterModule.rightMul m.snd) ^ (k + 1)) m := by
        rw [pow_succ']
        rfl
      rw [hpow] at hmem
      rw [submodulePow_succ_succ]
      exact hmem

theorem levitzkiRadical_counterModule_eq :
    levitzkiRadical TriRing CounterModule = counterAA := by
  apply le_antisymm
  · rw [levitzkiRadical_def, sSup_le_iff]
    intro N hN m hmN
    have hNloc := (isLocallyNilpotentSubmodule_iff N).mp hN
    have hm_snd : m.snd.scalar = 0 := by
      by_contra hne
      have h1 : m.snd.scalar = 1 :=
        (LanskiAlg.zmod2_eq_zero_or_one m.snd.scalar).resolve_left hne
      let F : Finset CounterModule := {m}
      have hF : (↑F : Set CounterModule) ⊆ (N : Set CounterModule) := by
        intro x hx
        simp only [F, Finset.coe_singleton, Set.mem_singleton_iff] at hx
        exact hx ▸ hmN
      obtain ⟨l, hl, hL⟩ := hNloc F hF
      let L : List CounterModule := List.replicate l m
      have hzero := hL L List.length_replicate (fun x hx ↦ by
        rw [(List.mem_replicate.mp hx).2]
        exact Finset.mem_singleton_self m)
      have hmap : L.map (fun x ↦ Submodule.span TriRing {x}) =
          List.replicate l (Submodule.span TriRing {m}) := by
        simp [L, List.map_replicate]
      rw [hmap, submoduleListProd_replicate _ hl] at hzero
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl.ne'
      have hpow := pow_mem_submodulePow_span m k
      rw [hzero, Submodule.mem_bot, CounterModule.rightMul_pow] at hpow
      have hsnd := congrArg (fun x : CounterModule ↦ x.snd.scalar) hpow
      simp only [CounterModule.rightMul_apply, CounterModule.zero_snd, LanskiRing.mul_scalar,
        LanskiRing.pow_scalar, LanskiRing.zero_scalar, h1, one_pow, mul_one] at hsnd
      exact (by decide : (1 : ZMod 2) ≠ 0) hsnd
    have hm_fst : m.fst.scalar = 0 := by
      by_contra hne
      have h1 : m.fst.scalar = 1 :=
        (LanskiAlg.zmod2_eq_zero_or_one m.fst.scalar).resolve_left hne
      obtain ⟨u, hu⟩ := LanskiRing.isUnit_of_scalar_eq_one h1
      have h10 : (⟨1, 0⟩ : CounterModule) ∈ N := by
        have hsmul : (⟨(↑u⁻¹ : LanskiRing), 0, 0, 0⟩ : TriRing) • m = ⟨1, 0⟩ := by
          apply CounterModule.ext <;> simp [← hu]
        exact hsmul ▸ N.smul_mem _ hmN
      have hle : CounterSubmodule ≤ N := by
        rw [counterSubmodule_cyclic, Submodule.span_singleton_le_iff_mem]
        exact h10
      have hlocN : IsLocallyNilpotentSubmodule CounterSubmodule := by
        rw [isLocallyNilpotentSubmodule_iff]
        exact fun F hF ↦ hNloc F (hF.trans hle)
      exact counterSubmodule_not_isLocallyNilpotent hlocN
    exact ⟨hm_fst, hm_snd⟩
  · rw [levitzkiRadical_def]
    exact le_sSup isLocallyNilpotentSubmodule_counterAA

theorem submoduleProd_counterSubmodule_le_levitzkiRadical :
    submoduleProd CounterSubmodule CounterSubmodule ≤ levitzkiRadical TriRing CounterModule := by
  rw [levitzkiRadical_counterModule_eq, submoduleProd_le_iff]
  intro f hf
  rintro _ ⟨m, _, rfl⟩
  have hs0 : (f ⟨0, 1⟩).snd.scalar = 0 :=
    mem_counterSubmodule_iff.mp (hf (LinearMap.mem_range_self f ⟨0, 1⟩))
  rw [CounterModule.end_eq_rightMul f]
  exact ⟨by simp [CounterModule.rightMul_apply, hs0],
    by simp [CounterModule.rightMul_apply, hs0]⟩

private theorem submodulePow_top_eq {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (hM : IsCoprodProjective R M) (A : Submodule R M) :
    ∀ {l : ℕ}, 0 < l →
      submodulePow (submoduleProd A ⊤) l = submoduleProd (submodulePow A l) ⊤
  | 1, _ => by rw [submodulePow_one, submodulePow_one]
  | l + 2, _ => by
      rw [submodulePow_succ_succ, submodulePow_top_eq hM A (Nat.succ_pos l),
        submoduleProd_top_left, ← hM.submoduleProd_assoc, submodulePow_succ_succ]

private theorem le_prime_of_pow_le {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {P K : Submodule R M} (hP : IsPrimeSubmodule P) (hK : K.IsFullyInvariant) :
    ∀ {l : ℕ}, 0 < l → submodulePow K l ≤ P → K ≤ P
  | 1, _, h => by rwa [submodulePow_one] at h
  | l + 2, _, h => by
      rw [submodulePow_succ_succ] at h
      rcases ((isPrimeSubmodule_iff P).mp hP).2.2
        (isFullyInvariant_submodulePow hK (l + 1)) hK h with h1 | h2
      · exact le_prime_of_pow_le hP hK (Nat.succ_pos l) h1
      · exact h2

private theorem counterSubmodule_le_primeRadical :
    CounterSubmodule ≤ primeRadical TriRing CounterModule := by
  rw [primeRadical_def, le_sInf_iff]
  intro P hP
  have hAA : counterAA ≤ P := by
    intro x hxAA
    let F : Finset CounterModule := {x}
    have hF : (↑F : Set CounterModule) ⊆ (counterAA : Set CounterModule) := by
      intro y hy
      simp only [F, Finset.coe_singleton, Set.mem_singleton_iff] at hy
      exact hy ▸ hxAA
    obtain ⟨l, hl, hL⟩ :=
      (isLocallyNilpotentSubmodule_iff _).mp isLocallyNilpotentSubmodule_counterAA F hF
    let L : List CounterModule := List.replicate l x
    have hzero := hL L List.length_replicate (fun y hy ↦ by
      rw [(List.mem_replicate.mp hy).2]
      exact Finset.mem_singleton_self x)
    have hmap : L.map (fun y ↦ Submodule.span TriRing {y}) =
        List.replicate l (Submodule.span TriRing {x}) := by
      simp [L, List.map_replicate]
    rw [hmap, submoduleListProd_replicate _ hl] at hzero
    let K := submoduleProd (Submodule.span TriRing {x}) ⊤
    have hKpow : submodulePow K l = ⊥ := by
      rw [submodulePow_top_eq isCoprodProjective_counterModule _ hl, hzero, submoduleProd_bot_left]
    have hKle : K ≤ P :=
      le_prime_of_pow_le hP (isFullyInvariant_submoduleProd_top _) hl (hKpow ▸ bot_le)
    exact hKle (le_submoduleProd_top _ (Submodule.mem_span_singleton_self x))
  have hprod : submoduleProd CounterSubmodule CounterSubmodule ≤ P :=
    (submoduleProd_counterSubmodule_le_levitzkiRadical.trans
      levitzkiRadical_counterModule_eq.le).trans hAA
  exact ((isSemiprimeSubmodule_iff P).mp hP.isSemiprimeSubmodule).2
    counterSubmodule_isFullyInvariant hprod

/-! ### Part 4: Four Public Disproof Theorems for `arXiv:2109.14043v2` -/

/-- Counterexample to the unamended form of Proposition 3.10 Part 2 (`Lfiyrad`): there exists a
projective (hence `M^(Λ)`-projective) module `M` such that `𝔏(M / 𝔏(M)) ≠ ⊥`. -/
theorem counterexample_prop_3_10_part2 :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      IsCoprodProjective R M ∧ levitzkiRadical R (M ⧸ levitzkiRadical R M) ≠ ⊥ := by
  refine ⟨TriRing, inferInstance, CounterModule, inferInstance, inferInstance,
    isCoprodProjective_counterModule, ?_⟩
  let L := levitzkiRadical TriRing CounterModule
  have hL_eq : L = counterAA := levitzkiRadical_counterModule_eq
  have hL_fi : L.IsFullyInvariant := hL_eq ▸ counterAA_isFullyInvariant
  let Nbar : Submodule TriRing (CounterModule ⧸ L) := CounterSubmodule.map L.mkQ
  have hNbar_prod : submoduleProd Nbar Nbar = ⊥ := by
    rw [← isCoprodProjective_counterModule.isQuasiProjective.epiproduct hL_fi CounterSubmodule]
    rw [← le_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
    exact submoduleProd_counterSubmodule_le_levitzkiRadical
  have hNbar_loc : IsLocallyNilpotentSubmodule Nbar := by
    rw [isLocallyNilpotentSubmodule_iff]
    intro F hF
    refine ⟨2, by omega, fun xs hlen hxs ↦ ?_⟩
    rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
    have hx : Submodule.span TriRing {x} ≤ Nbar :=
      (Submodule.span_singleton_le_iff_mem x Nbar).mpr (hF (hxs x List.mem_cons_self))
    have hy : Submodule.span TriRing {y} ≤ Nbar :=
      (Submodule.span_singleton_le_iff_mem y Nbar).mpr
        (hF (hxs y (List.mem_cons_of_mem x List.mem_cons_self)))
    rw [List.map_cons, List.map_cons, List.map_nil, submoduleListProd_cons, List.foldl_cons,
      List.foldl_nil]
    exact le_bot_iff.mp ((submoduleProd_mono hx hy).trans hNbar_prod.le)
  have hNbar_ne : Nbar ≠ ⊥ := by
    intro hbot
    have hmem : L.mkQ ⟨1, 0⟩ ∈ Nbar :=
      Submodule.mem_map_of_mem (by simp : (⟨1, 0⟩ : CounterModule) ∈ CounterSubmodule)
    rw [hbot, Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, hL_eq,
      mem_counterAA_iff] at hmem
    have h1 := hmem.1
    simp only [LanskiRing.one_scalar] at h1
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  intro hbot
  have hle : Nbar ≤ levitzkiRadical TriRing (CounterModule ⧸ L) := by
    rw [levitzkiRadical_def]
    exact le_sSup hNbar_loc
  rw [hbot, le_bot_iff] at hle
  exact hNbar_ne hle

/-- Counterexample to the unamended form of Corollary 3.11 (`Lsp`): there exists a projective
(hence `M^(Λ)`-projective) module `M` whose Levitzki radical `𝔏(M)` is not a semiprime submodule. -/
theorem counterexample_cor_3_11 :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      IsCoprodProjective R M ∧ ¬ IsSemiprimeSubmodule (levitzkiRadical R M) := by
  refine ⟨TriRing, inferInstance, CounterModule, inferInstance, inferInstance,
    isCoprodProjective_counterModule, ?_⟩
  intro hsp
  have hle := ((isSemiprimeSubmodule_iff _).mp hsp).2
    counterSubmodule_isFullyInvariant submoduleProd_counterSubmodule_le_levitzkiRadical
  rw [levitzkiRadical_counterModule_eq] at hle
  have hmem : (⟨1, 0⟩ : CounterModule) ∈ counterAA := hle (by simp)
  have h1 := hmem.1
  simp only [LanskiRing.one_scalar] at h1
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

/-- Counterexample to the unamended form of Corollary 3.13 (`nesL`): there exists a projective
(hence `M^(Λ)`-projective) module `M` with `primeRadical R M ≠ levitzkiRadical R M`. -/
theorem counterexample_cor_3_13 :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      IsCoprodProjective R M ∧ primeRadical R M ≠ levitzkiRadical R M := by
  refine ⟨TriRing, inferInstance, CounterModule, inferInstance, inferInstance,
    isCoprodProjective_counterModule, ?_⟩
  intro heq
  have hle : CounterSubmodule ≤ counterAA := by
    rw [← levitzkiRadical_counterModule_eq, ← heq]
    exact counterSubmodule_le_primeRadical
  have hmem : (⟨1, 0⟩ : CounterModule) ∈ counterAA := hle (by simp)
  have h1 := hmem.1
  simp only [LanskiRing.one_scalar] at h1
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

/-- Counterexample to the unamended form of Proposition 4.4 (`accnillocnil`): there exists a
projective (hence `M^(Λ)`-projective) module `M` with ACC on annihilators and a proper fully
invariant nil-submodule `N < M` that is not locally nilpotent. -/
theorem counterexample_prop_4_4 :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (N : Submodule R M),
      IsCoprodProjective R M ∧ HasAnnihilatorACC R M ∧ N.IsFullyInvariant ∧
        N < ⊤ ∧ IsNilSubmodule N ∧ ¬ IsLocallyNilpotentSubmodule N := by
  exact ⟨TriRing, inferInstance, CounterModule, inferInstance, inferInstance, CounterSubmodule,
    isCoprodProjective_counterModule, hasAnnihilatorACC_counterModule,
    counterSubmodule_isFullyInvariant, counterSubmodule_lt_top,
    counterSubmodule_isNilSubmodule, counterSubmodule_not_isLocallyNilpotent⟩

private def shiftInc (n k : ℕ) : BWord where
  toList := (List.range (k + 1)).map (n + ·)
  ne_nil := by simp
  sorted := List.pairwise_lt_range.map (f := (n + ·)) fun _ _ h ↦ Nat.add_lt_add_left h n

@[simp]
private theorem shiftInc_head (n k : ℕ) : (shiftInc n k).head = n := by
  have hmem : n ∈ (shiftInc n k).toList := by simp [shiftInc]
  have hle : (shiftInc n k).head ≤ n := (shiftInc n k).head_le_of_mem hmem
  have hmem_head : (shiftInc n k).head ∈ (List.range (k + 1)).map (n + ·) :=
    (shiftInc n k).head_mem
  simp only [List.mem_map, List.mem_range] at hmem_head
  rcases hmem_head with ⟨i, _, hi⟩
  omega

@[simp]
private theorem shiftInc_last (n k : ℕ) : (shiftInc n k).last = n + k := by
  have hmem : n + k ∈ (shiftInc n k).toList := by simp [shiftInc]
  have hge : n + k ≤ (shiftInc n k).last := (shiftInc n k).le_last_of_mem hmem
  have hmem_last : (shiftInc n k).last ∈ (List.range (k + 1)).map (n + ·) :=
    (shiftInc n k).last_mem
  simp only [List.mem_map, List.mem_range] at hmem_last
  rcases hmem_last with ⟨i, hi_lt, hi⟩
  omega

@[simp]
private theorem shiftInc_zero (n : ℕ) : shiftInc n 0 = BWord.single n := by
  apply BWord.ext
  simp [shiftInc]

private theorem shiftInc_append_single (n k : ℕ)
    (h : (shiftInc n k).last < (BWord.single (n + k + 1)).head) :
    (shiftInc n k).append (BWord.single (n + k + 1)) h = shiftInc n (k + 1) := by
  apply BWord.ext
  simp [shiftInc, List.range_succ, add_assoc]

private theorem rightMul_shiftInc_range_le_pow (n : ℕ) :
    ∀ k : ℕ,
      LinearMap.range
        (CounterModule.rightMul (LanskiRing.ofAlg (LanskiAlg.single (shiftInc n k) 1))) ≤
        submodulePow CounterSubmodule (k + 1)
  | 0 => by
      rintro _ ⟨m, rfl⟩
      rw [submodulePow_one, mem_counterSubmodule_iff, CounterModule.rightMul_apply]
      simp
  | k + 1 => by
      have ih := rightMul_shiftInc_range_le_pow n k
      let s₁ := LanskiRing.ofAlg (LanskiAlg.single (shiftInc n k) 1)
      let s₂ := LanskiRing.ofAlg (LanskiAlg.single (BWord.single (n + k + 1)) 1)
      have hlt : (shiftInc n k).last < (BWord.single (n + k + 1)).head := by simp
      have hmul : s₁ * s₂ = LanskiRing.ofAlg (LanskiAlg.single (shiftInc n (k + 1)) 1) := by
        dsimp only [s₁, s₂]
        rw [LanskiRing.ofAlg_mul_ofAlg, LanskiAlg.single_mul_single]
        simp only [hlt, ↓reduceDIte, mul_one, shiftInc_append_single]
      have hf₂ : LinearMap.range (CounterModule.rightMul s₂) ≤ CounterSubmodule := by
        rintro _ ⟨m, rfl⟩
        rw [mem_counterSubmodule_iff, CounterModule.rightMul_apply]
        simp [s₂]
      rintro _ ⟨m, rfl⟩
      have hm₁ : CounterModule.rightMul s₁ m ∈ submodulePow CounterSubmodule (k + 1) :=
        ih ⟨m, rfl⟩
      have heq :
          CounterModule.rightMul (LanskiRing.ofAlg (LanskiAlg.single (shiftInc n (k + 1)) 1)) m =
            CounterModule.rightMul s₂ (CounterModule.rightMul s₁ m) := by
        rw [← hmul]
        apply CounterModule.ext <;> simp [CounterModule.rightMul_apply, mul_assoc]
      rw [heq, submodulePow_succ (Nat.succ_pos k)]
      exact apply_mem_submoduleProd hf₂ hm₁

/-- Despite failing local nilpotency (`counterexample_prop_4_4`), `CounterSubmodule` still
satisfies Lemma 4.12 (`relRightAnn CounterSubmodule CounterSubmodule ≠ ⊥`), witnessed by
`⟨ofAlg (single [0] 1), 0⟩`. -/
theorem counterSubmodule_relRightAnn_self_ne_bot :
    relRightAnn CounterSubmodule CounterSubmodule ≠ ⊥ := by
  let y : CounterModule := ⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.single 0) 1), 0⟩
  have hyN : y ∈ CounterSubmodule := by simp [y]
  have hy_ne : y ≠ 0 := by
    intro h0
    have h1 := congrArg (fun m : CounterModule ↦ m.fst.alg.toFinsupp (BWord.single 0)) h0
    simp only [y, LanskiRing.ofAlg_alg, LanskiAlg.single_toFinsupp, Finsupp.single_eq_same,
      CounterModule.zero_fst, LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp,
      Finsupp.zero_apply] at h1
    exact (by decide : (1 : ZMod 2) ≠ 0) h1
  have hyR : y ∈ rightAnnSubmodule CounterSubmodule := by
    rw [rightAnnSubmodule_def]
    have hK : submoduleProd CounterSubmodule (Submodule.span TriRing {y}) = ⊥ := by
      rw [eq_bot_iff, submoduleProd_le_iff]
      intro f hf
      obtain ⟨s, rfl⟩ : ∃ s : LanskiRing, f = CounterModule.rightMul s :=
        ⟨_, CounterModule.end_eq_rightMul f⟩
      have h0s : (⟨0, s⟩ : CounterModule) ∈ Submodule.span TriRing {y} := by
        have h1 := hf (LinearMap.mem_range_self (CounterModule.rightMul s) ⟨0, 1⟩)
        simpa [CounterModule.rightMul_apply] using h1
      rcases Submodule.mem_span_singleton.mp h0s with ⟨t, ht⟩
      have hs : s = LanskiRing.ofAlg t.a21 *
          LanskiRing.ofAlg (LanskiAlg.single (BWord.single 0) 1) := by
        have h := congrArg CounterModule.snd ht
        simpa [y] using h.symm
      have hmul0 : t.a21 * LanskiAlg.single (BWord.single 0) 1 = 0 := by
        have hne : LanskiAlg.single (BWord.single 0) (1 : ZMod 2) ≠ 0 := by
          intro h0
          have hv := congrArg (fun a : LanskiAlg ↦ a.toFinsupp (BWord.single 0)) h0
          simp at hv
        rw [LanskiAlg.mul_eq_zero_iff hne]
        intro u _
        rw [single_support_eq, Finset.sup_singleton, BWord.single_head]
        exact Nat.zero_le _
      have hs0 : s = 0 := by
        rw [hs, LanskiRing.ofAlg_mul_ofAlg, hmul0, LanskiRing.ofAlg_zero]
      subst hs0
      rintro _ ⟨m, _, rfl⟩
      simp only [CounterModule.rightMul_apply, mul_zero, Submodule.mem_bot]
      apply CounterModule.ext <;> rfl
    exact (show Submodule.span TriRing {y} ≤ _ from le_sSup hK) (Submodule.subset_span rfl)
  intro hbot
  have hyRel : y ∈ relRightAnn CounterSubmodule CounterSubmodule := by
    rw [relRightAnn_def]
    exact ⟨hyR, hyN⟩
  rw [hbot, Submodule.mem_bot] at hyRel
  exact hy_ne hyRel

private theorem mul_shiftInc_eq_zero_imp {x : LanskiRing} {n k : ℕ}
    (hx : x * LanskiRing.ofAlg (LanskiAlg.single (shiftInc n k) 1) = 0) :
    x.scalar = 0 ∧ ∀ w ∈ x.alg.toFinsupp.support, n ≤ w.last := by
  let u := shiftInc n k
  have h1 : x.scalar • LanskiAlg.single u 1 + x.alg * LanskiAlg.single u 1 = 0 := by
    have h := congrArg LanskiRing.alg hx
    simpa [u] using h
  have hlen : ∀ w ∈ (x.alg * LanskiAlg.single u 1).toFinsupp.support, u.len < w.len := by
    intro w hw
    rcases LanskiAlg.mem_support_mul_elim hw with ⟨a, _, b, hb, _, rfl⟩
    rw [single_support_eq, Finset.mem_singleton] at hb
    subst hb
    simp [BWord.len_pos]
  have hcoeff : x.scalar = 0 := by
    have hu := congrArg (fun a : LanskiAlg ↦ a.toFinsupp u) h1
    have hmul_u : (x.alg * LanskiAlg.single u 1).toFinsupp u = 0 := by
      by_contra hne
      have hu_mem : u ∈ (x.alg * LanskiAlg.single u 1).toFinsupp.support :=
        Finsupp.mem_support_iff.mpr hne
      exact (hlen u hu_mem).ne rfl
    simpa [hmul_u] using hu
  refine ⟨hcoeff, ?_⟩
  have hmul0 : x.alg * LanskiAlg.single u 1 = 0 := by
    simpa [hcoeff] using h1
  have hu_ne : LanskiAlg.single u (1 : ZMod 2) ≠ 0 := by
    intro h0
    have hv := congrArg (fun a : LanskiAlg ↦ a.toFinsupp u) h0
    simp at hv
  rw [LanskiAlg.mul_eq_zero_iff hu_ne] at hmul0
  intro w hw
  have hsup := hmul0 w hw
  rw [single_support_eq, Finset.sup_singleton] at hsup
  simpa [u] using hsup

private theorem lanskiRing_mul_ofAlg_support (r : LanskiRing) (a : LanskiAlg) :
    ∀ v ∈ (r * LanskiRing.ofAlg a).alg.toFinsupp.support,
      v ∈ a.toFinsupp.support ∨
        ∃ u ∈ r.alg.toFinsupp.support, ∃ b ∈ a.toFinsupp.support,
          ∃ h : u.last < b.head, v = u.append b h := by
  intro v hv
  rw [LanskiRing.mul_alg, LanskiRing.ofAlg_scalar, LanskiRing.ofAlg_alg,
    zero_smul, add_zero] at hv
  rcases Finset.mem_union.mp (Finsupp.support_add hv) with h1 | h2
  · left
    rcases LanskiAlg.zmod2_eq_zero_or_one r.scalar with hr | hr
    · simp [hr] at h1
    · simpa [hr] using h1
  · right
    exact LanskiAlg.mem_support_mul_elim h2

/-- `CounterSubmodule` also satisfies Proposition 4.13 (`subm`): `relLeftAnn CounterSubmodule
(submodulePow CounterSubmodule j) = ⊥` for all `j > 0`, and the explicit sequence
`A k = range (rightMul (single [k] 1))` inside `CounterSubmodule` satisfies both conclusions. -/
theorem counterSubmodule_prop_4_13_holds :
    (∀ j > 0, relLeftAnn CounterSubmodule (submodulePow CounterSubmodule j) = ⊥) ∧
    ∃ A : ℕ → Submodule TriRing CounterModule,
      (∀ i, A i ≤ CounterSubmodule) ∧
      (∀ k, submoduleListProd ((List.range (k + 1)).map A) ≠ ⊥) ∧
      (∀ k n, n ≤ k →
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A n) = ⊥) := by
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [eq_bot_iff]
    intro m hm
    rw [relLeftAnn_def] at hm
    have hmL : m ∈ leftAnnSubmodule (submodulePow CounterSubmodule j) := hm.1
    rw [mem_leftAnnSubmodule_iff] at hmL
    let n : ℕ := 1 + (m.fst.alg.toFinsupp.support.sup BWord.last ⊔
      m.snd.alg.toFinsupp.support.sup BWord.last)
    let k : ℕ := j - 1
    have hpow : k + 1 = j := Nat.sub_add_cancel hj
    let f := CounterModule.rightMul (LanskiRing.ofAlg (LanskiAlg.single (shiftInc n k) 1))
    have hf : LinearMap.range f ≤ submodulePow CounterSubmodule j := by
      rw [← hpow]
      exact rightMul_shiftInc_range_le_pow n k
    have hfm := hmL f hf
    have hf1 : m.fst * LanskiRing.ofAlg (LanskiAlg.single (shiftInc n k) 1) = 0 := by
      simpa [f, CounterModule.rightMul_apply] using congrArg CounterModule.fst hfm
    have hf2 : m.snd * LanskiRing.ofAlg (LanskiAlg.single (shiftInc n k) 1) = 0 := by
      simpa [f, CounterModule.rightMul_apply] using congrArg CounterModule.snd hfm
    obtain ⟨hs1, hsupp1⟩ := mul_shiftInc_eq_zero_imp hf1
    obtain ⟨hs2, hsupp2⟩ := mul_shiftInc_eq_zero_imp hf2
    have ha1 : m.fst.alg = 0 := by
      apply LanskiAlg.ext
      ext w
      by_contra hne
      have hw : w ∈ m.fst.alg.toFinsupp.support := by
        simpa using hne
      have hle : w.last ≤ m.fst.alg.toFinsupp.support.sup BWord.last := Finset.le_sup hw
      have hge := hsupp1 w hw
      omega
    have ha2 : m.snd.alg = 0 := by
      apply LanskiAlg.ext
      ext w
      by_contra hne
      have hw : w ∈ m.snd.alg.toFinsupp.support := by
        simpa using hne
      have hle : w.last ≤ m.snd.alg.toFinsupp.support.sup BWord.last := Finset.le_sup hw
      have hge := hsupp2 w hw
      omega
    rw [Submodule.mem_bot]
    apply CounterModule.ext <;> apply LanskiRing.ext <;> simp [hs1, hs2, ha1, ha2]
  · let A : ℕ → Submodule TriRing CounterModule := fun k ↦
      LinearMap.range
        (CounterModule.rightMul (LanskiRing.ofAlg (LanskiAlg.single (BWord.single k) 1)))
    have hA_sub : ∀ i, A i ≤ CounterSubmodule := by
      rintro i _ ⟨m, rfl⟩
      rw [mem_counterSubmodule_iff, CounterModule.rightMul_apply]
      simp
    have hfold : ∀ k : ℕ, submoduleListProd ((List.range (k + 2)).map A) =
        submoduleProd (submoduleListProd ((List.range (k + 1)).map A)) (A (k + 1)) := by
      intro k
      have hne : (List.range (k + 1)).map A ≠ [] := by simp
      obtain ⟨hd, tl, hdt⟩ := List.exists_cons_of_ne_nil hne
      have hr : (List.range (k + 2)).map A = (List.range (k + 1)).map A ++ [A (k + 1)] := by
        rw [List.range_succ, List.map_append, List.map_singleton]
      rw [hr, hdt, List.cons_append, submoduleListProd_cons, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← submoduleListProd_cons]
    have hinc : ∀ k : ℕ,
        (⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord k) 1), 0⟩ : CounterModule) ∈
          submoduleListProd ((List.range (k + 1)).map A) := by
      intro k
      induction k with
      | zero =>
          change _ ∈ submoduleListProd [A 0]
          rw [submoduleListProd_singleton]
          refine ⟨⟨1, 0⟩, ?_⟩
          apply CounterModule.ext <;> simp [CounterModule.rightMul_apply]
      | succ k ih =>
          rw [hfold k]
          let f := CounterModule.rightMul
            (LanskiRing.ofAlg (LanskiAlg.single (BWord.single (k + 1)) 1))
          have hf : LinearMap.range f ≤ A (k + 1) := le_rfl
          have hmem := apply_mem_submoduleProd hf ih
          have hlt : (BWord.incWord k).last < (BWord.single (k + 1)).head := by simp
          have hmul :
              LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord k) 1) *
                  LanskiRing.ofAlg (LanskiAlg.single (BWord.single (k + 1)) 1) =
                LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord (k + 1)) 1) := by
            rw [LanskiRing.ofAlg_mul_ofAlg, LanskiAlg.single_mul_single]
            simp only [hlt, ↓reduceDIte, mul_one, BWord.incWord_append_single]
          have heq : f ⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord k) 1), 0⟩ =
              ⟨LanskiRing.ofAlg (LanskiAlg.single (BWord.incWord (k + 1)) 1), 0⟩ := by
            apply CounterModule.ext <;> simp [f, CounterModule.rightMul_apply, hmul]
          rwa [← heq]
    have hle_ann : ∀ k : ℕ, submoduleListProd ((List.range (k + 1)).map A) ≤ annSub k := by
      intro k
      induction k with
      | zero =>
          change submoduleListProd [A 0] ≤ annSub 0
          rw [submoduleListProd_singleton]
          rintro _ ⟨m, rfl⟩
          rw [mem_annSub_iff, CounterModule.rightMul_apply]
          simp only [LanskiRing.mul_scalar, LanskiRing.ofAlg_scalar, mul_zero,
            LanskiRing.mul_alg, LanskiRing.ofAlg_alg, zero_smul, add_zero, true_and]
          exact ⟨fun _ _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
      | succ k ih =>
          rw [hfold k, submoduleProd_le_iff]
          intro f hf
          obtain ⟨s, rfl⟩ : ∃ s : LanskiRing, f = CounterModule.rightMul s :=
            ⟨_, CounterModule.end_eq_rightMul f⟩
          have hs_mem : ⟨0, s⟩ ∈ A (k + 1) := by
            simpa [CounterModule.rightMul_apply] using
              hf (LinearMap.mem_range_self (CounterModule.rightMul s) ⟨0, 1⟩)
          rcases hs_mem with ⟨m₀, hm₀⟩
          have hs_eq : s =
              m₀.snd * LanskiRing.ofAlg (LanskiAlg.single (BWord.single (k + 1)) 1) := by
            simpa [CounterModule.rightMul_apply] using congrArg CounterModule.snd hm₀.symm
          have hs_prop : s.scalar = 0 ∧ ∀ v ∈ s.alg.toFinsupp.support, v.last = k + 1 := by
            rw [hs_eq]
            refine ⟨by simp, fun v hv ↦ ?_⟩
            rcases lanskiRing_mul_ofAlg_support m₀.snd
                (LanskiAlg.single (BWord.single (k + 1)) 1) v hv with hv1 |
                ⟨a, _, b, hb, hlt, rfl⟩
            · rw [single_support_eq, Finset.mem_singleton] at hv1
              subst hv1
              simp
            · rw [single_support_eq, Finset.mem_singleton] at hb
              subst hb
              simp
          rintro _ ⟨x, _, rfl⟩
          rw [mem_annSub_iff, CounterModule.rightMul_apply]
          have hmul_prop : ∀ r : LanskiRing,
              (r * s).scalar = 0 ∧ ∀ w ∈ (r * s).alg.toFinsupp.support, k + 1 ≤ w.last := by
            intro r
            refine ⟨by simp [hs_prop.1], fun w hw ↦ ?_⟩
            have hdecomp : w ∈ s.alg.toFinsupp.support ∨
                ∃ a ∈ r.alg.toFinsupp.support, ∃ b ∈ s.alg.toFinsupp.support,
                  ∃ h : a.last < b.head, w = a.append b h := by
              rw [LanskiRing.mul_alg, hs_prop.1, zero_smul, add_zero] at hw
              rcases Finset.mem_union.mp (Finsupp.support_add hw) with h1 | h2
              · left
                by_cases hr0 : r.scalar = 0
                · simp [hr0] at h1
                · rcases LanskiAlg.zmod2_eq_zero_or_one r.scalar with hr | hr
                  · exact absurd hr hr0
                  · simpa [hr] using h1
              · right
                exact LanskiAlg.mem_support_mul_elim h2
            rcases hdecomp with hv | ⟨a, _, b, hb, hlt, rfl⟩
            · exact (hs_prop.2 w hv).ge
            · simp [hs_prop.2 b hb]
          exact ⟨hmul_prop x.fst, hmul_prop x.snd⟩
    refine ⟨A, hA_sub, ?_, ?_⟩
    · intro k hbot
      have hmem := hinc k
      rw [hbot, Submodule.mem_bot] at hmem
      have h1 := congrArg (fun m : CounterModule ↦ m.fst.alg.toFinsupp (BWord.incWord k)) hmem
      simp only [LanskiRing.ofAlg_alg, LanskiAlg.single_toFinsupp, Finsupp.single_eq_same,
        CounterModule.zero_fst, LanskiRing.zero_alg, LanskiAlg.zero_toFinsupp,
        Finsupp.zero_apply] at h1
      exact (by decide : (1 : ZMod 2) ≠ 0) h1
    · intro k n hnk
      rw [eq_bot_iff, submoduleProd_le_iff]
      intro f hf
      obtain ⟨s, rfl⟩ : ∃ s : LanskiRing, f = CounterModule.rightMul s :=
        ⟨_, CounterModule.end_eq_rightMul f⟩
      have hs_mem : ⟨0, s⟩ ∈ A n := by
        simpa [CounterModule.rightMul_apply] using
          hf (LinearMap.mem_range_self (CounterModule.rightMul s) ⟨0, 1⟩)
      rcases hs_mem with ⟨m₀, hm₀⟩
      have hs_eq : s = m₀.snd * LanskiRing.ofAlg (LanskiAlg.single (BWord.single n) 1) := by
        simpa [CounterModule.rightMul_apply] using congrArg CounterModule.snd hm₀.symm
      have hs_prop : s.scalar = 0 ∧ ∀ v ∈ s.alg.toFinsupp.support, v.head ≤ n := by
        rw [hs_eq]
        refine ⟨by simp, fun v hv ↦ ?_⟩
        rcases lanskiRing_mul_ofAlg_support m₀.snd
            (LanskiAlg.single (BWord.single n) 1) v hv with h1 | ⟨a, _, b, hb, hlt, rfl⟩
        · rw [single_support_eq, Finset.mem_singleton] at h1
          subst h1; simp
        · rw [single_support_eq, Finset.mem_singleton] at hb
          subst hb; simp only [BWord.append_head]
          exact (a.head_le_last.trans hlt.le).trans (by simp)
      rintro _ ⟨x, hx, rfl⟩
      have hx_ann : x ∈ annSub n := (annSub_le_iff.mpr hnk) (hle_ann k hx)
      rw [mem_annSub_iff] at hx_ann
      have kill_of_ann : ∀ {r : LanskiRing},
          (r.scalar = 0 ∧ ∀ u ∈ r.alg.toFinsupp.support, n ≤ u.last) → r * s = 0 := by
        intro r ⟨hrs, hru⟩
        apply LanskiRing.ext
        · simp [hrs, hs_prop.1]
        · rw [LanskiRing.mul_alg, hrs, hs_prop.1, zero_smul, zero_smul, zero_add, zero_add]
          apply LanskiAlg.ext; ext w; by_contra hne
          have hw : w ∈ (r.alg * s.alg).toFinsupp.support := by simpa using hne
          rcases LanskiAlg.mem_support_mul_elim hw with ⟨u, hu, v, hv, hlt, _⟩
          have h1 := hru u hu; have h2 := hs_prop.2 v hv; omega
      rw [Submodule.mem_bot, CounterModule.rightMul_apply,
        kill_of_ann hx_ann.1, kill_of_ann hx_ann.2]
      rfl

/-! ### Part 5: Counterexample to Unamended Lemma 4.7 (`rannintersection`) -/

private abbrev Ex47Mod := ℤ × ZMod 2

private def ex47N1 : Submodule ℤ Ex47Mod :=
  Submodule.span ℤ {((0 : ℤ), (1 : ZMod 2))}

private def ex47N2 : Submodule ℤ Ex47Mod :=
  Submodule.span ℤ {((2 : ℤ), (0 : ZMod 2))}

private theorem ex47_rightAnn_N1 : rightAnnSubmodule ex47N1 = ⊤ := by
  let K₁ : Submodule ℤ Ex47Mod := Submodule.span ℤ {((1 : ℤ), (0 : ZMod 2))}
  let K₂ : Submodule ℤ Ex47Mod := Submodule.span ℤ {((1 : ℤ), (1 : ZMod 2))}
  have hK : ∀ b : ZMod 2, submoduleProd ex47N1 (Submodule.span ℤ {((1 : ℤ), b)}) = ⊥ := by
    intro b
    rw [← le_bot_iff, submoduleProd_le_iff]
    intro f hf
    rw [ex47N1, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rcases Submodule.mem_span_singleton.mp (hf (LinearMap.mem_range_self f (0, 1))) with ⟨c, hc⟩
    have h2 : (2 : ℤ) • ((0 : ℤ), (1 : ZMod 2)) = 0 := by apply Prod.ext <;> decide
    have h2f : (2 : ℤ) • f (0, 1) = 0 := by rw [← map_smul, h2, map_zero]
    rw [← hc] at h2f
    have hc0 : c = 0 := by
      have hf1 := congrArg Prod.fst h2f
      simp only [Prod.smul_fst, smul_eq_mul, mul_one, Prod.fst_zero] at hf1
      omega
    rw [SetLike.mem_coe, Submodule.mem_bot, ← hc, hc0, zero_smul]
  have hK₁ : submoduleProd ex47N1 K₁ = ⊥ := hK 0
  have hK₂ : submoduleProd ex47N1 K₂ = ⊥ := hK 1
  have hsup : K₁ ⊔ K₂ = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    rcases x with ⟨a, b⟩
    have h10 : ((1 : ℤ), (0 : ZMod 2)) ∈ K₁ ⊔ K₂ :=
      Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    have h11 : ((1 : ℤ), (1 : ZMod 2)) ∈ K₁ ⊔ K₂ :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have h01 : ((0 : ℤ), (1 : ZMod 2)) ∈ K₁ ⊔ K₂ := by
      have hsub : ((1 : ℤ), (1 : ZMod 2)) - ((1 : ℤ), (0 : ZMod 2)) = (0, 1) := by
        apply Prod.ext <;> simp
      exact hsub ▸ Submodule.sub_mem _ h11 h10
    rcases LanskiAlg.zmod2_eq_zero_or_one b with rfl | rfl
    · have heq : a • ((1 : ℤ), (0 : ZMod 2)) = (a, 0) := by apply Prod.ext <;> simp
      exact heq ▸ Submodule.smul_mem _ a h10
    · have heq : a • ((1 : ℤ), (0 : ZMod 2)) + ((0 : ℤ), (1 : ZMod 2)) = (a, 1) := by
        apply Prod.ext <;> simp
      exact heq ▸ Submodule.add_mem _ (Submodule.smul_mem _ a h10) h01
  refine top_unique ?_
  rw [← hsup, rightAnnSubmodule_def]
  exact sup_le (le_sSup hK₁) (le_sSup hK₂)

private theorem ex47_rightAnn_N2 : rightAnnSubmodule ex47N2 = ex47N1 := by
  apply le_antisymm
  · rw [rightAnnSubmodule_def, sSup_le_iff]
    intro K hK y hyK
    let f : Ex47Mod →ₗ[ℤ] Ex47Mod := (LinearMap.fst ℤ ℤ (ZMod 2)).smulRight y
    have hf : LinearMap.range f ≤ K := by
      rintro _ ⟨x, rfl⟩
      exact K.smul_mem x.1 hyK
    have h20 : ((2 : ℤ), (0 : ZMod 2)) ∈ ex47N2 := Submodule.mem_span_singleton_self _
    have hf20 : f (2, 0) = 0 := by
      have hmem := apply_mem_submoduleProd hf h20
      rw [hK, Submodule.mem_bot] at hmem
      exact hmem
    have hy1 : y.1 = 0 := by
      have h1 := congrArg Prod.fst hf20
      simp only [f, LinearMap.smulRight_apply, LinearMap.fst_apply, Prod.smul_fst, smul_eq_mul,
        Prod.fst_zero] at h1
      omega
    rcases y with ⟨a, b⟩
    simp only at hy1
    subst hy1
    rcases LanskiAlg.zmod2_eq_zero_or_one b with rfl | rfl
    · exact Submodule.zero_mem _
    · exact Submodule.mem_span_singleton_self _
  · rw [rightAnnSubmodule_def]
    refine le_sSup ?_
    change submoduleProd ex47N2 ex47N1 = ⊥
    rw [← le_bot_iff, submoduleProd_le_iff]
    intro f hf
    rw [ex47N2, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rcases Submodule.mem_span_singleton.mp (hf (LinearMap.mem_range_self f (1, 0))) with ⟨c, hc⟩
    have h20 : ((2 : ℤ), (0 : ZMod 2)) = (2 : ℤ) • ((1 : ℤ), (0 : ZMod 2)) := by
      apply Prod.ext <;> simp
    rw [SetLike.mem_coe, Submodule.mem_bot, h20, map_smul, ← hc]
    apply Prod.ext
    · simp
    · change (2 : ℤ) • (c • (1 : ZMod 2)) = 0
      rw [smul_smul, mul_comm, ← smul_smul]
      have h21 : (2 : ℤ) • (1 : ZMod 2) = 0 := by decide
      rw [h21, smul_zero]

private theorem ex47_rightAnn_sup : rightAnnSubmodule (ex47N1 ⊔ ex47N2) = ⊥ := by
  rw [rightAnnSubmodule_def, ← le_bot_iff, sSup_le_iff]
  intro K hK
  have hK1 : submoduleProd ex47N1 K = ⊥ :=
    le_bot_iff.mp ((submoduleProd_mono_left le_sup_left K).trans hK.le)
  have hK2 : submoduleProd ex47N2 K = ⊥ :=
    le_bot_iff.mp ((submoduleProd_mono_left le_sup_right K).trans hK.le)
  have hKle : K ≤ ex47N1 := by
    rw [← ex47_rightAnn_N2, rightAnnSubmodule_def]
    exact le_sSup hK2
  intro y hyK
  rw [Submodule.mem_bot]
  rcases Submodule.mem_span_singleton.mp (hKle hyK) with ⟨c, hc⟩
  rcases y with ⟨a, b⟩
  have ha : a = 0 := by
    have h1 := congrArg Prod.fst hc
    simpa using h1.symm
  subst ha
  rcases LanskiAlg.zmod2_eq_zero_or_one b with rfl | rfl
  · rfl
  · let f : Ex47Mod →ₗ[ℤ] Ex47Mod :=
      (LinearMap.inr ℤ ℤ (ZMod 2)).comp (LinearMap.snd ℤ ℤ (ZMod 2))
    have hf : LinearMap.range f ≤ K := by
      rintro _ ⟨⟨x, z⟩, rfl⟩
      rcases LanskiAlg.zmod2_eq_zero_or_one z with rfl | rfl
      · exact Submodule.zero_mem K
      · exact hyK
    have h01 : ((0 : ℤ), (1 : ZMod 2)) ∈ ex47N1 := Submodule.mem_span_singleton_self _
    have hmem := apply_mem_submoduleProd hf h01
    rw [hK1, Submodule.mem_bot] at hmem
    have h1 := congrArg Prod.snd hmem
    exact ((by decide : (1 : ZMod 2) ≠ 0) h1).elim

/-- Counterexample to the unamended form of Lemma 4.7 (`rannintersection`): on `ℤ × ZMod 2`,
the intersection of right annihilators `Ann^r_M(N₁) ⊓ Ann^r_M(N₂)` does not equal
`Ann^r_M(N₁ ⊔ N₂)`. -/
theorem counterexample_lemma_4_7 :
    ∃ (R : Type) (_ : Ring R) (M : Type) (_ : AddCommGroup M) (_ : Module R M)
      (N : Bool → Submodule R M),
      (⨅ i, rightAnnSubmodule (N i)) ≠ rightAnnSubmodule (⨆ i, N i) := by
  refine ⟨ℤ, inferInstance, Ex47Mod, inferInstance, inferInstance,
    fun b ↦ cond b ex47N1 ex47N2, ?_⟩
  rw [iInf_bool_eq, iSup_bool_eq]
  simp only [cond, ex47_rightAnn_N1, ex47_rightAnn_N2, ex47_rightAnn_sup, top_inf_eq]
  intro hbot
  have hmem : ((0 : ℤ), (1 : ZMod 2)) ∈ ex47N1 := Submodule.mem_span_singleton_self _
  rw [hbot, Submodule.mem_bot] at hmem
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg Prod.snd hmem)

end Papers.arxiv_2109_14043
