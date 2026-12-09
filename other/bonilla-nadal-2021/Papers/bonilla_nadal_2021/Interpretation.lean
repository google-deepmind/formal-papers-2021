/-
Copyright (c) 2026 Pedro Bonilla Nadal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Papers.bonilla_nadal_2021.Basic
public import Papers.bonilla_nadal_2021.SyntacticLCC

/-!
# Master Thesis Ch. 5 (Seely 1984): Interpretations of Martin-Löf Theories in LCCCs

Universal-property LCCC structure on `C(M)`, interpretations `Interp M C`, soundness,
the canonical interpretation, and the universal property of `C(M)`:

* `Theory.CM_LCC`: `C(M)` as a universal-property LCCC (`term_is_CM`, `pb_is_CM`,
  `dprod_is_CM`).
* `Theory.display_pb` and `Theory.idTot_pb`: display pullback squares and identity-type
  pullback squares in `C(M)`.
* `Interp M C`: interpretation of `M` in an LCCC `C`, avoiding the Seely coherence
  issue by stating substitution via the isomorphism-invariant universal property
  `subst_pb` rather than strict equality with chosen pullbacks.
* Soundness (`Interp.sound_congr`, `Interp.term_section`, `Interp.unit_eta_sound`,
  `Interp.id_diag_iso`, `Interp.reflection_sound`, `Interp.lam_sound`).
* `canonical M`: the canonical interpretation `M → C(M)`.
* `prop542`, `prop543`, `prop543_ML`: `Int(M, C) ≅ LCCFun(C(M), C)` and
  `MLHom(M, M') ≅ LCCFun(C(M), C(M'))`.
-/

public section

namespace Papers.bonilla_nadal_2021

universe u u' w₁ w₂ w₃

namespace Theory

variable {M : Theory.{u}}

/-! ## `C(M)` is an LCC in the universal-property sense -/

/-- The global element `λ _^1. x : 1 → a`. -/
def constArr {A : M.Ty} (x : M.Tm A) : M.Tm (M.Arr M.Unit A) := M.lam (fun _ => x)

@[simp] theorem app_constArr {A : M.Ty} (x : M.Tm A) (t : M.Tm M.Unit) :
    M.app (constArr x) t = x := M.beta _ _

theorem term_is_CM : (CM M).IsTerminal M.Unit :=
  fun A => ⟨toUnit A, fun g => toUnit_uniq g⟩

theorem pb_is_CM {A B C : M.Ty} (f : M.Tm (M.Arr A C)) (g : M.Tm (M.Arr B C)) :
    (CM M).IsPullback f g (pbP1 f g) (pbP2 f g) :=
  ⟨pb_comm f g, fun _ u w h =>
    ⟨pbLift f g u w h, ⟨pbLift_p1 f g u w h, pbLift_p2 f g u w h⟩,
      fun m h1 h2 => pbLift_uniq f g u w h m h1 h2⟩⟩

/-- In `C(M)` every pullback square is a pullback of elements: closed terms are
    the global elements `1 → a`. -/
theorem pb_point {X Y Z S : M.Ty} {f : M.Tm (M.Arr X Z)} {g : M.Tm (M.Arr Y Z)}
    {s1 : M.Tm (M.Arr S X)} {s2 : M.Tm (M.Arr S Y)} (hS : (CM M).IsPullback f g s1 s2)
    (x : M.Tm X) (y : M.Tm Y) (hxy : M.app f x = M.app g y) :
    ∃ s : M.Tm S, (M.app s1 s = x ∧ M.app s2 s = y) ∧
      ∀ s' : M.Tm S, M.app s1 s' = x → M.app s2 s' = y → s' = s := by
  obtain ⟨m, ⟨h1, h2⟩, hm⟩ :=
    hS.2 M.Unit (constArr x) (constArr y) (fun_ext (fun t => by simp [hxy]))
  refine ⟨M.app m M.star, ⟨?_, ?_⟩, ?_⟩
  · have := congrArg (fun k => M.app k M.star) h1; simpa using this
  · have := congrArg (fun k => M.app k M.star) h2; simpa using this
  · intro s' e1 e2
    have := hm (constArr s') (fun_ext (fun t => by simp [e1])) (fun_ext (fun t => by simp [e2]))
    have := congrArg (fun k => M.app k M.star) this
    simpa using this

/-- The `Φ`-normal form of the dependent product `Π_f(e)` for `f : x → y`,
    `e : E → x`: the type `Π u^{Φ(f)(y)}. Φ(e)(π u)` depending on `y`. -/
abbrev PiFam {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X)) (y : M.Tm Y) :
    M.Ty :=
  M.Pi (PhiTy f y) (fun u => PhiTy e (M.fst u))

/-- Evaluation of `φ : Π u^{Φ(f)(y)}. Φ(e)(π u)` at the point `⟨x, r⟩ : Φ(f)(y)`. -/
def evAt {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X)) (y : M.Tm Y)
    (φ : M.Tm (PiFam f e y)) (x : M.Tm X) (hx : y = M.app f x) : M.Tm E :=
  M.fst (M.app φ (M.pair (B := fun x' => M.Id y (M.app f x')) x (ofEq hx)))

theorem e_evAt {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X)) (y : M.Tm Y)
    (φ : M.Tm (PiFam f e y)) (x : M.Tm X) (hx : y = M.app f x) :
    M.app e (evAt f e y φ x hx) = x := by
  have := M.reflect (M.snd (M.app φ (M.pair (B := fun x' => M.Id y (M.app f x')) x (ofEq hx))))
  exact this.symm.trans (fst_pair' _ _)

theorem evAt_congr {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    {y y' : M.Tm Y} (hy : y = y') {φ : M.Tm (PiFam f e y)} {φ' : M.Tm (PiFam f e y')}
    (hφ : HEq φ φ') {x x' : M.Tm X} (hxx : x = x') (h : y = M.app f x) (h' : y' = M.app f x') :
    evAt f e y φ x h = evAt f e y' φ' x' h' := by
  subst hy; subst hxx; cases hφ; rfl

theorem evAt_eq {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X)) (y : M.Tm Y)
    (φ : M.Tm (PiFam f e y)) (u : M.Tm (PhiTy f y)) (x : M.Tm X) (hu : M.fst u = x)
    (hx : y = M.app f x) : evAt f e y φ x hx = M.fst (M.app φ u) :=
  congrArg (fun v => M.fst (M.app φ v)) (sig_id_ext (by simp [hu]))

theorem evAt_lam {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X)) (y : M.Tm Y)
    (L : (u : M.Tm (PhiTy f y)) → M.Tm (PhiTy e (M.fst u))) (x : M.Tm X)
    (hx : y = M.app f x) :
    evAt f e y (M.lam L) x hx =
      M.fst (L (M.pair (B := fun x' => M.Id y (M.app f x')) x (ofEq hx))) := by
  unfold evAt; rw [app_lam]

theorem devEq {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (w : M.Tm (PbTy f (sigFst (PiFam f e)))) :
    M.fst (M.fst (M.snd w)) = M.app f (M.fst w) := by
  have := M.reflect (M.snd (M.snd w))
  simp only [app_sigFst] at this
  exact this.symm

/-- The counit `ev : f^*(Π_f e) → E` of the chosen dependent product in `C(M)`. -/
def dev {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X)) :
    M.Tm (M.Arr (PbTy f (sigFst (PiFam f e))) E) :=
  M.lam (fun w => evAt f e (M.fst (M.fst (M.snd w))) (M.snd (M.fst (M.snd w))) (M.fst w)
    (devEq f e w))

theorem app_dev {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (w : M.Tm (PbTy f (sigFst (PiFam f e)))) :
    M.app (dev f e) w =
      evAt f e (M.fst (M.fst (M.snd w))) (M.snd (M.fst (M.snd w))) (M.fst w) (devEq f e w) :=
  M.beta _ _

/-- The transpose `k : R → Π_f e` of `h : S → E`, given a choice `sel` of the
    elements of the pullback `S`. -/
def transposeArr {X Y E R S : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (r : M.Tm (M.Arr R Y)) (h : M.Tm (M.Arr S E))
    (sel : (x : M.Tm X) → (r0 : M.Tm R) → M.app f x = M.app r r0 → M.Tm S)
    (hsel : ∀ x r0 hx, M.app e (M.app h (sel x r0 hx)) = x) :
    M.Tm (M.Arr R (M.Sigma Y (PiFam f e))) :=
  M.lam (fun r0 => M.pair (B := PiFam f e) (M.app r r0)
    (M.lam (fun u => M.pair (B := fun z => M.Id (M.fst u) (M.app e z))
      (M.app h (sel (M.fst u) r0 (M.reflect (M.snd u)).symm))
      (ofEq (hsel _ _ _).symm))))

theorem app_transposeArr {X Y E R S : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (r : M.Tm (M.Arr R Y)) (h : M.Tm (M.Arr S E))
    (sel : (x : M.Tm X) → (r0 : M.Tm R) → M.app f x = M.app r r0 → M.Tm S)
    (hsel : ∀ x r0 hx, M.app e (M.app h (sel x r0 hx)) = x) (r0 : M.Tm R) :
    M.app (transposeArr f e r h sel hsel) r0 = M.pair (B := PiFam f e) (M.app r r0)
      (M.lam (fun u => M.pair (B := fun z => M.Id (M.fst u) (M.app e z))
        (M.app h (sel (M.fst u) r0 (M.reflect (M.snd u)).symm))
        (ofEq (hsel _ _ _).symm))) :=
  M.beta _ _

/-- The universal property of the chosen `Π_f(e)` in `C(M)`, against every
    pullback square (not only the chosen ones). -/
theorem dprod_is_CM {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X)) :
    (CM M).IsDepProd f e (sigFst (PiFam f e)) (pbP1 f (sigFst (PiFam f e)))
      (pbP2 f (sigFst (PiFam f e))) (dev f e) := by
  refine ⟨pb_is_CM f _, fun_ext (fun w => by
    rw [CM_comp, app_comp, app_dev, e_evAt, app_pbP1]), ?_⟩
  intro R r S s1 s2 hS h hh
  have hhp : ∀ s, M.app e (M.app h s) = M.app s1 s := fun s => by
    have := congrArg (fun k => M.app k s) hh; simpa using this
  have hSp : ∀ s, M.app f (M.app s1 s) = M.app r (M.app s2 s) := app_eq_of_comp_eq hS.1
  -- choose the elements of the pullback `S`
  let sel : (x : M.Tm X) → (r0 : M.Tm R) → M.app f x = M.app r r0 → M.Tm S :=
    fun x r0 hx => Classical.choose (pb_point hS x r0 hx)
  have sel_spec : ∀ x r0 hx, M.app s1 (sel x r0 hx) = x ∧ M.app s2 (sel x r0 hx) = r0 :=
    fun x r0 hx => (Classical.choose_spec (pb_point hS x r0 hx)).1
  have sel_uniq : ∀ x r0 hx (s : M.Tm S), M.app s1 s = x → M.app s2 s = r0 →
      s = sel x r0 hx :=
    fun x r0 hx => (Classical.choose_spec (pb_point hS x r0 hx)).2
  have hsel : ∀ x r0 hx, M.app e (M.app h (sel x r0 hx)) = x :=
    fun x r0 hx => by rw [hhp, (sel_spec x r0 hx).1]
  refine ⟨transposeArr f e r h sel hsel, ⟨?_, ?_⟩, ?_⟩
  · -- `π ∘ k = r`
    exact fun_ext (fun r0 => by rw [CM_comp, app_comp, app_transposeArr, app_sigFst, fst_pair'])
  · -- `ev ∘ f^*(k) = h`
    intro m h1 h2
    apply fun_ext
    intro s
    have e1 : M.fst (M.app m s) = M.app s1 s := by
      have := congrArg (fun k => M.app k s) h1; simpa using this
    have e2 : M.fst (M.snd (M.app m s)) = M.app (transposeArr f e r h sel hsel) (M.app s2 s) := by
      have := congrArg (fun k => M.app k s) h2; simpa using this
    rw [app_transposeArr] at e2
    rw [CM_comp, app_comp, app_dev]
    rw [evAt_congr f e (y := M.fst (M.fst (M.snd (M.app m s))))
      (φ := M.snd (M.fst (M.snd (M.app m s)))) (x := M.fst (M.app m s))
      (y' := M.app r (M.app s2 s))
      (by rw [e2, fst_pair'])
      ((snd_heq_of_eq e2).trans (M.snd_pair _ _)) e1 _ (hSp s).symm]
    rw [evAt_lam, fst_pair']
    exact congrArg (M.app h) (sel_uniq _ _ (by rw [fst_pair']; exact hSp s) s
      (by rw [fst_pair']) rfl).symm
  · -- uniqueness of `k`
    intro k' hk1 hk2
    apply fun_ext
    intro r0
    have hp1 : M.fst (M.app k' r0) = M.app r r0 := by
      have := congrArg (fun k => M.app k r0) hk1; simpa using this
    generalize hp : M.app k' r0 = p at hp1
    obtain ⟨y', φ', rfl⟩ : ∃ y' φ', p = M.pair (B := PiFam f e) y' φ' :=
      ⟨_, _, (M.sigma_eta p).symm⟩
    rw [fst_pair'] at hp1
    subst hp1
    rw [app_transposeArr]
    refine pair_congr rfl (heq_of_eq (fun_ext (fun u => ?_)))
    rw [app_lam]
    apply sig_id_ext
    rw [fst_pair']
    have hu : M.app f (M.fst u) = M.app r r0 := (M.reflect (M.snd u)).symm
    have hcomm : comp f s1 = comp (sigFst (PiFam f e)) (comp k' s2) := by
      have hS1 : comp f s1 = comp r s2 := hS.1
      rw [hS1]
      show comp r s2 = comp (sigFst (PiFam f e)) (comp k' s2)
      rw [← hk1]; exact ((CM M).assoc _ _ _).symm
    have key := hk2 (pbLift f (sigFst (PiFam f e)) s1 (comp k' s2) hcomm)
      (pbLift_p1 _ _ _ _ _) (pbLift_p2 _ _ _ _ _)
    have := congrArg (fun k => M.app k (sel (M.fst u) r0 hu)) key
    simp only [app_comp] at this
    rw [app_pbLift, app_dev] at this
    have hb : M.fst (M.snd (M.pair (B := fun x => M.Sigma (M.Sigma Y (PiFam f e))
        (fun y => M.Id (M.app f x) (M.app (sigFst (PiFam f e)) y)))
        (M.app s1 (sel (M.fst u) r0 hu))
        (M.pair (M.app (comp k' s2) (sel (M.fst u) r0 hu))
          (ofEq (app_eq_of_comp_eq hcomm (sel (M.fst u) r0 hu)))))) =
        M.pair (B := PiFam f e) (M.app r r0) φ' := by
      rw [fst_snd_pair_id, fst_pair', app_comp, (sel_spec _ _ hu).2, hp]
    rw [evAt_congr f e (y' := M.app r r0) (φ' := φ') (x' := M.fst u)
      (x := M.fst (M.pair (B := fun x => M.Sigma (M.Sigma Y (PiFam f e))
        (fun y => M.Id (M.app f x) (M.app (sigFst (PiFam f e)) y)))
        (M.app s1 (sel (M.fst u) r0 hu))
        (M.pair (M.app (comp k' s2) (sel (M.fst u) r0 hu))
          (ofEq (app_eq_of_comp_eq hcomm (sel (M.fst u) r0 hu))))))
      (by rw [hb, fst_pair']) ((snd_heq_of_eq hb).trans (M.snd_pair _ _))
      (by rw [fst_pair', (sel_spec _ _ hu).1]) _ hu.symm] at this
    rw [evAt_eq f e _ φ' u (M.fst u) rfl] at this
    exact this

variable (M)

/-- `C(M)` as an LCC: terminal object `1` (Prop. 5.3.1), pullbacks
    `Σ x. Σ y. I(f x, g y)` (Prop. 5.3.2), and dependent products
    `Π_f(e) := Σ y^b. Π u^{Φ(f)(y)}. Φ(e)(π u)` (Thm. 5.3.3). -/
@[expose, reducible] def CM_LCC : LCC.{u} where
  cat := CM M
  str :=
    { term := M.Unit
      term_is := term_is_CM
      pb := fun f g => PbTy f g
      pb1 := fun f g => pbP1 f g
      pb2 := fun f g => pbP2 f g
      pb_is := fun f g => pb_is_CM f g
      dprod := fun f e => M.Sigma _ (PiFam f e)
      dprodHom := fun f e => sigFst (PiFam f e)
      dpb := fun f e => PbTy f (sigFst (PiFam f e))
      dpb1 := fun f e => pbP1 f (sigFst (PiFam f e))
      dpb2 := fun f e => pbP2 f (sigFst (PiFam f e))
      dev := fun f e => dev f e
      dprod_is := fun f e => dprod_is_CM f e }

variable {M}

/-! ## Display squares and the square of the identity type in `C(M)` -/

/-- `⟨x, b⟩ ↦ ⟨t(x), b⟩ : Σ x^{a'}. b(t(x)) → Σ y^a. b(y)`, the top side of the
    square of the substitution `b(t(x))`. -/
def substMap {A A' : M.Ty} (t : M.Tm (M.Arr A' A)) (B : M.Tm A → M.Ty) :
    M.Tm (M.Arr (M.Sigma A' (fun x => B (M.app t x))) (M.Sigma A B)) :=
  M.lam (fun w => M.pair (B := B) (M.app t (M.fst w)) (M.snd w))

@[simp] theorem app_substMap {A A' : M.Ty} (t : M.Tm (M.Arr A' A)) (B : M.Tm A → M.Ty)
    (w : M.Tm (M.Sigma A' (fun x => B (M.app t x)))) :
    M.app (substMap t B) w = M.pair (B := B) (M.app t (M.fst w)) (M.snd w) := M.beta _ _

/-- The substitution square of `b(t(x))` is a pullback in `C(M)`. -/
theorem display_pb {A A' : M.Ty} (t : M.Tm (M.Arr A' A)) (B : M.Tm A → M.Ty) :
    (CM M).IsPullback t (sigFst B) (sigFst (fun x => B (M.app t x))) (substMap t B) := by
  refine ⟨fun_ext (fun w => by simp), ?_⟩
  intro Q q1 q2 hq
  have hq' : ∀ q, M.fst (M.app q2 q) = M.app t (M.app q1 q) := fun q => by
    have := congrArg (fun k => M.app k q) hq
    simp at this
    exact this.symm
  refine ⟨M.lam (fun q => M.pair (B := fun x => B (M.app t x)) (M.app q1 q)
      (tr (fun y => M.Tm (B y)) (hq' q) (M.snd (M.app q2 q)))), ⟨?_, ?_⟩, ?_⟩
  · exact fun_ext (fun q => by simp)
  · exact fun_ext (fun q => by
      simp only [app_comp, app_lam, app_substMap]
      apply sigma_ext
      · simp [hq']
      · exact (M.snd_pair _ _).trans ((M.snd_pair _ _).trans (tr_heq _ _ _)))
  · intro m' h1 h2
    apply fun_ext
    intro q
    have e1 : M.fst (M.app m' q) = M.app q1 q := by
      have := congrArg (fun k => M.app k q) h1; simpa using this
    have e2 : M.pair (B := B) (M.app t (M.fst (M.app m' q))) (M.snd (M.app m' q)) =
        M.app q2 q := by
      have := congrArg (fun k => M.app k q) h2; simpa using this
    rw [app_lam]
    apply sigma_ext
    · rw [e1, fst_pair']
    · refine HEq.trans ?_ (M.snd_pair _ _).symm
      refine HEq.trans ?_ (tr_heq _ _ _).symm
      exact (M.snd_pair _ _).symm.trans (snd_heq_of_eq e2)

/-- `Σ x^a. Σ y^a. I(x, y)`, the total object of the identity type (Def. 5.4.3). -/
abbrev IdTot (A : M.Ty) : M.Ty := M.Sigma A (fun x => M.Sigma A (fun y => M.Id x y))

def idP1 (A : M.Ty) : M.Tm (M.Arr (IdTot A) A) := M.lam (fun w => M.fst w)
def idP2 (A : M.Ty) : M.Tm (M.Arr (IdTot A) A) := M.lam (fun w => M.fst (M.snd w))

@[simp] theorem app_idP1 (A : M.Ty) (w : M.Tm (IdTot A)) : M.app (idP1 A) w = M.fst w :=
  M.beta _ _
@[simp] theorem app_idP2 (A : M.Ty) (w : M.Tm (IdTot A)) :
    M.app (idP2 A) w = M.fst (M.snd w) := M.beta _ _

/-- The square `1_a ∘ p1 = 1_a ∘ p2` on `Σ x. Σ y. I(x, y)` is a pullback (the
    kernel pair of `1_a`): this is the categorical content of `I(x, y) = δ_a`. -/
theorem idTot_pb (A : M.Ty) : (CM M).IsPullback (idArr A) (idArr A) (idP1 A) (idP2 A) := by
  refine ⟨fun_ext (fun w => by simpa using M.reflect (M.snd (M.snd w))), ?_⟩
  intro Q q1 q2 hq
  have hq' : ∀ q, M.app q1 q = M.app q2 q := fun q => by
    have := congrArg (fun k => M.app k q) hq; simpa using this
  refine ⟨M.lam (fun q => M.pair (B := fun x => M.Sigma A (fun y => M.Id x y)) (M.app q1 q)
      (M.pair (M.app q2 q) (ofEq (hq' q)))), ⟨fun_ext (fun q => by simp),
      fun_ext (fun q => by simp [fst_snd_pair_id (F := fun x => x) (G := fun y => y)])⟩, ?_⟩
  intro m' h1 h2
  apply fun_ext
  intro q
  have e1 : M.fst (M.app m' q) = M.app q1 q := by
    have := congrArg (fun k => M.app k q) h1; simpa using this
  have e2 : M.fst (M.snd (M.app m' q)) = M.app q2 q := by
    have := congrArg (fun k => M.app k q) h2; simpa using this
  rw [app_lam]
  apply sigma_ext
  · rw [e1, fst_pair']
  · refine HEq.trans ?_ (M.snd_pair _ _).symm
    exact sig_id_heq (r := fun y => y) e1 (by rw [e2, fst_pair'])

theorem jArr_substMap {X Y Z : M.Ty} (f : M.Tm (M.Arr X Z)) (g : M.Tm (M.Arr Y Z)) :
    comp (jArr g) (substMap f (PhiTy g)) = pbP2 f g :=
  fun_ext (fun w => by simp)

end Theory

open Theory

/-! ## Def. 5.4.1-5.4.2: interpretations of a Martin-Löf theory in an LCC -/

/-- Def. 5.4.1-5.4.2: an interpretation `⟦·⟧ : M → C` of the theory `M` in the
    LCC `C`.

    * a closed type `b` gives an object `obj b`; a closed term `t : a → b` gives
      an arrow `arr t` (Def. 5.4.3: "a closed term is equivalent to a function
      term"); `arr_id`, `arr_comp` are the clauses for variables, `λ` and
      application of closed terms;
    * a type `b(x^a)` gives the object `fam a b := (⟦Σ x^a. b(x)⟧, ⟦π⟧)` of
      `C/ā` (Def. 5.4.1, second bullet).  It is a definition, not a datum: the
      clauses `Σ x^a. b(x) = Σ_α β` and `π = β` of Def. 5.4.2 force it;
    * a term `t(x^a) : b(x^a)` gives the section `tm t` of `fam a b`
      (Def. 5.4.1, third bullet; see `term_section`);
    * `unit_terminal`: `1̄ = ⊤`;
    * `subst_pb`: `⟦b(t)⟧ = t̄^* ⟦b⟧`, as a universal property: the square of
      the substitution is *a* pullback (see the coherence note at the top);
    * `id_diag`: `⟦I(x₁, x₂)⟧ = δ_a`: the square `1 ∘ p1 = 1 ∘ p2` on
      `⟦Σ x. Σ y. I(x, y)⟧` is a pullback, i.e. that object is the kernel pair
      of `1_ā`, which is `ā` with the diagonal (see `id_diag_iso`);
    * `pi_dprod`: `⟦Π x^a. b(x)⟧ = Π_α β`, stated on the `Φ`-normal form
      `Π u^{Φ(f)(y)}. Φ(e)(π u)` (every type is isomorphic to a type `Φ(e)` by
      Lemma 5.3.2, and every arrow `f` to a projection by Lemma 5.3.1). -/
structure Interp (M : Theory.{u}) (C : LCC.{u'}) where
  obj : M.Ty → C.cat.Obj
  arr : {A B : M.Ty} → M.Tm (M.Arr A B) → C.cat.Hom (obj A) (obj B)
  arr_id : ∀ A : M.Ty, arr (idArr A) = C.cat.id (obj A)
  arr_comp : ∀ {A B D : M.Ty} (g : M.Tm (M.Arr B D)) (f : M.Tm (M.Arr A B)),
    arr (comp g f) = C.cat.comp (arr g) (arr f)
  unit_terminal : C.cat.IsTerminal (obj M.Unit)
  subst_pb : ∀ {A A' : M.Ty} (t : M.Tm (M.Arr A' A)) (B : M.Tm A → M.Ty),
    C.cat.IsPullback (arr t) (arr (sigFst B)) (arr (sigFst (fun x => B (M.app t x))))
      (arr (substMap t B))
  id_diag : ∀ A : M.Ty,
    C.cat.IsPullback (C.cat.id (obj A)) (C.cat.id (obj A)) (arr (idP1 A)) (arr (idP2 A))
  pi_dprod : ∀ {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X)),
    C.cat.IsDepProd (arr f) (arr e) (arr (sigFst (PiFam f e)))
      (arr (pbP1 f (sigFst (PiFam f e)))) (arr (pbP2 f (sigFst (PiFam f e)))) (arr (dev f e))

/-- Def. 5.4.4: `Int(M, C)` is the type `Interp M C`. -/
abbrev Int (M : Theory.{u}) (C : LCC.{u'}) : Type (max u u') := Interp M C

namespace Interp

variable {M : Theory.{u}} {C : LCC.{u'}} (I : Interp M C)

/-- A type `b(x^a)` is interpreted as `β : b̄ → ā` with `b̄ = ⟦Σ x^a. b(x)⟧`
    and `β = ⟦π⟧`. -/
abbrev fam (A : M.Ty) (B : M.Tm A → M.Ty) : SliceObj C.cat (I.obj A) :=
  ⟨I.obj (M.Sigma A B), I.arr (sigFst B)⟩

/-- A term `t(x^a) : b(x^a)` is interpreted as `⟦λ x. ⟨x, t(x)⟩⟧ : ā → b̄`. -/
def tm {A : M.Ty} {B : M.Tm A → M.Ty} (t : (x : M.Tm A) → M.Tm (B x)) :
    C.cat.Hom (I.obj A) (I.fam A B).dom :=
  I.arr (M.lam (fun x => M.pair (B := B) x (t x)))

/-! ### Prop. 5.4.1: soundness -/

/-- Equality rules between closed terms are preserved.  (Honest remark: in this
    HOAS encoding judgmental equality *is* Lean equality, so this part of
    soundness is immediate; the categorical content of soundness is in the
    following theorems.) -/
theorem sound_congr {A B : M.Ty} {t t' : M.Tm (M.Arr A B)} (h : t = t') :
    I.arr t = I.arr t' := congrArg _ h

/-- Def. 5.4.1, third bullet: a term `t(x^a) : b(x^a)` is interpreted as a
    section `t̄` of `β : b̄ → ā`, i.e. `β ∘ t̄ = 1_ā`. -/
theorem term_section {A : M.Ty} {B : M.Tm A → M.Ty} (t : (x : M.Tm A) → M.Tm (B x)) :
    C.cat.comp (I.fam A B).hom (I.tm t) = C.cat.id (I.obj A) := by
  show C.cat.comp (I.arr (sigFst B)) (I.arr (M.lam (fun x => M.pair (B := B) x (t x)))) = _
  rw [← I.arr_comp, ← I.arr_id]
  exact congrArg I.arr (fun_ext (fun x => by simp))

/-- Equality rule 1 (`t : 1` implies `t = ∗`): any two arrows into `1̄` agree. -/
theorem unit_eta_sound {X : C.cat.Obj} (g g' : C.cat.Hom X (I.obj M.Unit)) : g = g' := by
  obtain ⟨f, hf⟩ := I.unit_terminal X
  rw [hf g, hf g']

/-- Type formation rule 2: `⟦I(x, y)⟧ = δ_a`.  The two projections of
    `⟦Σ x. Σ y. I(x, y)⟧` coincide, and the first one is an isomorphism onto
    `ā` whose inverse is the diagonal `δ`. -/
theorem id_diag_iso (A : M.Ty) :
    I.arr (idP1 A) = I.arr (idP2 A) ∧
      ∃ δ : C.cat.Hom (I.obj A) (I.obj (IdTot A)),
        C.cat.comp (I.arr (idP1 A)) δ = C.cat.id (I.obj A) ∧
        C.cat.comp (I.arr (idP2 A)) δ = C.cat.id (I.obj A) ∧
        C.cat.comp δ (I.arr (idP1 A)) = C.cat.id (I.obj (IdTot A)) := by
  obtain ⟨hc, hu⟩ := I.id_diag A
  have h12 : I.arr (idP1 A) = I.arr (idP2 A) := by
    rw [C.cat.id_comp, C.cat.id_comp] at hc; exact hc
  obtain ⟨δ, ⟨h1, h2⟩, -⟩ := hu (I.obj A) (C.cat.id _) (C.cat.id _) rfl
  refine ⟨h12, δ, h1, h2, ?_⟩
  obtain ⟨c, -, hc'⟩ := hu (I.obj (IdTot A)) (I.arr (idP1 A)) (I.arr (idP2 A))
    (by rw [C.cat.id_comp, C.cat.id_comp, h12])
  rw [hc' (C.cat.comp δ (I.arr (idP1 A))) (by rw [C.cat.assoc, h1, C.cat.id_comp])
      (by rw [C.cat.assoc, h2, C.cat.id_comp, h12]),
    hc' (C.cat.id _) (C.cat.comp_id _) (C.cat.comp_id _)]

/-- The map `⟨z, p⟩ ↦ ⟨f z, ⟨g z, p⟩⟩ : Σ z^c. I(f z, g z) → Σ x. Σ y. I(x, y)`. -/
def idClassify {Cc A : M.Ty} (f g : M.Tm (M.Arr Cc A)) :
    M.Tm (M.Arr (M.Sigma Cc (fun z => M.Id (M.app f z) (M.app g z))) (IdTot A)) :=
  M.lam (fun w => M.pair (B := fun x => M.Sigma A (fun y => M.Id x y)) (M.app f (M.fst w))
    (M.pair (M.app g (M.fst w)) (M.snd w)))

/-- Equality rule 6 (reflection: `t(z) : I(f(z), g(z))` implies `f = g`) is
    valid: if the interpreted type `I(f(z), g(z))` over `c̄` has a section,
    then `f̄ = ḡ` in `C`. -/
theorem reflection_sound {Cc A : M.Ty} (f g : M.Tm (M.Arr Cc A))
    (s : C.cat.Hom (I.obj Cc) (I.obj (M.Sigma Cc (fun z => M.Id (M.app f z) (M.app g z)))))
    (hs : C.cat.comp (I.arr (sigFst (fun z => M.Id (M.app f z) (M.app g z)))) s =
      C.cat.id (I.obj Cc)) :
    I.arr f = I.arr g := by
  have hf : comp (idP1 A) (idClassify f g) =
      comp f (sigFst (fun z => M.Id (M.app f z) (M.app g z))) :=
    fun_ext (fun w => by simp [idClassify])
  have hg : comp (idP2 A) (idClassify f g) =
      comp g (sigFst (fun z => M.Id (M.app f z) (M.app g z))) :=
    fun_ext (fun w => by simp [idClassify, fst_snd_pair_id (F := fun x => x) (G := fun y => y)])
  have h12 := (I.id_diag_iso A).1
  calc I.arr f = C.cat.comp (I.arr f) (C.cat.comp (I.arr (sigFst _)) s) := by
          rw [hs, C.cat.comp_id]
    _ = C.cat.comp (I.arr (comp (idP1 A) (idClassify f g))) s := by
          rw [hf, I.arr_comp, C.cat.assoc]
    _ = C.cat.comp (I.arr (comp (idP2 A) (idClassify f g))) s := by
          rw [I.arr_comp, I.arr_comp, h12]
    _ = I.arr g := by rw [hg, I.arr_comp, ← C.cat.assoc, hs, C.cat.comp_id]

/-- The term `λ y. ⟨y, λ u. t(y, u)⟩ : y → Σ y. Π u^{Φ(f)(y)}. Φ(e)(π u)`. -/
def lamArr {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (t : (y : M.Tm Y) → (u : M.Tm (PhiTy f y)) → M.Tm (PhiTy e (M.fst u))) :
    M.Tm (M.Arr Y (M.Sigma Y (PiFam f e))) :=
  M.lam (fun y => M.pair (B := PiFam f e) y (M.lam (t y)))

/-- The body `x ↦ π(t(f x, ⟨x, r(f x)⟩)) : x → E` of that `λ`-term, as an arrow over `x`. -/
def bodyArr {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (t : (y : M.Tm Y) → (u : M.Tm (PhiTy f y)) → M.Tm (PhiTy e (M.fst u))) :
    M.Tm (M.Arr X E) :=
  M.lam (fun x => M.fst (t (M.app f x)
    (M.pair (B := fun x' => M.Id (M.app f x) (M.app f x')) x (M.refl (M.app f x)))))

theorem body_over {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (t : (y : M.Tm Y) → (u : M.Tm (PhiTy f y)) → M.Tm (PhiTy e (M.fst u))) :
    comp e (bodyArr f e t) = idArr X :=
  fun_ext (fun x => by
    have := M.reflect (M.snd (t (M.app f x)
      (M.pair (B := fun x' => M.Id (M.app f x) (M.app f x')) x (M.refl (M.app f x)))))
    rw [app_comp, app_idArr, bodyArr, app_lam]
    exact this.symm.trans (fst_pair' _ _))

theorem lam_over {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (t : (y : M.Tm Y) → (u : M.Tm (PhiTy f y)) → M.Tm (PhiTy e (M.fst u))) :
    comp (sigFst (PiFam f e)) (lamArr f e t) = idArr Y :=
  fun_ext (fun y => by simp [lamArr])

theorem dev_lam {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (t : (y : M.Tm Y) → (u : M.Tm (PhiTy f y)) → M.Tm (PhiTy e (M.fst u)))
    (h : comp f (idArr X) = comp (sigFst (PiFam f e)) (comp (lamArr f e t) f)) :
    comp (dev f e) (pbLift f (sigFst (PiFam f e)) (idArr X) (comp (lamArr f e t) f) h) =
      bodyArr f e t :=
  fun_ext (fun x => by
    rw [app_comp, app_pbLift, app_dev]
    have hb : M.fst (M.snd (M.pair (B := fun x => M.Sigma (M.Sigma Y (PiFam f e))
        (fun y => M.Id (M.app f x) (M.app (sigFst (PiFam f e)) y)))
        (M.app (idArr X) x) (M.pair (M.app (comp (lamArr f e t) f) x)
          (ofEq (app_eq_of_comp_eq h x))))) =
        M.pair (B := PiFam f e) (M.app f x) (M.lam (t (M.app f x))) := by
      rw [fst_snd_pair_id, fst_pair', app_comp, lamArr, app_lam]
    rw [evAt_congr f e (y' := M.app f x) (φ' := M.lam (t (M.app f x))) (x' := x)
      (by rw [hb, fst_pair']) ((snd_heq_of_eq hb).trans (M.snd_pair _ _)) (by simp) _ rfl,
      evAt_lam, bodyArr, app_lam]
    exact congrArg (fun v => M.fst (t (M.app f x) v)) (sig_id_ext (by simp)))

/-- Term formation rule 2 is sound: `⟦λ u. t(y, u)⟧` is the `Π`-transpose of the
    interpreted body.  It satisfies the defining equation `ev ∘ f^*(k) = h`, and
    it is the unique arrow over `ȳ` that does. -/
theorem lam_sound {X Y E : M.Ty} (f : M.Tm (M.Arr X Y)) (e : M.Tm (M.Arr E X))
    (t : (y : M.Tm Y) → (u : M.Tm (PhiTy f y)) → M.Tm (PhiTy e (M.fst u))) :
    C.cat.comp (I.arr e) (I.arr (bodyArr f e t)) = C.cat.id (I.obj X) ∧
    C.cat.comp (I.arr (sigFst (PiFam f e))) (I.arr (lamArr f e t)) = C.cat.id (I.obj Y) ∧
    (∀ m : C.cat.Hom (I.obj X) (I.obj (PbTy f (sigFst (PiFam f e)))),
      C.cat.comp (I.arr (pbP1 f (sigFst (PiFam f e)))) m = C.cat.id (I.obj X) →
      C.cat.comp (I.arr (pbP2 f (sigFst (PiFam f e)))) m =
        C.cat.comp (I.arr (lamArr f e t)) (I.arr f) →
      C.cat.comp (I.arr (dev f e)) m = I.arr (bodyArr f e t)) ∧
    (∀ k' : C.cat.Hom (I.obj Y) (I.obj (M.Sigma Y (PiFam f e))),
      C.cat.comp (I.arr (sigFst (PiFam f e))) k' = C.cat.id (I.obj Y) →
      (∀ m : C.cat.Hom (I.obj X) (I.obj (PbTy f (sigFst (PiFam f e)))),
        C.cat.comp (I.arr (pbP1 f (sigFst (PiFam f e)))) m = C.cat.id (I.obj X) →
        C.cat.comp (I.arr (pbP2 f (sigFst (PiFam f e)))) m = C.cat.comp k' (I.arr f) →
        C.cat.comp (I.arr (dev f e)) m = I.arr (bodyArr f e t)) →
      k' = I.arr (lamArr f e t)) := by
  have ha : C.cat.comp (I.arr e) (I.arr (bodyArr f e t)) = C.cat.id (I.obj X) := by
    rw [← I.arr_comp, body_over, I.arr_id]
  have hb : C.cat.comp (I.arr (sigFst (PiFam f e))) (I.arr (lamArr f e t)) =
      C.cat.id (I.obj Y) := by
    rw [← I.arr_comp, lam_over, I.arr_id]
  have hm0 : comp f (idArr X) = comp (sigFst (PiFam f e)) (comp (lamArr f e t) f) := by
    rw [comp_assoc, lam_over]
    exact ((CM M).comp_id f).trans ((CM M).id_comp f).symm
  have hc : ∀ m : C.cat.Hom (I.obj X) (I.obj (PbTy f (sigFst (PiFam f e)))),
      C.cat.comp (I.arr (pbP1 f (sigFst (PiFam f e)))) m = C.cat.id (I.obj X) →
      C.cat.comp (I.arr (pbP2 f (sigFst (PiFam f e)))) m =
        C.cat.comp (I.arr (lamArr f e t)) (I.arr f) →
      C.cat.comp (I.arr (dev f e)) m = I.arr (bodyArr f e t) := by
    intro m h1 h2
    obtain ⟨c, -, huniq⟩ := (I.pi_dprod f e).1.2 (I.obj X) (C.cat.id _)
      (C.cat.comp (I.arr (lamArr f e t)) (I.arr f))
      (by rw [C.cat.comp_id, C.cat.assoc, hb, C.cat.id_comp])
    have e1 := huniq m h1 h2
    have e2 := huniq (I.arr (pbLift f (sigFst (PiFam f e)) (idArr X) (comp (lamArr f e t) f) hm0))
      (by rw [← I.arr_comp, pbLift_p1, I.arr_id])
      (by rw [← I.arr_comp, pbLift_p2, I.arr_comp])
    rw [e1, ← e2, ← I.arr_comp, dev_lam]
  refine ⟨ha, hb, hc, ?_⟩
  intro k' hk1 hk2
  obtain ⟨k, -, hku⟩ := (I.pi_dprod f e).2.2 (I.obj Y) (C.cat.id _) (I.obj X) (C.cat.id _)
    (I.arr f) (Cat.isPullback_id (I.arr f)) (I.arr (bodyArr f e t)) ha
  rw [hku k' hk1 hk2, hku _ hb hc]

end Interp

/-! ## Def. 5.4.3: the canonical interpretation `˜· : M → C(M)` -/

/-- Def. 5.4.3: closed types and closed terms are interpreted as themselves; a
    type `b(x^a)` as the projection `π : Σ x^a. b(x) → a`; `I(x, y)` as
    `Σ x^a. Σ y^a. I(x, y) → a × a`. -/
@[expose] def canonical (M : Theory.{u}) : Interp M (CM_LCC M) where
  obj A := A
  arr t := t
  arr_id _ := rfl
  arr_comp _ _ := rfl
  unit_terminal := term_is_CM
  subst_pb t B := display_pb t B
  id_diag A := idTot_pb A
  pi_dprod f e := dprod_is_CM f e

/-! ## Prop. 5.4.2 and Prop. 5.4.3 -/

namespace Interp

variable {M : Theory.{u}} {C : LCC.{u'}}

/-- The chosen pullbacks `Σ x. Σ y. I(f x, g y)` are sent to pullbacks: the
    square of the substitution `Φ(g)(f(x))`, composed with the isomorphism `j`
    of Lemma 5.3.1. -/
theorem pres_chosen_pb (I : Interp M C) {X Y Z : M.Ty} (f : M.Tm (M.Arr X Z))
    (g : M.Tm (M.Arr Y Z)) :
    C.cat.IsPullback (I.arr f) (I.arr g) (I.arr (pbP1 f g)) (I.arr (pbP2 f g)) := by
  have H := Cat.IsPullback.comp_iso (I.arr (jArr g)) (I.arr (iArr g))
    (by rw [← I.arr_comp, jArr_iArr, I.arr_id]) (by rw [← I.arr_comp, iArr_jArr, I.arr_id])
    (by rw [← I.arr_comp, jArr_over]) (I.subst_pb f (PhiTy g))
  rw [← I.arr_comp, jArr_substMap] at H
  exact H

/-- Remark 5.4.4: an interpretation induces an LCC functor `F : C(M) → C`. -/
@[expose] def toLCCFun (I : Interp M C) : LCCFun (CM_LCC M) C where
  obj := I.obj
  map := I.arr
  map_id := I.arr_id
  map_comp := I.arr_comp
  pres_term := I.unit_terminal
  pres_pb f g := I.pres_chosen_pb f g
  pres_dprod f e := I.pi_dprod f e

/-- `F ∘ ˜·`: the interpretation obtained by composing the canonical
    interpretation with an LCC functor `F : C(M) → C`. -/
@[expose] def ofLCCFun (F : LCCFun (CM_LCC M) C) : Interp M C where
  obj A := F.obj ((canonical M).obj A)
  arr t := F.map ((canonical M).arr t)
  arr_id A := F.map_id A
  arr_comp g f := F.map_comp g f
  unit_terminal := F.pres_term
  subst_pb t B := F.pres_pb_all (display_pb t B)
  id_diag A := by
    have h := F.pres_pb_all (idTot_pb A)
    rw [show F.map (idArr A) = C.cat.id (F.obj A) from F.map_id A] at h
    exact h
  pi_dprod f e := F.pres_dprod f e

theorem toLCCFun_ofLCCFun (F : LCCFun (CM_LCC M) C) : (ofLCCFun F).toLCCFun = F := by
  cases F; rfl

theorem ofLCCFun_toLCCFun (I : Interp M C) : ofLCCFun I.toLCCFun = I := by
  cases I; rfl

end Interp

/-- Prop. 5.4.2: for every interpretation `⟦·⟧ : M → C` there is a unique LCC
    functor `F : C(M) → C` with `F ∘ ˜· = ⟦·⟧`. -/
theorem prop542 {M : Theory.{u}} {C : LCC.{u'}} (I : Interp M C) :
    ∃ F : LCCFun (CM_LCC M) C, Interp.ofLCCFun F = I ∧
      ∀ F' : LCCFun (CM_LCC M) C, Interp.ofLCCFun F' = I → F' = F :=
  ⟨I.toLCCFun, Interp.ofLCCFun_toLCCFun I, fun F' h => by
    rw [← h, Interp.toLCCFun_ofLCCFun]⟩

/-- Prop. 5.4.3 (1): `Int(M, C) ≅ hom_LCC(C(M), C)`. -/
@[expose] def prop543 (M : Theory.{u}) (C : LCC.{u'}) : Bij (Int M C) (LCCFun (CM_LCC M) C) where
  toFun I := I.toLCCFun
  invFun F := Interp.ofLCCFun F
  left_inv I := Interp.ofLCCFun_toLCCFun I
  right_inv F := Interp.toLCCFun_ofLCCFun F

/-- Def. 5.4.5: an interpretation `M → M'` is an interpretation `M → C(M')`. -/
abbrev MLHom (M M' : Theory.{u}) : Type u := Interp M (CM_LCC M')

/-- Prop. 5.4.3 (2): `hom_ML(M, M') ≅ hom_LCC(C(M), C(M'))`. -/
def prop543_ML (M M' : Theory.{u}) : Bij (MLHom M M') (LCCFun (CM_LCC M) (CM_LCC M')) :=
  prop543 M (CM_LCC M')


end Papers.bonilla_nadal_2021
