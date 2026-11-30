/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Bennett.Compile

/-! # The reversible compiler is correct -/

namespace Crypto.Lang

open Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {C R W R' W' Γ : Ctx} {Q Q' T : List Shape} {s t : Shape}
  {k : Kind} {n : ℕ} {c : C.Val} {b ctl : Bool} {x y z : Basis Q}

/-- From zero garbage and the control `b`, the circuit takes `x` to `y`. -/
@[expose] public def Forward.Maps (F : Θ.QOracle) (A : Forward Θ C Q) (c : C.Val) (b : Bool) (x y : Basis Q) : Prop :=
  ∃ g, A.circ.perm F c (A.G.zero, b, x) = (g, b, y)

/-- From zero, the circuit computes `v`. -/
def Value.Computes (F : Θ.QOracle) (V : Value Θ C Q t) (c : C.Val) (x : Basis Q) (v : t.Val Bool) : Prop :=
  ∃ g, V.circ.perm F c (t.zero, V.G.zero, x) = (v, g, x)

variable {F : Θ.QOracle}

theorem Value.computes_word (e : QExp C Q) : (word e).Computes F c x (ofBV _ (e.eval c x)) := by
  simpa only [Computes, word, Shape.zero_xor] using e.value.perm_lift F c (Shape.zero _) x

namespace Forward.Maps

variable {A B : Forward Θ C Q}

theorem congr (h : A.Maps F c b x y) (e : y = z) : A.Maps F c b x z := e ▸ h

theorem seq (h : A.Maps F c b x y) (h' : B.Maps F c b y z) : (A.seq B).Maps F c b x z := by
  obtain ⟨g, h⟩ := h; obtain ⟨g', h'⟩ := h'
  exact ⟨(g, g'), by simp [Forward.seq, h, h']⟩

theorem ite_cl {A B : Bool → Forward Θ C Q} {e : Cond C []}
    (h : if e.eval c .nil then (A ctl).Maps F c b x y else (B ctl).Maps F c b x y) :
    (Forward.ite ctl A B (.inl e)).Maps F c b x y := by
  split at h <;> obtain ⟨g, h⟩ := h
  · exact ⟨(g, _), by simp [Forward.ite, *]; rfl⟩
  · exact ⟨(_, g), by simp [Forward.ite, *]; rfl⟩

theorem ite_qu {A B : Bool → Forward Θ C Q} {pol v : Bool} {e : QExp C Q} (hv : v = (decide (e.eval c x ≠ 0) == pol))
    (h : (A true).Maps F c (v && (!ctl || b)) x y) (h' : (B true).Maps F c (!v && (!ctl || b)) y z) :
    (Forward.ite ctl A B (.inr (pol, e))).Maps F c b x z := by
  obtain ⟨g, h⟩ := h; obtain ⟨g', h'⟩ := h'; obtain ⟨g₀, h₀⟩ := e.test.perm_lift F c false x
  have : (if pol then e.test.circ.lift else .seq e.test.circ.lift (.x (.var .z))).perm F c
      (false, Shape.zero _, x) = (v, g₀, x) := by
    cases pol <;> simp [h₀, hv]
  exact ⟨_, by simp [Forward.ite, this, Circ.perm_branch, h, h']; rfl⟩

theorem store {V : Value Θ C Q t} {v} (h : V.Computes F c x v) (p : Wires C [] Q t) (move : Bool) :
    (store V p move ctl).Maps F c b x (p.put c .nil x (if !ctl || b then
      if move then v else t.xor (p.get c .nil x) v else p.get c .nil x)) := by
  obtain ⟨g', h⟩ := h
  exact ⟨(_, g'), by simp [Forward.store, Circ.perm_store, h]; rfl⟩

theorem storeWord (e : QExp C Q) (p : Wires C [] Q .qword) (move : Bool) :
    (storeWord p move ctl e).Maps F c b x (p.put c .nil x (if !ctl || b then if move then ofBV _ (e.eval c x)
      else Shape.qword.xor (p.get c .nil x) (ofBV _ (e.eval c x)) else p.get c .nil x)) := by
  unfold Forward.storeWord; split
  · split
    · cases move <;> exact ⟨_, by simp [Circ.perm_copyWord]; rfl⟩
    · exact store (Value.computes_word _) ..
  · exact store (Value.computes_word _) ..

theorem declare {V : Value Θ C Q t} {v v'} (h : V.Computes F c x v) {A : Forward Θ C (t :: Q)}
    (h' : A.Maps F c b (v, x) (v', y)) : (declare V A).Maps F c b x y := by
  obtain ⟨g, h⟩ := h; obtain ⟨g', h'⟩ := h'
  exact ⟨((v', g), g'), by simp [Forward.declare, Circ.perm_declare, h, h']⟩

theorem insert {β : Modes Γ} {A : Forward Θ C (β.qu (s :: T))} {x y}
    (h : A.Maps F c b ((β.insert s T).wires.getBits c .nil x) y) :
    (A.insert β).Maps F c b x ((β.insert s T).wires.putBits c .nil x y) := by
  obtain ⟨g, h⟩ := h
  exact ⟨g, by simp [Forward.insert, h]⟩

end Forward.Maps

theorem Modes.bits_extend {T' : List Shape} (σ : Args (Var Q) T') (β : Modes Γ) (ι : ∀ {s}, Var (β.qu T) s → Var Q s)
    {g u} (h : ∀ s (v : Var _ s), (ι v).get x = v.get (β.qval u g)) :
    (β.extend σ ι).wires.getBits c .nil x = β.qval (σ.wires.getBits c .nil x) g ∧
      ∀ y, (β.extend σ ι).wires.putBits c .nil x (β.qval y g) = σ.wires.putBits c .nil x y := by
  induction β with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons b β ih =>
    cases b
    · exact ih _ h
    · have := ih (fun v => ι v.s) fun _ v => h _ v.s
      refine ⟨Prod.ext (h _ .z) this.1, fun y => .trans ?_ (this.2 y)⟩
      exact congrArg (Args.putBits c .nil _ · _)
        ((congrArg ((ι .z).set x) (h _ .z).symm).trans (Wires.put_get (W := []) (r := c) (w := ()) (.var (ι .z)) x))

theorem Modes.bits_insert (β : Modes Γ) (g) (v : s.Val Bool) (u : Basis T) :
    (β.insert s T).wires.getBits (Q := s :: _) c .nil (v, β.qval u g) = β.qval (T := s :: T) (v, u) g ∧ ∀ v' u',
      (β.insert s T).wires.putBits c .nil (v, β.qval u g) (β.qval (T := s :: T) (v', u') g) = (v', β.qval u' g) := by
  have get {T'} (σ : Args (Var T) T') : (σ.map fun v => β.qlift v).wires.getBits c .nil (β.qval u g) =
      σ.wires.getBits c .nil u := by induction σ <;> simp [β.getBits_qlift, *]
  have put {T'} (σ : Args (Var T) T') (u y) : (σ.map fun v => β.qlift v).wires.putBits c .nil (β.qval u g) y =
      β.qval (σ.wires.putBits c .nil u y) g := by induction σ generalizing u <;> simp [β.setBits_qlift, *]
  have := β.bits_extend (c := c) (Q := s :: _) (x := (v, β.qval u g)) (.cons .z (((Args.vars T).map fun v =>
    β.qlift v).map .s)) .s fun _ _ => rfl
  exact ⟨by simpa [get, insert] using this.1, fun v' u' => by simpa [put, insert] using this.2 (v', u')⟩

public theorem Forward.Maps.insert_qval {β : Modes Γ} {A : Forward Θ C (β.qu (s :: T))} {g v v' u u'}
    (h : A.Maps F c b (β.qval (T := s :: T) (v, u) g) (β.qval (T := s :: T) (v', u') g)) :
    (A.insert β).Maps F c b (v, β.qval u g) (v', β.qval u' g) :=
  .congr (.insert ((β.bits_insert g v u).1.symm ▸ h)) ((β.bits_insert g v u).2 ..)

variable {β : Modes R} (hβ : β.Valid W)

theorem Exp.value_computes (e : Exp R W k) (hs) (c x) : ∃ v, (e.value hβ hs).Computes F c x v ∧
    ∀ r w, c = β.cval r → x = β.state r w → k.Wired → v = k.enc (e.eval r w) := by
  cases e with
  | word e =>
    exact ⟨_, Value.computes_word _, by rintro r w rfl rfl -; exact congrArg _ (e.eval_lift hβ hs r w)⟩
  | zero s => exact ⟨_, ⟨_, rfl⟩, fun _ _ _ _ _ => Shape.enc_zero.symm⟩
  | _ => exact ⟨_, ⟨_, rfl⟩, fun _ _ _ _ h => h.elim⟩

theorem Exp.assign_maps (e : Exp R W k) (hs) (p : Place R W W k) (hp) (c x) :
    ∃ v, (e.assign hβ ctl hs p hp).Maps F c b x ((p.toWires hβ hp).put c .nil x
        (if !ctl || b then v else (p.toWires hβ hp).get c .nil x)) ∧
      ∀ r w, c = β.cval r → x = β.state r w → v = k.enc (e.eval r w) := by
  cases e with
  | word e =>
    rw [assign]; split
    · next d _ =>
      refine ⟨_, .storeWord .., ?_⟩
      rintro r w rfl rfl
      rw [d.1.eval_lift hβ _ r w, p.get_toWires hβ hp r w w, Exp.eval, d.2.2]
      funext j; simp
    · exact ⟨_, .storeWord .., by rintro r w rfl rfl; exact congrArg (ofBV _) (e.eval_lift hβ hs r w)⟩
  | _ =>
    obtain ⟨v, hv, h⟩ := value_computes (F := F) hβ _ hs c x
    exact ⟨v, .store hv .., fun r w hc hx => h r w hc hx (p.wired hβ)⟩

theorem ask_computes {a m : ℕ} (o : Ξ) (pos ha hb za zb ne z z') (p : Wires C [] Q (.vec a .qword)) (x) {u}
    (h : p.get c .nil x = (Shape.bits a).enc u) :
      Value.Computes F ⟨ne, z, _, z', (Circ.askWords o pos ha hb za zb p).swap, rfl⟩ c x
      ((Shape.bits m).enc (wordsOfBits m (F o (bitsOfWords _ u)))) := by
  obtain ⟨g, e⟩ := Circ.perm_askWords (n := m) F c o pos ha hb za zb p h
  exact ⟨g, by simp only [Circ.perm_swap, e]⟩

theorem LoopArgs.copies_computes (σ : LoopArgs R W Q n R' W' Q') (h c x) :
    (σ.copies hβ h).Computes F c x (Args.spareVal hβ c x σ.r h.1 []) := by
  have slot {t} (ne z b) (p : b = true → Wires β.cl [] (β.wires W) t) :
      (Circ.copyIf ne z b p).perm F c (Shape.zero _, x) = (Shape.onlyIfVal b fun hb => (p hb).get c .nil x, x) := by
    cases b
    · exact Prod.ext (funext nofun) rfl
    · simp [Circ.copyIf, Shape.onlyIfVal]
  have all {Γ} (τ : Args (ReadArg R W n) Γ) (h seen) :
      (τ.copies hβ h seen).perm F c (Shape.zero _, x) = (Args.spareVal hβ c x τ h seen, x) := by
    induction τ generalizing seen with
    | nil => exact Prod.ext (funext nofun) rfl
    | cons a τ ih => simp [Args.copies, Args.spareVal, Args.spare, slot, ih]
  exact ⟨_, by simp only [copies, Circ.perm_skip₁, all]; rfl⟩

/-- A round of a loop on its own garbage. -/
theorem round_stage {G : Shape} (σ : LoopArgs R W Q n R' W' Q') (h z f) (i : Fin n) (c) {g : Fin n → G.Val Bool}
    (hg : ∀ j : Fin n, i ≤ j → g j = G.zero) {x g' y} (hf : f (((σ.stage hβ h (.cur true (.var .z) z)).at i).read c)
      (G.zero, b, ((σ.wires hβ h).map (WireArg.at i)).getBits c .nil x) = (g', b, y)) :
    ∃ g₁ : Fin n → G.Val Bool, (∀ j : Fin n, i.1 + 1 ≤ j → g₁ j = G.zero) ∧
      ((σ.stage hβ h (.cur true (.var .z) z)).at i).perm f c (g, b, x) =
        (g₁, b, ((σ.wires hβ h).map (WireArg.at i)).putBits c .nil x y) :=
  ⟨Function.update g i g', fun j hj => (Function.update_of_ne (Fin.ne_of_gt hj) ..).trans (hg j (Nat.le_of_succ_le hj)),
    σ.perm_stage hβ h (G := .vec n G) _ (put := Function.update g i) (fun _ => rfl) (hg i le_rfl) hf⟩

namespace Stmt

variable {ξ : Θ.Lift Θ'} {F : Θ'.QOracle}

/-- Where the control is not set, the variables are not changed. -/
theorem bennett_idle (S : Stmt Θ R W Q) (h) (c x) : (S.bennett ξ β hβ h true).Maps F c false x x := by
  induction S with
  | skip => exact ⟨_, rfl⟩
  | seq _ _ ih ih' => exact (ih ..).seq (ih' ..)
  | set p e =>
    obtain ⟨v, hv, -⟩ := e.assign_maps (F := F) (ctl := true) (b := false) hβ h.2 p h.1 c x; simpa [bennett] using hv
  | ite e _ _ ih ih' =>
    rw [bennett]; rcases e.stage hβ h.1 with _ | ⟨_, _⟩
    · exact .ite_cl (by split; exacts [ih .., ih' ..])
    · exact .ite_qu rfl (by simpa using ih ..) (by simpa using ih' ..)
  | letR e _ ih =>
    rw [bennett]; split
    · obtain ⟨v, hv, -⟩ := e.value_computes (F := F) hβ h.1 c x; exact .declare hv (ih ..)
    · exact ih ..
  | letW e _ ih =>
    obtain ⟨v, hv, -⟩ := e.value_computes (F := F) hβ h.1 c x
    exact .declare hv (by simpa using (ih (hβ.consW h.2.1) h.2.2 c _).insert (x := (v, x)))
  | invoke σ _ _ ih =>
    exact .declare (σ.once.copies_computes hβ h.1 c x) <| (ih (σ.once.r.valid_modes hβ σ.once.w) h.2 _ _).imp fun g e =>
      (σ.once.perm_stage hβ h.1 _ (put := id) (fun _ => rfl) rfl e).trans (by rw [Args.putBits_getBits]; rfl)
  | each _ σ _ _ _ ih =>
    exact .declare (σ.copies_computes hβ h.1 c x) <|
      (foldl_inv (fun i s => ∃ g, (∀ j : Fin _, i ≤ j → g j = Shape.zero _) ∧ s = (g, false, _, x))
      ⟨_, fun _ _ => rfl, rfl⟩ (by
        rintro i _ ⟨g, hg, rfl⟩
        obtain ⟨g', e⟩ := ih (σ.r.valid_modes hβ σ.w) h.2.1 _ _
        exact (round_stage hβ σ h.1 _ _ i c hg e).imp fun _ h => ⟨h.1,
          h.2.trans (by rw [Args.putBits_getBits])⟩)).imp fun _ h => h.2
  | call o p =>
    obtain ⟨u, hu⟩ := Shape.enc_surjective (((p.toWires hβ h.1).sub .fst).get c .nil x)
    exact .congr (.store (ask_computes _ _ _ _ _ _ _ _ _ _ x hu.symm) ..) (Wires.put_get ..)
  | _ => exact h.elim

/-- Where the control is set, or if there is none, the circuit computes the statement. -/
public theorem bennett_maps {O} (hO : ξ.Agree O F) (S : Stmt Θ R W Q) (h) (hb : !ctl || b) {r w w'}
    (e : (⟦S⟧ r w).eval O = some w') :
    (S.bennett ξ β hβ h ctl).Maps F (β.cval r) b (β.state r w) (β.state r w') := by
  induction S generalizing ctl b with
  | skip => cases e; exact ⟨_, rfl⟩
  | seq _ _ ih ih' =>
    rw [den_seq, eval_bind, Option.bind_eq_some_iff] at e
    obtain ⟨_, e, e'⟩ := e
    exact (ih _ _ hb e).seq (ih' _ _ hb e')
  | set p v =>
    cases e
    obtain ⟨_, hv, e⟩ := v.assign_maps (F := F) (ctl := ctl) (b := b) hβ h.2 p h.1 (β.cval r) (β.state r w)
    rwa [ite_eq_left hb, e r w rfl rfl, p.put_toWires hβ _ r w] at hv
  | ite c S T ih ih' =>
    have := c.eval_stage hβ h.1 r w
    rw [den_ite] at e; rw [bennett]; revert this
    rcases c.stage hβ h.1 with _ | ⟨_, _⟩ <;> intro hc
    · refine .ite_cl ?_
      rw [hc] at e; split <;> simp only [Sum.elim_inl, ↓reduceIte, *] at e
      exacts [ih _ _ hb e, ih' _ _ hb e]
    · cases hv : c.eval r w <;> rw [hv] at e hc
      · exact .ite_qu hc (S.bennett_idle ..) (ih' _ _ (ctl := true) hb e)
      · exact .ite_qu hc (ih _ _ (ctl := true) hb e) (T.bennett_idle ..)
  | letR v _ ih =>
    rw [bennett]; split
    · obtain ⟨_, hv, e'⟩ := v.value_computes (F := F) hβ h.1 (β.cval r) (β.state r w)
      exact .declare (e' r w rfl rfl (by cases v <;> trivial) ▸ hv) (ih _ _ hb e)
    · obtain ⟨g, e'⟩ := ih (β := .cons false β) (hβ.consR nofun) _ hb e
      exact ⟨g, (Circ.perm_letR ..).trans (v.eval_stage hβ h.1 _ r w ▸ e')⟩
  | letW v _ ih =>
    obtain ⟨_, hv, e'⟩ := v.value_computes (F := F) hβ h.1 (β.cval r) (β.state r w)
    rw [den_letW, eval_map, Option.map_eq_some_iff] at e
    obtain ⟨⟨v', _⟩, e, rfl⟩ := e
    exact .declare (e' r w rfl rfl h.2.1 ▸ hv) (ih (hβ.consW h.2.1) _ hb e).insert_qval
  | invoke σ _ _ ih =>
    rw [den_invoke, Actuals.run, eval_map, eval_rename, Option.map_eq_some_iff, ← σ.once_at 0] at e
    obtain ⟨_, e, rfl⟩ := e
    obtain ⟨g, e⟩ := ih (σ.once.r.valid_modes hβ σ.once.w) h.2 hb e
    rw [← σ.once.read_stage hβ h.1 _ 0 r w w, ← σ.once.getBits_wires hβ h.1 0 r w w] at e
    exact .declare (σ.once.copies_computes hβ h.1 ..)
      ⟨g, (σ.once.perm_stage hβ h.1 _ (put := id) (fun _ => rfl) rfl e).trans (by rw [σ.once.putBits_wires]; rfl)⟩
  | each _ σ _ _ _ ih =>
    obtain rfl := h.2.2
    refine .declare (σ.copies_computes hβ h.1 ..) <| (eval_forM_rel (fun i u s => ∃ g, (∀ j : Fin _, i ≤ j →
      g j = Shape.zero _) ∧ s = (g, b, σ.outerState hβ h.1 r w u)) ?_ ⟨_, fun _ _ => rfl, rfl⟩ e).imp fun _ h => h.2
    rintro i u _ _ ⟨g, hg, rfl⟩ e
    rw [Actuals.run, eval_map, eval_rename, Option.map_eq_some_iff] at e
    obtain ⟨_, e, rfl⟩ := e
    obtain ⟨g', e⟩ := ih (σ.r.valid_modes hβ σ.w) h.2.1 hb e
    rw [← σ.read_stage hβ h.1 _ i r w u, ← σ.getBits_wires hβ h.1 i r w u] at e
    exact (round_stage hβ σ h.1 _ _ i _ hg e).imp fun _ h => ⟨h.1, h.2.trans (by rw [σ.putBits_wires])⟩
  | call o p =>
    cases e
    refine .congr (.store (ask_computes (u := (p.get r w w).1) _ _ _ _ _ _ _ _ _ ((p.toWires hβ h.1).sub .fst) _
      (congrArg Prod.fst (p.get_toWires hβ h.1 r w w) :)) ..) ?_
    rw [ite_eq_left hb, hO o _ (Option.some_get h.2).symm, wordsOfBits_cast]
    exact (Place.put_toWires hβ (p.sub (.snd (.lit _))) ⟨h.1, trivial⟩ r w w _).trans (by simp)
  | _ => exact h.elim

end Stmt

end Crypto.Lang
