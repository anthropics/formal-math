/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Ready
import QL.Run.Long.Stack.Moves.Trees

/-! # Texts that pass long strings through short calls

An adapter fetches symbols one by one, calls a guest on the string that they spell, and sends its result back bit by
bit. A port keeps the symbols on the stack `0`. -/

public section

namespace QL.Tape

open QL.BinaryTree Alg Crypto

/-! ## The adapter -/

/-- The word that asks for a symbol, or hands in a bit. -/
@[expose] def portWord (c : Option Bool) : List Bool := c.isSome :: c.getD false :: .replicate 62 false

/-- The symbol that the first two bits spell. -/
@[expose] def portSym (a : List Bool) : Sym := if a.getD 0 false then some (a.getD 1 false) else none

/-- A call of the port. -/
abbrev port (c : Option Bool) : Alg (rawSig Unit) Sym := shortCall () (false, 1, portWord c) portSym

section
variable {G : Type} (c : Option Bool → Alg (rawSig G) Sym)

/-- A symbol is fetched by the call `c none`, after the bits `l`; the mark ends them. -/
@[expose] def fetchOne (l : Hid (List Bool)) : Alg (rawSig G) (Hid (List Bool) ⊕ Hid (List Bool)) :=
  (c none).bind fun y => charge 0 (y.elim (.inr l) fun b => .inl ⟨l.val ++ [b]⟩)

/-- The first bit `b` of `r` is sent by the call `c (some b)`. -/
@[expose] def sendOne (r : Hid (List Bool)) : Alg (rawSig G) (Hid (List Bool) ⊕ Unit) :=
  after 0 (r.val.head?.elim (.pure (.inr ())) fun b => (c (some b)).bind fun _ => charge 0 (.inl ⟨r.val.tail⟩))

/-- The calls `c` are made above any contents of the stacks. -/
@[expose] def Speaks (ans : AllowedAnswers (rawSig G)) : Prop :=
  ∀ (Γ : Ctx) (L : Γ.ι → St) (x : Γ.ι → Option Bool), Shallow Γ (fun _ => ⊤) L → Poly Γ x →
    InFrame Γ (fun _ => []) (fun _ => ⊤) L (fun _ => ans) (fun i _ => L i) fun i => c (x i)

end

/-- The input of the guest and the number of words of its result are fetched, the guest is called, the result sent. -/
@[expose] def adapter {β : Type} (b : β) : Alg (rawSig Unit) (Hid β) :=
  (loop (fetchOne port) ⟨[]⟩).bind fun q => after q.val.length <| (loop (fetchOne port) ⟨[]⟩).bind fun u =>
    (ask (rawQ () (true, u.val.length, q.val))).bind fun a : List Bool =>
      after a.length <| (loop (sendOne port) ⟨a⟩).bind fun _ => charge 0 ⟨b⟩

section
variable {Γ : Ctx} {L : Γ.ι → St}

theorem fit_top {n : Γ.ι → ℕ} : Fit Γ (fun _ => ⊤) n := .of_le_self fun _ => le_top

private theorem speaks_port : Speaks port (rawAns ⊤) := fun Γ _ c low hc =>
  inFrame_short low (.const false) (.un_const 1) (by poly [portWord]) (fun _ _ h => h.1.le) (by
    have := @Poly.var Γ (fun _ => List Bool) _ fun i => rawAns ⊤ (rawQ () (false, 1, portWord (c i)))
    poly [portSym])

section
variable {G : Type} {c : Option Bool → Alg (rawSig G) Sym} {ans : AllowedAnswers (rawSig G)} (speaks : Speaks c ans)
include speaks

/-- For each bit `b` that is fetched, `f b` is pushed on the stack `j`. -/
theorem Speaks.fetch (j : ℕ) (f : Bool → List Bool) (low : Shallow Γ (fun _ => ⊤) L)
    (lt : j < 9 := by decide) : InFrame Γ (fun _ => []) (fun _ => ⊤) L (fun _ => ans)
      (fun i l => (L i).put j (laid (l.val.flatMap f))) fun _ => loop (fetchOne c) ⟨[]⟩ := by
  refine .loop (La := fun i l => (L i).put j (laid (l.val.flatMap f))) .hid (fun _ => St.put_nil)
    (.andThen (speaks _ _ _ (low.weaken.put j fit_top) (.const none)) ?_) .hid
  have pushed (b : Bool) {Δ : Ctx} {σ : Δ.ι → St} : Move Δ σ (fun p => (σ p).put j (laid (f b))) (fun _ => 0)
      fun _ => (.inl ⟨[]⟩ : Hid (List Bool) ⊕ Hid (List Bool)) :=
    .seq (.ends (.pushAll j (.const ((f b).map some)) lt) fun _ => by simp [laid]) (.give (.const _))
  refine .cases (Poly.var.eq (.const none)) (.finish (.const (enc (.inr ⟨[]⟩ : Hid (List Bool) ⊕ Hid (List Bool))))
    ?_ ?_) (.cases (Poly.var.weakenSub.eq (.const (some true))) (.ends ((pushed true).of_enc ?_) ?_)
      (.ends ((pushed false).of_enc ?_) ?_))
  iterate 2
    rintro ⟨⟨_, _, _⟩, ⟨⟩⟩
    rfl
  iterate 2
    rintro ⟨⟨⟨_, _, _⟩, _⟩, ⟨⟩⟩
    first | rfl | simp [laid_append]
  all_goals rintro ⟨⟨⟨_, _ | _ | _, _⟩, h⟩, h'⟩ <;>
      first | rfl | exact (h rfl).elim | exact (h' rfl).elim | simp [laid_append]

/-- The bits above the mark on the stack `j` are sent. -/
theorem Speaks.send (j : ℕ) {l : Γ.ι → List Bool} (low : Shallow Γ (fun _ => ⊤) L)
    (lt : j < 9 := by decide) : InFrame Γ (fun _ => []) (fun _ => ⊤) (fun i => (L i).put j ((l i).map some ++ [none]))
      (fun _ => ans) (fun i _ => L i) fun i => loop (sendOne c) ⟨l i⟩ := by
  have round {Δ : Ctx} {σ : Δ.ι → St} {r : Δ.ι → List Bool} (low : Shallow Δ (fun _ => ⊤) σ) :
      InFrame Δ (fun _ => []) (fun _ => ⊤) (fun p => (σ p).put j ((r p).map some ++ [none])) (fun _ => ans)
        (fun p => Sum.elim (fun r : Hid (List Bool) => (σ p).put j (r.val.map some ++ [none])) fun _ : Unit => σ p)
        fun p => sendOne c ⟨r p⟩ := by
    have popped : Move Δ (fun p => (σ p).put j ((r p).map some ++ [none])) (fun p => (r p).head?.elim (σ p) fun _ =>
        (σ p).put j ((r p).tail.map some ++ [none])) (fun _ => 0) fun p => (r p).head? := by
      refine .ends (.pop j _ (fun p => ((r p).map some ++ [none] ++ σ p j).tail) (fun p => by cases r p <;> simp) lt)
        fun p => ?_
      ext k : 1
      cases r p <;> by_cases e : k = j <;> simp [e]
    have later : Shallow Δ (fun _ => ⊤) fun p => (σ p).put j ((r p).tail.map some ++ [none]) := low.put j fit_top
    let Θ := Δ.ext (fun _ => Sym) fun p x => x = (r p).head?
    refine .afterGiven popped (.optionSplit (Γ := Θ) (F := fun p o => (o.elim (.pure (.inr ())) fun b =>
      (c (some b)).bind fun _ => charge 0 (.inl ⟨(r p.1).tail⟩) : Alg (rawSig G) (Hid (List Bool) ⊕ Unit)))
      (Poly.var.congr fun p => by rw [p.2.2]) (.pure (.const _) fun p => by rw [show (r p.1.1).head? = _ from p.2]; rfl)
      (.starts (.andThen (speaks _ _ _ (later.weaken.weaken) (.some .var))
        (.finish (.const (enc (.inl ⟨[]⟩ : Hid (List Bool) ⊕ Unit))) (fun _ => rfl) fun _ => rfl)) fun p => ?_))
    rw [show (r p.1.1).head? = _ from p.2.2]; rfl
  exact .loop (La := fun i r => (L i).put j (r.val.map some ++ [none])) .hid (fun _ => rfl) (round low.weaken) .hid

end

/-- The stacks of the adapter, which does not read its input. -/
abbrev unread (ws : List Word) : St := tab [[], laid (unpack ws) ++ [none, none]]

theorem inFrame_adapter {ws : Γ.ι → List Word} : InFrame Γ (fun _ => []) (fun _ => ⊤) (fun i => unread (ws i))
    (fun _ => rawAns ⊤) (fun _ b => b.val.leaves) fun i => adapter ([], unread (ws i)) := by
  have low {Δ : Ctx} {ws : Δ.ι → List Word} : Shallow Δ (fun _ => ⊤) fun p => unread (ws p) :=
    .tab (n := fun p => (laid (unpack (ws p)) ++ [none, none]).length) fit_top fun _ => by simp
  have posed {Δ : Ctx} {ws : Δ.ι → List Word} {q : Δ.ι → List Bool} : Move Δ
      (fun p => (((unread (ws p)).put 2 [none]).put 1 [none]).put 2 (laid ((q p).flatMap ([·]))))
      (fun p => (unread (ws p)).put 1 (none :: ((q p).map some ++ [none]))) (fun p => (q p).length) fun _ => () :=
    .seq (.pour 2 1 (fun p => (q p).reverse) (r := fun _ => []) (fun _ => by simp [tab, laid])
      (.of_le .refl fun _ => by simp)) (.ends (.mark 1) fun _ => by stacks [laid])
  have asked {Δ : Ctx} {ws : Δ.ι → List Word} {q u : Δ.ι → List Bool} : InFrame Δ (fun _ => []) (fun _ => ⊤)
      (fun p => ((unread (ws p)).put 1 (none :: ((q p).map some ++ [none]))).put 1
        (laid ((u p).flatMap fun _ => .replicate 64 false))) (fun _ => rawAns ⊤)
      (fun p a => (unread (ws p)).put 1 (SigBig.a (rawQ () (true, (u p).length, q p)) a))
      fun p => ask (rawQ () (true, (u p).length, q p)) :=
    .starts (InFrame.ask (q := fun p => rawQ () (true, (u p).length, q p)) (Poly.const true)
      ⟨_, .const 1, fun _ _ _ => le_rfl⟩ (low.put 1 fit_top)) fun _ =>
          by rw [Errand.laid_words]; simp [SigBig.q, rawQ, Raw.laid]
  have turned {Δ : Ctx} {ws : Δ.ι → List Word} {a : Δ.ι → List Bool} :
      Move Δ (fun p => (unread (ws p)).put 1 (laid (a p) ++ [none]))
      (fun p => (unread (ws p)).put 2 ((a p).map some ++ [none])) (fun p => (a p).length) fun _ => () :=
    .ends (.turn 1 2 (fun p => (a p).reverse) (r := fun p => unread (ws p) 1) (fun _ => by simp [laid])
      (.of_le .refl fun _ => by simp)) fun _ => by rw [St.set_put]; simp [laid]
  refine .first (.seq (.mark 2) (.mark 1)) (.bind (speaks_port.fetch 2 ([·]) ((low.put 2 fit_top).put 1 fit_top)) ?_)
  refine .after posed (.bind (speaks_port.fetch 1 (fun _ => .replicate 64 false) (low.put 1 fit_top)) ?_)
  refine .bind asked (.after turned ?_)
  exact .andThen (speaks_port.send 2 low) (.of_enc (b := fun _ => ()) (.mark 1) fun _ => rfl)

/-! ## The port -/

/-- The answer of the port to the bits `u`, and the stacks after it. -/
@[expose] def portReply (σ : St) (u : List Bool) : List Bool × St :=
  bif u.headD false then (u, σ.put 0 [some (u.tail.headD false)])
  else ((σ.top 0).isSome :: (σ.top 0).getD false :: u.tail.tail, σ.pop 0)

theorem inFrame_portReply {σ : Γ.ι → St} {u : Γ.ι → List Bool} (len : ∀ i, (u i).length = 64)
    (full : ∀ i, (u i).headD false = false → σ i 0 ≠ []) : InFrame Γ (fun _ => []) (fun _ => ⊤)
      (fun i => (σ i).put 1 (laid (u i) ++ [none])) (fun _ => rawAns (G := Unit) ⊤)
      (fun _ (b : Hid (List Bool × St)) => b.val.leaves) fun i => charge 64 ⟨portReply (σ i) (u i)⟩ := by
  obtain ⟨f, b, r, rfl⟩ : ∃ (f b : Γ.ι → Bool) (r : Γ.ι → List Bool), u = fun i => f i :: b i :: r i :=
    ⟨_, _, fun i => (u i).tail.tail, funext fun i => by
      have := len i
      rcases e : u i with _ | ⟨_, _ | _⟩ <;> simp_all
      exacts [⟨(congrArg (·.headD false) e).symm, (congrArg (·.tail.headD false) e).symm⟩]⟩
  have back {Δ : Ctx} {σ : Δ.ι → St} {o : Δ.ι → List Bool} (len : ∀ p, (o p).length = 64) :
      Move Δ (fun p => (σ p).put 7 ((o p).map some ++ [none])) (fun p => (σ p).put 1 ((o p).map some ++ [none]))
        (fun _ => 64) fun _ => () :=
    .seq (.ends (.turn 7 6 o (r := fun p => σ p 7) (fun _ => by simp) (.of_le .refl fun p => (len p).le))
      fun _ => by rw [St.set_put]) (.ends (.turn 6 1 (fun p => (o p).reverse) (r := fun p => σ p 6)
        (fun _ => by simp [laid]) (.of_le .refl fun p => by simp [len])) fun _ => by rw [St.set_put]; simp [laid])
  have turned : Move Γ (fun i => (σ i).put 1 (laid (f i :: b i :: r i) ++ [none]))
      (fun i => (σ i).put 7 ((f i :: b i :: r i).map some ++ [none])) (fun _ => 64) fun _ => () :=
    .ends (.turn 1 7 (fun i => (f i :: b i :: r i).reverse) (r := fun i => σ i 1) (fun _ => by simp [laid])
      (.of_le .refl fun i => List.length_reverse.trans_le (len i).le)) fun _ => by rw [St.set_put]; simp [laid]
  have store {Δ : Ctx} {σ : Δ.ι → St} {b : Δ.ι → Bool} {r : Δ.ι → List Bool} (len : ∀ p, (r p).length + 2 = 64) :
      Move Δ (fun p => (σ p).put 7 ((b p :: r p).map some ++ [none]))
        (fun p => (portReply (σ p) (true :: b p :: r p)).leaves) (fun _ => 64) fun _ => () := by
    refine .bind (.pop 7 (fun p => some (b p)) (fun p => (r p).map some ++ [none] ++ σ p 7) fun _ => by simp)
      (.seq (.push 0 .var) (.seq (.push 7 .var) (.seq (.push 7 (.const (some true))) (.starts
        (back fun p => len p.1) ?_))))
    rintro ⟨_, _, rfl⟩
    ext k : 1
    by_cases k = 7 <;> by_cases k = 0 <;> simp_all [portReply]
  have take {Δ : Ctx} {σ : Δ.ι → St} {b : Δ.ι → Bool} {r : Δ.ι → List Bool} (len : ∀ p, (r p).length + 2 = 64)
      (full : ∀ p, σ p 0 ≠ []) : Move Δ (fun p => (σ p).put 7 ((b p :: r p).map some ++ [none]))
        (fun p => (portReply (σ p) (false :: b p :: r p)).leaves) (fun _ => 64) fun _ => () := by
    refine .bind (.pop 7 (fun p => some (b p)) (fun p => (r p).map some ++ [none] ++ σ p 7) fun _ => by simp) ?_
    refine .bind (.pop (Γ := Δ.ext (fun _ => Sym) _) 0 (fun p => (σ p.1).top 0) (fun p => (σ p.1 0).tail)
      fun p => ?_) ?_
    swap
    refine .seq (.push 7 (Poly.some (Poly.var.option_getD (.const false)))) ?_
    refine .seq (.push 7 (Poly.some Poly.var.option_isSome)) (.starts (back fun p => len p.1.1) ?_)
    swap
    · have := full p.1
      cases e : σ p.1 0 <;> simp_all [St.top]
    · rintro ⟨_, _, rfl⟩
      ext k : 1
      by_cases k = 7 <;> by_cases k = 0 <;> simp_all [portReply]
  refine .ends (Errand.work (.of_enc (b := fun _ => ()) (L₁ := fun i => (portReply (σ i) (f i :: b i :: r i)).leaves)
    (.seq turned (.test 7 f (fun i => (b i :: r i).map some ++ [none] ++ σ i 7) (fun _ => by simp) ?_ ?_))
    fun _ => rfl)) fun _ _ o => by rw [out_charge.1 o]
  on_goal 1 => refine .ends (.starts (store fun p => len p.1) fun p => ?_) fun p => by rw [p.2]
  on_goal 2 => refine .ends (.starts (take (fun p => len p.1) fun p => full p.1 p.2) fun p => ?_) fun p => by rw [p.2]
  all_goals
    ext k : 1
    by_cases k = 7 <;> simp_all

end

end QL.Tape
