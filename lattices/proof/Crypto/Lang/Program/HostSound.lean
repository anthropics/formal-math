/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program.Host
public import Crypto.Lang.Sound
public import Crypto.Machine.Computes
import Crypto.Lang.Program.LayoutSound
public import Crypto.Machine.Forget
import Crypto.Asm.Guest
import Crypto.Asm.Lift
import Crypto.Words.Memory

/-! # The code of a host runs as its meaning says -/

namespace Crypto.Lang

open Asm ITree Crypto.Comp
open Prog (Store)

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q : List Shape} {k : ℕ}

/-! ## Sizes and registers -/

section

variable {E : Env} {A : Bounds} {C : Store} {n wd : ℕ} {r : R.Val} {w : W.Val} (h : E.Models C n A wd Q r w)
include h

public theorem SizeArg.eval_op (z : SizeArg R k) :
    (z.op E).eval C.aregs = k ∧ (Loc.mem (z.op E)).Stable (E.writes C n W) := by
  cases z
  exacts [⟨rfl, nofun⟩, h.eval_size _]

end

namespace Host

variable {ar : Arity Ω' Ξ'} {ℓ m : ℕ} (H : Host ar Θ R W ℓ m Q) {E : Env} {A : Bounds} {p : Prices Ω Ξ}

/-- An answer that does not raise the potential is covered by its price. -/
public theorem coversCall_price {a b c v φ} {cl : Clause Θ R W Q a b} (le : cl.price E A p ≤ c)
    (keeps : ∀ r x w es y, (cl.den r x w (H.receive x w)).Path es y → φ y.2 ≤ φ w) : H.CoversCall E A p c v φ cl := by
  cases cl
  · refine ⟨_, Stmt.realizes _, fun r x w es w' path => ?_⟩
    have := keeps r x w es _ (path_map.2 ⟨w', path, rfl⟩)
    simp only [Clause.price] at *; omega
  · exact le_add_right le

/-- The answers cost their prices. -/
public theorem covers_price : H.Covers E A p (H.price E A p) where
  call _ := H.coversCall_price le_rfl fun _ _ _ _ _ _ => le_rfl
  qcall := by simp +contextual

variable {C : Store} {n wd k' lv' : ℕ} {r : R.Val} {w : W.Val} {k lv : AOp} (h : E.Models C n A wd Q r w)
include h

/-! ## One answer, from a store `D` that represents `w₁` -/

section Answer

variable {D : Store} {w₁ : W.Val} (hD : Agree (E.writes C n W) C D) (hW : W.Holds E.W D w₁)
include hD hW

public theorem runs_clause (ready : H.Ready E C k lv k' lv') {a b l : ℕ} (query : words a ≤ H.q) (x : BitVec a)
    {S : Stmt Θ R W Q} {z : Src R W (.vec l)} (fits : words b ≤ l) (small : S.stack ≤ n) {B}
    (steps : Realizes Q S.code ⟦S⟧ S.stack S.hosted B) :
    (Code.seq (S.code E) (z.ret E).code).Runs Θ p ⟨E.writes C n W, ⊤⟩ wd
      (D.write ((H.base E).eval C.aregs + ℓ + m) (toWords x))
      (place (window C Q E.Q) (numQubits Q) wd ((Clause.code S z fits).den r x w₁ (H.receive x w₁))) fun a F i =>
        a.1 = F.result _ ∧ W.Holds E.W F a.2 ∧ i + 1 ≤ B E A p r (H.receive x w₁) a.2 + z.returnSteps E A := by
  obtain ⟨written, holds⟩ := (h.step hD hW).write_vec H.query query (wordsOfBits _ x)
  rw [h.baseW hD, ready.query, ofFn_wordsOfBits] at written holds
  have asked := hD.trans (h.writes_eq hD n ▸ written)
  have run := (steps.mono small le_top fun _ _ _ _ _ _ => le_rfl).runs_from (p := p) h asked holds
  simp only [Clause.den, place, rename_map]
  refine .map (.seq_done (run.mono fun w₂ F i ⟨models, same, hi⟩ => ?_))
  obtain ⟨F', ret, val, -⟩ := z.exec_ret models
  have sub : insert (.addr, 0) (temps E.nd E.na) ⊆ E.scratch F n :=
    Set.insert_subset (.inr rfl) Env.temps_subset_scratch
  refine ret.runs ⟨h.writes_eq same n ▸ sub.trans Env.scratch_subset_writes, bot_le⟩
    fun j hj => .skip ⟨by rw [val, Store.bitsOfWords_words _ fits],
      (models.scratch (ret.agree.mono sub)).holdsW, ?_⟩
  simp only [Src.returnSteps, receive] at *; omega

public theorem runs_qcall (x) (small : (H.qcall x).stack ≤ n) :
    (Code.seq ((H.qcall x).code (qenv E)) (.atom (.aset 0 (.lit 0)))).Runs Θ p ⟨E.writes C n W, ⊤⟩
      (ar.blockWidth x + wd) D (place id (ar.blockWidth x) (ar.blockWidth x + wd) (⟦H.qcall x⟧ r w₁)) fun w₂ F i =>
      W.Holds E.W F w₂ ∧ i + 1 ≤ H.price E A p (.inr x) := by
  set blk := Shape.block (ar.inLen (ar.emb x)) (ar.outLen (ar.emb x))
  have size : blk.size = ar.blockWidth x := by simp [blk]
  have win : placement (window D [blk] (qenv E).Q) (numQubits [blk]) (ar.blockWidth x + wd) =
      placement id (ar.blockWidth x) (ar.blockWidth x + wd) := by
    simp only [numQubits, size, Nat.add_zero]
    exact placement_congr (fun i hi => by simp [window, Loc.base, size, hi]) _
  have block := (h.step hD hW).wires (L := (qenv E).Q) (wd' := ar.blockWidth x + wd) (Q' := [blk])
    (B := ar.blockWidth x) (by simp [Loc.Stable]) (by rintro _ (_ | ⟨⟨⟩⟩); simp [Var.loc, Loc.base, size])
    rfl (win ▸ by
      simpa [size] using isPlacement_placement (win := id) (fun _ _ _ _ => id) fun _ h => Nat.lt_add_right wd h)
  have run := ((H.qcall x).realizes.mono small le_top fun _ _ _ _ _ _ => le_rfl).runs (p := p)
    (M := ⟨E.writes C n W, ⊤⟩) block ⟨(h.writes_eq hD n).le, le_rfl⟩
  rw [place, win] at run
  refine .seq_done (run.mono fun w₂ F i ⟨models, _, hi⟩ => .atom (.inr (.inr rfl)) ⟨?_, Nat.add_le_add_right hi 2⟩)
  exact (models.scratch (Agree.setAddr (Or.inr rfl) 0)).holdsW

end Answer

/-! ## The run of the guest -/

variable (ready : H.Ready E C k lv k' lv')
include ready

/-- A guest with any names runs in the areas of `H`; they are bound by `hc`, `hq` as the handler `J` says. It adds
up the prices `c` of its calls; an answer keeps `I` and takes at most its price and the growth of `φ`. -/
public theorem runs_site {Ω'' Ξ'' σ α : Type} [Fintype Ω''] [Fintype Ξ''] [DecidableEq Ω''] [DecidableEq Ξ'']
    {Θ' : QSig Ω'' Ξ''} {G wid emb hc hq} {t : Comp Θ' α} {Rg : α × ℕ → Store → Cost → Prop} {c : Prices Ω'' Ξ''}
    {J : Handler Θ' Θ σ} {I : σ → Store → Prop} {φ : σ → ℤ} {s₀} (state : σ → W.Val)
    (widths : guestSig wid emb C = Θ') (own : J.own = wd)
    (guest : G.Partly Θ' k' 0 (Store.start [lv'] (List.ofFn (H.input.get w))).forget (weigh (Eff.count c) 0 t) Rg)
    (holds : ∀ s D, I s D → W.Holds E.W D (state s)) (start : I s₀ C) (total : (simulate J k' t s₀).Total)
    (call : ∀ o x s D, Agree (E.writes C n W) C D → I s D → Code.Serves Θ p ⟨E.writes C n W, ⊤⟩ J
      ((H.base E).eval C.aregs + ℓ + m) o x s D (fun s' F i => I s' F ∧ i + φ s ≤ c (.inl o) + φ s') (hc o))
    (qcall : ∀ x s D, Agree (E.writes C n W) C D → I s D → Code.QServes Θ p ⟨E.writes C n W, ⊤⟩ J x s D
      (fun s' F i => I s' F ∧ i + φ s ≤ c (.inr x) + φ s') (fun s' F i => I s' F ∧ i + φ s ≤ φ s') (hq x)) :
    (Code.host wid emb G hc hq (H.frame E k lv) (H.base E)).Runs Θ p ⟨E.writes C n W, ⊤⟩ wd C
      (withQubits k' (simulate J k' t s₀)) fun y D j => ∃ x F κ, Rg (y.1, x) F κ ∧
        W.Holds E.W D (H.output.set (state y.2) (F.words m)) ∧
        j + φ s₀ ≤ frameSteps Θ' ℓ m A + k' + Prog.wt lv' + κ.steps + x + φ y.2 := by
  have size {k} (z : SizeArg R k) := (z.eval_op h).1
  have input : readWords C.mem ((H.base E).eval C.aregs) ℓ = List.ofFn (H.input.get w) :=
    List.ext_getElem (by simp [readWords]) fun i _ hi => by
      simpa [readWords] using h.mem_vec H.input ⟨i, by simpa using hi⟩
  obtain ⟨b, hb, bound⟩ := h.keptW.laid.mem H.input
  have frame : Prog.frameWords Θ'.inW Θ'.outW ((H.base E).eval C.aregs) ℓ m ≤
      Prog.frameWords Θ'.inW Θ'.outW A.mem ℓ m := by
    have := Prog.wt_mono (le_of_add_le_left bound)
    simp only [Prog.frameWords, base, hb, Loc.base]; omega
  refine .hostPriced (I := fun s D => I s D ∧ Agree (E.writes C n W) C D)
    ⟨⟨rfl, size _, size _, ready.qubits, ready.param⟩, widths⟩ own (ready.output ▸ h.covers_vec H.output le_rfl)
    (input ▸ guest :) ⟨start, .refl _ _⟩ le_rfl (fun _ _ _ _ => le_top) total
    (fun o x s D ⟨hI, hD⟩ => (call o x s D hD hI).frame fun _ _ _ next same => ⟨⟨next.1, hD.trans same⟩, next.2⟩)
    (fun x s D ⟨hI, hD⟩ => (qcall x s D hD hI).frame (fun _ _ _ next same => ⟨⟨next.1, hD.trans same⟩, next.2⟩)
      fun _ _ next => ⟨⟨next.1, hD⟩, next.2⟩) ?_
  rintro a x F κ s D j _ - hR ⟨hI, hD⟩ steps
  have written := ((h.step hD (holds s D hI)).write_vec H.output le_rfl (F.words m)).2
  rw [h.baseW hD, ready.output, Store.ofFn_words,
    show splice 0 _ (F.words m) = F.words m from funext fun j => by simp [splice]] at written
  exact ⟨x, F, κ, hR, written, by simp only [frameSteps, Prog.hostCost_steps, Cost.zero_steps] at *; omega⟩

variable [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {G : Prog Ω' Ξ'}
  {t : List Word → Comp ar.qsig (Fin m → Word)} {T : Prices Ω' Ξ' → ℕ} {Inp : List Word → Prop}

/-- The host runs as its meaning says, the guest on qubits above those in use. It takes the time of a guest whose calls
cost `c`, and what `v` and `φ` cover. -/
public theorem runs (guest : G.Computes ar.qsig [lv'] k' t T Inp) (hi : Inp (List.ofFn (H.input.get w)))
    (hn : H.stack ≤ n) {c v φ} (covers : H.Covers E A p c v φ) :
    ((H.site E k lv).run G (H.base E)).Runs Θ p ⟨E.writes C n W, ⊤⟩ wd C
      (place (window C Q E.Q) (numQubits Q) wd (weigh (Eff.count v) 0 (H.den k' t r w)))
      fun x D j => W.Holds E.W D x.1 ∧ j + G.length ≤ frameSteps ar.qsig ℓ m A + T c + φ w + x.2 := by
  have lt : ∀ j < numQubits Q, window C Q E.Q j < wd := fun j hj => (placement_of_lt hj).ge.trans_lt (h.placed.lt j hj)
  -- The handler on the qubits of the host, which adds up the weight of its own calls.
  let J := ((H.handler r).place (window C Q E.Q) wd).weigh (Eff.count v)
  have meaning : place (window C Q E.Q) (numQubits Q) wd (weigh (Eff.count v) 0 (H.den k' t r w)) =
      (withQubits k' (simulate J k' (t (List.ofFn (H.input.get w))) (w, 0))).map
        fun y => (H.output.set y.2.1 y.1, y.2.2) := by
    have placed := simulate_place (H := H.handler r) lt k' (t (List.ofFn (H.input.get w))) w
    simp only [den, denOn, place, ← weigh_rename, rename_map, rename_withQubits, weigh_map, weigh_withQubits]
    rw [← show _ = rename (placement _ (numQubits Q) wd) _ from placed, weigh_simulate (Eff.onNames_count _)]
    simp [withQubits, J]
  refine meaning ▸ .map ((H.runs_site h ready (·.1) (J := J) (I := fun s D => W.Holds E.W D s.1)
    (φ := fun s => s.2 - φ s.1) ?widths rfl (guest.runs c _ hi).partly.forget (fun _ _ => id) h.holdsW
    ?total ?call ?qcall).mono ?post)
  case widths => simp only [guestSig, site, fun {k} (z : SizeArg R k) => (z.eval_op h).1]
  case total =>
    refine (all_simulate (I := fun _ => True) (fun o x s _ => ?_) (fun x s _ => ?_) (guest.total hi) k' trivial).total
    · exact all_map.2 (all_weigh.2 (all_rename.2 (H.callsLe_call 0 o x).total))
    · exact all_weigh.2 (all_rename.2 (H.callsLe_qcall 0 x).total)
  case call =>
    rintro o x ⟨w₁, b⟩ D hD hW
    have paid := covers.call o
    have small := (H.stack_call_le o).trans hn
    simp only [site]
    cases e : H.call o <;> rw [e] at paid small
    · obtain ⟨B, steps, paid⟩ := paid
      refine .code (ready.query ▸ h.covers_vec H.query (H.fits o)) ?_
      simp only [J, Handler.weigh, Handler.place_call, handler_call, e]
      refine .map (((H.runs_clause h hD hW ready (H.fits o) x _ small steps).weighed _ b).partly.mono ?_)
      rintro ⟨⟨y, w₂⟩, _⟩ F i ⟨⟨answer, holds, hi⟩, _, path, rfl⟩
      obtain ⟨es, path, rfl⟩ := path_rename.1 path
      obtain ⟨_, acted, same⟩ := path_map.1 path
      have := paid r x w₁ es w₂ ((Prod.mk.inj same).2 ▸ acted)
      exact ⟨answer, holds, by simp only [Trace.weight_rename] at *; omega⟩
    · refine .same (.weigh ⟨‹_›, ‹_›, by rw [Handler.place_call, handler_call, e]; rfl⟩ _) ⟨hW, ?_⟩
      simp only [CoversCall, Eff.count] at *; omega
  case qcall =>
    rintro x ⟨w₁, b⟩ D hD hW
    have small := (H.stack_qcall_le x).trans hn
    refine .qcode (.congr (((H.runs_qcall h hD hW x small).weighed (Eff.count v) b).partly.mono ?_)
      (congrArg _ ((congrArg (rename · _) (liftAbove_comp_block ..).symm).trans (rename_rename ..).symm))) rfl
      ⟨hW, by simp⟩
    rintro ⟨w₂, _⟩ F i ⟨⟨holds, hi⟩, _, path, rfl⟩
    obtain ⟨es, path, rfl⟩ := path_rename.1 path
    have := covers.qcall x r w₁ es _ path
    exact ⟨holds, by simp only [Trace.weight_rename] at *; omega⟩
  case post =>
    rintro y D j ⟨x, _, κ, ⟨F, κ', ⟨result, time⟩, rfl, steps, -⟩, holds, owed⟩
    exact ⟨(show y.1 = _ from result) ▸ holds, by simp at time owed ⊢; omega⟩

end Host

end Crypto.Lang
