/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Body
import QL.Run.Long.Stack.Contents

/-! # The host answers the calls of a guest

The guest is run while the output of the rounds, the place of its result and the place of a query, `L` words each, are
sunk. At a call of the guest and at its end the words go to the stack `0`, and a small machine begins on the stacks as
they were left. -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Asm

namespace Cmd

/-- The words that are left to read go to the stack `0`. -/
@[expose] def receive : Cmd := unpackAll 0 false ⨟ clear

/-- The number `m` is put on the stack `0`, above a mark. -/
@[expose] def number (m : ℕ) : Cmd := fill 0 1 none ⨟ fill 0 m (some false)

/-- As many words as the counter says are passed over; as many as the second parameter says are to be read. -/
@[expose] def pass : Cmd := whileCount (tick ⨟ next false) ⨟ param true

end Cmd

/-- The words `ws` have arrived. -/
@[expose] def St.arrived (σ : St) (ws : List Word) : St := σ.put 0 (laid (unpack ws) ++ [none])

open Asm.Code
open Prog (Store)

variable {Ω Ξ Ω' κ : Type} {Θ : QSig Ω Ξ}

/-- The number of words of the output goes to the second register. The output, and twice as many cells behind it, are
sunk; the register `0` points to the output. -/
@[expose] def parkC : Code Ω Ξ := point 2 6 ;; point 7 6 ;; sinkCall ;; sinkC 7 ;; point 0 11

/-- The register `10` gets the number of bits of a word. -/
@[expose] def widthC : Code Ω Ξ := atom (.aset 10 (.lit 64))

/-- The query is read, the rounds are run, and their output is the answer. -/
@[expose] def serveC (w : ℕ) (R : BinaryTree) (xc : Ext Ω Ξ) (rc : Code Ω Ξ) : Code Ω Ξ :=
  (raiseC ;; (Cmd.pass.seq .receive).code w skip) ;; runC w R xc rc ;; parkC

theorem tame_parkC {w : ℕ} : Tame (21 + w) (parkC : Code Ω Ξ) := tame_short

theorem tame_widthC {w : ℕ} : Tame (21 + w) (widthC : Code Ω Ξ) := tame_short

theorem tame_serveC {w R} {xc : Ext Ω Ξ} {rc} (h : ∀ b, Tame 20 (xc b)) (hr : Tame 20 rc) :
    Tame (21 + w) (serveC w R xc rc) := (Tame.seq tame_short (tame_idle _)).seq ((tame_runC h hr).seq tame_parkC)

/-! ## Calls that are answered -/

/-- The site stands in the code for the calls of the rounds. -/
theorem sited_runC {Ωm Ξm : Type} [Fintype Ωm] [DecidableEq Ωm] [Fintype Ξm] [DecidableEq Ξm] {s : Site Ω Ξ Ωm Ξm}
    {w R rc} {xc : Prog Ωm Ξm → Ext Ω Ξ} (calls : ∀ b, Sited s (xc · b)) : Sited s fun A => runC w R (xc A) rc :=
  have act a : Sited s fun A => actC w (xc A) rc a := by
    cases a
    case ext b => exact .seq .const (.seq .const (.seq (calls b) .const))
    all_goals exact .const
  .seq .const (.seq (.host fun a => .code (.seq (.seq .const (act a.1)) .const)) (.seq .const (act _)))

section
variable [Fintype Ω'] [DecidableEq Ω'] (w m : ℕ) (R : κ → BinaryTree) (xc : κ → Ext Ω Ξ) (rc : Code Ω Ξ) (a₀ a₁ : κ)
  (x : Wiring Ω Ω' κ) (G : Prog Ω' Empty)

/-- The small machines `R a`, whose own calls are answered by `xc a`, give the input of `G` (`a₀`), answer its calls,
and turn its result into the output (`a₁`); `R a₀` is told `m`. -/
abbrev servingC : Code Ω Ξ :=
  (startC w ;; (Cmd.number m).code w skip) ;; runC w (R a₀) (xc a₀) rc ;; (parkC ;; widthC) ;;
    (x.site fun a => serveC w (R a) (xc a) rc).run G (.reg 11) ;;
    (raiseC ;; Cmd.receive.code w skip) ;; runC w (R a₁) (xc a₁) rc ;; finishC

@[inherit_doc servingC, expose, irreducible]
def servingProgram : Prog Ω Ξ := (servingC w m R xc rc a₀ a₁ x G).assemble

variable {w m R xc rc a₀ a₁ x G}

theorem tame_servingC (h : ∀ a b, Tame 20 (xc a b)) (hr : Tame 20 rc) :
    Tame (21 + w) (servingC w m R xc rc a₀ a₁ x G) :=
  (tame_startC.seq (tame_idle _)).seq <| (tame_runC (h _) hr).seq <| (tame_parkC.seq tame_widthC).seq <|
    (Wiring.tame_site fun _ => tame_serveC (h _) hr).seq <| (Tame.seq tame_short (tame_idle _)).seq <|
    (tame_runC (h _) hr).seq tame_short

theorem classical_servingProgram (hx : ∀ a b, (xc a b).Classical) (hr : rc.Classical)
    (hG : G.Classical) : (servingProgram w m R xc rc a₀ a₁ x G).Classical := by
  have run a := avoids_runC (w := w) (c := R a) (hx a) hr
  unfold servingProgram
  refine Code.Classical.assemble ⟨⟨avoids_startC .., avoids_idle ..⟩, run _, by simp [parkC, widthC],
    Classical.host rfl hG fun o => ?_, by simp [avoids_idle], run _, by simp⟩
  cases e : x.names o <;> simp [Wiring.site, e, serveC, parkC, avoids_idle, run]

theorem length_servingProgram (h : ∀ a b, Tame 20 (xc a b)) (hr : Tame 20 rc) (short : rc.length ≤ 1) {n : κ → ℕ}
    (part : ∀ a, bodyConst w (R a) + ((xc a false).length + (xc a true).length) ≤ n a) :
    (servingProgram w m R xc rc a₀ a₁ x G).length ≤
      20 * (w + 1) * m + n a₀ + n a₁ + G.length + ∑ o, (x.names o).elim 1 n := by
  have text := (tame_servingC (w := w) (m := m) (R := R) (a₀ := a₀) (a₁ := a₁) (x := x) (G := G) h
    hr).length_assemble_le
  have start := length_startC (Ω := Ω) (Ξ := Ξ) (w := w)
  have run a := (length_runC (w := w) (c := R a) (xc := xc a) short).trans (part a)
  have idle (c : Cmd) := Cmd.length_code (Ω := Ω) (Ξ := Ξ) (w := w) (g := skip) c
  have told : ((Cmd.number m).code w skip : Code Ω Ξ).length ≤ 20 * (w + 1) * (m + 2) :=
    (idle _).trans (by simp [Cmd.number, Cmd.fill, Cmd.size, Cmd.size_times]; nlinarith)
  have received : (Cmd.receive.code w skip : Code Ω Ξ).length ≤ 4000 * (w + 1) := (idle _).trans (by
    simp [Cmd.receive, Cmd.unpackAll, Cmd.pushBit, Cmd.size, Cmd.size_times]; omega)
  have parked : (parkC : Code Ω Ξ).length ≤ 200 * (w + 1) := by
    simp only [parkC, Code.length, length_sinkCall, length_sinkC]
    omega
  have served a : (serveC w (R a) (xc a) rc).length ≤ n a := by
    have := (idle .pass).trans (show _ ≤ 50 * (w + 1) by simp only [Cmd.pass, Cmd.size]; omega)
    have := run a
    simp only [serveC, Cmd.code, Code.length, length_raiseC] at *
    omega
  have handlers : ∑ o, ((x.site fun a => serveC w (R a) (xc a) rc).h o).length ≤ ∑ o, (x.names o).elim 1 n :=
    Finset.sum_le_sum fun o _ => by cases e : x.names o <;> simp [Wiring.site, e, Code.length, served]
  have := run a₀
  have := run a₁
  rw [servingProgram]
  refine text.trans ?_
  simp only [Code.length, length_raiseC, length_sinkC, widthC, Finset.univ_eq_empty, Finset.sum_empty,
    mul_add] at *
  omega

variable (w m R xc rc a₀ a₁ x) in
/-- One text for all guests. -/
@[expose] def servingHost : HostProgram Ω' Empty Ω Ξ :=
  (((startC w ;; (Cmd.number m).code w skip).mapNames .inl id ;; (runC w (R a₀) (xc a₀) rc).mapNames .inl id ;;
    (parkC ;; widthC).mapNames .inl id ;; call (.inr 0) (.reg 11) ;; ((raiseC ;; Cmd.receive.code w skip) ;;
      runC w (R a₁) (xc a₁) rc ;; finishC).mapNames .inl id : Code (Ω ⊕ Fin 1) Ξ)).hostText
    (x.site fun a => serveC w (R a) (xc a) rc) .guest

theorem plug_servingHost : (servingHost w m R xc rc a₀ a₁ x).plug G = servingProgram w m R xc rc a₀ a₁ x G := by
  unfold servingProgram
  exact (plug_hostText ..).trans (congrArg assemble (by simp only [plug_seq, plug_mapNames]; rfl))

theorem isHost_served : Machine.IsHost (servingProgram w m R xc rc a₀ a₁ x) :=
  ⟨servingHost w m R xc rc a₀ a₁ x, trivial, fun _ => plug_servingHost.symm⟩

theorem isHost_serving {Ωm Ξm : Type} [Fintype Ωm] [DecidableEq Ωm] [Fintype Ξm] [DecidableEq Ξm] {s : Site Ω Ξ Ωm Ξm}
    {xc : Prog Ωm Ξm → κ → Ext Ω Ξ} (calls : ∀ a b, Sited s (xc · a b)) :
    Machine.IsHost fun A => servingProgram w m R (xc A) rc a₀ a₁ x G := by
  unfold servingProgram
  refine Sited.isHost (.seq .const (.seq (sited_runC (calls _)) (.seq .const (.seq (.host fun o => ?_)
    (.seq .const (.seq (sited_runC (calls _)) .const))))))
  simp only [Wiring.site]
  cases x.names o
  exacts [.same _, .code (.seq .const (.seq (sited_runC (calls _)) .const))]

end

namespace Dims

variable {d : Dims} {g : Code Ω Ξ} {s : State} {σ : St} {Sx : ℕ} {o : List Bool}
  {ws : List Word} {C D : Store}

namespace Tr

private theorem pass {u} (cnt : s.cnt = u.length) (inp : s.inp = u ++ ws) (low : s.low = false) :
    d.Tp g Θ .pass s (3 * u.length + d.L + 2) fun s' =>
      s'.st = s.st ∧ s'.cap = s.cap ∧ s'.out = s.out ++ u ∧ s'.cnt = d.L ∧ s'.inp = ws ∧ s'.low = false := by
  let I n (s' : State) := ∃ v r : List Word, v ++ r = u ∧ n = r.length ∧ s'.st = s.st ∧ s'.cap = s.cap ∧
    s'.out = s.out ++ v ∧ s'.cnt = n ∧ s'.inp = r ++ ws ∧ s'.low = false
  refine use (whileCount (k := 2) (n := u.length) I (fun _ _ ⟨_, _, h⟩ => h.2.2.2.2.2.1) ?_
    ⟨[], u, rfl, rfl, rfl, rfl, by simp, cnt, inp, low⟩) ?_
  · rintro n ⟨st, cap, x, y, out, cnt, inp, low⟩ ⟨v, _ | ⟨b, r⟩, all, ⟨⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact seq (tick (next rfl ⟨v ++ [b], r, by simp [← all], rfl, rfl, rfl, by simp, rfl, rfl, rfl⟩))
  · rintro s' ⟨v, _ | _, all, ⟨⟩, st, cap, out, -, inp, low⟩
    exact le (param (b := true) ⟨st, cap, by simpa [← all] using out, rfl, inp, low⟩) (by simp; omega)

private theorem receive (st : s.st = σ) (cnt : s.cnt = d.L) (inp : s.inp = ws) (whole : ws.length = d.L)
    (low : s.low = false) (short : s.out.length ≤ 2 * d.L) (room : (σ 0).length + (64 * d.L + 1) ≤ s.cap) :
    d.Tp g Θ .receive s (403 * d.L + 470) fun s' => Holds (σ.arrived ws) s' ∧ s'.out = [] := by
  refine seq (unpackAll d.w.zero_le cnt (inp ▸ whole) low (.inl (by simpa [st] using room)) fun _ _ _ => ?_)
  exact le (k₁ := 3 * d.L + 1) (le (clear ⟨⟨by simp [st, inp, St.arrived], rfl⟩, rfl⟩) (by simp [inp, whole]; omega))

end Tr

/-- The input and the number `m` are laid on the stacks. -/
theorem run_told (fit : d.Suits Sx) (told : d.told = d.L) (reads : Lies (Prog.memOf d.whole) 0 d.input) {m}
    (high : 64 * d.input.length + d.L + m + 3 ≤ d.Y) :
    d.zone.Exec Θ (startC d.w ;; (Cmd.number m).code d.w g) d.first
      ((501 * (1 + 64 * d.input.length + d.L) + (m + 3)) * d.unit)
      (d.Stores ((firstSt d.input d.L).put 0 (.replicate m (some false) ++ [none]))) := by
  refine .seq ((run_startC fit told reads).mono (fun _ C ⟨s, r, out, holds⟩ => ?_) le_rfl)
    (Nat.mul_le_mul_right _ le_self_add)
  have number : d.Tp g Θ (.number m) s (m + 3) fun s' => Holds ((firstSt d.input d.L).put 0
      (.replicate m (some false) ++ [none])) s' ∧ s'.out = [] :=
    .seq (Tr.fill d.w.zero_le (m := m) (.fresh (by simp [holds.1, firstSt]; omega) out holds.2) fun _ _ room =>
      .le (Tr.fill d.w.zero_le (n := m) (m := 0) (by rw [Nat.zero_add]; exact room) fun _ _ _ =>
          ⟨⟨by simp [holds.1], holds.2⟩, out⟩))
  exact (number C r).mono (fun _ _ ⟨s, r, holds, out⟩ => ⟨s, r, out, holds⟩)
    (by rw [Nat.add_mul _ (m + 3), Nat.add_sub_cancel_left])

variable (d) in
/-- The rounds have ended with the output `o` of `L` words above the stacks `σ`, and the area is sunk. -/
@[expose] def Parked (o : List Bool) (σ : St) (D : Store) : Prop :=
  ∃ s C D₀ ws, d.Rep s C ∧ (s.st = σ ∧ s.out = pack o ∧ (σ 0).length + (64 * d.L + 1) ≤ s.cap) ∧
    s.out.length = d.L ∧ s.cnt = d.L ∧ Sunk (d.row s.cap) (d.L + 2 * d.L + 1) C D₀ ∧ Wrote D₀ d.L (2 * d.L) ws D ∧
    ∀ v, d.L + 2 * d.L + 1 ≤ v → D.mem v = D₀.mem v

theorem run_parkC {L} (r : Rep { d with L } s C) (h : Halted o σ s) (len : o.length = 64 * d.L) :
    d.zone.Exec Θ parkC C (32 * d.L + 15) fun D => d.Parked o σ D ∧ D.aregs 0 = 0 := by
  have out := h.out
  have words : s.out.length = d.L := by rw [out, length_pack, len]; omega
  have high : (σ 0).length + (64 * d.L + 1) ≤ s.cap := len ▸ h.room
  refine .seq (.point (n := d.L) (r.written.trans words).le ?_)
  replace r : d.Rep s (C.setAddr 2 (C.aregs 6)) := { r with
    second := r.written.trans words, head j hj := (Function.update_of_ne (by omega) ..).trans (r.head j hj)
    column j hj := .of_row (d := { d with L }) rfl (r.column j hj) }
  generalize C.setAddr 2 (C.aregs 6) = C at r
  have room := high.trans r.cap
  have area := r.area_le
  refine .seq (.point (n := d.L) (r.written.trans words).le ?_)
  rw [r.written]
  refine .seq (k₁ := 10 * (2 * d.L + 1)) (((r.setCount _).sinkCall (by dsimp only; omega)).mono
    (fun _ D ⟨down, asked⟩ => ?_) (by dsimp only; omega))
  refine .seq (k₁ := 10 * d.L + 2) ((run_sinkC (n := d.L) down (by simp [words]) (by omega) (by simpa using r.zero) rfl
    (show _ ≤ d.top by dsimp only; omega) le_rfl).mono fun _ E down => ?_)
  have zero : E.aregs 11 = 0 := (down.aregs 11 (by omega)).trans (by simpa using r.zero)
  refine .le (.point zero.le ⟨⟨{ s with cnt := s.out.length }, _, E, readWords E.mem d.L (2 * d.L), r.setCount _,
    ⟨h.holds.1, out, high⟩, words, words, ?_,
    ⟨length_readWords .., by simp [Lies], rfl, fun a ha => by simp [ha], fun _ _ => rfl⟩, fun _ _ => rfl⟩,
    by simp [zero]⟩)
  convert down using 1
  simp only [words]; omega

theorem Parked.taller {k y y'} (h : (d.tall k y).Parked o σ D) (le : y ≤ y') : (d.tall k y').Parked o σ D :=
  have ⟨s, C, D₀, ws, r, more⟩ := h
  ⟨s, C, D₀, ws, r.taller le, more⟩

namespace Parked

variable (h : d.Parked o σ D)
include h

theorem reads : onArea.Reads (.reg 11) D 0 d.L d.L 0 d.L ∧ Lies D.mem 0 (pack o) ∧ 64 * d.L + 70 ≤ d.top := by
  obtain ⟨s, C, D₀, ws, r, ⟨-, out, room⟩, words, cnt, down, wrote, -⟩ := h
  have kept a (ha : a = 6 ∨ a = 7 ∨ a = 11 := by decide) : D.aregs a = C.aregs a :=
    (wrote.aregs a (by omega)).trans (down.aregs a (by omega))
  have six := (kept 6).trans (r.written.trans words)
  refine ⟨⟨(kept 11).trans r.zero, six, (kept 7).trans (r.cnt.trans cnt), rfl, six⟩,
    out ▸ lies_iff.2 fun i hi => ?_, ?_⟩
  · rw [Nat.zero_add, wrote.below i (words ▸ hi), down.mem, Function.comp, sink_of_lt (by omega), lies_iff.1 r.out i hi]
  · have := room.trans r.cap
    have := r.area_le
    omega

theorem run_widthC : d.zone.Exec Θ widthC D 1 fun E => d.Parked o σ E ∧ E.aregs 10 = 64 :=
  have ⟨s, C, D₀, ws, r, left, len, cnt, down, wrote, above⟩ := h
  .aset (show 64 ≤ d.top from le_trans (by omega) h.reads.2.2) ⟨⟨s, C, D₀, ws, r, left, len, cnt, down,
    { wrote with aregs a ha := (Function.update_of_ne ha.2.2 ..).trans (wrote.aregs a ha) }, above⟩, rfl⟩

/-- Words `ws` have been written, as the result of the guest (`k = 0`) or as a query (`k = L`); they are received. -/
private theorem raise {k} (hk : k ≤ d.L) (whole : ws.length = d.L) :
    d.zone.Exec Θ raiseC (D.write (d.L + k) ws) (24 * d.L + 9) fun E =>
      ∃ (s : State) (u v : List Word), d.Rep s E ∧ u.length = k ∧ s.st = σ ∧ s.cnt = d.L ∧ s.inp = u ++ (ws ++ v) ∧
      v.length = d.L - k ∧ s.low = false ∧ s.out.length = d.L ∧ (σ 0).length + (64 * d.L + 1) ≤ s.cap := by
  obtain ⟨s, C, D₀, old, r, ⟨st, -, high⟩, words, cnt, down, wrote, above⟩ := h
  have room := high.trans r.cap
  let E := D.write (d.L + k) ws
  have split : readWords E.mem d.L (2 * d.L) =
      readWords E.mem d.L k ++ (ws ++ readWords E.mem (d.L + k + d.L) (d.L - k)) := by
    rw [show 2 * d.L = k + (d.L + (d.L - k)) by omega, readWords_add, readWords_add]
    congr 2
    exact (congrArg _ whole.symm).trans (readWords_writeAt ..)
  rw [← words] at down above
  refine (r.raise (n := 2 * s.out.length) (ws := readWords E.mem d.L (2 * d.L)) (E := E) (by omega) down
    ⟨by simp [words], by simp [Lies, words, E], wrote.regs, wrote.aregs, fun v hv =>
      (writeAt_outside _ _ _ (.inl (by omega))).trans (wrote.below v (words ▸ hv))⟩ fun v hv =>
      (writeAt_outside _ _ _ (.inr (by omega))).trans (above v hv)).mono (fun _ F rep => ?_) (by omega)
  exact ⟨_, _, _, rep, length_readWords .., st, cnt, split, length_readWords .., rfl, words, high⟩

variable (whole : ws.length = d.L)
include whole

/-- A query has arrived. -/
theorem run_asked : d.zone.Exec Θ (raiseC ;; (Cmd.pass.seq .receive).code d.w g) (D.write (d.L + d.L) ws)
    ((410 * d.L + 480) * d.unit) (d.Stores (σ.arrived ws)) := by
  have ten := ten_le (d := d)
  refine .seq ((h.raise le_rfl whole).mono (fun _ E ⟨s, u, v, r, len, st, cnt, inp, over, low, out,
    room⟩ => ?_) le_rfl) (by nlinarith)
  obtain rfl := List.eq_nil_of_length_eq_zero (over.trans d.L.sub_self)
  refine ((Tr.use (k := 407 * d.L + 474) (Tr.pass (cnt.trans len.symm) inp low)
    fun s' ⟨st', cap, out', cnt, inp, low⟩ => (Tr.receive (st'.trans st) cnt (by simpa using inp) whole
      low (by simp [out', out, len]; omega) (cap ▸ room)).le) E r).mono (fun _ _ ⟨s, r, holds, out⟩ =>
    ⟨s, r, out, holds⟩) ?_
  have : 24 * d.L + 9 ≤ (3 * d.L + 6) * d.unit := by nlinarith
  rw [show 410 * d.L + 480 = 407 * d.L + 474 + (3 * d.L + 6) by omega, Nat.add_mul _ (3 * d.L + 6)]
  omega

/-- The result has arrived. -/
theorem run_ended : d.zone.Exec Θ (raiseC ;; Cmd.receive.code d.w g) (D.write d.L ws)
    ((410 * d.L + 480) * d.unit) (d.Stores (σ.arrived ws)) := by
  have ten := ten_le (d := d)
  refine .seq ((h.raise (k := 0) d.L.zero_le whole).mono (fun _ E ⟨s, u, v, r, len, st, cnt, inp, _,
    low, out, room⟩ => ?_) le_rfl) (by nlinarith)
  obtain rfl := List.eq_nil_of_length_eq_zero len
  refine (Tr.receive (s := { s with inp := s.inp.take d.L, low := false }) st cnt
    (by simp [inp, ← whole]) whole rfl (by dsimp only; omega) room E (Rep.take (low ▸ r) _)).mono
    (fun _ _ ⟨s, r, holds, out⟩ => ⟨s, r, out, holds⟩) ?_
  have : 24 * d.L + 9 ≤ (7 * d.L + 10) * d.unit := by nlinarith
  rw [show 410 * d.L + 480 = 403 * d.L + 470 + (7 * d.L + 10) by omega, Nat.add_mul _ (7 * d.L + 10)]
  omega

end Parked

end Dims

end QL.Tape
