/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Bennett.Blocks
public import Crypto.Circuit.Bennett.Args
public import Crypto.Circuit.Expr
import Crypto.Util.ByRecursor
import Crypto.Words.Memory

/-! # The reversible compiler

Overwritten values are kept on garbage wires; the circuit acts on the garbage, a control wire and the variables. -/

namespace Crypto.Lang

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {C R W R' W' Γ : Ctx} {Q T : List Shape} {s t : Shape}
  {k k' : Kind} {n : ℕ}

/-- A circuit on garbage, a control wire and `Q`. -/
public structure Forward (Θ : QSig Ω Ξ) (C : Ctx) (Q : List Shape) : Type 1 where
  G : Shape
  size : Sz C [] G.size
  circ : Circ Θ C (G :: .one :: Q)
  plain : circ.plain

/-- A circuit that computes a value on the wires `t` and leaves garbage. -/
public structure Value (Θ : QSig Ω Ξ) (C : Ctx) (Q : List Shape) (t : Shape) : Type 1 where
  ne : t ≠ .one
  len : Sz C [] t.size
  G : Shape
  size : Sz C [] G.size
  circ : Circ Θ C (t :: G :: Q)
  plain : circ.plain

attribute [simp] Forward.plain Value.plain

/-- A word. -/
@[expose] public def Value.word (e : QExp C Q) : Value Θ C Q .qword :=
  let A := e.value
  ⟨nofun, .lit _, A.G, .lit _, A.circ.lift, by simp [A.plain]⟩

namespace Forward

/-- Nothing. -/
@[expose] public def skip : Forward Θ C Q := ⟨.bits 0, .lit _, .skip, rfl⟩

/-- One after the other. -/
@[expose] public def seq (A B : Forward Θ C Q) : Forward Θ C Q :=
  ⟨.prod A.G B.G, A.size.add B.size, .seq (.part .fst A.circ) (.part (.snd A.size) B.circ),
    by simp [Circ.part]⟩

/-- A choice on a classical condition, or on a word on wires. -/
@[expose] public def ite (ctl : Bool) (A B : Bool → Forward Θ C Q) : Cond C [] ⊕ Bool × QExp C Q → Forward Θ C Q
  | .inl c => ⟨.prod (A ctl).G (B ctl).G, (A ctl).size.add (B ctl).size,
      .ite c (.part .fst (A ctl).circ) (.part (.snd (A ctl).size) (B ctl).circ), by simp [Circ.part]⟩
  | .inr (pol, e) =>
    let z : Sz C [] (Shape.prod .one (A true).G).size := (Sz.lit 1).add (A true).size
    let T := e.test
    ⟨.prod (.prod .one T.G) (.prod (.prod .one (A true).G) (.prod .one (B true).G)),
      (Sz.lit _).add (z.add ((Sz.lit 1).add (B true).size)),
      .branch ctl z (if pol then T.circ.lift else .seq T.circ.lift (.x (.var .z))) (A true).circ (B true).circ,
      by cases ctl <;> cases pol <;> simp [Circ.branch, T.plain, Circ.gate₁, Circ.cnot, Circ.ccx]⟩

/-- Compute a value; assign it to the wires `p` if `move`, else add it to them. -/
@[expose] public def store (V : Value Θ C Q t) (p : Wires C [] Q t) (move ctl : Bool) : Forward Θ C Q :=
  ⟨.prod t V.G, V.len.add V.size, .store V.len V.circ p (.update V.ne V.len move ctl), by simp [Circ.store]⟩

/-- The same for a word; one that is already on other wires is not copied first. -/
@[expose] public def storeWord (p : Wires C [] Q .qword) (move ctl : Bool) : QExp C Q → Forward Θ C Q
  | .wire q =>
    if h : q.apart? p then
      have h (r w) : (q.span r w).Apart (p.span r w) := Wires.apart_of_apart? h
      match move with
      | true => ⟨.qword, .lit _, .invoke
          ⟨.nil, .nil, .cons (.var .z) (.cons q.up.up (.cons p.up.up (.cons (.var (.s .z)) .nil)))⟩
          (fun r w => Args.Distinct.apart (by simpa [Args.Distinct] using h r w)) (.copyWord ctl),
          by cases ctl <;> rfl⟩
      | false => ⟨.bits 0, .lit _, (Circ.update (t := .qword) nofun (.lit _) false ctl).subst
          (.cons q.up.up (.cons p.up.up (.cons (.var (.s .z)) .nil)))
          fun r w => by simpa [Args.Distinct] using h r w, by simp⟩
    else store (.word (.wire q)) p move ctl
  | e => store (.word e) p move ctl

/-- Compute a value on new wires, on which `A` goes on. -/
@[expose] public def declare (V : Value Θ C Q t) (A : Forward Θ C (t :: Q)) : Forward Θ C Q :=
  let z : Sz C [] (Shape.prod t V.G).size := V.len.add V.size
  ⟨.prod (.prod t V.G) A.G, z.add A.size, .declare V.len z V.circ A.circ, by simp [Circ.declare]⟩

end Forward

namespace Modes

/-- The wires of the variables marked by `β`, found by `ι`, followed by `σ`. -/
@[expose] public def extend {T' : List Shape} (σ : Args (Var Q) T') :
    {Γ : Ctx} → (β : Modes Γ) → (∀ {s}, Var (β.qu T) s → Var Q s) → Args (Var Q) (β.qu T')
  | _, nil, _ => σ
  | _, cons false β, ι => extend σ β ι
  | _, cons true β, ι => .cons (ι .z) (extend σ β fun v => ι v.s)

/-- A variable moved behind those marked by `β`. -/
@[expose] public def insert (β : Modes Γ) (s : Shape) (T : List Shape) : Args (Var (s :: β.qu T)) (β.qu (s :: T)) :=
  β.extend (.cons .z (((Args.vars T).map fun v => β.qlift v).map .s)) .s

theorem toList_extend {T' : List Shape} (σ : Args (Var Q) T') (β : Modes Γ) (ι : ∀ {s}, Var (β.qu T) s → Var Q s) {d}
    (h : ∀ s (v : Var _ s), (ι v).ix = d + v.ix) :
      (β.extend σ ι).toList Var.ix = .range' d β.count ++ σ.toList Var.ix := by
  induction β generalizing d with
  | nil => rfl
  | cons b β ih =>
    cases b
    · exact ih _ h
    · simp [extend, h, ih (fun v => ι v.s) (d := d + 1) fun _ _ => by simp [h, Nat.add_assoc, Nat.add_comm],
        List.range'_succ]

theorem nodup_insert (β : Modes Γ) : ((β.insert s T).toList Var.ix).Nodup := by
  have (Γ') (σ : Args (Var T) Γ') : (σ.map (B := Var (β.qu T)) fun v => β.qlift v).toList Var.ix =
      (σ.toList Var.ix).map (· + β.count) := by induction σ <;> simp [*]
  rw [insert, toList_extend (d := 1) _ _ _ fun _ _ => Nat.add_comm ..]
  simp only [Args.toList, Args.toList_ix_map_s, this, Args.toList_ix_vars, List.nodup_append, List.nodup_cons,
    (List.nodup_range.map (add_left_injective _)).map (add_left_injective 1), List.mem_range'_1,
    List.mem_cons, List.mem_map, and_true, Var.ix]
  exact ⟨List.nodup_range' .., by simp, by rintro a ⟨_, _⟩ b (rfl | ⟨_, ⟨_, _, rfl⟩, rfl⟩) <;> omega⟩

end Modes

/-- The circuit with the first variable after the control moved behind those marked by `β`. -/
@[expose] public def Forward.insert (β : Modes Γ) (A : Forward Θ C (β.qu (s :: T))) : Forward Θ C (s :: β.qu T) :=
  ⟨A.G, A.size, A.circ.on (.cons .z (.cons (.s .z) (((β.insert s T).map .s).map .s)))
    (by simpa using (β.nodup_insert.map (add_left_injective 1)).map (add_left_injective 1)), by simp [Circ.on]⟩

/-- A size passed as an argument. -/
@[expose] public def ReadArg.size {m : ℕ} : ReadArg R [] n (.nat m) → Sz R [] m
  | fix (.r ⟨v, .nil⟩) => .var v
  | _ => .lit m

/-- The same register or variable. -/
@[expose] public def Place.same : {k k' : Kind} → Place R W Γ k → Place R W Γ k' → Bool
  | _, _, ⟨v, .nil⟩, ⟨v', .nil⟩ => v.ix == v'.ix
  | _, _, _, _ => false

public theorem Place.get_eq_of_same {p p' : Place R W Γ k} (h : p.same p') (r w g) : p.get r w g = p'.get r w g := by
  have : p.v.ix = p'.v.ix ∧ p.path.offset r w = p'.path.offset r w := by
    obtain ⟨_, _ | _⟩ := p <;> obtain ⟨_, _ | _⟩ := p' <;> simp_all [same]
  exact Kind.ext_flat fun j hj => by rw [p.flat_get _ hj, p'.flat_get _ hj, this.1, this.2]

variable {β : Modes R} (hβ : β.Valid W)

/-- What is added to `p`, if the expression has the form `p ⊕ e`. -/
@[expose] public def WExp.delta (p : Place R W W .word) : (e : WExp R W) → e.Static β →
    Option {d : WExp R W // d.Static β ∧ ∀ r w, e.eval r w = BitVec.xor (p.get r w w) (d.eval r w)}
  | op .xor (get (.w p')) d, hs =>
    if h : p'.same p then some ⟨d, hs.2.1, fun r w => congrArg (BitVec.xor · _) (Place.get_eq_of_same h r w w)⟩
    else none
  | _, _ => none

by_recursor
/-- A value computed on wires. -/
@[expose] public def Exp.value : {k : Kind} → (e : Exp R W k) → e.Static β → Value Θ β.cl (β.wires W) k.wires
  | _, word e, hs => .word (e.lift hβ hs)
  | _, zero s z, _ => ⟨s.wires_ne_one, z.wires β, .bits 0, .lit _, .skip, rfl⟩
  | _, idx .., _ | _, nat _, _ => ⟨nofun, .lit _, .bits 0, .lit _, .skip, rfl⟩

/-- An assignment. -/
@[expose] public def Exp.assign (ctl : Bool) : {k : Kind} → (e : Exp R W k) → e.Static β → (p : Place R W W k) →
    p.path.Static β → Forward Θ β.cl (β.wires W)
  | _, word e, hs, p, hp => match e.delta p hs with
    | some d => .storeWord (p.toWires hβ hp) false ctl (d.1.lift hβ d.2.1)
    | none => .storeWord (p.toWires hβ hp) true ctl (e.lift hβ hs)
  | _, e, hs, p, hp => .store (e.value hβ hs) (p.toWires hβ hp) true ctl

/-- The sizes in the scope of a classical variable, outside it. -/
@[expose] public def Exp.sizes (β : Modes R) :
    {k : Kind} → Exp R W k → ∀ {m}, Ref (k :: β.cl) [] (.nat m) → Sz β.cl [] m
  | _, nat z, _, .r .z => z.stage β
  | _, _, _, .r (.s v) => .var v

public theorem ReadArg.base_ne_one (a : ReadArg R W n k) : a.base ≠ .one := by
  have ne (k : Kind) : k.wires ≠ .one := by cases k <;> first | exact Shape.wires_ne_one _ | exact nofun
  cases a; exacts [ne _, ne _, ne _, nofun]

public theorem Args.spare_ne_one (σ : Args (ReadArg R W n) R') (seen) : σ.spare β seen ≠ .one := by
  cases σ <;> exact nofun

/-- Copy `p` if there is room for it. -/
@[expose] public def Circ.copyIf (ne : t ≠ .one) (z : Sz C [] t.size) :
    (b : Bool) → (b = true → Wires C [] Q t) → Circ Θ C (.onlyIf b t :: Q)
  | true, p => .onWires₁ (p rfl) (.xorCells ne z)
  | false, _ => .skip

by_recursor
/-- Copy the variables that are passed again. -/
@[expose] public def Args.copies : {R' : Ctx} → (σ : Args (ReadArg R W n) R') → σ.All (ReadArg.Static β) →
    (seen : List ℕ) → Circ Θ β.cl (σ.spare β seen :: β.wires W)
  | _, nil, _, _ => .skip
  | _, cons a σ, h, seen => .seq
      (.part .fst (.copyIf a.base_ne_one (a.baseSize β) (a.repeated β seen) fun hb =>
        a.baseWires hβ h.1 (Bool.and_eq_true_iff.1 hb).1))
      (.part (.snd (a.spareSize β _)) (σ.copies h.2 _))

public theorem Args.plain_copies (σ : Args (ReadArg R W n) R') (h seen) : (σ.copies (Θ := Θ) hβ h seen).plain := by
  have slot {t} (ne z b p) : (Circ.copyIf (Θ := Θ) (C := β.cl) (Q := β.wires W) (t := t) ne z b p).plain := by
    cases b <;> rfl
  induction σ generalizing seen <;> simp [copies, Circ.part, *]

/-- The scope of a classical variable. -/
@[expose] public def Forward.letR (e : Exp R W k) (hs : e.Static β) (h : e.quantum β = false)
    (A : Forward Θ (k :: β.cl) Q) : Forward Θ β.cl Q :=
  ⟨A.G, A.size.bind (e.sizes β), .letR (e.stage hβ hs h) A.circ, A.plain⟩

section
variable {Q' : List Shape} (σ : LoopArgs R W Q n R' W' Q') (h : σ.Static β) (a : ∀ r w i, (σ.at i).Apart r w)
  (A : Forward Θ (σ.r.modes β).cl ((σ.r.modes β).wires W'))

/-- The size of the callee's garbage, in the caller's sizes. -/
@[expose] public def Forward.outerSize : Sz β.cl [] A.G.size :=
  A.size.bind fun | .r v => ((σ.r.clArgs hβ h.1).get v).size

/-- The copies of the variables that are passed again. -/
@[expose] public def LoopArgs.copies : Value Θ β.cl (β.wires W) (σ.r.spare β []) :=
  ⟨σ.r.spare_ne_one _, σ.r.spareSize β [], .bits 0, .lit _, (σ.r.copies hβ h.1 []).skip₁,
    by simp [Circ.skip₁, Args.plain_copies]⟩

/-- A call, with the arguments of round `i`. -/
@[expose] public def Forward.invoke (i : Fin n) : Forward Θ β.cl (β.wires W) := .declare (σ.copies hβ h)
  ⟨A.G, A.outerSize hβ σ h, .invoke ((σ.stage hβ h (.fix (.var .z))).at i)
    (fun c w => σ.apart_stage hβ h _ a (fun _ => rfl) c w i) A.circ, by simp⟩

/-- A loop; each round has its own garbage. -/
@[expose] public def Forward.each (c : Sz R W n) : Forward Θ β.cl (β.wires W) :=
  .declare (σ.copies hβ h) ⟨.vec n A.G, (c.stage β).mul (A.outerSize hβ σ h), .each (c.stage β)
    (σ.stage hβ h (.cur true (.var .z) { z := A.outerSize hβ σ h })) (σ.apart_stage hβ h _ a fun _ => rfl) A.circ,
    by simp⟩

end

namespace Stmt

variable (ξ : Θ.Lift Θ')

public theorem le_of_words {a m m' : ℕ} (h : a = words m) (e : m' = m) : m' ≤ a * wordBits :=
  h ▸ e ▸ le_words_mul m

by_recursor
/-- The circuit; if `ctl`, it changes the variables only where the control is set. -/
@[expose] public def bennett : {R W : Ctx} → {Q : List Shape} → (S : Stmt Θ R W Q) → (β : Modes R) → β.Valid W →
    S.Oblivious ξ β → (ctl : Bool) → Forward Θ' β.cl (β.wires W)
  | _, _, _, skip, _, _, _, _ => .skip
  | _, _, _, seq S T, β, hβ, h, ctl => .seq (S.bennett β hβ h.1 ctl) (T.bennett β hβ h.2 ctl)
  | _, _, _, set p e, _, hβ, h, ctl => e.assign hβ ctl h.2 p h.1
  | _, _, _, ite c S T, β, hβ, h, ctl => .ite ctl (S.bennett β hβ h.2.1) (T.bennett β hβ h.2.2) (c.stage hβ h.1)
  | _, _, _, letR e S, β, hβ, h, ctl =>
    if hq : e.quantum β then
      .declare (e.value hβ h.1) (S.bennett (.cons true β) (hβ.consR fun _ => by cases e <;> trivial) (hq ▸ h.2) ctl)
    else
      .letR hβ e h.1 (Bool.eq_false_iff.2 hq)
        (S.bennett (.cons false β) (hβ.consR nofun) (Bool.eq_false_iff.2 hq ▸ h.2) ctl)
  | _, _, _, letW e S, β, hβ, h, ctl => .declare (e.value hβ h.1) ((S.bennett β (hβ.consW h.2.1) h.2.2 ctl).insert β)
  | _, _, _, invoke σ a S, _, hβ, h, ctl => .invoke hβ σ.once h.1 (fun r w i => (σ.once_at i).symm ▸ a r w)
      (S.bennett _ (σ.once.r.valid_modes hβ σ.once.w) h.2 ctl) 0
  | _, _, _, each c σ a S _, _, hβ, h, ctl => .each hβ σ h.1 a (S.bennett _ (σ.r.valid_modes hβ σ.w) h.2.1 ctl) c
  | _, _, _, call (b := b) o p ha hb za zb, β, hβ, h, ctl =>
    let o' := (ξ o).get h.2
    let x := za.stage β; let y := zb.stage β
    let x' := x.cast o'.2.1.symm; let y' := y.cast o'.2.2.1.symm
    let q := p.toWires hβ h.1
    .store (t := .vec b .qword) ⟨nofun, (y.words.cast hb.symm).mul (.lit _), _, (x'.add y').cast (by simp),
      (Circ.askWords o'.1 o'.2.2.2 (le_of_words ha o'.2.1) (le_of_words hb o'.2.2.1) x' y'
        (q.sub .fst)).swap, rfl⟩
      (q.sub (.snd ((x.words.cast ha.symm).mul (.lit _)))) true ctl
  | _, _, _, narrow .., _, _, h, _ | _, _, _, gate .., _, _, h, _ | _, _, _, qcall .., _, _, h, _
  | _, _, _, measure .., _, _, h, _ | _, _, _, fresh .., _, _, h, _ | _, _, _, prim _, _, _, h, _ => h.elim
termination_by structural _ _ _ S => S

end Stmt

end Crypto.Lang
