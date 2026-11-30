/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Sim.Plain
public import QL.Quantum.Ops.Finite
public import QL.Quantum.Ops.Sockets
public import QL.Quantum.Registers.Tape
public import QL.Quantum.Stages.Rules.Basic

/-! # Terms that describe long circuits

An `Op` is a circuit, an exchange of two cells or a measurement. An `Ins` names the trash cell on top by the head of
the stack: it is a small circuit on the local tapes, an exchange of a local tape with a cell, a move of the head, or a
measurement. A `Tm` describes a long list of them; `call` computes a further term when it is needed. -/

public section

namespace QL

open QL.BinaryTree

/-- Where a qubit lies. -/
inductive Zone : Type
  | loc
  | work
  | trash
deriving @[expose] DecidableEq

/-- The position `s.2` of the cell `s.1`. -/
abbrev Site : Type := (Zone × ℕ) × ℕ

instance : Enc Zone := ⟨fun | .loc => nil | .work => nil ⫶ nil | .trash => nil ⫶ nil ⫶ nil⟩

instance : Enc.Injective Zone := ⟨fun a b h => by cases a <;> cases b <;> first | rfl | cases h⟩

/-- A cell. -/
abbrev Cell : Type := Zone × ℕ

/-- A wire of a local tape. -/
@[expose] def Wire.loc (w : Wire) : Site := ((.loc, w.tape), w.pos)

theorem Wire.loc_injective : Wire.loc.Injective := by
  rintro ⟨_, _⟩ ⟨_, _⟩ e; simpa [Wire.loc] using e

/-- A value is read from a cell that is not on the trash. -/
@[expose] def Site.Row (r : ℕ → Option Site) : Prop := (∀ i, ∀ s ∈ r i, s.1.1 ≠ .trash) ∧ Lined.Straight r

/-- The operations of a long circuit. -/
inductive Op : Type
  | gates (C : Circ Site)
  | swap (c c' : Cell)
  | observe (c : Cell)

namespace Op

/-- The operation on other cells. -/
@[expose] def onto (ρ : Cell → Cell) : Op → Op
  | gates C => gates (C.on (Prod.map ρ id))
  | swap c c' => swap (ρ c) (ρ c')
  | observe c => observe (ρ c)

/-- The wires on which an operation may write. -/
@[expose] def Writes : Op → Site → Prop
  | gates C, s => ∃ γ ∈ C, s ∈ γ.targets
  | swap c c', s => s.1 = c ∨ s.1 = c'
  | observe _, _ => False

/-- What the operations do; measurements are deferred, and the inverse omits them. -/
@[expose] noncomputable def ops [Extra] (defers : Prop := False) (watch : Bool := true) : Ops Op Site where
  act
    | gates C => C.act
    | swap c c' => .funLeft ℂ ℂ (· ∘ Prod.map (Equiv.swap c c') id)
    | observe _ => .id
  inv
    | gates C => [gates C.adj]
    | swap c c' => [swap c c']
    | observe _ => [gates []]
  row := Site.Row
  plain o := ∀ c, o ≠ observe c
  plain_inv := by rintro (_ | _ | _) <;> simp
  observes l r := ∃ c, l = [observe c] ∧ r = fun i => some (c, i)
  defers := defers
  writes := bif watch then some Writes else none
  writes_inv := by
    cases watch <;> rintro _ ⟨⟩
    rintro (C | _ | _) _ ⟨⟩ s hit <;> first | contradiction | exact hit | obtain ⟨_, ⟨⟩, -⟩ := hit | skip
    obtain ⟨γ, mem, hw⟩ := hit
    obtain ⟨γ₀, mem₀, back⟩ := List.mem_flatMap.1 mem
    exact ⟨γ₀, List.mem_reverse.1 mem₀, (Gate.ops Site).writes_inv _ rfl γ₀ γ back s hw⟩

end Op

/-- The steps of a long circuit. -/
inductive Ins : Type
  | gates (C : Circ Wire)
  /-- the local tape `t` is exchanged with the work cell `z` or with the trash cell under the head -/
  | swap (z : Option ℕ) (t : ℕ)
  | move (fwd : Bool)
  /-- the trash cell under the head is measured, and the head moves on -/
  | observe

namespace Ins

/-- The cell `z`, the head being at `h`. -/
@[expose] def cell (h : ℕ) : Option ℕ → Cell
  | some c => (.work, c)
  | none => (.trash, h)

/-- The head afterward. -/
@[expose] def next : Ins → ℕ → ℕ
  | move fwd, h => bif fwd then h + 1 else h - 1
  | observe, h => h + 1
  | _, h => h

/-- The operation, the head being at `h`. -/
@[expose] def op (h : ℕ) : Ins → Op
  | gates C => .gates (C.on Wire.loc)
  | swap z t => .swap (.loc, t) (cell h z)
  | move _ => .gates []
  | observe => .observe (.trash, h)

/-- The inverse; a measurement is omitted. -/
@[expose] def inv : Ins → Ins
  | gates C => gates C.adj
  | swap z t => swap z t
  | move fwd => move !fwd
  | observe => move false

/-- The inverse of the inverse: the same step without a measurement. -/
@[expose] def mute (i : Ins) : Ins := i.inv.inv

/-- The same, `s` local tapes further up, on the work cells `f c`. -/
@[expose] def onto (s : ℕ) (f : ℕ → ℕ) : Ins → Ins
  | gates C => gates (C.on (Wire.tapes (· + s)))
  | swap z t => swap (z.map f) (t + s)
  | move fwd => move fwd
  | observe => observe

/-- The same, `s` local tapes further up and `o` work cells further to the right. -/
abbrev lift (s o : ℕ) : Ins → Ins := onto s (o + ·)

theorem onto_zero {f : ℕ → ℕ} {i : Ins} (same : ∀ c t, i = swap (some c) t → f c = c) : i.onto 0 f = i := by
  rcases i with C | ⟨_ | c, t⟩ | _ | _
  · change gates (C.map (Gate.map id)) = _
    exact congrArg gates ((List.map_congr_left fun g _ => by cases g <;> simp [Gate.map]).trans C.map_id)
  · rfl
  · exact congrArg (swap · t) (congrArg _ (same c t rfl))
  all_goals rfl

@[simp] theorem lift_zero : lift 0 0 = fun i => i := funext fun _ => onto_zero fun _ _ _ => Nat.zero_add _

theorem lift_lift (s o s' o' : ℕ) (i : Ins) : lift s o (lift s' o' i) = lift (s' + s) (o + o') i := by
  rcases i with _ | ⟨_ | _, _⟩ | _ | _ <;> simp [onto, Circ.on_on, Wire.tapes, Nat.add_assoc]
  rfl

/-- With the head at `h`, the step keeps to the first `e` work cells and to the stack. -/
@[expose] def Inside [Extra] [so : Sockets] (e h : ℕ) : Ins → Prop
  | gates C => C.Ok
  | swap z _ => ∀ c ∈ z, c < e
  | move fwd => fwd = false → 0 < h
  | observe => True

/-- The head after a list of steps. -/
@[expose] def last (l : List Ins) (h : ℕ) : ℕ := l.foldl (fun h i => i.next h) h

/-- The operations of a list of steps, the head starting at `h`. -/
@[expose] def trace : List Ins → ℕ → List Op
  | [], _ => []
  | i :: l, h => i.op h :: trace l (i.next h)

/-- The action of a list of steps. -/
noncomputable abbrev run [Extra] (l : List Ins) (h : ℕ) : Amp Site →ₗ[ℂ] Amp Site := Op.ops.run (trace l h)

/-- The inverse of a list of steps. -/
@[expose] def adj (l : List Ins) : List Ins := l.reverse.map inv

theorem adj_adj {l : List Ins} : adj (adj l) = l.map mute := by simp [adj, List.map_reverse, Function.comp_def, mute]

/-- All steps keep to the first `e` work cells and to the stack. -/
@[expose] def Keeps [Extra] [so : Sockets] (e : ℕ) : List Ins → ℕ → Prop
  | [], _ => True
  | i :: l, h => i.Inside e h ∧ Keeps e l (i.next h)

/-- The lowest trash cell that may be visited after the step, if it was `lo` before: a measured cell is left behind. -/
@[expose] def floor (lo h : ℕ) : Ins → ℕ
  | observe => h + 1
  | _ => lo

/-- The head never goes below `lo`, nor back to a measured cell, nor more than `s` cells below `top` or a cell that it
has visited. -/
@[expose] def Above (s : ℕ) : List Ins → (h lo top : ℕ) → Prop
  | [], h, lo, top => lo ≤ h ∧ top ≤ h + s
  | i :: l, h, lo, top => (lo ≤ h ∧ top ≤ h + s) ∧ Above s l (i.next h) (i.floor lo h) (max top h)

/-- If `S` is finite, the head never goes below its start, nor back by more than `S`, nor to a measured cell. -/
@[expose] def Forward (S : ℕ∞) (l : List Ins) (h : ℕ) : Prop := ∀ s : ℕ, S ≤ s → Above s l h h h

end Ins

/-- Descriptions of long circuits. -/
inductive Tm : Type
  | gates (C : Circ Wire)
  /-- exchange the local tape 1 with a cell -/
  | swap (z : Option ℕ)
  | move (fwd : Bool)
  | observe
  | seq (a b : Tm)
  | adj (a : Tm)
  /-- `s.1` local tapes further up and `s.2` work cells further to the right -/
  | lift (s : UnaryNumber × ℕ) (a : Tm)
  /-- the term that `c` computes from `c ⫶ x` -/
  | call (c x : BinaryTree)

namespace Tm

/-- The term as a tree. -/
@[expose] def raw : Tm → BinaryTree
  | gates C => ofUnary 0 ⫶ enc C
  | swap z => ofUnary 1 ⫶ enc z
  | move fwd => ofUnary 2 ⫶ enc (some fwd)
  | observe => ofUnary 2 ⫶ enc (none (α := Bool))
  | seq a b => ofUnary 3 ⫶ a.raw ⫶ b.raw
  | adj a => ofUnary 4 ⫶ a.raw
  | lift s a => ofUnary 5 ⫶ enc s ⫶ a.raw
  | call c x => ofUnary 6 ⫶ c ⫶ x

instance : Enc Tm := ⟨raw⟩

/-- The term unfolds to `l` in at most `n` steps. Calls take time at most `τ`, give terms of at most `b` bits, are
nested at most `d` deep and let the terms that wait grow by at most `x` bits; the gates lie on the first `v` places of
the first `u` local tapes, and the shifts are at most `2 ^ v`. -/
inductive Unf (τ b v : ℕ) : ℕ → ℕ → ℕ → Tm → List Ins → ℕ → Prop
  | gates {d x u C n} : (∀ w ∈ C.wires, w.tape < u ∧ w.pos < v) → Unf τ b v d x u (gates C) [.gates C] (n + 1)
  | swap {d x u z n} : Unf τ b v d x u (swap z) [.swap z 1] (n + 1)
  | move {d x u fwd n} : Unf τ b v d x u (move fwd) [.move fwd] (n + 1)
  | observe {d x u n} : Unf τ b v d x u observe [.observe] (n + 1)
  | seq {d x u s t l l' n n'} : Unf τ b v d x u s l n → Unf τ b v d x u t l' n' →
      Unf τ b v d x u (seq s t) (l ++ l') (n + n' + 1)
  | adj {d x u t l n} : Unf τ b v d x u t l n → Unf τ b v d x u (adj t) (Ins.adj l) (n + 1)
  | lift {d x u s o t l n} : Unf τ b v d x u t l n → o ≤ 2 ^ v →
      Unf τ b v d x (u + s) (lift (⟨s⟩, o) t) (l.map (.lift s o)) (n + 1)
  | call {d x x' u c y t l n} :
    Eval c (c ⫶ y) (enc t) τ → leafCount t ≤ b → leafCount t + x ≤ leafCount (call c y) + x' →
      Unf τ b v d x u t l n → Unf τ b v (d + 1) x' u (call c y) l (n + 1)

theorem Unf.skip {τ b v d x u n} : Unf τ b v d x u (.gates []) [.gates []] (n + 1) := .gates nofun

theorem Unf.mono {τ b v d x u t l n τ' b' v' d' x' u' n'} (h : Unf τ b v d x u t l n) (hτ : τ ≤ τ') (hb : b ≤ b')
    (hv : v ≤ v') (hd : d ≤ d') (hx : x ≤ x') (hu : u ≤ u') (hn : n ≤ n') : Unf τ' b' v' d' x' u' t l n' := by
  induction h generalizing d' x' u' n' with
  | gates low =>
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < n' by omega)
    exact .gates fun w hw => (low w hw).imp (·.trans_le hu) (·.trans_le hv)
  | @seq _ _ _ _ _ _ _ n m _ _ ih ih' =>
    obtain ⟨k, rfl⟩ : ∃ k, n' = n + (m + k) + 1 := ⟨n' - (n + m + 1), by omega⟩
    exact .seq (ih hd hx hu le_rfl) (ih' hd hx hu (by omega))
  | call e s room _ ih =>
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < d' by omega)
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < n' by omega)
    exact .call (e.mono hτ) (s.trans hb) (room.trans (by omega)) (ih (by omega) le_rfl hu (by omega))
  | adj _ ih =>
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < n' by omega)
    exact .adj (ih hd hx hu (by omega))
  | lift _ near ih =>
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hu)
    obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < n' by omega)
    exact .lift (ih hd hx (by omega) (by omega)) (near.trans (Nat.pow_le_pow_right two_pos hv))
  | _ => obtain ⟨_, rfl⟩ := Nat.exists_eq_add_one.2 (show 0 < n' by omega); constructor

theorem Unf.steps {τ b v d x u t l n n'} (h : Unf τ b v d x u t l n) (hn : n ≤ n') : Unf τ b v d x u t l n' :=
  h.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl hn

theorem Unf.length_le {τ b v d x u t l n} (h : Unf τ b v d x u t l n) : l.length ≤ n := by
  induction h <;> grind [Ins.adj]

/-- The number of steps is at most exponential in the bounds on the calls. -/
theorem Unf.length_le_pow {τ b v d x u t l n} (h : Unf τ b v d x u t l n) : l.length ≤ leafCount t * (b + 1) ^ d := by
  have one (t : Tm) (d) : 1 ≤ leafCount t * (b + 1) ^ d := Nat.mul_pos (enc t).size_pos (by positivity)
  induction h with
  | gates | swap | move | observe => exact one ..
  | @seq _ _ _ s t _ _ _ _ _ _ ih ih' =>
    rw [List.length_append, show leafCount (s.seq t) = 4 + (leafCount s + leafCount t) from rfl, add_mul, add_mul]
    omega
  | adj _ ih =>
    simp only [Ins.adj, List.length_map, List.length_reverse]
    exact ih.trans (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  | lift _ _ ih =>
    exact (List.length_map _).trans_le (ih.trans (Nat.mul_le_mul_right _
        ((Nat.le_add_left ..).trans (Nat.le_add_left ..))))
  | @call d _ _ _ c x t _ _ _ small _ _ ih =>
    calc _ ≤ (b + 1) * (b + 1) ^ d := ih.trans (Nat.mul_le_mul_right _ (small.trans b.le_succ))
      _ = 1 * (b + 1) ^ (d + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (enc (Tm.call c x)).size_pos

end Tm

namespace Poly

variable {Γ : Ctx} {s t : Γ.ι → Tm}

theorem tm_gates {C : Γ.ι → Circ Wire} (h : Poly Γ C) : Poly Γ fun i => Tm.gates (C i) := (PolyT.const _).cons h
theorem tm_seq (h : Poly Γ s) (h' : Poly Γ t) : Poly Γ fun i => (s i).seq (t i) :=
  (PolyT.const _).cons (PolyT.cons h h')
theorem tm_adj (h : Poly Γ t) : Poly Γ fun i => (t i).adj := (PolyT.const _).cons h
theorem tm_swap {z : Γ.ι → Option ℕ} (h : Poly Γ z) : Poly Γ fun i => Tm.swap (z i) := (PolyT.const _).cons h
theorem tm_lift {p : Γ.ι → UnaryNumber × ℕ} (hp : Poly Γ p) (h : Poly Γ t) : Poly Γ fun i => (t i).lift (p i) :=
  (PolyT.const _).cons (PolyT.cons hp h)
theorem tm_call {c x : Γ.ι → BinaryTree} (h : Poly Γ c) (h' : Poly Γ x) : Poly Γ fun i => Tm.call (c i) (x i) :=
  (PolyT.const _).cons (PolyT.cons h h')

end Poly

end QL
