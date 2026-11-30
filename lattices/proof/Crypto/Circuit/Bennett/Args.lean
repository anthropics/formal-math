/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Bennett.Stage
public import Crypto.Circuit.Wiring
import Crypto.Util.ByRecursor

/-! # Arguments of calls and loops, split into classical ones and wires

Wires passed to a circuit are distinct, so a read-only variable that is passed a second time is copied first. -/

namespace Crypto.Lang

variable {R W R' W' Γ : Ctx} {T Q Q' : List Shape} {s G G' : Shape} {k : Kind} {n : ℕ} (β : Modes R)

/-- The same argument under one more variable. -/
public abbrev WireArg.up (a : WireArg R W Q n s) : WireArg R W (G :: Q) n s := ⟨a.v.s, a.walk⟩

by_recursor
/-- The wires that the argument ranges over in all rounds. -/
@[expose, implicit_reducible] public def ReadArg.base : {k : Kind} → ReadArg R W n k → Shape
  | k, fix _ => k.wires
  | _, inR a | _, inW a => a.walk.kind.wires
  | _, index .. => .bits 0

/-- The read-only variable it lies in, if any. -/
@[expose] public def Src.root : {k : Kind} → Src R W k → Option ℕ
  | _, r p => some p.v.ix
  | _, w _ | _, word _ | _, idx _ | _, nat _ => none

/-- The read-only variable it lies in, if any. -/
@[expose] public def ReadArg.root : {k : Kind} → ReadArg R W n k → Option ℕ
  | _, fix a => a.root
  | _, inR a => some a.v.ix
  | _, inW _ | _, index .. => none

/-- It is on wires, in one of the read-only variables `seen`. -/
@[expose] public def ReadArg.repeated (seen : List ℕ) (a : ReadArg R W n k) : Bool :=
  a.quantum β && a.root.any seen.contains

/-- Room for `s` if needed. -/
@[expose, implicit_reducible] public def Shape.onlyIf : Bool → Shape → Shape
  | true, s => s
  | false, _ => .bits 0

by_recursor
/-- Room for copies of the variables that are passed again. -/
@[expose, implicit_reducible] public def Args.spare : {R' : Ctx} → Args (ReadArg R W n) R' → List ℕ → Shape
  | _, nil, _ => .bits 0
  | _, cons a σ, seen => .prod (.onlyIf (a.repeated β seen) a.base) (σ.spare (a.root.toList ++ seen))

/-- The copy if there is one, else the original. -/
@[expose] public def Wires.choose : (b : Bool) → Wires R W Q (.onlyIf b s) → Wires R W Q s → Wires R W Q s
  | true, p, _ => p
  | false, _, p => p

/-- The content of a slot. -/
@[expose] public def Shape.onlyIfVal : (b : Bool) → (b = true → s.Val Bool) → (onlyIf b s).Val Bool
  | true, x => x rfl
  | false, _ => nofun

variable {β} (hβ : β.Valid W)

by_recursor
/-- The walk over the given wires. -/
@[expose] public def Walk.over {k₀ : Kind} (β : Modes R) :
    {k : Kind} → (a : Walk R W n k₀ k) → Wires β.cl [] Q a.kind.wires → WireArg β.cl [] Q n k.wires
  | _, fix _, d => .fix d
  | _, cur up _ z, d => .cur up d (z.wires β)

by_recursor
/-- The walk in a classical variable. -/
@[expose] public def Walk.stage {k₀ : Kind} :
    {k : Kind} → (a : Walk R W n k₀ k) → a.whole.Static β → Walk β.cl [] n k₀ k
  | _, fix p, h => fix (p.stage hβ h)
  | _, cur up p z, h => cur up (p.stage hβ h) (z.stage β)

by_recursor
/-- A classical argument. -/
@[expose] public def ReadArg.stage :
    {k : Kind} → (a : ReadArg R W n k) → a.Static β → a.quantum β = false → ReadArg β.cl [] n k
  | _, fix a, hs, h => fix (a.stage hβ hs h)
  | _, inR a, hs, h => inR ⟨β.cvar a.v h, a.walk.stage hβ hs⟩
  | _, index up small fits, _, _ => index up small fits

by_recursor
/-- The wires that an argument ranges over. -/
@[expose] public def ReadArg.baseWires :
    {k : Kind} → (a : ReadArg R W n k) → a.Static β → a.quantum β → Wires β.cl [] (β.wires W) a.base
  | _, fix a, hs, h => a.wires hβ hs h
  | _, inR a, hs, h => (Src.r a.whole).wires hβ hs h
  | _, inW a, hs, _ => a.whole.toWires hβ hs

/-- Their number. -/
@[expose] public def ReadArg.baseSize (β : Modes R) : {k : Kind} → (a : ReadArg R W n k) → Sz β.cl [] a.base.size
  | _, fix (.r p) => p.path.wireCount β
  | _, inR a => a.walk.whole.wireCount β
  | _, _ => .lit _

/-- The room for its copy. -/
@[expose] public def ReadArg.spareSize (a : ReadArg R W n k) (β : Modes R) :
    (b : Bool) → Sz β.cl [] (Shape.onlyIf b a.base).size
  | true => a.baseSize β
  | false => .lit _

by_recursor
/-- The argument, ranging over the given wires. -/
@[expose] public def ReadArg.over :
    {k : Kind} → (a : ReadArg R W n k) → a.quantum β → Wires β.cl [] Q a.base → WireArg β.cl [] Q n k.wires
  | _, fix _, _, d => .fix d
  | _, inR a, _, d | _, inW a, _, d => a.walk.over β d

/-- The wires of an argument. -/
@[expose] public def PlaceArg.wires (a : WriteArg R W n k) (h : a.walk.whole.Static β) :
    WireArg β.cl [] (β.wires W) n k.wires :=
  a.walk.over β (a.whole.toWires hβ h)

namespace Args

/-- An entry for a variable if it is classical. -/
@[expose] public def consCl {A : Kind → Type 1} {μ : Modes Γ} :
    (b : Bool) → (b = false → A k) → Args A μ.cl → Args A (Modes.cl (.cons b μ : Modes (k :: Γ)))
  | false, a, σ => cons (a rfl) σ
  | true, _, σ => σ

/-- An entry for a variable if it is on wires. -/
@[expose] public def consQu {A : Shape → Type 1} {μ : Modes Γ} :
    (b : Bool) → (b = true → A k.wires) → Args A (μ.qu T) → Args A (Modes.qu T (.cons b μ : Modes (k :: Γ)))
  | false, _, σ => σ
  | true, a, σ => cons (a rfl) σ

section
variable {C : Ctx} {μ : Modes Γ} {c : C.Val} {x : k.Val} {r : Γ.Val}

theorem val_consCl {A : Kind → Type 1} (b) {f : b = false → A k} {σ : Args A μ.cl} {g : ∀ {k}, A k → Src C [] k}
    (head : ∀ h, (g (f h)).get c .nil .nil = x) (tail : (σ.map g).val (Src.get c .nil .nil) = μ.cval r) :
    ((consCl b f σ).map g).val (Src.get c .nil .nil) = Modes.cval (.cons b μ) (x, r) := by
  cases b; exacts [Prod.ext (head rfl) tail, tail]

theorem bits_consQu {A : Shape → Type 1} (b) {f : b = true → A k.wires} {σ : Args A (μ.qu T)}
    {g : ∀ {s}, A s → Wires C [] Q s} {l : Args (Wires C [] Q) T} {q : Basis Q}
    (head : ∀ h, (g (f h)).get c .nil q = k.enc x) (tail : (σ.map g).getBits c .nil q = μ.qval (l.getBits c .nil q) r ∧
      ∀ y, (σ.map g).putBits c .nil q (μ.qval y r) = l.putBits c .nil q y) :
    ((consQu b f σ).map g).getBits c .nil q = Modes.qval (l.getBits c .nil q) (.cons b μ) (x, r) ∧
      ∀ y, ((consQu b f σ).map g).putBits c .nil q (Modes.qval y (.cons b μ) (x, r)) = l.putBits c .nil q y := by
  cases b
  · exact tail
  · refine ⟨Prod.ext (head rfl) tail.1, fun y => .trans ?_ (tail.2 y)⟩
    simp only [consQu, map, putBits, Modes.qval, ← head rfl, Wires.put_get]

end

by_recursor
/-- The classical arguments. -/
@[expose] public def clArgs : {R' : Ctx} → (σ : Args (ReadArg R W n) R') → σ.All (ReadArg.Static β) →
    Args (ReadArg β.cl [] n) (σ.modes β).cl
  | _, nil, _ => nil
  | _, cons a σ, h => consCl _ (a.stage hβ h.1) (σ.clArgs h.2)

by_recursor
/-- The wires of the other read arguments, the copies being on `d`, followed by `τ`. -/
@[expose] public def quArgs (τ : Args (WireArg β.cl [] (G :: β.wires W) n) T) : {R' : Ctx} →
    (σ : Args (ReadArg R W n) R') → σ.All (ReadArg.Static β) → (seen : List ℕ) →
    Wires β.cl [] (G :: β.wires W) (σ.spare β seen) → Args (WireArg β.cl [] (G :: β.wires W) n) ((σ.modes β).qu T)
  | _, nil, _, _, _ => τ
  | _, cons a σ, h, _, d => consQu _ (fun hq => a.over hq (.choose _ (d.sub .fst) (a.baseWires hβ h.1 hq).up))
      (quArgs τ σ h.2 _ (d.sub (.snd (a.spareSize β _))))

by_recursor
/-- The room for all copies. -/
@[expose] public def spareSize (β : Modes R) : {R' : Ctx} → (σ : Args (ReadArg R W n) R') → (seen : List ℕ) →
    Sz β.cl [] (σ.spare β seen).size
  | _, nil, _ => .lit _
  | _, cons a σ, _ => (a.spareSize β _).add (σ.spareSize β _)

/-- The copies. -/
@[expose] public def spareVal (c : β.cl.Val) (q : Basis (β.wires W)) : {R' : Ctx} → (σ : Args (ReadArg R W n) R') →
    σ.All (ReadArg.Static β) → (seen : List ℕ) → (σ.spare β seen).Val Bool
  | _, nil, _, _ => nofun
  | _, cons a σ, h, _ =>
    (Shape.onlyIfVal _ fun hb => (a.baseWires hβ h.1 (Bool.and_eq_true_iff.1 hb).1).get c .nil q, spareVal c q σ h.2 _)

by_recursor
/-- The wires of the writable arguments. -/
@[expose] public def wArgs : {W' : Ctx} → (σ : Args (WriteArg R W n) W') → σ.All (·.walk.whole.Static β) →
    Args (WireArg β.cl [] (β.wires W) n) W'.wires
  | _, nil, _ => nil
  | _, cons a σ, h => cons (a.wires hβ h.1) (σ.wArgs h.2)

end Args

theorem Walk.static_at {k₀ : Kind} {a : Walk R W n k₀ k} (h : a.whole.Static β) (i) : (a.at i).Static β := by
  cases a <;> simp_all

theorem ReadArg.static_at {a : ReadArg R W n k} (h : a.Static β) (i) : (a.at i).Static β := by
  cases a; exacts [h, Walk.static_at h i, Walk.static_at h i, trivial]

theorem ReadArg.quantum_at (a : ReadArg R W n k) (i) : (a.at i).quantum β = a.quantum β := by cases a <;> rfl

theorem ReadArg.stage_at (a : ReadArg R W n k) (hs h i) :
    (a.stage hβ hs h).at i = (a.at i).stage hβ (static_at hs i) ((a.quantum_at i).trans h) := by
  rcases a with _ | ⟨_, _ | _⟩ | _ | _ <;> first | rfl | cases h

theorem ReadArg.root_at (a : ReadArg R W n k) (i) : (a.at i).root = a.root := by cases a <;> rfl

theorem ReadArg.over_at (a : ReadArg R W n k) (hs h i) : (a.over h (a.baseWires hβ hs h).up).at i =
    ((a.at i).wires hβ (static_at hs i) ((a.quantum_at i).trans h)).up (a := G) := by
  rcases a with _ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | _ <;> first | rfl | cases h

theorem ReadArg.get_over (a : ReadArg R W n k) (h i) {d : Wires β.cl [] Q a.base}
    {d' : Wires β.cl [] Q' a.base} {c q q'} (e : d.get c .nil q = d'.get c .nil q') :
    ((a.over h d).at i).get c .nil q = ((a.over h d').at i).get c .nil q' := by
  rcases a with _ | ⟨_, _ | ⟨up, _, z⟩⟩ | ⟨_, _ | ⟨up, _, z⟩⟩ | _
  case index => cases h
  case inR.cur | inW.cur => exact congrArg (((z.wires β).at up i).get _ _) e
  all_goals exact e

theorem ReadArg.span_over (a : ReadArg R W n k) (h i) (d : Wires β.cl [] Q a.base) (c) :
    let x := ((a.over h d).at i).span c .nil
    x.root = d.v.ix ∧ d.path.offset c .nil ≤ x.lo ∧ x.lo + x.len ≤ d.path.offset c .nil + a.base.size := by
  rcases a with _ | ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | _
  case index => cases h
  case inR.cur | inW.cur =>
    exact ⟨rfl, Nat.le_add_right .., (Nat.add_assoc ..).trans_le (Nat.add_le_add_left (Step.offset_add_le _) _)⟩
  all_goals exact ⟨rfl, le_rfl, le_rfl⟩

theorem ReadArg.get_baseWires {a : ReadArg R W n k} {seen} (hb : a.repeated β seen) (hs h r w w') :
    (a.baseWires hβ hs h).get (β.cval r) .nil (β.state r w) =
      (a.baseWires hβ hs h).get (β.cval r) .nil (β.state r w') := by
  have read {k} (p : Place R W R k) (hs h) :=
    ((Src.r p).get_wires hβ hs h r w w).trans ((Src.r p).get_wires hβ hs h r w w').symm
  rcases a with (_ | _ | _ | _ | _) | _ | _ | _
  case fix.r => exact read ..
  case inR a => exact read a.whole hs h
  all_goals simp [repeated, root, Src.root] at hb

theorem Src.apart_qspan {k' : Kind} {a : Src R W k} {b : Src R W k'} {r w} (ne : ∀ i ∈ a.root, i ∉ b.root)
    (h : ∀ x ∈ a.span r w, ∀ y ∈ b.span r w, x.Apart y) : ∀ x ∈ a.qspan β r w, ∀ y ∈ b.qspan β r w, x.Apart y := by
  have lt {k} (p : Place R W R k) (m) : p.v.ix < R.length + m := p.v.ix_lt.trans_le (Nat.le_add_right ..)
  intro x hx y hy
  cases a <;> cases b <;>
    simp only [qspan, Option.mem_def, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at hx hy
  · exact hx.2 ▸ hy.2 ▸ .inl fun e => ne _ rfl (congrArg some e.symm)
  · exact hx.2 ▸ hy ▸ .inl (lt ..).ne
  · exact hx ▸ hy.2 ▸ .inl (lt ..).ne'
  · exact hx ▸ hy ▸ (h _ rfl _ rfl).imp_left fun n e => n (Nat.add_left_cancel e)

theorem Walk.wired {k₀ : Kind} (a : Walk R W n k₀ k) (h : k₀.Wired) : k.Wired := by
  cases a; exacts [Path.wired ‹_› h, trivial]

theorem PlaceArg.static_at {a : WriteArg R W n k} (h : a.walk.whole.Static β) (i) : (a.at i).path.Static β :=
  Walk.static_at h i

theorem PlaceArg.wires_at (a : WriteArg R W n k) (hs i) :
    (a.wires hβ hs).at i = (a.at i).toWires hβ (static_at hs i) := by
  obtain ⟨_, _ | _⟩ := a <;> rfl

namespace Args

include hβ in
public theorem valid_modes (σ : Args (ReadArg R W n) R') (τ : Args (WriteArg R W n) W') : (σ.modes β).Valid W' := by
  refine ⟨fun v => ?_, fun v => ?_⟩
  · induction σ with
    | nil => cases v
    | cons a σ ih =>
      cases v with
      | s v => exact ih v
      | z =>
        rcases a with p | a | a | _
        exacts [p.wired hβ, fun h => a.walk.wired (hβ.r _ h), fun _ => a.walk.wired (hβ.w a.v), nofun]
  · exact (τ.get v).walk.wired (hβ.w (τ.get v).v)

variable (i : Fin n) (r : R.Val) (w₀ w : W.Val)

section
variable (σ : Args (ReadArg R W n) R') (h : σ.All (ReadArg.Static β)) (τ : Args (WireArg β.cl [] (G :: β.wires W) n) T)

theorem val_clArgs : ((σ.clArgs hβ h).map (ReadArg.at i)).val (Src.get (β.cval r) .nil .nil) =
    (σ.modes β).cval ((σ.map (ReadArg.at i)).val (Src.get r w₀ w)) := by
  induction σ with
  | nil => rfl
  | cons a σ ih => exact val_consCl _ (fun hq => a.stage_at hβ h.1 hq i ▸ Src.get_stage ..) (ih _)

theorem bits_quArgs {seen} {d : Wires β.cl [] (G :: β.wires W) (σ.spare β seen)} {x : G.Val Bool} {w₁}
    (hd : d.get (Q := G :: _) (β.cval r) .nil (x, β.state r w) = spareVal hβ (β.cval r) (β.state r w₁) σ h seen) :
    let q : Basis (G :: _) := (x, β.state r w); let r' := (σ.map (ReadArg.at i)).val (Src.get r w₀ w)
    let l := (quArgs hβ τ σ h seen d).map (WireArg.at i); let l' := τ.map (WireArg.at i)
    l.getBits (β.cval r) .nil q = (σ.modes β).qval (l'.getBits (β.cval r) .nil q) r' ∧
      ∀ y, l.putBits (β.cval r) .nil q ((σ.modes β).qval y r') = l'.putBits (β.cval r) .nil q y := by
  induction σ generalizing seen with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | @cons k _ a σ ih =>
    have ih := ih h.2 (d := d.sub (.snd (a.spareSize β _))) (congrArg Prod.snd hd)
    refine bits_consQu _ (fun hq => (a.get_over hq i (d' := (a.baseWires hβ h.1 hq).up)
      (q' := (x, β.state r w)) ?_).trans (by rw [a.over_at]; exact Src.get_wires ..)) ih
    -- The copy, if there is one, holds what the variable holds.
    have (b) (hb : b = true → a.repeated β seen) (p : Wires β.cl [] (G :: β.wires W) (.onlyIf b a.base))
        (e : p.get (Q := G :: _) (β.cval r) .nil (x, β.state r w) = Shape.onlyIfVal b fun _ =>
          (a.baseWires hβ h.1 hq).get (β.cval r) .nil (β.state r w₁)) :
        (Wires.choose b p (a.baseWires hβ h.1 hq).up).get (Q := G :: _) (β.cval r) .nil (x, β.state r w) =
          (a.baseWires hβ h.1 hq).up.get (Q := G :: _) (β.cval r) .nil (x, β.state r w) := by
      cases b
      · rfl
      · exact e.trans ((ReadArg.get_baseWires hβ (hb rfl) _ _ r w₁ w).trans rfl)
    exact this _ id _ (congrArg Prod.fst hd)

end

section
variable (σ : Args (WriteArg R W n) W') (h : σ.All (·.walk.whole.Static β))

theorem getBits_wArgs : ((σ.wArgs hβ h).map (WireArg.at i)).getBits (β.cval r) .nil (β.state r w) =
    W'.enc ((σ.map (PlaceArg.at i)).val (Place.get r w₀ w)) := by
  induction σ with
  | nil => rfl
  | cons a σ ih =>
    exact Prod.ext ((congrArg (Wires.get _ _ _) (a.wires_at hβ h.1 i)).trans (Place.get_toWires ..)) (ih _)

theorem putBits_wArgs (x : W'.Val) : ((σ.wArgs hβ h).map (WireArg.at i)).putBits (β.cval r) .nil (β.state r w)
    (W'.enc x) = β.state r ((σ.map (PlaceArg.at i)).put r w₀ x w) := by
  induction σ generalizing w with
  | nil => rfl
  | cons a σ ih =>
    simp only [wArgs, map, putBits, Ctx.enc, a.wires_at hβ h.1 i, Place.put_toWires hβ _ _ r w₀]
    exact ih ..

end

/-- The wires of some source outside the variables `seen` whose cells are listed in `L`. -/
def Covered (seen : List ℕ) (L : List Span) (x : Span) : Prop :=
  ∃ k, ∃ a : Src R W k, ∃ hs h, (∀ y ∈ a.span r w, y ∈ L) ∧ (∀ i ∈ a.root, i ∉ seen) ∧
    x = ((a.wires hβ hs h).up (a := G)).span (β.cval r) .nil

/-- Distinct wires, each among the copies from `o` on or covered. -/
def Separate (seen : List ℕ) (L : List Span) (o : ℕ) (l : List Span) : Prop :=
  l.Pairwise Span.Apart ∧ ∀ x ∈ l, x.root = 0 ∧ o ≤ x.lo ∨ Covered (G := G) hβ r w seen L x

variable {hβ i r w} {L l : List Span} {seen : List ℕ} {o : ℕ}

theorem Separate.skip {seen' o' L'} (h : Separate (G := G) hβ r w (seen' ++ seen) L o' l) (le : o ≤ o') :
    Separate (G := G) hβ r w seen (L' ++ L) o l :=
  ⟨h.1, fun x hx => (h.2 x hx).imp (.imp_right le.trans) fun ⟨_, b, hb, h', m, old, e⟩ =>
    ⟨_, b, hb, h', fun y hy => List.mem_append_right _ (m y hy),
      fun i hi hi' => old i hi (List.mem_append_right _ hi'), e⟩⟩

theorem Separate.cons {a : Src R W k} {hs h o'} (hl : Separate (G := G) hβ r w (a.root.toList ++ seen) L o' l)
    (le : o ≤ o') (hL : ((a.span r w).toList ++ L).Pairwise Span.Apart) (new : ∀ i ∈ a.root, i ∉ seen) :
    Separate (G := G) hβ r w seen ((a.span r w).toList ++ L) o
      (((a.wires hβ hs h).up (a := G)).span (β.cval r) .nil :: l) := by
  refine ⟨.cons (fun x hx => ?_) hl.1,
    List.forall_mem_cons.2 ⟨.inr ⟨_, a, hs, h, by simp +contextual, new, rfl⟩, (hl.skip le).2⟩⟩
  rcases hl.2 x hx with e | ⟨_, b, hb, h', m, old, rfl⟩
  · exact .inl (e.1 ▸ Nat.succ_ne_zero _)
  · simpa using a.apart_wires hβ hs hb h h' r w (Src.apart_qspan
      (fun i hi hi' => old i hi' (by simp [Option.mem_def.1 hi]))
      fun x hx y hy => (List.pairwise_append.1 hL).2.2 x (Option.mem_toList.2 hx) y (m y hy))

theorem separate_wArgs (σ : Args (WriteArg R W n) W') (h)
    (hL : ((σ.map (PlaceArg.at i)).toList (Place.span r w)).Pairwise Span.Apart) :
    Separate (G := G) hβ r w seen ((σ.map (PlaceArg.at i)).toList (Place.span r w)) o
      ((((σ.wArgs hβ h).map (WireArg.at i)).up (a := G)).toList (Wires.span (β.cval r) .nil)) := by
  induction σ with
  | nil => exact ⟨.nil, fun _ => nofun⟩
  | cons a σ ih =>
    simp only [wArgs, map, toList, a.wires_at hβ h.1 i]
    exact .cons (a := .w (a.at i)) (h := rfl) (ih h.2 (List.pairwise_cons.1 hL).2) le_rfl hL nofun

theorem toList_consQu {A B : Shape → Type 1} {P : List Span → Prop} {μ : Modes Γ} (b) (a : b = true → A k.wires)
    (σ : Args A (μ.qu T)) (f : ∀ {s}, A s → B s) (g : ∀ {s}, B s → Span) (h₀ : P ((σ.map f).toList g))
    (h₁ : ∀ h, P (g (f (a h)) :: (σ.map f).toList g)) : P (((consQu b a σ).map f).toList g) := by
  cases b; exacts [h₀, h₁ rfl]

theorem separate_quArgs (σ : Args (ReadArg R W n) R') (h) (τ : Args (WireArg β.cl [] (G :: β.wires W) n) T)
    (hL : (((σ.map (ReadArg.at i)).toList (Src.span r w)).reduceOption ++ L).Pairwise Span.Apart)
    (hτ : ∀ seen o, Separate (G := G) hβ r w seen L o ((τ.map (WireArg.at i)).toList (Wires.span (β.cval r) .nil)))
    (d : Wires β.cl [] (G :: β.wires W) (σ.spare β seen)) (hd : d.v.ix = 0) :
    Separate (G := G) hβ r w seen (((σ.map (ReadArg.at i)).toList (Src.span r w)).reduceOption ++ L)
      (d.path.offset (β.cval r) .nil)
      (((quArgs hβ τ σ h seen d).map (WireArg.at i)).toList (Wires.span (β.cval r) .nil)) := by
  induction σ generalizing seen with
  | nil => exact hτ ..
  | @cons k _ a σ ih =>
    have split (x : Option Span) (l) : (x :: l).reduceOption ++ L = x.toList ++ (l.reduceOption ++ L) := by
      cases x <;> rfl
    rw [map, toList, split] at hL ⊢
    have ih := ih h.2 (List.pairwise_append.1 hL).2.1 (d.sub (.snd (a.spareSize β _))) hd
    have tail := ih.skip (L' := ((a.at i).span r w).toList) (Nat.le_add_right ..)
    refine toList_consQu _ _ _ _ _ tail fun hq => ?_
    have copy (b) (p : Wires β.cl [] (G :: β.wires W) (.onlyIf b a.base)) (q) : b = false ∧ Wires.choose b p q = q ∨
        let c := Wires.choose b p q
        c.v.ix = p.v.ix ∧ c.path.offset (β.cval r) .nil = p.path.offset (β.cval r) .nil ∧
          a.base.size = (Shape.onlyIf b a.base).size := by
      cases b; exacts [.inl ⟨rfl, rfl⟩, .inr ⟨rfl, rfl, rfl⟩]
    rcases copy _ (d.sub .fst) (a.baseWires hβ h.1 hq).up with ⟨new, e⟩ | ⟨e₁, e₂, e₃⟩
    · simp only [e, a.over_at]
      refine .cons (by rwa [a.root_at]) (Nat.le_add_right ..) hL fun j hj => ?_
      simpa [ReadArg.repeated, hq, ← a.root_at i, Option.mem_def.1 hj] using new
    · obtain ⟨root, lo, hi⟩ := a.span_over hq i (.choose _ (d.sub .fst) (a.baseWires hβ h.1 hq).up) (β.cval r)
      rw [e₁] at root; rw [e₂] at lo hi; rw [e₃] at hi
      refine ⟨.cons (fun x hx => ?_) ih.1, List.forall_mem_cons.2 ⟨.inl ⟨root.trans hd, lo⟩, tail.2⟩⟩
      rcases ih.2 x hx with e | ⟨_, b, hb, h', -, -, rfl⟩
      · exact .inr (.inl (hi.trans e.2))
      · exact .inl (by rw [root.trans hd]; exact (Nat.succ_ne_zero _).symm)

end Args

theorem Args.map_at_up (σ : Args (WireArg R W Q n) Q') (i : Fin n) :
    (σ.map (B := WireArg R W (G :: Q) n) WireArg.up).map (WireArg.at i) = (σ.map (WireArg.at i)).map Wires.up := by
  induction σ with
  | nil => rfl
  | cons _ _ ih => exact congrArg _ ih

namespace LoopArgs

variable (σ : LoopArgs R W Q n R' W' Q') (h : σ.Static β)

/-- The copies, then the wires of the caller's variables. -/
public abbrev outer (β : Modes R) : List Shape := σ.r.spare β [] :: β.wires W

/-- The wires of all arguments that are on wires. -/
@[expose] public def wires : Args (WireArg β.cl [] (σ.outer β) n) ((σ.r.modes β).wires W') :=
  Args.quArgs hβ ((σ.w.wArgs hβ h.2.1).map WireArg.up) σ.r h.1 [] (.var .z)

public theorem distinct_wires (apart : ∀ r w i, (σ.at i).Apart r w) (c : β.cl.Val) (i : Fin n) :
    ((σ.wires hβ h).map (WireArg.at i)).Distinct c .nil := by
  obtain ⟨r, w, rfl⟩ := hβ.exists_val c
  obtain ⟨ww, -, rw⟩ := apart r w i
  exact (Args.separate_quArgs _ _ _ (List.pairwise_append.2 ⟨h.2.2 r w i, ww, rw⟩)
    (fun _ _ => Args.map_at_up .. ▸ Args.separate_wArgs _ _ ww) _ rfl).1

/-- The arguments of the body's circuit: classical ones; garbage, control and wires. -/
@[expose] public def stage (g : WireArg β.cl [] (G :: .one :: σ.outer β) n G') :
    LoopArgs β.cl [] (G :: .one :: σ.outer β) n (σ.r.modes β).cl [] (G' :: .one :: (σ.r.modes β).wires W') :=
  ⟨σ.r.clArgs hβ h.1, .nil, .cons g (.cons (.fix (.var (.s .z))) (((σ.wires hβ h).map WireArg.up).map WireArg.up))⟩

variable (g : WireArg β.cl [] (G :: .one :: σ.outer β) n G')

public theorem apart_stage (apart : ∀ r w i, (σ.at i).Apart r w) (hg : ∀ i, (g.at i).v.ix = 0) (c w i) :
    ((σ.stage hβ h g).at i).Apart c w := by
  have := σ.distinct_wires hβ h apart c i
  refine Args.Distinct.apart ?_
  simp only [Args.Distinct, stage, Args.map, Args.toList, Args.map_at_up, Args.spans_up, List.pairwise_cons,
    List.pairwise_map]
  exact ⟨by simp [hg, WireArg.at], by simp, this.imp (by simp)⟩

/-- A round on any state: the body acts on the garbage `g`, the control and the arguments. -/
public theorem perm_stage {f} {i c} {x : G.Val Bool} {b : Bool} {q : Basis (σ.outer β)} {put : G'.Val Bool → G.Val Bool}
    (hput : ∀ y, (g.at i).put (Q := G :: .one :: _) c .nil (x, b, q) y = (put y, b, q)) {x₀ x' y}
    (hget : (g.at i).get (Q := G :: .one :: _) c .nil (x, b, q) = x₀)
    (hf : f (((σ.stage hβ h g).at i).read c) (x₀, b, ((σ.wires hβ h).map (WireArg.at i)).getBits c .nil q) =
      (x', b, y)) : ((σ.stage hβ h g).at i).perm f c (x, b, q) =
      (put x', b, ((σ.wires hβ h).map (WireArg.at i)).putBits c .nil q y) := by
  simp only [stage] at hf
  simp [stage, Args.map_at_up, Args.getBits_up, Args.putBits_up, hget, hput, hf, WireArg.at]

variable (i : Fin n) (r : R.Val) (w₀ w : W.Val)

public theorem read_stage : ((σ.stage hβ h g).at i).read (β.cval r) =
    (σ.r.modes β).cval ((σ.at i).r.val (Src.get r w₀ w)) :=
  σ.r.val_clArgs hβ i r w₀ w h.1

/-- The state of the caller with the copies made in the state `w₀`. -/
public abbrev outerState : Basis (σ.outer β) := (Args.spareVal hβ (β.cval r) (β.state r w₀) σ.r h.1 [], β.state r w)

public theorem getBits_wires : ((σ.wires hβ h).map (WireArg.at i)).getBits (β.cval r) .nil
    (σ.outerState hβ h r w₀ w) =
      (σ.r.modes β).state ((σ.at i).r.val (Src.get r w₀ w)) ((σ.at i).w.val (Place.get r w₀ w)) :=
  (σ.r.bits_quArgs hβ i r w₀ w h.1 _ rfl).1.trans (congrArg (Modes.qval · _ _)
    (by rw [Args.map_at_up, Args.getBits_up, σ.w.getBits_wArgs hβ i r w₀ w]; rfl))

public theorem putBits_wires (x : W'.Val) : ((σ.wires hβ h).map (WireArg.at i)).putBits (β.cval r) .nil
    (σ.outerState hβ h r w₀ w) ((σ.r.modes β).state ((σ.at i).r.val (Src.get r w₀ w)) x) =
      σ.outerState hβ h r w₀ ((σ.at i).w.put r w₀ x w) :=
  ((σ.r.bits_quArgs hβ i r w₀ w h.1 _ rfl).2 _).trans
    (by rw [Args.map_at_up, Args.putBits_up, σ.w.putBits_wArgs hβ i r w₀ w]; rfl)

end LoopArgs

end Crypto.Lang
