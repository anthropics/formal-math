/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Words
import Crypto.Util.ByRecursor

/-! # Staging

Indices, places and expressions are translated to the context of the classical variables and the wires. -/

namespace Crypto.Lang

variable {R W Γ : Ctx} {T : List Shape} {s t : Shape} {k k' : Kind} {n : ℕ}

by_recursor
/-- The wires of all the variables. -/
@[expose, simp, implicit_reducible] public def Ctx.wires : Ctx → List Shape
  | [] => []
  | k :: Γ => k.wires :: wires Γ

/-- The bits of all the variables. -/
@[expose, simp] public def Ctx.enc : (Γ : Ctx) → Γ.Val → Basis Γ.wires
  | [], _ => ()
  | k :: Γ, g => (k.enc g.1, enc Γ g.2)

by_recursor
/-- The wires of a variable. -/
@[expose, simp] public def Var.wires : {Γ : Ctx} → {k : Kind} → Var Γ k → Var Γ.wires k.wires
  | _, _, .z => .z
  | _, _, .s v => .s v.wires

@[simp] theorem Var.ix_wires (v : Var Γ k) : v.wires.ix = v.ix := by induction v <;> simp [*]

theorem Var.getBits_wires (v : Var Γ k) (g : Γ.Val) : v.wires.get (Γ.enc g) = k.enc (v.get g) := by
  induction v <;> simp [*]

theorem Var.setBits_wires (v : Var Γ k) (g : Γ.Val) (x : k.Val) :
    v.wires.set (Γ.enc g) (k.enc x) = Γ.enc (v.set g x) := by
  induction v <;> simp [*]

namespace Modes

/-- The classical variables. -/
@[expose, simp, implicit_reducible] public def cl : {Γ : Ctx} → Modes Γ → Ctx
  | _, .nil => []
  | k :: _, .cons false β => k :: cl β
  | _ :: _, .cons true β => cl β

/-- The wires of the other variables, followed by `T`. -/
@[expose, simp, implicit_reducible] public def qu (T : List Shape) : {Γ : Ctx} → Modes Γ → List Shape
  | _, .nil => T
  | _ :: _, .cons false β => qu T β
  | k :: _, .cons true β => k.wires :: qu T β

/-- The values of the classical variables. -/
@[expose, simp] public def cval : {Γ : Ctx} → (β : Modes Γ) → Γ.Val → β.cl.Val
  | _, .nil, _ => ()
  | _ :: _, .cons false β, g => (g.1, cval β g.2)
  | _ :: _, .cons true β, g => cval β g.2

/-- The bits of the other variables, followed by `x`. -/
@[expose, simp] public def qval (x : Basis T) : {Γ : Ctx} → (β : Modes Γ) → Γ.Val → Basis (β.qu T)
  | _, .nil, _ => x
  | _ :: _, .cons false β, g => qval x β g.2
  | k :: _, .cons true β, g => (k.enc g.1, qval x β g.2)

/-- A classical variable. -/
@[expose, simp] public def cvar : {Γ : Ctx} → (β : Modes Γ) → (v : Var Γ k) → β.get v = false → Var β.cl k
  | _ :: _, .cons false _, .z, _ => .z
  | _ :: _, .cons false β, .s v, h => .s (cvar β v h)
  | _ :: _, .cons true β, .s v, h => cvar β v h

/-- The wires of a variable. -/
@[expose, simp] public def qvar : {Γ : Ctx} → (β : Modes Γ) → (v : Var Γ k) → β.get v = true → Var (β.qu T) k.wires
  | _ :: _, .cons true _, .z, _ => .z
  | _ :: _, .cons true β, .s v, h => .s (qvar β v h)
  | _ :: _, .cons false β, .s v, h => qvar β v h

/-- A variable of `T`. -/
@[expose, simp] public def qlift (v : Var T s) : {Γ : Ctx} → (β : Modes Γ) → Var (β.qu T) s
  | _, .nil => v
  | _ :: _, .cons false β => qlift v β
  | _ :: _, .cons true β => .s (qlift v β)

/-- The number of variables on wires. -/
@[expose, simp] public def count : {Γ : Ctx} → Modes Γ → ℕ
  | _, .nil => 0
  | _ :: _, .cons false β => count β
  | _ :: _, .cons true β => count β + 1

variable (β : Modes Γ) (g : Γ.Val) (x : Basis T)

theorem get_cvar (v : Var Γ k) (h) : (β.cvar v h).get (β.cval g) = v.get g := by
  induction v <;> rcases β with _ | ⟨_ | _, β⟩ <;> first | rfl | cases h | apply_assumption

theorem getBits_qvar (v : Var Γ k) (h) : (β.qvar v h).get (β.qval x g) = k.enc (v.get g) := by
  induction v <;> rcases β with _ | ⟨_ | _, β⟩ <;> first | rfl | cases h | apply_assumption

public theorem getBits_qlift (v : Var T s) : (β.qlift v).get (β.qval x g) = v.get x := by
  induction β with
  | nil => rfl
  | cons b β ih => cases b <;> exact ih _

public theorem setBits_qlift (v : Var T s) (y) : (β.qlift v).set (β.qval x g) y = β.qval (v.set x y) g := by
  induction β with
  | nil => rfl
  | cons b β ih => cases b <;> simp [ih]

@[simp] public theorem ix_qlift (v : Var T s) : (β.qlift v).ix = v.ix + β.count := by
  induction β with
  | nil => rfl
  | cons b β ih => cases b <;> simp [ih, Nat.add_assoc]

theorem ix_qvar_lt (v : Var Γ k) (h) : (β.qvar (T := T) v h).ix < β.count := by
  induction v with
  | z => rcases β with _ | ⟨_ | _, β⟩; exacts [Bool.noConfusion h, Nat.succ_pos _]
  | s v ih => rcases β with _ | ⟨_ | _, β⟩; exacts [ih β h, Nat.succ_lt_succ (ih β h)]

theorem ix_qvar_inj (v : Var Γ k) (v' : Var Γ k') (h h')
    (e : (β.qvar (T := T) v h).ix = (β.qvar (T := T) v' h').ix) : v.ix = v'.ix := by
  induction v generalizing k' with
  | z => cases v' <;> rcases β with _ | ⟨_ | _, β⟩ <;> first | rfl | cases e | cases h
  | s v ih =>
    cases v' <;> rcases β with _ | ⟨_ | _, β⟩
    exacts [Bool.noConfusion h', Nat.noConfusion e, congrArg _ (ih _ _ _ _ e), congrArg _ (ih _ _ _ _ (Nat.succ.inj e))]

end Modes

theorem Kind.Wired.nonempty (h : k.Wired) : Nonempty k.Val := by
  cases k with
  | data s => exact ⟨s.const 0⟩
  | _ => cases h

/-- The variables marked by `β`, and those of `W`, can be kept on wires. -/
public structure Modes.Valid (β : Modes R) (W : Ctx) : Prop where
  r : ∀ {k} (v : Var R k), β.get v → k.Wired
  w : ∀ {k}, Var W k → k.Wired

namespace Modes.Valid

variable {β : Modes R}

public theorem consR (h : β.Valid W) {b : Bool} (hb : b → k.Wired) : Valid (.cons b β : Modes (k :: R)) W :=
  ⟨fun | .z => hb | .s v => h.r v, h.w⟩

public theorem consW (h : β.Valid W) (hk : k.Wired) : β.Valid (k :: W) := ⟨h.r, fun | .z => hk | .s v => h.w v⟩

/-- Every value of the classical variables occurs. -/
public theorem exists_val (h : β.Valid W) (c : β.cl.Val) : ∃ r, ∃ _ : W.Val, β.cval r = c := by
  obtain ⟨hr, hw⟩ := h
  have : Nonempty W.Val := by
    induction W with
    | nil => exact ⟨()⟩
    | cons k W ih => exact ⟨(hw .z).nonempty.some, (ih fun v => hw v.s).some⟩
  refine exists_comm.1 ⟨this.some, ?_⟩
  induction β with
  | nil => exact ⟨(), rfl⟩
  | cons b β ih =>
    cases b
    · obtain ⟨r, e⟩ := ih c.2 fun v => hr v.s; exact ⟨(c.1, r), Prod.ext rfl e⟩
    · obtain ⟨r, e⟩ := ih c fun v => hr v.s; exact ⟨((hr .z rfl).nonempty.some, r), e⟩

end Modes.Valid

variable (β : Modes R)

/-! ## Indices -/

by_recursor
/-- The variable as a number, if it is classical. -/
@[expose] public def Ref.stage : Ref R W k → Ix β.cl []
  | .r v => if h : β.get v = false then (Ref.r (β.cvar v h)).leaf else .lit 0
  | .w _ => .lit 0

by_recursor
/-- A size among the classical variables. -/
@[expose] public def Ref.stageSize : Ref R W (.nat n) → Sz β.cl [] n
  | .r v => if h : β.get v = false then .var (β.cvar v h) else .lit n
  | .w _ => .lit n

/-- The size over the classical variables. -/
@[expose] public def Sz.stage (z : Sz R W n) : Sz β.cl [] n := z.bind (Ref.stageSize β)

/-- The size in wires. -/
@[expose] public def Sz.wires (z : Sz R W s.size) : Sz β.cl [] s.wires.size :=
  ((z.stage β).mul (.lit wordBits)).cast s.size_wires.symm

/-- The stride over the classical variables. -/
@[expose] public def Stride.stage (z : Stride R W n s) : Stride β.cl [] n s := ⟨z.z.stage β, z.small, z.fits⟩

/-- The stride in wires. -/
@[expose] public def Stride.wires (z : Stride R W n s) : Stride β.cl [] n s.wires := { z := z.z.wires β }

variable {β} (hβ : β.Valid W)

include hβ in
public theorem Ix.Static.spec {e : Ix R W} (h : e.Static β) (r w) :
    (e.bind (Ref.stage β)).eval (β.cval r) .nil = e.eval r w ∧
      (e.WF r w → (e.bind (Ref.stage β)).WF (β.cval r) .nil) := by
  refine Ix.bind_spec (h.mono fun k x hx => ?_)
  cases x with
  | r v =>
    have : β.get v = false := by
      cases k with
      | data => exact hx
      | _ => exact Bool.eq_false_iff.2 (hβ.r v)
    rw [Ref.stage, dite_eq_left this]
    exact ⟨Ref.wf_leaf .., Ref.eval_leaf (β.get_cvar r v this)⟩
  | w v => cases k <;> first | exact hx.elim | exact (hβ.w v).elim

/-- The index over the classical variables. -/
@[expose] public def Num.stage {P : ℕ → Prop} (i : Num R W P) (h : i.e.Static β) : Num β.cl [] P :=
  ⟨i.e.bind (Ref.stage β), fun c _ => by
    obtain ⟨r, w, rfl⟩ := hβ.exists_val c
    exact ⟨(h.spec hβ r w).2 (i.ok r w).1, (h.spec hβ r w).1 ▸ (i.ok r w).2⟩⟩

@[simp] public theorem Num.eval_stage {P : ℕ → Prop} (i : Num R W P) (h : i.e.Static β) (r w) :
    (i.stage hβ h).e.eval (β.cval r) .nil = i.e.eval r w := (h.spec hβ r w).1

/-! ## Places -/

by_recursor
/-- The step over the classical variables. -/
@[expose] public def Step.stage (hβ : β.Valid W) : {s t : Shape} → (st : Step R W s t) → st.Static β → Step β.cl [] s t
  | _, _, fst, _ => fst
  | _, _, snd z, _ => snd (z.stage β)
  | _, _, elem i z, h => elem (i.stage hβ h) (z.stage β)
  | _, _, slice l o z, h => slice l (o.stage hβ h) (z.stage β)
  | _, _, iso e, _ => iso e
  | _, _, sized z, _ => sized (z.stage β)

by_recursor
/-- The step on wires. -/
@[expose] public def Step.wires (hβ : β.Valid W) :
    {s t : Shape} → (st : Step R W s t) → st.Static β → Step β.cl [] s.wires t.wires
  | _, _, fst, _ => fst
  | _, _, snd z, _ => snd (z.wires β)
  | _, _, elem i z, h => elem (i.stage hβ h) (z.wires β)
  | _, _, slice l o z, h => slice l (o.stage hβ h) (z.wires β)
  | _, _, iso e, _ => iso e.wires
  | _, _, sized z, _ => sized (z.wires β)

namespace Step

variable (st : Step R W s t) (h : st.Static β) (r : R.Val) (w : W.Val)

theorem get_stage (x : s.Val Word) : (st.stage hβ h).get (β.cval r) .nil x = st.get r w x := by
  cases st with
  | elem i => simp [stage, i.eval_stage hβ h r w]
  | slice _ i => funext j; simp [stage, Lang.slice, i.eval_stage hβ h r w]
  | _ => rfl

theorem get_wires (x : s.Val Word) : (st.wires hβ h).get (β.cval r) .nil (s.enc x) = t.enc (st.get r w x) := by
  cases st with
  | elem i => simp [wires, i.eval_stage hβ h r w]
  | slice _ i => funext j; simp [wires, Lang.slice, i.eval_stage hβ h r w]
  | _ => simp [wires]

theorem put_wires (x : s.Val Word) (y : t.Val Word) :
    (st.wires hβ h).put (β.cval r) .nil (s.enc x) (t.enc y) = s.enc (st.put r w x y) := by
  cases st with
  | iso e => exact e.symm.wires_hom_enc y
  | elem i => funext j; simp [wires, i.eval_stage hβ h r w, Function.update_apply, apply_ite (Shape.enc _)]
  | slice _ i => funext j; simp [wires, i.eval_stage hβ h r w, splice, apply_dite (Shape.enc _)]
  | _ => rfl

theorem offset_wires : (st.wires hβ h).offset (β.cval r) .nil = st.offset r w * wordBits := by
  cases st with
  | elem i | slice _ i => simp [wires, i.eval_stage hβ h r w, Nat.mul_assoc]
  | _ => simp [wires]

end Step

namespace Path

variable {k₀ : Kind}

by_recursor
/-- The path in a classical variable. -/
@[expose] public def stage (hβ : β.Valid W) : {k : Kind} → (p : Path R W k₀ k) → p.Static β → Path β.cl [] k₀ k
  | _, nil, _ => nil
  | _, snoc p st, h => snoc (p.stage hβ h.1) (st.stage hβ h.2)
termination_by structural _ p => p

by_recursor
/-- The path in the wires of a variable. -/
@[expose] public def wires (hβ : β.Valid W) :
    {k : Kind} → (p : Path R W k₀ k) → p.Static β → Path β.cl [] (.data k₀.wires) (.data k.wires)
  | _, nil, _ => nil
  | _, snoc p st, h => snoc (p.wires hβ h.1) (st.wires hβ h.2)
termination_by structural _ p => p

/-- The number of wires of the part, computed as the path says if it does. -/
@[expose] public def wireCount (β : Modes R) : {k : Kind} → Path R W k₀ k → Sz β.cl [] k.wires.size
  | _, snoc _ (.sized z) => z.wires β
  | _, _ => .lit _

variable (p : Path R W k₀ k) (h : p.Static β) (r : R.Val) (w : W.Val)

theorem get_stage (x : k₀.Val) : (p.stage hβ h).get (β.cval r) .nil x = p.get r w x := by
  induction p with
  | nil => rfl
  | snoc p st ih => exact (st.get_stage hβ h.2 r w _).trans (congrArg _ (ih h.1))

theorem get_wires (x : k₀.Val) : (p.wires hβ h).get (β.cval r) .nil (k₀.enc x) = k.enc (p.get r w x) := by
  induction p with
  | nil => rfl
  | snoc p st ih => exact (congrArg _ (ih h.1)).trans (st.get_wires hβ h.2 r w _)

theorem put_wires (x : k₀.Val) (y : k.Val) :
    (p.wires hβ h).put (β.cval r) .nil (k₀.enc x) (k.enc y) = k₀.enc (p.put r w x y) := by
  induction p with
  | nil => rfl
  | snoc p st ih =>
    refine .trans (congrArg ((p.wires hβ h.1).put _ _ _) ?_) (ih h.1 _)
    exact (congrArg (Step.put _ _ _ · _) (p.get_wires hβ h.1 r w x)).trans (st.put_wires hβ h.2 r w ..)

theorem offset_wires : (p.wires hβ h).offset (β.cval r) .nil = p.offset r w * wordBits := by
  induction p with
  | nil => simp [wires]
  | snoc p st ih => simp only [wires, offset, ih h.1, st.offset_wires hβ _ r w, Nat.add_mul]

include p in
public theorem wired (h₀ : k₀.Wired) : k.Wired := by cases p; exacts [h₀, trivial]

end Path

/-! ## Sources -/

/-- The wires of all quantum variables: those of `R`, then those of `W`. -/
public abbrev Modes.wires (β : Modes R) (W : Ctx) : List Shape := β.qu W.wires

/-- Their state. -/
public abbrev Modes.state (β : Modes R) (r : R.Val) (w : W.Val) : Basis (β.wires W) := β.qval (W.enc w) r

/-- The wires of a writable place. -/
@[expose] public def Place.toWires (p : Place R W W k) (h : p.path.Static β) : Wires β.cl [] (β.wires W) k.wires :=
  ⟨β.qlift p.v.wires, p.path.wires hβ h⟩

public theorem Place.get_toWires (p : Place R W W k) (h r w₀ w) :
    (p.toWires hβ h).get (β.cval r) .nil (β.state r w) = k.enc (p.get r w₀ w) := by
  rw [toWires, Wires.get, β.getBits_qlift, p.v.getBits_wires]; exact p.path.get_wires hβ h r w₀ _

public theorem Place.put_toWires (p : Place R W W k) (h r w₀ w x) :
    (p.toWires hβ h).put (β.cval r) .nil (β.state r w) (k.enc x) = β.state r (p.put r w₀ w x) := by
  rw [toWires, Wires.put, β.getBits_qlift, p.v.getBits_wires, p.path.put_wires hβ h r w₀, β.setBits_qlift,
    p.v.setBits_wires]
  rfl

include hβ in
public theorem Place.wired (p : Place R W W k) : k.Wired := p.path.wired (hβ.w p.v)

by_recursor
/-- A classical source. -/
@[expose] public def Src.stage : {k : Kind} → (a : Src R W k) → a.Static β → a.quantum β = false → Src β.cl [] k
  | _, r p, hs, h => r ⟨β.cvar p.v h, p.path.stage hβ hs⟩
  | _, word c, _, _ => word c
  | _, idx i, _, _ => idx i
  | _, nat k, _, _ => nat k

by_recursor
/-- The wires of a source. -/
@[expose] public def Src.wires :
    {k : Kind} → (a : Src R W k) → a.Static β → a.quantum β → Wires β.cl [] (β.wires W) k.wires
  | _, r p, hs, h => ⟨β.qvar p.v h, p.path.wires hβ hs⟩
  | _, w p, hs, _ => p.toWires hβ hs

/-- The cells it reads if it is on wires, the variables of `W` being numbered after those of `R`. -/
@[expose, simp] public def Src.qspan (β : Modes R) (r : R.Val) (w : W.Val) : {k : Kind} → Src R W k → Option Span
  | _, .r p => if β.get p.v then some (p.span r w) else none
  | k, .w p => some ⟨R.length + p.v.ix, p.path.offset r w, k.size⟩
  | _, word _ | _, idx _ | _, nat _ => none

namespace Src

variable (a : Src R W k) (hs : a.Static β)

public theorem get_stage (h r w₀ w) : (a.stage hβ hs h).get (β.cval r) .nil .nil = a.get r w₀ w := by
  cases a with
  | r p => exact (p.path.get_stage hβ hs r w₀ _).trans (congrArg _ (β.get_cvar r p.v h))
  | w => cases h
  | _ => rfl

public theorem get_wires (h r w₀ w) : (a.wires hβ hs h).get (β.cval r) .nil (β.state r w) = k.enc (a.get r w₀ w) := by
  cases a with
  | r p => exact (congrArg _ (β.getBits_qvar r _ p.v h)).trans (p.path.get_wires hβ hs r w₀ _)
  | w p => exact p.get_toWires hβ ..
  | _ => cases h

include hβ in
public theorem wired (h : a.quantum β) : k.Wired := by
  cases a with
  | r p => exact p.path.wired (hβ.r p.v h)
  | w p => exact p.wired hβ
  | _ => cases h

theorem span_wires (h r w) : ∃ x ∈ a.qspan β r w, ∃ i,
    (a.wires hβ hs h).span (β.cval r) .nil = ⟨i, x.lo * wordBits, x.len * wordBits⟩ ∧
      ((∃ k, ∃ v : Var R k, ∃ hv, x.root = v.ix ∧ i = (β.qvar (T := W.wires) v hv).ix) ∨
        R.length ≤ x.root ∧ i = x.root - R.length + β.count) := by
  have := Kind.size_wires (a.wired hβ h)
  cases a with
  | r p => exact ⟨_, ite_eq_left h, _, congr(⟨_, $(p.path.offset_wires hβ hs r w), $this⟩), .inl ⟨_, p.v, h, rfl, rfl⟩⟩
  | w p => exact ⟨_, rfl, _, congr(⟨_, $(p.path.offset_wires hβ hs r w), $this⟩), .inr (by simp [wires, Place.toWires])⟩
  | _ => cases h

/-- Sources that are apart have distinct wires. -/
public theorem apart_wires {b : Src R W k'} (hb : b.Static β) (h h' r w)
    (apart : ∀ x ∈ a.qspan β r w, ∀ y ∈ b.qspan β r w, x.Apart y) :
    ((a.wires hβ hs h).span (β.cval r) .nil).Apart ((b.wires hβ hb h').span (β.cval r) .nil) := by
  obtain ⟨x, hx, i, e, hi⟩ := a.span_wires hβ hs h r w
  obtain ⟨y, hy, j, e', hj⟩ := b.span_wires hβ hb h' r w
  rw [e, e']
  refine (apart x hx y hy).imp (fun ne => ?_) fun h => by simp only [wordBits]; omega
  rcases hi with ⟨_, v, hv, ex, rfl⟩ | hi <;> rcases hj with ⟨_, u, hu, ey, rfl⟩ | hj
  · exact fun e => ne (ex.trans ((β.ix_qvar_inj v u hv hu e).trans ey.symm))
  · have := v.ix_lt; have := β.ix_qvar_lt (T := W.wires) v hv; dsimp only; omega
  · have := u.ix_lt; have := β.ix_qvar_lt (T := W.wires) u hu; dsimp only; omega
  · dsimp only; omega

end Src

/-! ## Expressions and conditions -/

by_recursor
/-- A classical expression. -/
@[expose] public def WExp.stage : (e : WExp R W) → e.Static β → e.quantum β = false → WExp β.cl []
  | get a, hs, h => get (a.stage hβ hs h)
  | ix e, hs, _ => ix (e.stage hβ hs)
  | op f x y, hs, h => op f (x.stage hs.1 (Bool.or_eq_false_iff.1 h).1) (y.stage hs.2.1 (Bool.or_eq_false_iff.1 h).2)

by_recursor
/-- The expression over classical variables and wires; classical parts stay classical. -/
@[expose] public def WExp.lift : (e : WExp R W) → e.Static β → QExp β.cl (β.wires W)
  | get a, hs => if h : a.quantum β then .wire (a.wires hβ hs h) else .cl (get (a.stage hβ hs (Bool.eq_false_iff.2 h)))
  | ix e, hs => .cl (ix (e.stage hβ hs))
  | op f x y, hs => if h : (op f x y).quantum β then .op ((Bitwise.of? f).get (hs.2.2 h)) (x.lift hs.1) (y.lift hs.2.1)
      else .cl ((op f x y).stage hβ hs (Bool.eq_false_iff.2 h))

public theorem WExp.eval_stage (e : WExp R W) (hs h r w) : (e.stage hβ hs h).eval (β.cval r) .nil = e.eval r w := by
  induction e with
  | get a => exact a.get_stage hβ ..
  | ix e => exact congrArg _ (e.eval_stage hβ ..)
  | op f x y ih ih' => exact congrArg₂ _ (ih ..) (ih' ..)

public theorem WExp.eval_lift (e : WExp R W) (hs r w) : (e.lift hβ hs).eval (β.cval r) (β.state r w) = e.eval r w := by
  induction e with
  | get a =>
    rw [lift]; split
    · exact (congrArg toBV (a.get_wires hβ _ _ r w w)).trans (toBV_ofBV _)
    · exact a.get_stage hβ ..
  | ix e => exact congrArg _ (e.eval_stage hβ ..)
  | op f x y ih ih' =>
    rw [lift]; split
    · rw [QExp.eval, Bitwise.op_get]; exact congrArg₂ _ (ih ..) (ih' ..)
    · exact eval_stage hβ ..

by_recursor
/-- A classical value. -/
@[expose] public def Exp.stage : {k : Kind} → (e : Exp R W k) → e.Static β → e.quantum β = false → Exp β.cl [] k
  | _, word e, hs, h => word (e.stage hβ hs h)
  | _, idx i small fits, hs, _ => idx (i.stage hβ hs) small fits
  | _, nat z, _, _ => nat (z.stage β)
  | _, zero s z, _, _ => zero s (z.stage β)

public theorem Exp.eval_stage (e : Exp R W k) (hs h r w) : (e.stage hβ hs h).eval (β.cval r) .nil = e.eval r w := by
  cases e with
  | word e => exact e.eval_stage hβ ..
  | idx i => exact Fin.ext (i.eval_stage hβ ..)
  | _ => rfl

by_recursor
/-- A classical condition, or a word on wires whose being nonzero is compared with a bit. -/
@[expose] public def Cond.stage : (c : Cond R W) → c.Static β → Cond β.cl [] ⊕ Bool × QExp β.cl (β.wires W)
  | zero e, hs =>
    if h : e.quantum β then .inr (false, e.lift hβ hs) else .inl (zero (e.stage hβ hs (Bool.eq_false_iff.2 h)))
  | eq x y, hs => .inl (eq (x.stage hβ hs.1) (y.stage hβ hs.2))
  | lt x y, hs => .inl (lt (x.stage hβ hs.1) (y.stage hβ hs.2))
  | not c, hs => (c.stage hs).map not fun x => (!x.1, x.2)

public theorem Cond.eval_stage (c : Cond R W) (hs r w) : c.eval r w = (c.stage hβ hs).elim
    (·.eval (β.cval r) .nil) fun x => decide (x.2.eval (β.cval r) (β.state r w) ≠ 0) == x.1 := by
  induction c with
  | zero e => rw [stage]; split <;> simp [e.eval_lift hβ hs r w, e.eval_stage hβ hs _ r w]
  | eq x y | lt x y => simp [stage, Num.eval_stage hβ _ _ r w]
  | not c ih => rw [eval, ih hs, stage]; rcases c.stage hβ hs with _ | ⟨_ | _, _⟩ <;> simp

end Crypto.Lang
