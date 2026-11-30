/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Program
public import Crypto.Lang.Program.Host
public import Crypto.Lang.Program.Told
public import Crypto.Asm.Overhead
public import Crypto.Lang.Tactic

/-! # Reductions

A reduction lays out its variables, prepares an input, runs a guest program on it while answering its oracle calls, and
computes a result. Its text has a place for the guest. -/

namespace Crypto.Lang

open Asm ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type}

/-- The layout has room for the stack of the parts, and the areas of the guest are in their places. -/
public structure Layout.Houses {ar : Arity Ω' Ξ'} {Θ : QSig Ω Ξ} {n ℓ m : ℕ} {R R' W : Ctx} {Q : List Shape} {room : ℕ∞}
    (L : Layout n R W room) (H : Host ar Θ R' W ℓ m Q) (pre post : Stmt Θ R' W Q) : Prop where
  pre : pre.stack ≤ room
  post : post.stack ≤ room
  call : ∀ o, (H.call o).stack ≤ room
  qcall : ∀ x, (H.qcall x).stack ≤ room
  input : (L.w.get H.input).far = false
  output : (L.w.get H.output).far = false
  query : (L.w.get H.query).far = false

public theorem Layout.houses {ar : Arity Ω' Ξ'} {Θ : QSig Ω Ξ} {n ℓ m : ℕ} {R R' W : Ctx} {Q : List Shape}
    {L : Layout n R W} {H : Host ar Θ R' W ℓ m Q} {pre post : Stmt Θ R' W Q} : L.Houses H pre post :=
  have near {k} (v : Var W k) := L.roomy.near.2.2 v
  ⟨le_top, le_top, fun _ => le_top, fun _ => le_top, near _, near _, near _⟩

/-- A reduction at level `n` that is told the further numbers `s` and starts on the wires `Q`: its guest reads `ℓ` words
and returns `m`; it returns `m'`. -/
public structure Reduction (ar : Arity Ω' Ξ') (Θ : QSig Ω Ξ) (n ℓ m m' : ℕ) (s : List ℕ := [])
    (Q : List Shape := []) : Type 1 where
  {R W : Ctx}
  {room : ℕ∞}
  layout : Layout n R W room
  host : Host ar Θ (toldCtx s R) W ℓ m Q
  pre : Stmt Θ (toldCtx s R) W Q
  post : Stmt Θ (toldCtx s R) W Q
  result : Src R W (.vec m')
  /-- the number that the guest is told -/
  lv : ℕ := ℓ
  level : SizeArg (toldCtx (n :: s) R) lv := by size_arg
  /-- the number of qubits that the guest gets -/
  k : ℕ := 0
  width : SizeArg (toldCtx (n :: s) R) k := by size_arg
  few : s.length ≤ 3 := by simp
  wires : Q.length ≤ 1 := by simp
  houses : layout.Houses host pre post := by exact Layout.houses

namespace Reduction

variable {ar : Arity Ω' Ξ'} {Θ : QSig Ω Ξ} {n ℓ m m' : ℕ} {s : List ℕ} {Q : List Shape}
  (X : Reduction ar Θ n ℓ m m' s Q)

/-- The places of the variables. -/
public abbrev env : Env := (X.layout.env 0 Q).told 2 s.length

/-- The bounds on their addresses. -/
public abbrev bounds : Bounds := X.layout.bounds 0 Q

/-- The values that are read. -/
public abbrev read (μ : ℕ → Word) : (toldCtx s X.R).Val := toldVal s (X.layout.readR μ)

/-- The state in which the guest starts, from the memory `μ`. -/
public noncomputable abbrev start (μ : ℕ → Word) : Comp Θ X.W.Val := ⟦X.pre⟧ (X.read μ) (X.layout.readW μ)

/-- The first part, then `u`, then the last part and the result. -/
@[expose] public noncomputable def denAround (u : X.W.Val → Comp Θ X.W.Val) (μ : ℕ → Word) : Comp Θ (Fin m' → Word) :=
  (((X.start μ).bind u).bind (⟦X.post⟧ (X.read μ))).map fun x => X.result.get (X.layout.readR μ) x x

/-- The meaning, for a guest that behaves as `t`. -/
@[expose] public noncomputable def den (t : List Word → Comp ar.qsig (Fin m → Word)) (μ : ℕ → Word) :
    Comp Θ (Fin m' → Word) :=
  X.denAround (X.host.den X.k t (X.read μ)) μ

/-- The same for a guest that finds `w` qubits. -/
@[expose] public noncomputable def denOn (w : ℕ) (t : List Word → Comp ar.qsig (Fin m → Word)) (μ : ℕ → Word) :
    Comp Θ (Fin m' → Word) :=
  X.denAround (X.host.denOn w t (X.read μ)) μ

section
variable {t : List Word → Comp ar.qsig (Fin m → Word)} {μ : ℕ → Word} {x : X.W.Val}

public theorem den_eq_denOn (none : X.k = 0 := by rfl) : X.den t μ = X.denOn 0 t μ := by
  rw [den, none]; exact congrArg (X.denAround · μ) (funext fun _ => X.host.den_zero)

/-- If the first part ends in the state `x`. -/
public theorem denAround_of_start (h : X.start μ = .done x) (u : X.W.Val → Comp Θ X.W.Val) : X.denAround u μ =
    ((u x).bind (⟦X.post⟧ (X.read μ))).map fun z => X.result.get (X.layout.readR μ) z z := by
  rw [denAround, h, done_bind]

end

/-! ## The text -/

eager_def
/-- The code around `c`, the names renamed by `f`. -/
@[expose] public def around {Ω'' : Type} (f : Ω → Ω'') (c : Code Ω'' Ξ) : Code Ω'' Ξ :=
  X.layout.wrap 0 Q (.seq (.seq ((X.pre.code X.env).mapNames f id) c) ((X.post.code X.env).mapNames f id)) X.result

eager_def
/-- The code with a call of a new name, after `first`, in place of the guest. -/
@[expose] public def body (first : Block := []) : Code (Ω ⊕ Fin 1) Ξ :=
  X.around .inl (first.andThen (.call (.inr 0) (X.host.base X.env)))

/-- Where the number `z` is found when the guest is entered. -/
public abbrev operand {k : ℕ} (z : SizeArg (toldCtx (n :: s) X.R) k) : AOp :=
  z.op ((X.layout.env 0 Q).told 1 (s.length + 1))

eager_def
/-- The handlers and the frame of the guest. -/
@[expose] public def site : Asm.Site Ω Ξ Ω' Ξ' := X.host.site X.env (X.operand X.width) (X.operand X.level)

section
variable {ar' : Arity Ω' Ξ'} {Θ' : QSig Ω Ξ} {n' ℓ' k k' : ℕ} {s' : List ℕ} {Q' : List Shape}
  (X' : Reduction ar' Θ' n' ℓ' k k' s' Q')

/-- Two reductions, at two levels for example, have one text. -/
public structure SameText : Prop where
  block : X.layout.block 0 = X'.layout.block 0
  env : X.env = X'.env
  base : X.host.base X.env = X'.host.base X'.env
  around : ∀ {Ω''} (f : Ω → Ω'') c, X.around f c = X'.around f c
  site : X.site = X'.site

variable {X X'}

section Parts
variable (site : ∀ E k lv, X.host.site E k lv = X'.host.site E k lv)
  (told : ∀ E, X.level.op E = X'.level.op E ∧ X.width.op E = X'.width.op E) (lengths : s.length = s'.length)
  (same : X.layout.env 0 Q = X'.layout.env 0 Q')
include lengths same

public theorem env_congr : X.env = X'.env := by rw [Reduction.env, same, lengths]

include site told in
public theorem site_congr : X.site = X'.site := by
  simp only [Reduction.site, operand, env_congr lengths same, same, lengths, site, told]

end Parts

public theorem base_congr (env : X.env = X'.env) (input : X.host.input.ix = X'.host.input.ix) :
    X.host.base X.env = X'.host.base X'.env := by
  rw [Host.base, Var.loc, env, input]; rfl

public theorem SameText.of_parts (layout : X.layout.formulas = X'.layout.formulas) (pre : X.pre.code = X'.pre.code)
    (post : X.post.code = X'.post.code) (site : ∀ E k lv, X.host.site E k lv = X'.host.site E k lv)
    (places : X.host.input.ix = X'.host.input.ix ∧ ∀ E, X.result.ret E = X'.result.ret E := by
      exact ⟨rfl, fun _ => rfl⟩)
    (told : ∀ E, X.level.op E = X'.level.op E ∧ X.width.op E = X'.width.op E := by exact fun _ => ⟨rfl, rfl⟩)
    (lengths : s.length = s'.length ∧ Q.length = Q'.length := by exact ⟨rfl, rfl⟩) : X.SameText X' := by
  obtain ⟨block, same⟩ := Layout.code_congr layout 0
  replace same := same Q Q' lengths.2
  have env := env_congr lengths.1 same
  exact ⟨block, env, base_congr env places.1,
    fun _ _ => by simp only [Reduction.around, Layout.wrap, env, block, same, pre, post, places],
    site_congr site told lengths.1 same⟩

public theorem SameText.body (h : X.SameText X') (first : Block := []) : X.body first = X'.body first := by
  rw [Reduction.body, h.around, h.base]; rfl

section At
variable {Ω'' Ξ'' : Type} [Fintype Ω''] [Fintype Ξ''] [DecidableEq Ω''] [DecidableEq Ξ''] (S : Asm.Site Ω Ξ Ω'' Ξ'')
  (first : Block)

variable (X) in
/-- The text that runs the guest at the site `S`, after `first`. -/
@[expose] public def textAt : HostProgram Ω'' Ξ'' Ω Ξ := (X.body first).hostText S

variable (X) in
/-- Its length without the guest, and the steps that load its literals. -/
@[expose] public def overheadAt : ℕ := ((X.body first).plug S .nil).overhead

public theorem SameText.textAt (h : X.SameText X') : X.textAt S first = X'.textAt S first := by
  rw [Reduction.textAt, h.body first, Reduction.textAt]

public theorem SameText.overheadAt (h : X.SameText X') : X.overheadAt S first = X'.overheadAt S first := by
  rw [Reduction.overheadAt, h.body first, Reduction.overheadAt]

end At

variable [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] (X)

/-- The text. -/
@[expose] public def text : HostProgram Ω' Ξ' Ω Ξ := X.textAt X.site []

/-- The length of the text without the guest, and the steps that load its literals. -/
@[expose] public def overhead : ℕ := X.overheadAt X.site []

variable {X}

public theorem SameText.text (h : X.SameText X') : X.text = X'.text :=
  (h.textAt ..).trans (congrArg (X'.textAt · []) h.site)

public theorem SameText.overhead (h : X.SameText X') : X.overhead = X'.overhead :=
  (h.overheadAt ..).trans (congrArg (X'.overheadAt · []) h.site)

end

section
variable {Ω'' Ξ'' : Type} [Fintype Ω''] [Fintype Ξ''] [DecidableEq Ω''] [DecidableEq Ξ''] (S : Asm.Site Ω Ξ Ω'' Ξ'')
  (G : Prog Ω'' Ξ'')

public theorem plug_around (c : Code (Ω ⊕ Fin 1) Ξ) : (X.around .inl c).plug S G = X.around id (c.plug S G) := by
  simp [around, Layout.wrap, Code.mapNames_id]

end

public theorem avoids_around {Ω'' : Type} (f : Ω → Ω'') {c : Code Ω'' Ξ} {q : Prop} {h} (wires : q → Q = [])
    (hc : c.Avoids q h) : (X.around f c).Avoids q h :=
  have part (S : Stmt Θ _ X.W Q) := ((S.avoids_code X.env).mono wires le_top).mapNames (n := h) f id
  (Layout.avoids_wrap ..).2 ⟨⟨part X.pre, hc⟩, part X.post⟩

section
variable {Ω'' Ξ'' : Type} [Fintype Ω''] [Fintype Ξ''] [DecidableEq Ω''] [DecidableEq Ξ''] (G : Prog Ω'' Ξ'')
  {S : Asm.Site Ω Ξ Ω'' Ξ''} {first : Block}

public theorem plug_body :
    (X.body first).plug S G = X.around id (first.andThen (S.run G (X.host.base X.env))) :=
  (X.plug_around ..).trans (congrArg _ (first.plug_andThen ..))

public theorem plug_textAt : (X.textAt S first).plug G = ((X.body first).plug S G).assemble := Code.plug_hostText ..

public theorem overheadAt_plug : ((X.body first).plug S G).overhead = X.overheadAt S first + G.length := by
  rw [Code.overhead_plug, overheadAt, show (X.body first).marks = 1 by simp [body, around, Layout.wrap], Nat.one_mul]

/-- Without wires the text is classical if the run of the guest is. -/
public theorem classical_textAt (h : Q = []) (run : (S.run G (X.host.base X.env)).Classical) :
    ((X.textAt S first).plug G).Classical := by
  rw [plug_textAt, plug_body]
  exact Code.Classical.assemble (X.avoids_around id (fun _ => h) ((Block.avoids_andThen ..).2 run))

end

variable [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] (G : Prog Ω' Ξ')

public theorem plug_text : X.text.plug G = (X.body.plug X.site G).assemble := X.plug_textAt G

/-- Without wires and with a classical guest that gets no qubits the text is classical. -/
public theorem classical_text (h : Q = []) (none : X.operand X.width = .lit 0 := by rfl) (cl : G.Classical) :
    (X.text.plug G).Classical :=
  X.classical_textAt G h (by rw [site, none]; exact X.host.classical_run _ h _ _ cl)

/-! ## Time -/

omit [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] in
/-- The steps outside the guest and the answers. -/
@[expose] public def fixed (p : Prices Ω Ξ) : ℕ :=
  X.layout.wrapCost 0 Q X.result + X.pre.cost p X.env X.bounds + X.post.cost p X.env X.bounds +
    frameSteps ar.qsig ℓ m X.bounds

/-- What a call of the guest costs. -/
public abbrev price (p : Prices Ω Ξ) : Prices Ω' Ξ' := X.host.price X.env X.bounds p

/-- The time, for a guest that takes the time `T c` when its calls cost `c`. -/
@[expose] public def time (T : Prices Ω' Ξ' → ℕ) (p : Prices Ω Ξ) : ℕ := X.overhead + X.fixed p + T (X.price p)

end Reduction

end Crypto.Lang
