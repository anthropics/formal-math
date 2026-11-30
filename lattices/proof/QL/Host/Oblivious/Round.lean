/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Oblivious.Load
public import QL.Host.Oblivious.Rounds
public import Crypto.Lang.Lib.BitArray
import Batteries.Data.BitVec.Lemmas
import Crypto.Words.Memory

/-! # The rounds of the tree machine on a heap

`round N H` is one round as a procedure; the handler `H` answers the host's instruction, `N` records marked values. A
relation between computations and `X` that both respect holds of all the rounds. -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Crypto.Comp ITree
open QL.BinaryTree hiding id

/-! ## The procedures -/

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {Γ : Lang.Ctx} {Q : List Shape}

/-- The variables of a round: the configuration is at `s`; a handler reads `query` and writes `out` and the heap. -/
context Slots (M : ℕ) where
  query rest : vec M
  flag : word
  s out : vec M
  .. Mem M

/-- Procedures on these variables; `Γ` are further sizes and `Q` the wires. -/
abbrev Handler (Θ : QSig Ω Ξ) (M : ℕ) (Γ : Lang.Ctx) (Q : List Shape) := Stmt Θ (.nat M :: Γ) (Slots M) Q

/-- Not `nil` if the instruction on top of the stack is the host's. -/
@[expose] def asksEx : TreeEx := TreeEx.tl^[10] (.hd (.hd (.tl .self)))

/-- The code that the instruction on top of the stack carries; not `nil` if it is marked. -/
@[expose] def markEx : TreeEx := .hd (.hd (.hd (.tl .self)))

/-- A marked instruction is replaced by the code that it carries. -/
@[expose] def openEx : TreeEx := .cons (.hd .self) (.cons markEx (.tl (.tl .self)))

/-- `flag := 0` unless the host is asked. -/
@[expose] proc look (M : ℕ) (size M) (in .. Γ) (var .. Slots M) (wire .. Q) using Θ :=
  (compile M asksEx) s out
  test out flag

/-- A step without the host. -/
@[expose] proc stepOn (M : ℕ) (size M) (in .. Γ) (var .. Slots M) (wire .. Q) using Θ :=
  (compile M stepEx) s out
  copy out s

/-- The value is the query; the stack loses its top. -/
@[expose] proc fetch (M : ℕ) (size M) (in .. Γ) (var .. Slots M) (wire .. Q) using Θ :=
  get A s query
  (compile M (.tl (.tl .self))) s rest

/-- The answer is put before the rest of the stack. -/
@[expose] proc resume (M : ℕ) (size M) (in .. Γ) (var .. Slots M) (wire .. Q) using Θ :=
  alloc M out rest s

/-- `flag := 0` unless the instruction marks the value. -/
@[expose] proc lookMark (M : ℕ) (size M) (in .. Γ) (var .. Slots M) (wire .. Q) using Θ :=
  (compile M markEx) s out
  test out flag
  get A s query

/-- One round; `N` records a value that is marked, `H` answers the host's instruction. -/
@[expose] def round {M : ℕ} (N H : Handler Θ M Γ Q) : Handler Θ M Γ Q :=
  (look M).seq (.ite (.zero (.get (place% => flag)))
    ((lookMark M).seq ((Stmt.ite (.zero (.get (place% => flag))) .skip N).seq (stepOn M)))
    ((fetch M).seq (H.seq (resume M))))

/-- The heap with the stack that `e` writes and the value `start L` of the input. -/
@[expose] proc setup (L M : ℕ) (e : Code Θ M) (size L M) (in x : vec L) (var s : vec M) (var .. Mem M) using Θ :=
  var ones : vec (64 * L)
  var b : vec (64 * L)
  var ones' : vec L
  var z : vec L
  var p : vec M
  var t : vec M
  var v : vec M
  var u : vec M
  init M
  e v u
  fill 1 ones
  fill 1 ones'
  unpackBits (Nat.mul_comm ..).le x b
  pushBits M (64 * L) ones b p
  pushBits M L ones' z t
  alloc M t p v
  alloc M v u s

/-- The words of the result if the run has halted, else zero. -/
@[expose] proc finish (L M : ℕ) (size L M) (in s : vec M) (in A B : vec M (vec M)) (var y : vec L) :=
  var t : vec M
  var c : word := 0
  var b : vec (64 * L)
  get B s t
  test t c
  fill 0 y
  if c = 0 then
    get A s t
    readBits M (64 * L) t A B b
    packBits (Nat.mul_comm ..).le b y

/-- Handlers of the whole program: they know the words `L` of the input, the rounds `R` and two more sizes, and have
`w` wires. -/
abbrev MainHandler (Θ : QSig Ω Ξ) (w L M R T K : ℕ) := Handler Θ M [.nat L, .nat R, .nat T, .nat K] [.vec w .one]

/-- Families of handlers; the oracles may depend on the number of words of the input, the number of wires on the number
of rounds. -/
abbrev Handlers (Θ : ℕ → QSig Ω Ξ) (w : ℕ → ℕ) := ∀ L M R T K, MainHandler (Θ L) (w R) L M R T K

/-- Where the handlers find their variables in the program. -/
@[expose] def handlerEnv : Env where
  R := [.areg 11, .areg 5, .areg 6, .areg 7, .areg 8]
  W := [.mem (.reg 10), .mem (.reg 22), .reg 10, .mem (.reg 23), .mem (.reg 25), .mem (.reg 26), .mem (.reg 27),
    .mem (.reg 28)]
  Q := [.mem (.lit 0)]
  top := .reg 29
  nd := 40
  na := 61

/-- The texts of the handlers are short. -/
abbrev Handlers.Short {Θ : ℕ → QSig Ω Ξ} {w : ℕ → ℕ} (H : Handlers Θ w) : Prop :=
  ((H 0 0 0 0 0).code handlerEnv).overhead ≤ 1000000

/-- The whole run: `L` words are read, `R` rounds are made, `R` words are written. -/
@[expose] proc body (w L M R T K : ℕ) (e : Code Θ M) (N H : MainHandler Θ w L M R T K) (size L M R T K)
    (in x : vec L) (var y : vec R) (wire q : vec w) using Θ :=
  var query : vec M
  var rest : vec M
  var flag : word := 0
  var s : vec M
  var out : vec M
  var top : vec M
  var A : vec M (vec M)
  var B : vec M (vec M)
  setup L M e x s
  for _ in range R do (round N H) q
  finish R M s A B y

/-! ## One round -/

variable {L M k : ℕ} {N H : Handler Θ M Γ Q} {r : Γ.Val} {w : Slots.Val M} {v c l : QL.BinaryTree}

/-- The heap among the variables of a round. -/
abbrev heap (w : Slots.Val M) : Mem.Val M := w.2.2.2.2.2

/-- The variables after a handler has written the pointer `o` and the heap `m`. -/
abbrev answered (w : Slots.Val M) (o : Fin M → Word) (m : Mem.Val M) : Slots.Val M :=
  (w.query, w.rest, w.flag, w.s, o, m)

/-- The variables hold the configuration `v ⫶ l` in at most `n` rows. -/
@[expose] def Holds (w : Slots.Val M) (n : ℕ) (v l : BinaryTree) : Prop :=
  ∃ g, Good (heap w) g ∧ g.top ≤ n ∧ g.Pts w.s (v ⫶ l)

theorem eval_asksEx : asksEx.eval (v ⫶ c ⫶ l) = .nil ↔ c.Own := iterate_tl_eq_nil 10 _

/-- At another instruction a round is a step; a value that is marked is recorded first. -/
private theorem round_step {t} (h : Holds w t v l) (hl : asksEx.eval (v ⫶ l) = .nil) :
    ∃ w₁ : Slots.Val M, ∃ g,
      ⟦round N H⟧ ((), r) w = (⟦if l.hd.hd.hd = nil then .skip else N⟧ ((), r) w₁).bind (⟦stepOn (Q := Q) M⟧ ((), r)) ∧
      Good (heap w₁) g ∧ g.top ≤ t ∧ g.Pts w₁.query v ∧ g.Pts w₁.s (v ⫶ l) := by
  obtain ⟨query, rest, flag, s, out, m⟩ := w
  obtain ⟨g, hm : Good m g, ht, hs : g.Pts s _⟩ := h
  obtain ⟨p, m₁, g₁, e₁, h₁, x₁ : g.Ext 0 g₁, p₁⟩ := does_compile (Θ := Θ) asksEx _ _ out _ g hm hs hm.le
  have := x₁.le'
  obtain ⟨u, m₂, g₂, e₂, h₂, x₂ : g₁.Ext 0 g₂, p₂⟩ := does_compile (Θ := Θ) markEx _ _ p m₁ g₁ h₁ (hs.mono x₁) h₁.le
  have := x₂.le'
  obtain ⟨q, _, get, hq, -⟩ := h₂.get (Θ := Θ) ((hs.mono x₁).mono x₂)
  refine ⟨(q, rest, (if l.hd.hd.hd = nil then 0 else BitVec.allOnes 64 : Word), s, u, m₂), g₂, ?_, h₂, by omega,
    hq, (hs.mono x₁).mono x₂⟩
  change g₂.Pts u l.hd.hd.hd at p₂
  change Mem.Val M at m
  unpack m
  unpack m₁
  unpack m₂
  simp only [Mem.Val.A] at get
  by_cases plain : l.hd.hd.hd = nil
  · run_proc [round, look, lookMark, e₁, h₁.test p₁, hl, ite_true, e₂, h₂.test p₂, plain, (get _).1]
  · run_proc [round, look, lookMark, e₁, h₁.test p₁, hl, ite_true, e₂, h₂.test p₂, plain, ite_false,
      allOnes_ne_zero, (get _).1]

private theorem den_stepOn {o m g} (hm : Good m g) (hs : g.Pts w.s (v ⫶ l)) (room : g.top + 14 ≤ M + 1) :
    ∃ w', ⟦stepOn (Θ := Θ) (Q := Q) M⟧ ((), r) (answered w o m) = .done w' ∧
      Holds w' (g.top + 14) (step (v, l)).1 (step (v, l)).2 := by
  obtain ⟨query, rest, flag, s, out, _⟩ := w
  obtain ⟨u, m', g', e, h', x, p⟩ := does_compile (Θ := Θ) stepEx _ _ o m g hm hs (by rw [rows_stepEx]; omega)
  refine ⟨(query, rest, flag, u, u, m'), ?_, g', h', (rows_stepEx ▸ x).le', eval_stepEx v l ▸ p⟩
  unpack m; unpack m'
  run_proc [stepOn, e]

/-- At the host's instruction a round is the handler's answer, put before the rest of the stack. -/
private theorem round_host {t} (h : Holds w t v (c ⫶ l)) (hc : ¬c.Own) :
    ∃ w₁ : Slots.Val M, ∃ g, ⟦round N H⟧ ((), r) w = (⟦H⟧ ((), r) w₁).bind (⟦resume (Q := Q) M⟧ ((), r)) ∧
      Good (heap w₁) g ∧ g.top ≤ t ∧
      g.Pts w₁.query v ∧ g.Pts w₁.rest l := by
  obtain ⟨query, rest, flag, s, out, m⟩ := w
  obtain ⟨g, hm : Good m g, ht, hs : g.Pts s _⟩ := h
  obtain ⟨p, m₁, g₁, e₁, h₁, x₁ : g.Ext 0 g₁, p₁⟩ := does_compile (Θ := Θ) asksEx _ _ out _ g hm hs hm.le
  have := x₁.le'
  obtain ⟨q, _, get, hq, -⟩ := h₁.get (Θ := Θ) (hs.mono x₁)
  obtain ⟨u, m₂, g₂, e₂, h₂, x₂ : g₁.Ext 0 g₂, p₂⟩ := does_compile (Θ := Θ) (.tl (.tl .self)) _ _ rest m₁ g₁ h₁
    (hs.mono x₁) h₁.le
  have := x₂.le'
  refine ⟨(q, u, BitVec.allOnes 64, s, p, m₂), g₂, ?_, h₂, by omega, hq.mono x₂, p₂⟩
  change Mem.Val M at m
  unpack m
  unpack m₁
  unpack m₂
  simp only [Mem.Val.A] at get
  run_proc [round, look, fetch, e₁, h₁.test p₁, eval_asksEx, hc, ite_false, allOnes_ne_zero, e₂, (get _).1]

private theorem den_resume {o m g u} (hm : Good m g) (ho : g.Pts o u) (hl : g.Pts w.rest l) (room : g.top ≤ M) :
    ∃ w', ⟦resume (Θ := Θ) (Q := Q) M⟧ ((), r) (answered w o m) = .done w' ∧ Holds w' (g.top + 1) u l := by
  obtain ⟨query, rest, flag, s, out, _⟩ := w
  obtain ⟨s', m', g', e, h', x, p⟩ := hm.alloc (Θ := Θ) (b := rest) ho hl room s
  refine ⟨(query, rest, flag, s', o, m'), ?_, g', h', x.le', p⟩
  unpack m; unpack m'
  run_proc [resume, e]

/-! ## All the rounds -/

universe u
variable {β : Type} {X : Type u} {R : Comp Θ β → X → Prop} {halt : BinaryTree → X} {stop : X}
  {mark : BinaryTree → X → X} {host : BinaryTree → (BinaryTree → X) → X}

/-- `H` takes at most `k` rows and acts as `host` says, as far as `R` can tell. -/
@[expose] def Handles (H : Handler Θ M Γ Q) (r : Γ.Val) (k : ℕ) (R : Comp Θ β → X → Prop)
    (host : BinaryTree → (BinaryTree → X) → X) :
    Prop :=
  ∀ v (w : Slots.Val M) g (F : Slots.Val M → Comp Θ β) (f : BinaryTree → X), Good (heap w) g → g.Pts w.query v →
    g.top + k ≤ M + 1 → (∀ o m g' u, Good m g' → g.Ext k g' → g'.Pts o u → R (F (answered w o m)) (f u)) →
      R ((⟦H⟧ ((), r) w).bind F) (host v f)

theorem Handles.mono (h : Handles H r k R host) {k' : ℕ} (hk : k ≤ k') : Handles H r k' R host :=
  fun v w g F f hm hv room next => h v w g F f hm hv (by omega) fun o m g' u hm' ext => next o m g' u hm' (ext.mono hk)

/-- After the handler, `E` looks at the answer and acts as `after` says. -/
theorem Handles.seq {E : Handler Θ M Γ Q} {after : BinaryTree → X → X} (h : Handles H r k R host)
    (hE : ∀ (z : Slots.Val M) g u (F : Slots.Val M → Comp Θ β) x, Good (heap z) g → g.Pts z.out u → R (F z) x →
      R ((⟦E⟧ ((), r) z).bind F) (after u x)) :
    Handles (H.seq E) r k R fun v f => host v fun u => after u (f u) := fun v w g F f hm hv room next => by
  rw [Stmt.den_seq, ITree.bind_assoc]
  exact h v w g _ _ hm hv room fun o m g' u hm' ext ho => hE _ g' u F _ hm' ho (next o m g' u hm' ext ho)

/-- `N` takes at most `k` rows and acts as `mark` says. -/
@[expose] def Marks (N : Handler Θ M Γ Q) (r : Γ.Val) (k : ℕ) (R : Comp Θ β → X → Prop) (mark : BinaryTree → X → X) :
    Prop :=
  ∀ v (w : Slots.Val M) g (F : Slots.Val M → Comp Θ β) (x : X), Good (heap w) g → g.Pts w.query v →
    g.top + k ≤ M + 1 → (∀ o m g', Good m g' → g.Ext k g' → R (F (answered w o m)) x) →
      R ((⟦N⟧ ((), r) w).bind F) (mark v x)

theorem marks_skip : Marks (.skip : Handler Θ M Γ Q) r k R fun _ x => x :=
  fun _ w g _ _ hm _ _ next => next w.out _ g hm (.refl _)

/-- The rounds, then `κ`, are related to the run. -/
theorem Handles.rounds (hH : Handles H r k R host) (hN : Marks N r k R mark) {κ : Slots.Val M → Comp Θ β}
    (h₁ : ∀ w t y, Holds w t y nil → R (κ w) (halt y)) (h₂ : ∀ w t v c l, Holds w t v (c ⫶ l) → R (κ w) stop)
    (n : ℕ) {t} (h : Holds w t v l) (room : t + n * (k + 14) ≤ M + 1) :
    R ((forM (fun (_ : Fin n) => ⟦round N H⟧ ((), r)) w).bind κ) (recorded halt stop host mark n v l) := by
  induction n generalizing t w v l with
  | zero => cases l; exacts [h₁ _ _ _ h, h₂ _ _ _ _ _ h]
  | succ n ih =>
    rw [Nat.succ_mul] at room
    rw [forM_succ, ITree.bind_assoc]
    by_cases hl : asksEx.eval (v ⫶ l) = .nil
    · obtain ⟨w₁, g, e, hm, ht, hv, hs⟩ := round_step (N := N) (H := H) (r := r) h hl
      have next o m g' (hm' : Good m g') (x : g.Ext k g') :
          R ((⟦stepOn (Q := Q) M⟧ ((), r) (answered w₁ o m)).bind fun w =>
            (forM (fun (_ : Fin n) => ⟦round N H⟧ ((), r)) w).bind κ)
            (recorded halt stop host mark n (step (v, l)).1 (step (v, l)).2) := by
        have := x.le'
        obtain ⟨w', e', h'⟩ := den_stepOn (Θ := Θ) (Q := Q) (r := r) (o := o) hm' (hs.mono x) (by omega)
        rw [e', done_bind]
        exact ih h' (by omega)
      rw [e, ITree.bind_assoc]
      obtain _ | ⟨c, l⟩ := l
      · simp only [step, recorded_nil] at next ⊢
        exact marks_skip v w₁ g _ _ hm hv (by omega) next
      by_cases plain : c.hd.hd = nil
      · rw [hd_cons, ite_eq_left plain, recorded_plain (eval_asksEx.1 hl) plain]
        exact marks_skip v w₁ g _ _ hm hv (by omega) next
      · rw [hd_cons, ite_eq_right plain, recorded_mark (eval_asksEx.1 hl) plain]
        exact hN v w₁ g _ _ hm hv (by omega) next
    obtain _ | ⟨c, l⟩ := l
    · exact (hl rfl).elim
    have hc := mt eval_asksEx.2 hl
    obtain ⟨w₁, g, e, hm, ht, hv, hl⟩ := round_host (N := N) (H := H) (r := r) h hc
    rw [e, ITree.bind_assoc, recorded_host hc]
    refine hH v w₁ g _ _ hm hv (by omega) fun o m g' u hm' x ho => ?_
    have := x.le'
    obtain ⟨w', e', h'⟩ := den_resume (Θ := Θ) (Q := Q) (r := r) hm' ho (hl.mono x) (by omega)
    rw [e', done_bind]
    exact ih h' (by omega)

/-! ## The start, the end, the whole run -/

/-- The words that hold the first bits of a result. -/
@[expose] def outWords (L : ℕ) (y : BinaryTree) : Fin L → Word := wordsOfBits L (outBits (64 * L) y)

theorem bitsOfWords_outWords {m : ℕ} (hm : m ≤ 64 * L) (y : BinaryTree) : bitsOfWords m (outWords L y) = outBits m y :=
  BitVec.eq_of_getLsbD_eq fun i hi => by simp [outWords, outBits, hi, hi.trans_le hm]

theorem den_setup {e : Code Θ M} (he : Loads e k c) (room : 65 * L + k + 4 ≤ M) (x : List Word) :
    ∃ s, ∃ m : Mem.Val M, ∃ g, ⟦setup L M e⟧ { x := fun j => x.getD j 0 }
        (fun _ => 0, fun _ => 0, fun _ _ => 0, fun _ _ => 0, ()) = .done (s, m) ∧
      Good m g ∧ g.top ≤ 65 * L + k + 5 ∧ g.Pts s (start L x ⫶ c) := by
  obtain ⟨m₀, e₀, h₀⟩ := den_init (Θ := Θ) (M := M)
  obtain ⟨u, m₁, g₁, e₁, h₁, x₁, p₁⟩ := he (fun _ => 0) (fun _ => 0) m₀ h₀ (by omega)
  obtain ⟨p, m₂, g₂, e₂, h₂, x₂, p₂⟩ := h₁.pushBits (Θ := Θ) (n := 64 * L) (fun _ => 1)
    (fun i => bitW ((natOfWords fun j : Fin L => x.getD j 0).testBit i)) (by omega) fun _ => 0
  have := x₂.le'
  obtain ⟨t, m₃, g₃, e₃, h₃, x₃, p₃⟩ := h₂.pushBits (Θ := Θ) (n := L) (fun _ => 1) (fun _ => 0) (by omega) fun _ => 0
  have := x₃.le'
  obtain ⟨v, m₄, g₄, e₄, h₄, x₄, p₄⟩ := h₃.alloc (Θ := Θ) p₃ (p₂.mono x₃) (by omega) fun _ => 0
  have := x₄.le'
  obtain ⟨s, m₅, g₅, e₅, h₅, x₅, p₅⟩ := h₄.alloc (Θ := Θ) p₄ (((p₁.mono x₂).mono x₃).mono x₄) (by omega) fun _ => 0
  have := x₅.le'
  refine ⟨s, m₅, g₅, ?_, h₅, by omega, ?_⟩
  · unpack m₀
    unpack m₁
    unpack m₂
    unpack m₃
    unpack m₄
    unpack m₅
    run_proc [setup, e₀, den_unpackBits, e₁, e₂, e₃, e₄, e₅]
  have level (n : ℕ) : ofUnary n = bits (.replicate n false) := by
    induction n <;> simp [ofUnary_zero, ofUnary_succ, List.replicate_succ, bit, *]
  have input (i : Fin (64 * L)) : (wordsNum x).testBit i = (natOfWords fun j : Fin L => x.getD j 0).testBit i := by
    simp [testBit_wordsNum, testBit_natOfWords, show i / 64 < L by omega]
  convert p₅ using 2
  simp only [start, level, decide_bitW_ne_zero, input]
  simp [List.filter_eq_self.2, List.ofFn_eq_map]

theorem den_finish {t} (h : Holds w t v l) (y : Fin L → Word) :
    ⟦finish (Θ := Θ) L M⟧ { s := w.s, A := w.A, B := w.B } { y } =
      .done { y := if l = .nil then outWords L v else fun _ => 0 } := by
  obtain ⟨g, hm, -, hs⟩ := h
  obtain ⟨a, b, get, ha, hb⟩ := hm.get (Θ := Θ) hs
  change ⟦finish L M⟧ { s := w.s, A := (heap w).A, B := (heap w).B } { y } = _
  generalize w.s = s, heap w = m at *
  by_cases h : l = .nil
  · run_proc [finish, (get _).1, (get _).2, hm.test hb, tl_cons, h, hm.readBits ha, den_packBits]
    rfl
  · run_proc [finish, (get _).1, (get _).2, hm.test hb, tl_cons, h, ite_false, allOnes_ne_zero]

/-- All the wires are passed on. -/
theorem placement_all (w : ℕ) : placement (fun x => if x < w then x else x - w) w w = id :=
  (placement_congr (fun _ h => ite_eq_left h) w).trans (placement_id w)

/-- The whole run, then `κ`, is related to the run of `c` from the input. -/
theorem Handles.body {w B T K j : ℕ} {N H : MainHandler Θ w L M B T K} (hH : Handles H ((), (), (), (), ()) k R host)
    (hN : Marks N ((), (), (), (), ()) k R mark) {e : Code Θ M} (he : Loads e j (c ⫶ nil))
    (room : 65 * L + j + 5 + B * (k + 14) ≤ M + 1)
    {κ : (Fin B → Word) → Comp Θ β} (h₁ : ∀ y, R (κ (outWords B y)) (halt y)) (h₂ : R (κ fun _ => 0) stop)
    (x : List Word) (y : Fin B → Word) :
    R ((⟦body w L M B T K e N H⟧ { x := fun j => x.getD j 0 } { y }).bind fun z => κ z.1)
      (recorded halt stop host mark B (start L x) (c ⫶ nil)) := by
  obtain ⟨s, m, g, e₀, hm, ht, hs⟩ := den_setup (L := L) he (by omega) x
  let z : Fin M → Word := fun _ => 0
  let w₀ : Slots.Val M := (z, z, (0 : Word), s, z, m)
  have parts : ⟦Machine.body w L M B T K e N H⟧ { x := fun j => x.getD j 0 } { y } =
      (forM (fun (_ : Fin B) => ⟦round N H⟧ ((), (), (), (), (), ())) w₀).bind fun w : Slots.Val M =>
        ⟦finish B M⟧ { s := w.s, A := w.A, B := w.B } { y } := by
    unpack m
    run_proc [Machine.body, e₀, place, (Stmt.classical_den ..).rename_eq, placement_all, rename_id]
    generalize ⟦round N H⟧ ((), (), (), (), (), ()) = ρ, ⟦finish _ M⟧ = φ
    let vars (w : Slots.Val M) := (w.B, w.A, w.top, w.out, w.s, w.flag, w.rest, w.query, y, ())
    rw [forM_map (g := fun _ => ρ) vars (fun _ _ => rfl) w₀, ITree.bind_map]
    exact congrArg _ (funext fun _ => ITree.map_id' _)
  rw [parts, ITree.bind_assoc]
  refine hH.rounds hN (fun w t y h => ?_) (fun w t v c l h => ?_) B ⟨g, hm, ht, hs⟩ room
  · rw [den_finish h]; exact h₁ y
  · rw [den_finish h]; exact h₂

end QL.Machine
