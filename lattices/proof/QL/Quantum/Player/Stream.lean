/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Sim.Plain
public import QL.Quantum.Ops.Finite
import QL.Comb.Fun
public import QL.Ket.Method.Rotate

/-! # Streams of orders

A quantum computation is a program with a small state that orders, one after the other, gates of the machine and
measurements. The wires stay in place, or they lie on a ring on which a new wire takes the qubit of an old one. -/

public section

namespace QL

open Crypto QL.BinaryTree
open scoped ENNReal

/-! ## A circuit acts on its wires only -/

section
variable [Extra] {ι κ : Type} [DecidableEq ι] {C : Circ ι} {ψ φ : Amp ι}

private theorem Gate.act_local {g : Gate ι} {y : ι → Bool} (h : ∀ x, (∀ w ∉ g.wires, x w = y w) → ψ x = φ x) :
    g.act ψ y = g.act φ y := by
  cases g with
  | h i => rw [act_h, act_h, h _ (by simp +contextual [wires]), h _ (by simp +contextual [wires])]
  | t i => rw [act_t, act_t, h _ fun _ _ => rfl]
  | xor => exact h _ (by simp +contextual [wires, flip])
  | ccx => exact h _ (by simp +contextual [wires])
  | ext =>
    rw [act_ext, act_ext]
    exact congrArg (Matrix.mulVec _ · _) (funext fun _ => h _ fun _ hw => ite_eq_right (mt (List.mem_append_right _)
      hw))

/-- An amplitude after the circuit depends on the basis states that differ on the wires of the circuit only. -/
theorem Circ.act_local {y : ι → Bool} (h : ∀ x, (∀ w ∉ C.wires, x w = y w) → ψ x = φ x) : C.act ψ y = C.act φ y := by
  induction C generalizing ψ φ with
  | nil => exact h y fun _ _ => rfl
  | cons g C ih =>
    exact ih fun x hx => Gate.act_local fun x' hx' => h x' fun w hw => by
      simp only [wires, List.flatMap_cons, List.mem_append, not_or] at hw hx
      exact (hx' w hw.1).trans (hx w hw.2)

/-- A wire that is not used stays zero. -/
theorem Circ.act_blank {w : ι} (hw : w ∉ C.wires) (h : ∀ y, ψ y ≠ 0 → y w = false) (y) (hy : C.act ψ y ≠ 0) :
    y w = false := by
  by_contra e
  exact hy ((act_local (φ := 0) fun x hx => by_contra fun c => e ((hx w hw).symm.trans (h x c))).trans (by simp))

omit [DecidableEq ι] [Extra] in
/-- A sum over the basis states that are zero outside finitely many wires. -/
theorem Amp.tsum_eq_sum_extend [Fintype κ] [DecidableEq κ] {e : κ → ι} (he : e.Injective)
    (h : ∀ y, ψ y ≠ 0 → ∀ w ∉ Set.range e, y w = false) (f : (ι → Bool) → ℝ≥0∞) :
    ∑' y, .ofReal (‖ψ y‖ ^ 2) * f y =
      ∑ y : κ → Bool, .ofReal (‖ψ (Function.extend e y fun _ => false)‖ ^ 2) *
        f (Function.extend e y fun _ => false) := by
  rw [← tsum_fintype (L := .unconditional _)]
  exact ((Function.extend_injective he _).tsum_eq fun y hy => ⟨y ∘ e, he.extend_eq (fun _ => rfl) fun w hw =>
    h y (fun c => hy (by simp [c])) w (not_exists.2 hw)⟩).symm

variable [Fintype κ] [DecidableEq κ] {e : κ → ι}

theorem Circ.WF.nsq_extend (wf : C.WF) (he : e.Injective) (h : ∀ w ∈ C.wires, w ∈ Set.range e) :
    Quantum.nsq (fun y : κ → Bool => C.act (.ket fun _ => false) (Function.extend e y fun _ => false)) = 1 := by
  obtain ⟨D, rfl⟩ := Circ.exists_on h
  have hD := wf.of_on
  have blank := Amp.ket_extend he (fun _ => false) fun _ => false
  simp only [Function.extend_const] at blank
  simp only [Circ.act_on_extend he, blank]
  rw [← hD.gatesOp_mulVec, Quantum.nsq_mulVec_of_isometry _ hD.isUnitary, Amp.ket_eq, Ket.nsq_ket]

/-- The mean of a function of the outcome. -/
theorem Circ.WF.tsum_born {Y : Type} (wf : C.WF) (he : e.Injective) (h : ∀ w ∈ C.wires, w ∈ Set.range e)
    (out : (ι → Bool) → Y) (f : Y → ℝ≥0∞) :
    ∑' o, ((Ket.born fun y : κ → Bool => C.act (.ket fun _ => false) (Function.extend e y fun _ => false)).map
      fun y => out (Function.extend e y fun _ => false)) o * f o =
      ∑' y, .ofReal (‖C.act (.ket fun _ => false) y‖ ^ 2) * f (out y) := by
  rw [Amp.tsum_eq_sum_extend he fun y hy w hw => Circ.act_blank (mt (h w) hw) (fun x hx => ?_) y hy]
  · rw [PMF.tsum_map_mul, tsum_fintype, Ket.born, dite_eq_left (wf.nsq_extend he h)]
    simp
  · by_contra c
    exact hx (by simp [Amp.ket, show x ≠ fun _ => false by rintro rfl; exact c rfl])

end

/-- The distribution of the bits on the wires `out` when `C` is applied to `|0⟩`. -/
@[expose] noncomputable def Circ.read {ι : Type} [DecidableEq ι] (C : Circ ι) (out : List ι) : PMF (List Bool) :=
  (Ket.born fun y : {w // w ∈ C.wires ++ out} → Bool =>
    C.act (.ket fun _ => false) (Function.extend Subtype.val y fun _ => false)).map
    fun y => out.map (Function.extend Subtype.val y fun _ => false)

/-- The mean of a function of the bits read. -/
theorem Circ.WF.tsum_read {ι : Type} [DecidableEq ι] {C : Circ ι} (wf : C.WF) (out : List ι) (f : List Bool → ℝ≥0∞) :
    ∑' o, C.read out o * f o = ∑' y, .ofReal (‖C.act (.ket fun _ => false) y‖ ^ 2) * f (out.map y) :=
  wf.tsum_born Subtype.val_injective (fun w hw => ⟨⟨w, List.mem_append_left _ hw⟩, rfl⟩) (out.map ·) f

/-! ## Orders -/

/-- A wire: it stays in place (`false`) or lies on the ring (`true`). -/
abbrev Spot : Type := Bool × ℕ

/-- What the machine is told to do. -/
inductive Order : Type
  | idle
  | gate (g : Crypto.Gate) (ws : List Spot)
  /-- the wire is measured, and the outcome is told -/
  | read (w : Spot)
  /-- the wire with the number `k` on the ring is taken into use -/
  | fresh (k : ℕ)

namespace Order

/-- The wires that are named. -/
@[expose] def wires : Order → List Spot
  | idle => []
  | gate _ ws => ws
  | read w => [w]
  | fresh k => [(true, k)]

/-- The kind of the order as a number with four binary digits. -/
@[expose] def kind : Order → Bool × Bool × Bool × Bool
  | idle => (false, false, false, false)
  | gate .x _ => (false, false, false, true)
  | gate .h _ => (false, false, true, false)
  | gate .s _ => (false, false, true, true)
  | gate .t _ => (false, true, false, false)
  | gate .cnot _ => (false, true, false, true)
  | gate .ccx _ => (false, true, true, false)
  | read _ => (false, true, true, true)
  | fresh _ => (true, false, false, false)

instance : Enc Order := ⟨fun o => enc (o.kind.1, o.kind.2.1, o.kind.2.2.1, o.kind.2.2.2, o.wires)⟩

theorem enc_injective : Function.Injective (enc : Order → BinaryTree) := fun o o' h => by
  have := Enc.Injective.inj (α := Bool × Bool × Bool × Bool × List Spot) h
  rcases o with _ | ⟨_ | _ | _ | _ | _ | _, _⟩ | _ | _ <;> rcases o' with _ | ⟨_ | _ | _ | _ | _ | _, _⟩ | _ | _ <;>
    simp_all [kind, wires]

/-- The gates on the wires. -/
@[expose] def gates : Order → Circ Spot
  | gate g ws =>
    let w j := ws.getD j default
    match g with
    | .x => [.ccx [] (w 0)]
    | .h => [.h (w 0)]
    | .s => [.t (w 0), .t (w 0)]
    | .t => [.t (w 0)]
    | .cnot => [.ccx [w 0] (w 1)]
    | .ccx => [.ccx [w 0, w 1] (w 2)]
  | _ => []

/-- The outcome is told. -/
@[expose] def reads : Order → Bool
  | read _ => true
  | _ => false

/-- The outcome replaces the first bit of the state. -/
@[expose] def told (o : Order) (s : List Bool) (z : Bool) : List Bool := bif o.reads then z :: s.tail else s

/-- A gate has its number of different wires; the numbers of the wires have at most `b` digits. -/
structure Fits (b : ℕ) (o : Order) : Prop where
  valid : ∀ g ws, o = .gate g ws → ws.length = g.numQubits ∧ ws.Nodup
  small : ∀ w ∈ o.wires, w.2 < 2 ^ b

theorem Fits.mono {b b' o} (h : Fits b o) (le : b ≤ b') : Fits b' o :=
  ⟨h.valid, fun w hw => (h.small w hw).trans_le (Nat.pow_le_pow_right two_pos le)⟩

theorem fits_idle {b} : Fits b idle := ⟨nofun, nofun⟩

theorem Fits.wf {b o} (h : Fits b o) : o.gates.WF ∧ o.gates.wires ⊆ o.wires := by
  rcases o with _ | ⟨g, ws⟩ | _ | _
  case gate =>
    obtain ⟨length, distinct⟩ := h.valid g ws rfl
    cases g <;> rcases ws with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩ <;> cases length <;>
      simp_all [gates, wires, Circ.WF, Gate.WF, Circ.wires, Gate.wires] <;> tauto
  all_goals exact ⟨Circ.wf_nil, List.nil_subset _⟩

/-- `L` wires stay in place; `top` wires of the ring have been taken, and the last `L` are in use. -/
@[expose] def _root_.QL.Spot.Live (L top : ℕ) (w : Spot) : Prop := bif w.1 then w.2 < top ∧ top ≤ w.2 + L else w.2 < L

/-- The number of wires of the ring that have been taken after the order. -/
@[expose] def taken : Order → ℕ → ℕ
  | fresh _, top => top + 1
  | _, top => top

/-- The wires are in use; a new wire is the next one. -/
@[expose] def Near (L top : ℕ) : Order → Prop
  | fresh k => k = top
  | o => ∀ w ∈ o.wires, w.Live L top

theorem Near.mono {L L' top o} (h : Near L top o) (le : L ≤ L') : Near L' top o := by
  have live {w : Spot} (h : w.Live L top) : w.Live L' top := by
    obtain ⟨_ | _, k⟩ := w <;> simp only [Spot.Live, _root_.cond] at * <;> omega
  cases o
  exacts [nofun, fun w hw => live (h w hw), fun w hw => live (h w hw), h]

/-- All orders are near. -/
@[expose] def Tidy (L : ℕ) : List Order → (top : ℕ) → Prop
  | [], _ => True
  | o :: l, top => o.Near L top ∧ Tidy L l (o.taken top)

theorem Tidy.mono {L L' l top} (h : Tidy L l top) (le : L ≤ L') : Tidy L' l top := by
  induction l generalizing top with
  | nil => trivial
  | cons o l ih => exact ⟨h.1.mono le, ih h.2⟩

theorem tidy_append {L l l' top} : Tidy L (l ++ l') top ↔ Tidy L l top ∧
    Tidy L l' (l.foldl (fun t o => o.taken t) top) := by
  induction l generalizing top <;> simp [Tidy, and_assoc, *]

end Order

/-- What a stream does: an order, and the rest, which depends on the outcome if this is told; the last state is kept. -/
inductive Plot : Type
  | done (s : List Bool)
  | next (o : Order) (t : Bool → Plot)

namespace Plot

/-- Orders that do not depend on outcomes. -/
@[expose] def ofList (l : List Order) (s : List Bool) : Plot := l.foldr (fun o t => next o fun _ => t) (done s)

/-- All orders are near and fit. -/
@[expose] def Tidy (b L : ℕ) : Plot → (top : ℕ) → Prop
  | done _, _ => True
  | next o t, top => (o.Fits b ∧ o.Near L top) ∧ ∀ z, Tidy b L (t z) (o.taken top)

theorem tidy_ofList_iff {b L l s top} : (ofList l s).Tidy b L top ↔ (∀ o ∈ l, o.Fits b) ∧ Order.Tidy L l top := by
  induction l generalizing top with
  | nil => simp [ofList, Tidy, Order.Tidy]
  | cons o l ih => exact (and_congr_right' ((forall_const _).trans ih)).trans (by simp [Order.Tidy]; tauto)

theorem Tidy.mono {b L L' t top} (h : Tidy b L t top) (le : L ≤ L') : Tidy b L' t top := by
  induction t generalizing top with
  | done => trivial
  | next o t ih => exact ⟨h.1.imp_right (·.mono le), fun z => ih z (h.2 z)⟩

/-- The numbers of the wires are below `2 ^ n`, so that no more qubits are needed. -/
theorem Tidy.min {b L n t top} (h : Tidy b L t top) (le : b ≤ n) (low : top ≤ 2 ^ n) :
    Tidy n (min L (4 * 2 ^ n)) t top := by
  induction t generalizing top with
  | done => trivial
  | next o t ih =>
    obtain ⟨⟨fits, near⟩, later⟩ := h
    have small := (fits.mono le).small
    have live (near : ∀ w ∈ o.wires, w.Live L top) w (hw : w ∈ o.wires) : w.Live (Min.min L (4 * 2 ^ n)) top := by
      have := And.intro (near w hw) (small w hw)
      obtain ⟨_ | _, k⟩ := w <;> simp only [Spot.Live, _root_.cond] at * <;> omega
    refine ⟨⟨fits.mono le, ?_⟩, fun z => ih z (later z) ?_⟩ <;> cases o
    exacts [nofun, live near, live near, near, low, low, low, near ▸ small _ (.head _)]

/-- The mean of `f` at the last state and the bits on the wires. -/
@[expose] noncomputable def mean (f : List Bool → (Spot → Bool) → ℝ≥0∞) : Plot → Amp Spot → ℝ≥0∞
  | done s, ψ => ∑' y, .ofReal (‖ψ y‖ ^ 2) * f s y
  | next (.read w) t, ψ => ∑ z, (t z).mean f (Ket.sift (· w) z ψ)
  | next o t, ψ => (t false).mean f (o.gates.act ψ)

theorem mean_ofList {f l s ψ} (silent : ∀ o ∈ l, o.reads = false) :
    (ofList l s).mean f ψ = ∑' y, .ofReal (‖Circ.act (l.flatMap Order.gates) ψ y‖ ^ 2) * f s y := by
  induction l generalizing ψ with
  | nil => rfl
  | cons o l ih =>
    rw [List.flatMap_cons, Circ.act_append, ← ih fun o ho => silent o (.tail _ ho)]
    cases o
    exacts [rfl, rfl, (nomatch silent _ (.head _)), rfl]

theorem mean_zero {t ψ} : mean (fun _ _ => 0) t ψ = 0 := by
  induction t generalizing ψ with
  | done => simp [mean]
  | next o t ih => cases o <;> simp [mean, ih]

end Plot

/-! ## Streams -/

/-- `code` takes a state to an order and the next state; `b` bounds what is small. -/
structure Stream : Type where
  b : ℕ
  code : BinaryTree
  state : List Bool
  /-- the answer is the last state, not the content of wires -/
  reports : Bool

namespace Stream

/-- From the state `s` the program computes the orders `l`, which tell no outcome, and arrives at the state `s'`. -/
inductive Leads (b : ℕ) (c : BinaryTree) : List Bool → List Order → List Bool → Prop
  | nil {s} : Leads b c s [] s
  | next {s s' s'' o l} : s.length ≤ b → Eval c (bits s) (enc o ⫶ bits s') b → o.Fits b → o.reads = false →
      Leads b c s' l s'' → Leads b c s (o :: l) s''

/-- The program orders nothing more. -/
abbrev Rests (b : ℕ) (c : BinaryTree) (s : List Bool) : Prop := s.length ≤ b ∧
    Eval c (bits s) (enc Order.idle ⫶ bits s) b

/-- From the state `s` the program computes the orders `l`, and then nothing more. -/
@[expose] def Yields (b : ℕ) (c : BinaryTree) (s : List Bool) (l : List Order) : Prop := ∃ s', Leads b c s l s' ∧
    Rests b c s'

/-- The state determines the order and the next state. -/
theorem step_unique {b b' c s t t'} {o o' : Order} (e : Eval c (bits s) (enc o ⫶ bits t) b)
    (e' : Eval c (bits s) (enc o' ⫶ bits t') b') : o = o' ∧ t = t' :=
  have := cons.inj (congrArg Prod.fst
    ((e.mono (le_max_left ..)).iterate.symm.trans (e'.mono (le_max_right ..)).iterate))
  ⟨Order.enc_injective this.1, by rw [← unbits_bits t, this.2, unbits_bits]⟩

section
variable {b b' : ℕ} {c : BinaryTree} {s t t' : List Bool} {l l' : List Order}

theorem Leads.trans (h : Leads b c s l t) (h' : Leads b c t l' t') : Leads b c s (l ++ l') t' := by
  induction h with
  | nil => exact h'
  | next hs e fits silent _ ih => exact .next hs e fits silent (ih h')

theorem Leads.split (h : Leads b c s (l ++ l') t) : ∃ u, Leads b c s l u ∧ Leads b c u l' t := by
  induction l generalizing s with
  | nil => exact ⟨s, .nil, h⟩
  | cons a l ih =>
    obtain _ | ⟨hs, ev, fits, silent, rest⟩ := h
    exact (ih rest).imp fun _ => .imp_left (.next hs ev fits silent)

theorem Leads.unique (h : Leads b c s l t) (h' : Leads b' c s l' t') (len : l.length = l'.length) :
    l = l' ∧ t = t' := by
  induction h generalizing l' with
  | nil => obtain rfl := List.length_eq_zero_iff.1 len.symm; cases h'; exact ⟨rfl, rfl⟩
  | next _ e _ _ _ ih =>
    obtain _ | ⟨_, e', _, _, h'⟩ := h'
    · cases len
    · obtain ⟨rfl, rfl⟩ := step_unique e e'
      exact (ih h' (Nat.succ.inj len)).imp_left (congrArg (_ :: ·))

theorem Leads.rest (h : Leads b c s l t) (h' : Yields b c s (l ++ l')) : Yields b c t l' :=
  have ⟨u, all, rests⟩ := h'
  have ⟨_, first, second⟩ := all.split
  ⟨u, (first.unique h rfl).2 ▸ second, rests⟩

theorem Leads.fits (h : Leads b c s l t) : ∀ o ∈ l, o.Fits b ∧ o.reads = false := by
  induction h with
  | nil => nofun
  | next _ _ fits silent _ ih => exact List.forall_mem_cons.2 ⟨⟨fits, silent⟩, ih⟩

theorem Yields.fits (h : Yields b c s l) : ∀ o ∈ l, o.Fits b ∧ o.reads = false := h.choose_spec.1.fits

theorem Rests.leads (h : Rests b c s) (k : ℕ) : Leads b c s (.replicate k .idle) s :=
  k.rec .nil fun _ => .next h.1 h.2 Order.fits_idle rfl

/-- Two lists that the program computes differ by idle orders at the end. -/
theorem Yields.eq_append (h : Yields b c s l) (h' : Yields b' c s l') :
    ∃ k k', l ++ .replicate k .idle = l' ++ .replicate k' .idle :=
  have ⟨_, leads, rests⟩ := h; have ⟨_, leads', rests'⟩ := h'
  ⟨_, _, ((leads.trans (rests.leads l'.length)).unique (leads'.trans (rests'.leads l.length)) (by simp [add_comm])).1⟩

/-- What vanishes on idle orders is the same for both. -/
theorem Yields.flatMap_eq {α : Type} {f : Order → List α} (h : Yields b c s l) (h' : Yields b' c s l')
    (idle : f .idle = []) : l.flatMap f = l'.flatMap f := by
  obtain ⟨_, _, e⟩ := h.eq_append h'
  simpa [List.flatMap_replicate, idle] using congrArg (·.flatMap f) e

end

/-- From a state the program computes the plot, in which every way has `k` steps, and then nothing more. -/
inductive Grows (b : ℕ) (c : BinaryTree) : (k : ℕ) → List Bool → Plot → Prop
  | done {s} : Rests b c s → Grows b c 0 s (.done s)
  | next {k s s' o t} : s.length ≤ b → Eval c (bits s) (enc o ⫶ bits s') b → (o.reads → s' ≠ []) →
      (∀ z, Grows b c k (o.told s' z) (t z)) → Grows b c (k + 1) s (.next o t)

theorem Grows.unique {b c k s t t'} (h : Grows b c k s t) (h' : Grows b c k s t') : t = t' := by
  induction h generalizing t' with
  | done => cases h'; rfl
  | next _ e _ _ ih =>
    obtain _ | ⟨_, e', _, h'⟩ := h'
    obtain ⟨rfl, rfl⟩ := step_unique e e'
    exact congrArg _ (funext fun z => ih z (h' z))

theorem Leads.grows {b c s l t} (h : Leads b c s l t) (rests : Rests b c t) : Grows b c l.length s (.ofList l t) := by
  induction h with
  | nil => exact .done rests
  | next hs e _ silent _ ih => exact .next hs e (by simp [silent]) fun _ => by rw [Order.told, silent]; exact ih rests

/-- The orders on one way from a state to the last state, with the outcomes. -/
inductive Way (b : ℕ) (c : BinaryTree) : List Bool → List (Order × Bool) → List Bool → Prop
  | done {s} : Rests b c s → Way b c s [] s
  | next {s s' o z l t} : Eval c (bits s) (enc o ⫶ bits s') b → Way b c (o.told s' z) l t → Way b c s ((o, z) :: l) t

/-- The first `b` bits; zeros follow the list. -/
@[expose] def padded (b : ℕ) (o : List Bool) : List Bool := .ofFn fun i : Fin b => o.getD i false

/-- The first `b` bits of the last state have the law `μ`. -/
@[expose] def _root_.QL.Plot.HasLaw (t : Plot) (b : ℕ) (μ : PMF (List Bool)) : Prop :=
  ∀ f : List Bool → ℝ≥0∞, t.mean (fun s _ => f (padded b s)) (.ket fun _ => false) = ∑' o, μ o * f o

/-- The stream reports its last state, it has ended after `M` steps on `b` wires, and the answer has the law `μ`. -/
structure Reacts (J : Stream) (M : ℕ) (μ : PMF (List Bool)) : Prop where
  reports : J.reports
  grows : ∀ k ≥ M, ∃ t, Grows J.b J.code k J.state t ∧ t.Tidy J.b J.b 0 ∧ t.HasLaw J.b μ

theorem Reacts.mono {J : Stream} {M M' μ} (h : J.Reacts M μ) (le : M ≤ M') : J.Reacts M' μ :=
  ⟨h.reports, fun k hk => h.grows k (le.trans hk)⟩

theorem Reacts.unique {J : Stream} {M M' μ μ'} (h : J.Reacts M μ) (h' : J.Reacts M' μ') : μ = μ' := by
  obtain ⟨t, grows, -, law⟩ := h.grows _ (le_max_left M M')
  obtain ⟨t', grows', -, law'⟩ := h'.grows _ (le_max_right M M')
  obtain rfl := grows.unique grows'
  exact PMF.ext fun o => by simpa [Pi.single_apply] using (law (Pi.single o 1)).symm.trans (law' _)

/-- What remains of a stream after its first orders: the program and its state. -/
abbrev Rest : Type := BinaryTree × List Bool

instance : Inhabited Rest := ⟨(.nil, [])⟩

/-- The stream begins with the orders `l`; then `τ` remains. -/
structure Begins (J : Stream) (l : List Order) (τ : Rest) : Prop where
  code : J.code = τ.1
  leads : Leads J.b J.code J.state l τ.2

/-- The stream as a tree. -/
@[expose] def raw (J : Stream) : BinaryTree := ofUnary J.b ⫶ (enc J.reports ⫶ J.code) ⫶ bits J.state

theorem raw_injective : raw.Injective := by
  rintro ⟨b, c, s, r⟩ ⟨b', c', s', r'⟩ e
  simp only [raw, cons.injEq, ofUnary_injective.eq_iff] at e
  obtain ⟨rfl, ⟨flag, rfl⟩, state⟩ := e
  rw [Enc.Injective.inj flag, ← unbits_bits s, state, unbits_bits]

/-- The stream is the circuit of the orders `l`. -/
structure Lists (J : Stream) (l : List Order) : Prop where
  silent : J.reports = false
  yields : Yields J.b J.code J.state l

theorem Lists.not_reacts {J : Stream} {l} (h : J.Lists l) : ¬∃ μ M, J.Reacts M μ :=
  fun ⟨_, _, reacts⟩ => nomatch h.silent.symm.trans reacts.reports

/-- What is small is at most `B`, there are at most `M` orders, and `3 W` cells of `b` wires, in place and on the ring,
suffice. -/
@[expose] def Fits (B M W : ℕ) (J : Stream) : Prop :=
  J.b ≤ B ∧ ((∃ l, J.Lists l ∧ l.length ≤ M ∧ Order.Tidy (W * (J.b * 3)) l 0) ∨ 1 ≤ W ∧ ∃ μ, J.Reacts M μ)

theorem Fits.mono {B M W B' M' W' : ℕ} {J : Stream} (h : J.Fits B M W) (hB : B ≤ B') (hM : M ≤ M') (hW : W ≤ W') :
    J.Fits B' M' W' :=
  ⟨h.1.trans hB, h.2.imp (.imp fun _ h => ⟨h.1, h.2.1.trans hM, h.2.2.mono (Nat.mul_le_mul_right _ hW)⟩)
    fun h => ⟨h.1.trans hW, h.2.imp fun _ h => h.mono hM⟩⟩

/-- Every third of the first `3 b` wires that stay in place. -/
@[expose] def outs (b : ℕ) : List Spot := (List.range b).map fun k => (false, 3 * k)

open Classical in
/-- The circuit. -/
@[expose] noncomputable def circ (J : Stream) : Circ Spot :=
  if h : ∃ l, Yields J.b J.code J.state l then h.choose.flatMap Order.gates else []

theorem Yields.circ_eq {J : Stream} {l} (h : Yields J.b J.code J.state l) : J.circ = l.flatMap Order.gates := by
  rw [circ, dite_eq_left ⟨l, h⟩]; exact (Exists.choose_spec (⟨l, h⟩ : ∃ l, _)).flatMap_eq h rfl

theorem Yields.wf {b c s l} (h : Yields b c s l) : Circ.WF (l.flatMap Order.gates) :=
  List.forall_mem_flatMap.2 fun o ho => (h.fits o ho).1.wf.1

open Classical in
/-- The distribution of the answer: the last state, or what is measured on the wires `outs`. -/
@[expose] noncomputable def law (J : Stream) : PMF (List Bool) :=
  if h : ∃ μ M, J.Reacts M μ then h.choose else J.circ.read (outs J.b)

theorem Lists.law_eq {J : Stream} {l} (h : J.Lists l) : J.law = Circ.read (l.flatMap Order.gates) (outs J.b) := by
  rw [law, dite_eq_right h.not_reacts, h.yields.circ_eq]

theorem Reacts.law_eq {J : Stream} {M μ} (h : J.Reacts M μ) : J.law = μ := by
  have some : ∃ μ M, J.Reacts M μ := ⟨μ, M, h⟩
  rw [law, dite_eq_left some]
  exact some.choose_spec.choose_spec.unique h

/-- The answer, from the last state and the bits on the wires. -/
@[expose] def answer (J : Stream) (s : List Bool) (y : Spot → Bool) : List Bool :=
  bif J.reports then padded J.b s else (outs J.b).map y

/-- In `T` steps a stream that fits does what a plot does, which gives the answer its law. -/
theorem Fits.exists_plot {B T W : ℕ} {J : Stream} (h : J.Fits B T W) : ∃ t, Grows J.b J.code T J.state t ∧
    t.Tidy J.b (W * (J.b * 3)) 0 ∧
      ∀ f : List Bool → ℝ≥0∞, t.mean (fun s y => f (J.answer s y)) (.ket fun _ => false) = ∑' o, J.law o * f o := by
  obtain ⟨l, lists, len, tidy⟩ | ⟨pos, μ, reacts⟩ := h.2
  · obtain ⟨s, leads, rests⟩ := lists.yields
    have all := leads.trans (rests.leads (T - l.length))
    have grows := all.grows rests
    rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' len] at grows
    have idle (k top) : Order.Tidy (W * (J.b * 3)) (.replicate k .idle) top := k.rec trivial fun _ ih => ⟨nofun, ih⟩
    refine ⟨_, grows, Plot.tidy_ofList_iff.2 ⟨fun o ho => (all.fits o ho).1, Order.tidy_append.2 ⟨tidy, idle ..⟩⟩,
      fun f => ?_⟩
    rw [Plot.mean_ofList fun o ho => (all.fits o ho).2, lists.law_eq, lists.yields.wf.tsum_read]
    simp [answer, lists.silent, List.flatMap_replicate, Order.gates]
  · obtain ⟨t, grows, tidy, law⟩ := reacts.grows T le_rfl
    exact ⟨t, grows, tidy.mono (by nlinarith), fun f => by simpa [answer, reacts.reports, reacts.law_eq] using law f⟩

theorem length_of_law {J : Stream} {l : List Bool} (h : l ∈ J.law.support) : l.length = J.b := by
  by_cases reacts : ∃ μ M, J.Reacts M μ
  · obtain ⟨μ, M, reacts⟩ := reacts
    obtain ⟨t, -, -, law⟩ := reacts.grows M le_rfl
    by_contra ne
    have never (s : List Bool) : Pi.single (M := fun _ => ℝ≥0∞) l 1 (padded J.b s) = 0 :=
      Pi.single_eq_of_ne (fun e => ne (by simp [← e, padded])) _
    have zero := law (Pi.single l 1)
    simp only [never, Plot.mean_zero] at zero
    exact h (by simpa [Pi.single_apply, reacts.law_eq] using zero.symm)
  · rw [law, dite_eq_right reacts] at h
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    simp [outs]

end Stream

/-- Run a long circuit on fresh qubits and measure. -/
@[expose, reducible] def runSig : Interface := ⟨Stream, fun _ => List Bool⟩

@[instance_reducible] instance : InterfaceCode runSig := ⟨Stream.raw, fun _ => inferInstanceAs (Enc (List Bool))⟩

instance : InterfaceCode.Inj runSig := ⟨Stream.raw_injective⟩

/-- Whatever is measured: not more than `b` bits. -/
@[expose] def runAns : AllowedAnswers runSig := fun J l => l.length ≤ J.b

/-- Born's rule. -/
@[expose] def runLaws : Laws runSig := fun J => {J.law}

end QL
