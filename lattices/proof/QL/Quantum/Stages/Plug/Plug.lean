/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.Family
public import QL.Quantum.Ops.Calls.Law
public import QLStatement.Base.Tie.Circuit.Socket
import QL.Comb.Fun
public import Crypto.World.Instrument

/-! # Templates as lists of operations; a call consists of the stages of the circuit that is called -/

public section

namespace QL

open Crypto Matrix Staged Function Ket

namespace Lined

/-- No wire follows another. -/
@[expose, reducible] def apart (ι : Type) : Lined ι := ⟨fun _ _ _ => False⟩

instance : Lined Empty := apart _

/-- A call puts the input and output wires of a unit anywhere: rows lie in its other wires. -/
instance (priority := high) work {a o w : ℕ} : Lined (Fin a ⊕ Fin o ⊕ Fin w) :=
  ⟨fun d i j => ∃ k l, i = .inr (.inr k) ∧ j = .inr (.inr l) ∧ next d k l⟩

variable {ι κ ρ σ β : Type} [Lined ι] [Lined κ] [Lined β] {e : ι → κ}

theorem keeps_inl : Keeps (Sum.inl : ι → ι ⊕ κ) := .of fun _ _ _ => .inl

theorem keeps_work {a o w : ℕ} : Keeps fun k : Fin w => (.inr (.inr k) : Fin a ⊕ Fin o ⊕ Fin w) :=
  .of fun _ k l h => ⟨k, l, rfl, rfl, h⟩

theorem Keeps.comp {f : κ → β} (hf : Keeps f) (he : Keeps e) : Keeps (f ∘ e) :=
  .of fun d i j h => by simpa using hf.2 _ _ _ (he.2 d i j h)

/-- The wires are moved by `e`, the registers by `f`. -/
theorem Keeps.sumMap (he : Keeps e) (f : ρ → σ) : Keeps (Sum.map e (Prod.map f (id : β → β))) := .of <| by
  rintro d _ _ (h | ⟨same, h⟩)
  exacts [.inl (by simpa using he.2 _ _ _ h), .inr ⟨congrArg f same, h⟩]

theorem Closed.sumMap (he : Closed e) {f : ρ → σ} : Closed (Sum.map e (Prod.map f (id : β → β))) := .of <| by
  rintro d (_ | ⟨_, b'⟩) (j | ⟨k, b⟩) (h | ⟨same, h⟩)
  · obtain ⟨i, rfl, step⟩ := he.2 _ _ _ h
    exact ⟨.inl i, rfl, .inl (by simpa using step)⟩
  · exact ⟨.inr (k, b'), congrArg (fun k => Sum.inr (k, b')) same, .inr ⟨rfl, h⟩⟩

end Lined

/-- What stands in the place of a call: `len` unitary operators in turn, and the text for them. The numbers of input
and output qubits are left open. -/
structure Plug : Type 1 where
  W : Type
  [fin : Fintype W]
  [dec : DecidableEq W]
  zero : W
  adv : W → ℂ
  nsq_adv : Quantum.nsq adv = 1
  env : HEnv := .trivial
  len : ℕ
  V : ℕ → ∀ {a o : ℕ}, (Fin a → Bool) → Matrix ((Fin o → Bool) × W) ((Fin o → Bool) × W) ℂ
  unitary : ∀ i {a o : ℕ} (x : Fin a → Bool), IsUnitary (V (o := o) i x)
  /-- the operators of the second subroutine -/
  alt : ℕ → ∀ {a o : ℕ}, (Fin a → Bool) → {U : Matrix ((Fin o → Bool) × W) ((Fin o → Bool) × W) ℂ // IsUnitary U} :=
    fun i _ _ x => ⟨V i x, unitary i x⟩
  /-- the basis states that the text knows -/
  T : Type
  emb : T ↪ W
  blank : T
  emb_blank : emb blank = zero
  text : ∀ {a o : ℕ}, (Fin a → Bool) → Staged ((Fin o → Bool) × T) ((Fin o → Bool) × T)
  /-- the text for the second subroutine -/
  text₂ : ∀ {a o : ℕ}, (Fin a → Bool) → Staged ((Fin o → Bool) × T) ((Fin o → Bool) × T) := text
  /-- the qubits of the register from which values may be read -/
  Bit : Type := Empty
  see : W → Bit → Bool := fun _ _ => false
  see_zero : ∀ b, see zero b = false := by exact fun _ => rfl
  lined : Lined Bit := by exact .apart _
  /-- the contents agree in what the qubits `Bit` do not show -/
  unseen : W → W → Prop := Eq
  unseen_refl : ∀ w, unseen w w := by exact fun _ => rfl

attribute [instance] Plug.fin Plug.dec Plug.lined

namespace Plug

variable (𝓑 : Plug) (a o : ℕ) {ι κ ρ σ Θ Θ' X : Type}

/-- The text. -/
@[expose, reducible] def socket : Socket a o := ⟨𝓑.T, 𝓑.blank, 𝓑.text⟩

/-- The two subroutines change places. -/
@[expose, reducible] def flip : Plug :=
  { 𝓑 with
    V i _ _ x := (𝓑.alt i x).1
    unitary i _ _ x := (𝓑.alt i x).2
    alt i _ _ x := ⟨𝓑.V i x, 𝓑.unitary i x⟩
    text := 𝓑.text₂
    text₂ := 𝓑.text }

/-- One of the operators as a box. -/
@[expose, reducible] noncomputable def stage (i : ℕ) : HBox a o where
  W := 𝓑.W
  zero := 𝓑.zero
  V := 𝓑.V i
  unitary := 𝓑.unitary i
  adv := 𝓑.adv
  nsq_adv := 𝓑.nsq_adv
  env := 𝓑.env
  alt := 𝓑.alt i

/-- The first `n` operators, one after the other. -/
@[expose]
noncomputable def upTo {a o : ℕ} (x : Fin a → Bool) : ℕ → Matrix ((Fin o → Bool) × 𝓑.W) ((Fin o → Bool) × 𝓑.W) ℂ
  | 0 => 1
  | n + 1 => 𝓑.V n x * upTo x n

theorem isUnitary_upTo {a o : ℕ} (x : Fin a → Bool) : ∀ n, IsUnitary (𝓑.upTo (o := o) x n)
  | 0 => .one
  | n + 1 => (𝓑.unitary n x).mul (isUnitary_upTo x n)

/-- The first `n` operators as a box. -/
@[expose, reducible] noncomputable def part (n : ℕ) : HBox a o where
  W := 𝓑.W
  zero := 𝓑.zero
  V x := 𝓑.upTo x n
  unitary x := 𝓑.isUnitary_upTo x n
  adv := 𝓑.adv
  nsq_adv := 𝓑.nsq_adv
  env := 𝓑.env
  alt x := ⟨𝓑.flip.upTo x n, 𝓑.flip.isUnitary_upTo x n⟩

/-- All operators as a box. -/
noncomputable abbrev box : HBox a o := 𝓑.part a o 𝓑.len

/-- The operations for a gate: the gate itself, or the stages of a call. -/
@[expose] def micro (g : HGate ι ρ) : List (HGate ι ρ × ℕ) :=
  match g.flag with
  | none => [(g, 0)]
  | some false => (List.range 𝓑.len).map (g, ·)
  | some true => (List.range 𝓑.len).reverse.map (g, ·)

/-- The operations of a template. -/
@[expose] def list (D : HCirc ι ρ) : List (HGate ι ρ × ℕ) := D.unroll.flatMap 𝓑.micro

variable (ι ρ) in
/-- The operation `(g, i)` is the gate `g` for the operator number `i`. -/
@[expose] noncomputable def acts [DecidableEq ι] [DecidableEq ρ] [lined : Lined ι] :
    Acts (HGate ι ρ × ℕ) ((ι → Bool) × (ρ → 𝓑.W)) (ι ⊕ ρ × 𝓑.Bit) where
  act g := g.1.act (𝓑.stage a o g.2)
  inv g := g.1.inv.map (·, g.2)
  bit p := Sum.elim p.1 fun k => 𝓑.see (p.2 k.1) k.2
  row := Lined.Straight
  rest p p' := ∀ k, 𝓑.unseen (p.2 k) (p'.2 k)

instance [DecidableEq ι] [DecidableEq ρ] {lined : Lined ι} :
    (𝓑.acts a o ι ρ (lined := lined)).Plain := ⟨fun _ => trivial⟩

instance [DecidableEq ι] [DecidableEq ρ] {lined : Lined ι} : (𝓑.acts a o ι ρ (lined := lined)).Defers := ⟨trivial⟩

/-- The call on wires of its own. -/
@[expose] def call₀ : HGate (Fin a ⊕ Fin o) Unit := .call false (.ofFn .inl) (.ofFn .inr) ()

/-- The places of the basis states of a call on the inputs `inp x`. -/
@[expose] def places₀ {a o : ℕ} (inp : X → Fin a → Bool) (τ : X → Θ) :
    Layout (Θ × (Fin a ⊕ Fin o → Bool) × (Unit → 𝓑.W)) fun _ : X => (Fin o → Bool) × 𝓑.T :=
  fun p => some (τ p.1, Sum.elim (inp p.1) p.2.1, fun _ => 𝓑.emb p.2.2)

/-- The operators carry out the text, for `a` input and `o` output qubits. -/
@[expose] def Stages : Prop :=
  ∀ (X Θ : Type) (inp : X → Fin a → Bool) (τ : X → Θ), (Injective fun x => (inp x, τ x)) →
    Compiles ((𝓑.acts a o _ _ (lined := .apart _)).hardware Θ True) (𝓑.micro (call₀ a o)) (fun x => 𝓑.text (inp x))
      (𝓑.places₀ inp τ) (𝓑.places₀ inp τ)

/-- The meanings of the foreign gates for which a judgment speaks. -/
class _root_.QL.Among : Type where
  ok : HEnv → Prop

/-- All meanings. -/
instance (priority := low) _root_.QL.Among.any : Among := ⟨fun _ => True⟩

/-- The meaning `E` only. -/
@[reducible, expose] def _root_.QL.Among.only (E : HEnv) : Among := ⟨(· = E)⟩

/-- Templates may contain the foreign gates of circuits, with the same meaning. -/
class _root_.QL.Extra.Hosted [mode : HMode] [Among] [Extra] : Prop where
  allowed {f} : Extra.allows f → mode.ext f
  same {E : HEnv} : Among.ok E → ∀ f, Extra.allows f → E.V f = Extra.env.V f

instance [HMode] [Among] : Extra.Hosted := ⟨nofun, fun _ => nofun⟩

instance [mode : HMode] (E : HEnv) : @Extra.Hosted _ (.only E) (mode.extra E) :=
  @Extra.Hosted.mk _ (.only E) (mode.extra E) id fun e _ _ => e ▸ rfl

/-- The operators of both subroutines carry out their texts. -/
structure Good [Among] : Prop where
  stages : 𝓑.Stages a o
  second : 𝓑.flip.Stages a o
  env : Among.ok 𝓑.env := by trivial

variable {𝓑 a o} {D D' : HCirc ι ρ} {rev : Prop}

theorem Good.flip [Among] (good : 𝓑.Good a o) : 𝓑.flip.Good a o := ⟨good.second, good.stages, good.env⟩

theorem Good.any [Among] (good : 𝓑.Good a o) : @Good 𝓑 a o .any := @Good.mk _ _ _ .any good.stages good.second trivial

@[simp] theorem list_append : 𝓑.list (D ++ D') = 𝓑.list D ++ 𝓑.list D' := by simp [list]

theorem list_of (g : HGate ι ρ) : 𝓑.list (.of [g]) = 𝓑.micro g := by simp [list]

theorem list_rep (k : ℕ) : 𝓑.list (D.rep k) = (List.replicate k (𝓑.list D)).flatten := by
  rw [list, HCirc.unroll_rep, ← Hole.flatten_replicate_flatMap, list]

theorem list_on (e : ι → κ) (f : ρ → σ) :
    𝓑.list (D.on e f) = (𝓑.list D).flatMap fun g => [(g.1.map e f, g.2)] := by
  rw [list, HCirc.unroll_on, List.flatMap_map, list, List.flatMap_assoc]
  refine List.flatMap_congr fun g _ => ?_
  rcases g with _ | ⟨_ | _⟩ | _ | _ <;> simp [micro, HGate.map, HGate.flag, List.flatMap_map,
    ← List.map_eq_flatMap]

theorem fst_mem_of_mem_list {g} (h : g ∈ 𝓑.list D) : g.1 ∈ D.unroll := by
  obtain ⟨g', h', hg⟩ := List.mem_flatMap.1 h
  unfold micro at hg
  split at hg <;> grind

theorem ports₀ : Gate.Ports a o (.ofFn .inl) (.ofFn .inr : List (Fin a ⊕ Fin o)) := by
  simp [List.nodup_ofFn, Sum.inl_injective, Sum.inr_injective, List.disjoint_left]

theorem act_call_ket (β : HBox a o) (b : Bool) (x : Fin a → Bool) (p : (Fin o → Bool) × β.W) :
    (HGate.call b (.ofFn .inl) (.ofFn .inr) ()).act β (Amp.ket (Sum.elim x p.1, fun _ => p.2)) =
      ∑ u, β.dir b x u p • Amp.ket (Sum.elim x u.1, fun _ => u.2) := by
  refine (HGate.act_call_ket ports₀ ..).trans (Finset.sum_congr rfl fun u _ => ?_)
  simp only [Gate.read_ofFn, Sum.elim_inl, Sum.elim_inr, Gate.put_ofFn Sum.inr_injective]
  refine congrArg (_ • Amp.ket ·) (Prod.ext (funext fun i => ?_) (funext fun () => by simp))
  cases i <;> simp [Sum.inr_injective.extend_apply]

variable [DecidableEq ι] [DecidableEq ρ] [lined : Lined ι]

theorem adj_list : (𝓑.acts a o ι ρ).adj (𝓑.list D) = 𝓑.list D.adj := by
  rw [list, list, HCirc.unroll_adj]
  induction D.unroll with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons, Acts.adj_append, ih, List.reverse_cons, List.flatMap_append, List.flatMap_append]
    congr 1
    rcases g with (_ | _ | _) | ⟨_ | _⟩ | _ | _ <;>
      simp [Acts.adj, acts, micro, HGate.inv, Gate.inv, HGate.flag, ← List.map_reverse, List.flatMap_map,
        ← List.map_eq_flatMap]

theorem run_map (l : List (HGate ι ρ)) (i : ℕ) :
    (𝓑.acts a o ι ρ).run (l.map (·, i)) = (HCirc.of l).act (𝓑.stage a o i) := by
  simp [Acts.run, HCirc.act, List.foldr_map, acts]

theorem run_adj_adj (l : List (HGate ι ρ × ℕ)) :
    (𝓑.acts a o ι ρ).run ((𝓑.acts a o ι ρ).adj ((𝓑.acts a o ι ρ).adj l)) = (𝓑.acts a o ι ρ).run l := by
  refine Acts.run_adj_adj ?_ l
  rintro ⟨(_ | i | _ | ⟨_, _ | _⟩ | _) | ⟨_ | _⟩ | _ | _, k⟩ ψ
  case gate.t =>
    have wf : (HCirc.of [.gate (.t i)] : HCirc ι ρ).WF a o := HCirc.all_of.2 (List.forall_mem_singleton.2 trivial)
    have same : (𝓑.acts a o ι ρ).adj ((𝓑.acts a o ι ρ).inv (.gate (.t i), k)) =
        (HCirc.of [.gate (.t i)]).adj.adj.unroll.map (·, k) := by
      simp [Acts.adj, acts, HCirc.unroll_adj, HGate.inv, Gate.inv]
    rw [same, run_map, HCirc.act_congr _ HCirc.unroll_of]
    exact (congrArg _ (wf.act_adj_act (β := 𝓑.stage a o k) ψ).symm).trans (wf.adj.act_adj_act _)
  all_goals rfl

omit lined in
private theorem act_part {b} {ins outs : List ι} {k : ρ} (wf : Gate.Ports a o ins outs) (n ψ) :
    (HGate.call b ins outs k).act (𝓑.part a o (n + 1)) ψ =
      bif b then (HGate.call b ins outs k).act (𝓑.part a o n) ((HGate.call b ins outs k).act (𝓑.stage a o n) ψ)
      else (HGate.call b ins outs k).act (𝓑.stage a o n) ((HGate.call b ins outs k).act (𝓑.part a o n) ψ) := by
  obtain ⟨-, ho, -, hn, hd⟩ := wf
  funext p
  cases b <;> simp only [Bool.cond_true, Bool.cond_false, HGate.act_call, Gate.read_put ho hn,
    Gate.read_put_of_disjoint hd, Gate.put_put, update_self, update_idem, HBox.dir, upTo, conjTranspose_mul,
    ← mulVec_mulVec]

/-- The operations act as the template does. -/
theorem run_list [HMode] [Phase] (wf : D.WF a o) : (𝓑.acts a o ι ρ).run (𝓑.list D) = D.act (𝓑.box a o) := by
  have called (𝓑 : Plug) (b ins outs) (k : ρ) (hg : Gate.Ports a o ins outs) (ψ) :
      (𝓑.acts a o ι ρ).run (𝓑.micro (.call b ins outs k)) ψ = (HGate.call b ins outs k).act (𝓑.box a o) ψ := by
    have none (ψ) : (HGate.call b ins outs k).act (𝓑.part a o 0) ψ = ψ := funext fun p => by
      cases b <;> simp [HGate.act_call, HBox.dir, upTo, Gate.put_read hg.2.1]
    unfold box
    cases b <;> simp only [micro, HGate.flag] <;> induction 𝓑.len generalizing ψ with
    | zero => exact (none ψ).symm
    | succ n ih =>
      simp only [List.range_succ, List.reverse_append, List.map_append, Acts.run_append, act_part hg, ih]
      rfl
  have one (g) (hg : HGate.WF a o g) (ψ) : (𝓑.acts a o ι ρ).run (𝓑.micro g) ψ = g.act (𝓑.box a o) ψ := by
    rcases g with _ | ⟨b, ins, outs, k, _ | _⟩ | _ | _
    case call.false => exact called 𝓑 b ins outs k hg.2 ψ
    case call.true =>
      refine .trans ?_ (called 𝓑.flip b ins outs k hg.2 ψ)
      cases b <;> simp only [micro, HGate.flag, Acts.run, List.foldr_map] <;> rfl
    all_goals rfl
  have all := wf.unroll
  refine LinearMap.ext fun ψ => ?_
  rw [list, HCirc.act]
  generalize D.unroll = l at all
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons, Acts.run_append, one g (all g (.head _)), ih _ fun g hg => all g (.tail _ hg)]
    rfl

/-! ## Rules -/

/-- The basis states of wires and registers. -/
abbrev Place (𝓑 : Plug) (Θ ι ρ : Type) : Type := Θ × (ι → Bool) × (ρ → 𝓑.W)

variable (𝓑 a o) in
/-- The template `D` carries out `C`. -/
@[expose] def Carries (rev : Prop) (D : HCirc ι ρ) {A B : X → Type} (C : ∀ x, Staged (A x) (B x))
    (lay : Layout (𝓑.Place Θ ι ρ) A) (lay' : Layout (𝓑.Place Θ ι ρ) B) : Prop :=
  Compiles ((𝓑.acts a o ι ρ).hardware Θ rev) (𝓑.list D) C lay lay'

variable {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay : Layout (𝓑.Place Θ ι ρ) A}
  {lay' : Layout (𝓑.Place Θ ι ρ) B}

theorem Carries.adj (h : 𝓑.Carries a o True D C lay lay') : 𝓑.Carries a o True D.adj (fun x => (C x).adj) lay' lay :=
  by rw [Carries, ← adj_list]; exact Compiles.adj run_adj_adj h

theorem run_flips [HMode] [Phase] {π} (flips : D.Flips π) (wf : D.WF a o) (y) :
    (𝓑.acts a o ι ρ).run (𝓑.list D) (Amp.ket y) = Amp.ket (π y.1, y.2) := funext fun _ => by
  classical simp only [run_list wf, flips.act, Amp.ket, Pi.single_apply, Prod.ext_iff, flips.inv.eq_iff]

/-- A template that takes the basis states at `place` to those at `place'` carries out a classical step. -/
theorem Carries.moves [HMode] [Phase] (wf : D.WF a o) {f : ∀ x, A x → B x} (bij : ∀ x, (f x).Bijective)
    {place : ∀ x, A x → (ι → Bool) × (ρ → 𝓑.W)} {place' : ∀ x, B x → (ι → Bool) × (ρ → 𝓑.W)}
    (apart : Apart fun p : Σ x, A x => some ((), place p.1 p.2))
    (apart' : Apart fun p : Σ x, B x => some ((), place' p.1 p.2))
    (act : ∀ x s, D.act (𝓑.box a o) (Amp.ket (place x s)) = Amp.ket (place' x (f x s))) :
    𝓑.Carries a o True D (fun x => map (f x)) (fun p => some ((), place p.1 p.2))
      fun p => some ((), place' p.1 p.2) := by
  have run x s y (hy : y ∈ some ((), place x s)) : ∃ z, some ((), place' x (f x s)) = some (y.1, z) ∧
      (𝓑.acts a o ι ρ).run (𝓑.list D) (Amp.ket y.2) = Amp.ket z :=
    ⟨_, rfl, by rw [← Option.some.inj hy, run_list wf, act]⟩
  refine .step ⟨.map (fun _ _ _ _ => rfl) apart' run, fun _ => .unmap (fun _ _ _ => rfl) apart run (fun ψ => ?_)
    fun x s _ => have ⟨u, e⟩ := (bij x).2 s; ⟨u, rfl, fun _ => e ▸ (bij x).1.eq_iff⟩⟩
  rw [adj_list, run_list wf.adj, run_list wf, wf.act_adj_act]

/-- A template that permutes the contents of the wires carries out a classical step. -/
theorem Carries.flips [mode : HMode] [ph : Phase] {π} (flips : D.Flips π) (wf : D.WF a o) {S : Type}
    {f : X → S → S} {place : X → S → (ι → Bool) × (ρ → 𝓑.W)}
    (apart : Apart fun p : Σ _ : X, S => some ((), place p.1 p.2))
    (moves : ∀ x s, place x (f x s) = (π (place x s).1, (place x s).2)) :
    𝓑.Carries a o True D (fun x => map (f x)) (fun p => some ((), place p.1 p.2))
      fun p => some ((), place p.1 p.2) :=
  have inv x : (f x).Involutive := fun s =>
    eq_of_heq (Sigma.mk.inj (apart ⟨x, _⟩ ⟨x, s⟩ _ (by simp only [moves, flips.inv _]) rfl)).2
  .moves wf (fun x => (inv x).bijective) apart apart fun x s => by rw [← run_list wf, run_flips flips wf, moves]

omit lined in
theorem act_map_push [DecidableEq κ] [DecidableEq σ] {β : HBox a o} (g : HGate ι ρ) {e : ι → κ} {f : ρ → σ}
    (he : e.Injective) (hf : f.Injective) (y : κ → Bool) (h : σ → β.W) (ψ : HAmp ι ρ β.W) :
    (g.map e f).act β (Acts.push (fun p => (extend e p.1 y, extend f p.2 h)) ψ) =
      Acts.push (fun p => (extend e p.1 y, extend f p.2 h)) (g.act β ψ) :=
  Acts.map_push (part := fun z => (z.1 ∘ e, z.2 ∘ f)) (fill := fun p z => (extend e p.1 z.1, extend f p.2 z.2))
    (fun _ _ => Prod.ext (extend_comp he ..) (extend_comp hf ..))
    (fun _ => Prod.ext (extend_comp_self ..) (extend_comp_self ..))
    (fun _ _ _ => Prod.ext (he.extend_twice ..) (hf.extend_twice ..)) (fun _ _ _ => g.act_map he hf ..) (y, h) ψ

/-- Templates among further wires and registers. -/
theorem hom_map [DecidableEq κ] [DecidableEq σ] [Lined κ] {e : ι → κ} {f : ρ → σ} (he : e.Injective)
    (keeps : Lined.Keeps e) (hf : f.Injective) : (𝓑.acts a o ι ρ).Hom (𝓑.acts a o κ σ) rev ⊤
      (fun p => [(p.1.map e f, p.2)]) (fun θ : (κ → Bool) × (σ → 𝓑.W) => fun p => (extend e p.1 θ.1, extend f p.2 θ.2))
      (Sum.map e (Prod.map f id)) := by
  have act (p : HGate ι ρ × ℕ) (θ : (κ → Bool) × (σ → 𝓑.W)) := act_map_push (β := 𝓑.stage a o p.2) p.1 he hf θ.1 θ.2
  refine .lax_of_inv ⟨fun θ θ' p p' same => ?_, he.sumMap (hf.prodMap injective_id),
    by rintro θ p (i | k) <;> simp [acts, he.extend_apply, hf.extend_apply], fun _ row => row.map (keeps.sumMap f),
    ?other, fun θ p p' near k => ?rest⟩ (fun p _ => act p) fun p _ => ⟨fun _ _ => trivial, ?_⟩
  case other =>
    rintro θ (w | ⟨k, b⟩) off p p' -
    · have off : ¬∃ i, e i = w := fun ⟨i, same⟩ => off ⟨.inl i, congrArg Sum.inl same⟩
      simp only [acts, Sum.elim_inl, extend_apply' _ _ _ off]
    · have off : ¬∃ i, f i = k := fun ⟨i, same⟩ => off ⟨.inr (i, b), by simp [same]⟩
      simp only [acts, Sum.elim_inr, extend_apply' _ _ _ off]
  case rest =>
    by_cases used : ∃ i, f i = k
    · obtain ⟨i, rfl⟩ := used
      simpa only [hf.extend_apply] using near i
    · simpa only [extend_apply' _ _ _ used] using 𝓑.unseen_refl _
  · have wires := extend_eq_extend he (congrArg Prod.fst same)
    have regs := extend_eq_extend hf (congrArg Prod.snd same)
    exact ⟨funext fun q => Prod.ext (congrFun wires.1 q.1) (congrFun regs.1 q.2), Prod.ext wires.2 regs.2⟩
  · obtain ⟨(_ | _ | _) | _ | _ | _, _⟩ := p <;> rfl

/-- The template among further wires and registers, which hold `y θ` and `g θ`. -/
theorem Carries.among [DecidableEq κ] [DecidableEq σ] [Lined κ] (h : 𝓑.Carries a o rev D C lay lay') {e : ι → κ}
    {f : ρ → σ} (he : e.Injective) (keeps : Lined.Keeps e) (hf : f.Injective) (y : Θ → κ → Bool) (g : Θ → σ → 𝓑.W)
    (tag : Θ → Θ') (apart : ∀ θ θ', (∀ w ∉ Set.range e, y θ w = y θ' w) → (∀ k ∉ Set.range f, g θ k = g θ' k) →
      tag θ = tag θ' → θ = θ') :
    𝓑.Carries a o rev (D.on e f) C
      (fun u => (lay u).map fun p => (tag p.1, extend e p.2.1 (y p.1), extend f p.2.2 (g p.1)))
      fun u => (lay' u).map fun p => (tag p.1, extend e p.2.1 (y p.1), extend f p.2.2 (g p.1)) := by
  rw [Carries, list_on]
  refine Compiles.hom h (hom_map he keeps hf) (fun _ _ => trivial) (fun θ => (y θ, g θ)) tag fun θ θ' same => ?_
  have same := congrFun same (fun _ => false, fun _ => 𝓑.zero)
  exact apart θ θ' (eq_of_extend_eq (congrArg Prod.fst same)) (eq_of_extend_eq (congrArg Prod.snd same))

/-- What lies outside the wires `e i` and the registers `f k`. -/
abbrev Rest (𝓑 : Plug) (e : ι → κ) (f : ρ → σ) (Θ : Type) : Type :=
  Θ × ({w // w ∉ Set.range e} → Bool) × ({k // k ∉ Set.range f} → 𝓑.W)

/-- A place, seen from the wires `e i` and the registers `f k`. -/
@[expose] def inside (e : ι → κ) (f : ρ → σ) (z : 𝓑.Place Θ κ σ) : 𝓑.Place (𝓑.Rest e f Θ) ι ρ :=
  ((z.1, z.2.1 ∘ Subtype.val, z.2.2 ∘ Subtype.val), z.2.1 ∘ e, z.2.2 ∘ f)

/-- The template on other wires and registers. -/
theorem Carries.on [DecidableEq κ] [DecidableEq σ] [Lined κ] {e : ι → κ} {f : ρ → σ} (he : e.Injective)
    (keeps : Lined.Keeps e) (hf : f.Injective) {lay : Layout (𝓑.Place Θ κ σ) A} {lay' : Layout (𝓑.Place Θ κ σ) B}
    (h : 𝓑.Carries a o rev D C (fun u => (lay u).map (inside e f)) fun u => (lay' u).map (inside e f)) :
    𝓑.Carries a o rev (D.on e f) C lay lay' := by
  classical
  have out {ι κ α : Type} {e : ι → κ} (he : e.Injective) (z : κ → α) (d : α) :
      extend e (fun i => z (e i)) (fun w => if w ∉ Set.range e then z w else d) = z :=
    he.extend_eq (fun _ => rfl) fun w hw => (ite_eq_left (not_exists.2 hw)).symm
  have placed := h.among he keeps hf (fun θ w => if hw : w ∉ Set.range e then θ.2.1 ⟨w, hw⟩ else false)
    (fun θ k => if hk : k ∉ Set.range f then θ.2.2 ⟨k, hk⟩ else 𝓑.zero) Prod.fst fun θ θ' wires regs tags =>
      Prod.ext tags (Prod.ext (funext fun w => by simpa only [w.2, not_false_eq_true, dite_true] using wires w w.2)
        (funext fun k => by simpa only [k.2, not_false_eq_true, dite_true] using regs k k.2))
  simpa only [Option.map_map, comp_def, inside, dite_eq_ite, out he, out hf, Prod.mk.eta, Option.map_id'] using placed

/-- Circuits without calls, beside the registers. -/
theorem hom_gate [Extra] [Phase] (same : ∀ f, Extra.allows f → 𝓑.env.V f = Extra.env.V f) {defers watch} :
    (Gate.ops ι defers ⊥ watch).Hom (𝓑.acts a o ι ρ) rev Gate.WF (fun p => [(.gate p, 0)])
      (fun (g : ρ → 𝓑.W) u => (u, g)) .inl := by
  have act (p : Gate ι) (hp : p.WF) (g : ρ → 𝓑.W) ψ : (𝓑.acts a o ι ρ).run [(.gate p, 0)] (Acts.push (·, g) ψ) =
      Acts.push (·, g) (p.act ψ) := funext fun z => by
    have inj : Injective fun u : ι → Bool => (u, g) := Prod.mk_left_injective _
    refine (congrFun (LinearMap.congr_fun (hp.act_congr (ex := 𝓑.env) fun f _ => same f) _) z.1).trans ?_
    by_cases hz : z.2 = g
    · obtain ⟨u, _⟩ := z
      obtain rfl : _ = g := hz
      exact (congrArg (p.act · u) (funext fun y => inj.extend_apply ψ 0 y)).trans (inj.extend_apply _ 0 u).symm
    · have off (u χ) : Acts.push (fun u : ι → Bool => (u, g)) χ (u, z.2) = 0 :=
        extend_apply' _ _ _ fun ⟨_, e⟩ => hz (congrArg Prod.snd e).symm
      exact (congrFun ((congrArg _ (funext (off · ψ))).trans (map_zero p.act)) _).trans (off z.1 _).symm
  refine .lax_of_inv ⟨?_, Sum.inl_injective, fun _ _ _ => rfl, fun _ row => Lined.Straight.map row Lined.keeps_inl,
    by rintro θ (i | k) off _ _ -; exacts [(off ⟨i, rfl⟩).elim, rfl], fun _ _ _ _ _ => 𝓑.unseen_refl _⟩ act
    fun p hp => ⟨fun _ hg => Circ.WF.adj (C := [p]) (by simpa) _ (List.mem_append_left _ hg), by cases p <;> rfl⟩
  rintro _ _ _ _ ⟨⟩
  exact ⟨rfl, rfl⟩

omit [DecidableEq ι] [DecidableEq ρ] lined in
theorem list_small (M : Circ ι) : 𝓑.list (.small M : HCirc ι ρ) = M.flatMap fun p => [(.gate p, 0)] := by
  rw [list, HCirc.small, HCirc.unroll_of, List.flatMap_map]; rfl

/-- A circuit without calls; the tag says what the registers hold. -/
theorem Carries.small [Extra] [Phase] {M : Circ ι} {lay : Layout (Ops.Place Θ ι) A} {lay' : Layout (Ops.Place Θ ι) B}
    {defers watch} (h : Compiles ((Gate.ops ι defers ⊥ watch).hardware Θ rev) M C lay lay') (wf : M.WF)
    (same : ∀ f, Extra.allows f → 𝓑.env.V f = Extra.env.V f) (g : Θ → ρ → 𝓑.W) (tag : Θ → Θ')
    (apart : Injective fun θ => (tag θ, g θ)) :
    𝓑.Carries a o rev (.small M) C (fun u => (lay u).map fun p => (tag p.1, p.2, g p.1))
      fun u => (lay' u).map fun p => (tag p.1, p.2, g p.1) := by
  rw [Carries, list_small]
  exact h.hom (hom_gate same) wf g tag fun _ _ regs tags =>
    apart (Prod.ext tags (Prod.mk.inj (congrFun regs fun _ => false)).2)

/-- The calls of the two subroutines change places. -/
@[expose] def _root_.QL.HGate.turn : HGate ι ρ → HGate ι ρ
  | .call b ins outs k second => .call b ins outs k (!second)
  | g => g

theorem Carries.turn (h : 𝓑.flip.Carries a o rev D C lay lay') (same : D'.unroll = D.unroll.map HGate.turn) :
    𝓑.Carries a o rev D' C lay lay' := by
  have turned : 𝓑.list D' = (𝓑.flip.list D).flatMap fun g => [(g.1.turn, g.2)] := by
    rw [list, same, List.flatMap_map, list, List.flatMap_assoc]
    refine List.flatMap_congr fun g _ => ?_
    rcases g with _ | ⟨_ | _⟩ | _ | _ <;> simp [micro, HGate.turn, HGate.flag, List.flatMap_map,
      ← List.map_eq_flatMap]
  have act (g : HGate ι ρ × ℕ) (_ : True) (_ : Unit) ψ : (𝓑.acts a o ι ρ).run [(g.1.turn, g.2)] (Acts.push id ψ) =
      Acts.push id ((𝓑.flip.acts a o ι ρ).act g ψ) := by
    have turned : g.1.turn.act (𝓑.stage a o g.2) = g.1.act (𝓑.flip.stage a o g.2) := by
      obtain ⟨_ | ⟨_, _, _, _, _ | _⟩ | _ | _, _⟩ := g <;> rfl
    rw [Acts.push_id, Acts.push_id]
    exact LinearMap.congr_fun turned ψ
  simpa [Carries, turned] using Compiles.fixed h (.lax_of_inv .same act fun g _ => ⟨fun _ _ => trivial, by
    obtain ⟨(_ | _ | _) | _ | _ | _, _⟩ := g <;> rfl⟩) fun _ _ => trivial

/-- The operators act on the basis states of the text as the text does. -/
theorem Good.embeds [Among] [Fintype 𝓑.T] (good : 𝓑.Good a o) (b : Bool) (x : Fin a → Bool) :
    Embeds (Prod.map id 𝓑.emb) ((𝓑.box a o).dir b x) (bif b then (𝓑.text x).matᴴ else (𝓑.text (o := o) x).mat) := by
  let _ := HMode.plain
  let _ := Phase.all
  let _ := Lined.apart (Fin a ⊕ Fin o)
  have call : 𝓑.Carries a o True (.of [call₀ a o]) _ _ _ :=
    list_of (call₀ a o) ▸ good.stages Unit Unit (fun _ => x) id (injective_of_subsingleton _)
  have column {b} {C : Unit → Staged _ _} (h : 𝓑.Carries a o True (.of [.call b (.ofFn .inl) (.ofFn .inr) ()]) C
      (𝓑.places₀ (o := o) (fun _ => x) id) (𝓑.places₀ (o := o) (fun _ => x) id)) :
      Embeds (Prod.map id 𝓑.emb) ((𝓑.box a o).dir b x) (C ()).mat := by
    ext q p
    obtain ⟨F, z, supp, places, run⟩ := (Acts.fuse_forward h).run () p _ rfl
    rw [run_list (HCirc.all_of.2 (List.forall_mem_singleton.2 (by exact ⟨nofun, ports₀⟩))), HCirc.act_of_cons] at run
    have entry := congrFun ((act_call_ket (𝓑.box a o) b x (Prod.map id 𝓑.emb p)).symm.trans run)
      (Sum.elim x q.1, fun _ => q.2)
    have placed u (hu : u ∈ F) : z u = (Sum.elim x u.1, fun _ => 𝓑.emb u.2) :=
      (congrArg Prod.snd (Option.some.inj (places u hu))).symm
    rw [Finset.sum_congr (s₁ := F) rfl fun u hu => by rw [placed u hu],
      Finset.sum_subset F.subset_univ fun u _ hu => by rw [not_not.1 (mt (supp u) hu), zero_smul]] at entry
    simpa [mul_apply, funMatrix_apply, Amp.ket, Pi.single_apply, Sum.elim_eq_iff,
      funext_iff (f := fun _ : Unit => q.2), ← Prod.ext_iff, Prod.ext_iff (x := q) (y := Prod.map ..), mul_comm]
      using entry
  cases b
  exacts [column call, mat_adj (𝓑.text x) ▸ column call.adj]

/-- A call on the wires `ins`, `outs` and the register `k`; `y x` and `h x` are the contents of the others. -/
theorem Good.call [Among] (good : 𝓑.Good a o) {ins outs : List ι} {k : ρ}
    (wf : Gate.Ports a o ins outs) (τ : X → Θ) (y : X → ι → Bool) (h : X → ρ → 𝓑.W)
    (apart : ∀ x x', (∀ w ∉ outs, y x w = y x' w) → (∀ j ≠ k, h x j = h x' j) → τ x = τ x' → x = x') :
    𝓑.Carries a o True (.of [.call false ins outs k]) (fun x => 𝓑.text (o := o) (Gate.read a ins (y x)))
      (fun p => some (τ p.1, Gate.put outs p.2.1 (y p.1), update (h p.1) k (𝓑.emb p.2.2)))
      fun p => some (τ p.1, Gate.put outs p.2.1 (y p.1), update (h p.1) k (𝓑.emb p.2.2)) := by
  obtain ⟨rfl, rfl, hi, ho, hd⟩ := wf
  have he : Injective (Sum.elim ins.get outs.get) :=
    (List.nodup_iff_injective_get.1 hi).sumElim (List.nodup_iff_injective_get.1 ho) fun i j e =>
      hd (List.get_mem ins i) (e ▸ List.get_mem outs j)
  have out (i : Fin outs.length) : outs.get i ∈ Set.range (Sum.elim ins.get outs.get) := ⟨.inr i, rfl⟩
  have off {w} (hw : w ∉ Set.range (Sum.elim ins.get outs.get)) : w ∉ outs := fun m =>
    (List.mem_iff_get.1 m).elim fun i e => hw (e ▸ out i)
  have gate : HCirc.of [HGate.call false ins outs k] =
      (HCirc.of [call₀ _ _]).on (Sum.elim ins.get outs.get) fun _ => k := by
    simp [HCirc.on, HCirc.of, call₀, HGate.map, comp_def]
  let rest (x) : 𝓑.Rest (Sum.elim ins.get outs.get) (fun _ : Unit => k) Θ := (τ x, y x ∘ Subtype.val, h x ∘ Subtype.val)
  have place (p : Σ _ : X, (Fin outs.length → Bool) × 𝓑.T) : inside (Sum.elim ins.get outs.get) (fun _ : Unit => k)
      (τ p.1, Gate.put outs p.2.1 (y p.1), update (h p.1) k (𝓑.emb p.2.2)) =
        (rest p.1, Sum.elim (Gate.read _ ins (y p.1)) p.2.1, fun _ => 𝓑.emb p.2.2) := by
    refine Prod.ext (Prod.ext rfl (Prod.ext (funext fun w => ite_eq_right (off w.2))
      (funext fun j => update_of_ne (fun e => j.2 ⟨(), e.symm⟩) ..)))
        (Prod.ext (funext ?_) (by simp [inside, comp_def]))
    rintro (i | i)
    · have : ins[i.1] ∉ outs := hd (List.getElem_mem i.2)
      simp [inside, Gate.put, Gate.read, this]
    · simp [inside, Gate.put, ho.idxOf_getElem]
  rw [gate]
  refine .on (lined := .apart _) he ⟨Nat.one_pos, nofun⟩ (injective_of_subsingleton _) ?_
  simp only [Option.map_some, place]
  rw [Carries, list_of]
  refine good.stages X _ _ rest fun x x' same => ?_
  obtain ⟨inputs, tags, wires, regs⟩ : Gate.read _ ins (y x) = Gate.read _ ins (y x') ∧ τ x = τ x' ∧ _ ∧ _ := by
    simpa only [rest, Prod.mk.injEq] using same
  refine apart x x' (fun w hw => ?_) (fun j hj => congrFun regs ⟨j, fun ⟨_, e⟩ => hj e.symm⟩) tags
  by_cases m : w ∈ Set.range (Sum.elim ins.get outs.get)
  · obtain ⟨i | i, rfl⟩ := m
    · simpa [Gate.read] using congrFun inputs i
    · exact (hw (List.get_mem ..)).elim
  · exact congrFun wires ⟨w, m⟩

end Plug

/-! ## Jobs and units -/

variable {a' o' : ℕ} {Y : Type}

/-- The job carries out `R`, for all contents of the registers, and `out` reads the output off the wires. -/
@[expose] def HJob.Runs (J : HJob) (𝓑 : Plug) (a o : ℕ) (out : List Bool → Y) (R : Caller 𝓑.T J.r Y) : Prop :=
  ∃ lay, 𝓑.Carries (Θ := Unit) a o False J.gates (fun _ : Unit => R.circuit)
    (fun p => some ((), fun _ => false, 𝓑.emb ∘ p.2.2)) lay ∧
      ∀ t, ∀ y ∈ lay ⟨(), t⟩, y.2.2 = 𝓑.emb ∘ t.2 ∧ out (.ofFn y.2.1) = R.out t.1

/-- On the input `x` the unit carries out `R x` and puts the output on its output wires. -/
@[expose] def HUnit.RunsOn (T : HUnit a' o') (𝓑 : Plug) (a o : ℕ) {X : Type} (code : X → Fin a' → Bool)
    (R : X → Caller 𝓑.T T.r (Fin o' → Bool)) : Prop :=
  ∃ lay, 𝓑.Carries (Θ := Unit) a o False T.gates (fun x => (R x).circuit)
    (fun p => some ((), Sum.elim (code p.1) fun _ => false, 𝓑.emb ∘ p.2.2)) lay ∧
      ∀ x t, ∀ y ∈ lay ⟨x, t⟩, y.2.2 = 𝓑.emb ∘ t.2 ∧ (fun k => y.2.1 (.inr (.inl k))) = (R x).out t.1

/-- `HUnit.RunsOn` for all inputs. -/
@[expose]
def HUnit.Runs (T : HUnit a' o') (𝓑 : Plug) (a o : ℕ) (R : (Fin a' → Bool) → Caller 𝓑.T T.r (Fin o' → Bool)) : Prop :=
  T.RunsOn 𝓑 a o id R

/-- The unit and its inverse carry out `𝓢.circuit` and its inverse; `e` says how the register of `𝓢` lies. -/
@[expose] def HUnit.Carries (T : HUnit a' o') (𝓑 : Plug) (a o : ℕ) (𝓢 : Socket a' o')
    (e : 𝓢.W ↪ (Fin T.w → Bool) × (Fin T.r → 𝓑.W)) : Prop :=
  e 𝓢.zero = (fun _ => false, fun _ => 𝓑.zero) ∧ 𝓑.Carries (Θ := Unit) a o True T.gates 𝓢.circuit
    (fun p => some ((), T.at' p.1 (p.2.1, e p.2.2))) fun p => some ((), T.at' p.1 (p.2.1, e p.2.2))

end QL
