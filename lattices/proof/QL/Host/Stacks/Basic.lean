/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Index.Words
public import QL.Machine.Text.Tame
import QL.Run.Long.Stack.Contents
public import QL.Machine.Compose.Repeat
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
public import QL.Run.Long.Stack.Basic

/-! # The host of the machine with stacks: the common notions

The host keeps the stacks. The small machine runs as its guest and orders the actions on them. -/

public section

open scoped ENNReal

namespace QL.Tape

open QL.BinaryTree Crypto
open Prog (Store)

/-! ## Calls and actions -/

/-- The bits above the first mark, and what lies below it. -/
@[expose] def upTo : List Sym → List Bool × List Sym
  | [] => ([], [])
  | none :: l => ([], l)
  | some b :: l => (b :: (upTo l).1, (upTo l).2)

@[simp] theorem upTo_append (l : List Bool) (r : List Sym) : upTo (l.map some ++ none :: r) = (l, r) := by
  induction l <;> simp [upTo, *]

/-- A call to the outside: a kind, the number of words of the answer, the query. -/
abbrev Raw : Type := Bool × ℕ × List Bool

/-- The query lies below as many symbols as the answer will have. -/
@[expose] def Raw.laid (r : Raw) : List Sym :=
  (List.replicate (64 * r.2.1) false).map some ++ none :: (r.2.2.map some ++ [none])

/-- Calls to the outside, with data in `G` that are not sent. -/
@[expose] def rawSig (G : Type) : Interface := ⟨G × Raw, fun _ => List Bool⟩

@[instance_reducible] instance {G : Type} : InterfaceCode (rawSig G) :=
  ⟨fun q : G × Raw => enc q.2.1, fun _ => ⟨fun _ => nil⟩⟩

@[instance_reducible] instance {G : Type} : SigBig (rawSig G) :=
  ⟨fun q : G × Raw => q.2.laid, fun _ (a : List Bool) => laid a ++ [none]⟩

/-- What the host is told to do. -/
inductive Act : Type
  | stay | push (j : ℕ) (s : Sym) | pop (j : ℕ) | ext (b : Bool) | stamp | halt
  deriving DecidableEq

/-- In the configuration `(v, k)` the action on the stacks `0, …, w` is `a`; the next configuration depends on the
symbol that comes back. -/
inductive Does (w : ℕ) : BinaryTree → BinaryTree → Act → (Sym → BinaryTree × BinaryTree) → Prop
  | halt (v) : Does w v nil .halt fun _ => (v, nil)
  | step {c} (v k) : c.Own → c.Quiet → Does w v (c ⫶ k) .stay fun _ => next v c k
  | push {j} (s k) : j ≤ w → Does w (enc (j, s)) (pushC ⫶ k) (.push j s) fun _ => (nil, k)
  | pop {j} (k) : j ≤ w → Does w (enc j) (popC ⫶ k) (.pop j) fun s => (enc s, k)
  | ext (b k) : Does w (enc b) (extC ⫶ k) (.ext b) fun _ => (nil, k)
  | stamp (k) : Does w nil (stampC ⫶ k) .stamp fun _ => (nil, k)
  | note {c} (v k) : c.Own → c.hd.hd ≠ nil → Does w v (c ⫶ k) .stay fun _ => (v, c.hd.hd ⫶ k)

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ}

/-- As a guest on the words `q`, told their number, the classical program `A` runs as `t` within `T` steps and `S`
words; `t` returns the first `n` words of its result. -/
structure Returns (A : Prog Ω Ξ) (Θ : QSig Ω Ξ) (q : List Word) (n : ℕ) (t : Comp Θ (List Word))
    (T S : ℕ) : Prop where
  plain : A.Classical
  runs : A.Runs Θ 0 0 (Store.start [q.length] q).forget t fun a D κ =>
    a = readWords D.mem (D.aregs 0) n ∧ κ.steps ≤ T ∧ κ.space ≤ S

theorem Returns.mono {A : Prog Ω Ξ} {q n t T S T' S'} (h : Returns A Θ q n t T S) (hT : T ≤ T') (hS : S ≤ S') :
    Returns A Θ q n t T' S' := ⟨h.plain, h.runs.mono fun _ _ _ h => ⟨h.1, h.2.1.trans hT, h.2.2.trans hS⟩⟩

theorem Returns.tame {Θ : QSig Ω Empty} {A : Prog Ω Empty} {q n t T S} (h : Returns A Θ q n t T S) :
    Returns A.tame Θ q n t T S :=
  (Prog.tame_eq h.plain).symm ▸ h

/-- `n` coins. -/
@[expose] def coinWords {Ω : Type} (ar : Arity Ω Empty) : ℕ → Comp ar.withCoin.qsig (List Word)
  | 0 => .done []
  | n + 1 => .ask (.call none) (0 : BitVec 0) fun a : Word => (coinWords ar n).map (a :: ·)

/-- The effects `f a` for the words `a` in turn. -/
@[expose] def each (f : Word → Comp Θ Unit) : List Word → Comp Θ (List Word)
  | [] => .done []
  | a :: l => (f a).bind fun _ => each f l

/-- How calls to the outside are answered: kind, query, number of words of the answer; how a word is recorded. -/
structure Outside (Θ : QSig Ω Ξ) : Type where
  run : Bool → List Bool → ℕ → Comp Θ (List Word)
  ok : Bool → List Bool → ℕ → Prop
  time : Bool → List Bool → ℕ → ℕ
  keep : Word → Comp Θ Unit := fun _ => .done ()

/-- The time of calls is counted `u` times. -/
@[expose] def Outside.stretch (X : Outside Θ) (u : ℕ) : Outside Θ := { X with time := fun b q n => u * X.time b q n }

theorem Outside.stretch_one (X : Outside Θ) : X.stretch 1 = X := by simp [stretch]

/-- What the host asks of the outside: to answer a call, or to record words. -/
@[expose, reducible] def outerSig : Interface := ⟨Raw ⊕ List Word, fun _ => List Word⟩

variable {ω : Type}

/-- What `X` does is valued by `V`, its time at the price `τ`. -/
@[expose] noncomputable def Outside.worth (X : Outside Θ) (V : FnT (effSig Θ) ω) (τ : ℝ≥0∞) : FnT outerSig ω
  | .inl (b, n, q), f, μ => ⨅ _ : X.ok b q n, τ * X.time b q n + val V (X.run b q n) f μ
  | .inr ws, f, μ => val V (each X.keep ws) f μ

theorem Outside.good_worth (X : Outside Θ) {V : FnT (effSig Θ) ω} (hV : V.Good ⊤) (τ) : (X.worth V τ).Good ⊤ := by
  refine .of_apply ?_
  rintro (⟨b, n, q⟩ | ws) f g c le μ
  · simp only [worth, ENNReal.add_iInf, add_left_comm c]
    exact iInf_mono fun _ => add_le_add_right (val_le hV (fun _ a _ => le a trivial) μ) _
  · exact val_le hV (fun _ a _ => le a trivial) μ

namespace Act

variable (O : FnT outerSig ω) (σ : St) (G : (St × Sym) ⊕ List Bool × St → ω → ℝ≥0∞)

/-- The value of an action, if `G` is that of the new stacks with the symbol that comes back, or of the output with the
stacks below it. Nothing is claimed beyond an answer of another length than was asked for. -/
@[expose] noncomputable def value : Act → ω → ℝ≥0∞
  | stay => G (.inl (σ, none))
  | push j s => G (.inl (σ.put j [s], none))
  | pop j => G (.inl (σ.pop j, σ.top j))
  | ext b => O (.inl (b, (upTo (σ 0)).1.length / 64, (upTo (upTo (σ 0)).2).1)) fun a μ =>
      ⨅ _ : a.length = (upTo (σ 0)).1.length / 64,
        G (.inl (Function.update σ 0 (laid (unpack a) ++ none :: (upTo (upTo (σ 0)).2).2), none)) μ
  | stamp => O (.inr (pack (upTo (σ 0)).1)) fun _ => G (.inl (Function.update σ 0 (upTo (σ 0)).2, none))
  | halt => G (.inr ((upTo (σ 0)).1, Function.update σ 0 (upTo (σ 0)).2))

/-- The action can be carried out on the stacks `0, …, w` of height at most `Y`. -/
@[expose] def Ok (w : ℕ) (Y : ℕ∞) : Act → Prop
  | stay => True
  | push j _ => j ≤ w ∧ ((σ j).length : ℕ∞) < Y
  | pop j => j ≤ w
  | ext b => ∃ (τ : St) (n : ℕ) (q : List Bool), σ = τ.put 0 (Raw.laid (b, n, q))
  | stamp | halt => ∃ (τ : St) (l : List Bool), σ = τ.put 0 (l.map some ++ [none])

/-- What it costs the host, in rounds. -/
@[expose] def cost : Act → ℕ
  | ext _ => 1 + (upTo (σ 0)).1.length + (upTo (upTo (σ 0)).2).1.length
  | stamp | halt => 1 + (upTo (σ 0)).1.length
  | _ => 1

variable {b b' : Bool} {n : ℕ} {q : List Bool}

private theorem upTo_laid {r : List Sym} :
    upTo (Raw.laid (b', n, q) ++ r) = (.replicate (64 * n) false, q.map some ++ none :: r) := by
  simp [Raw.laid, -List.map_replicate]

private theorem update_put {l : List Sym} : Function.update (σ.put 0 l) 0 (σ 0) = σ :=
  (Function.update_idem ..).trans (Function.update_eq_self ..)

theorem value_ext : (ext b).value O (σ.put 0 (Raw.laid (b', n, q))) G = O (.inl (b, n, q)) fun a μ =>
    ⨅ _ : a.length = n, G (.inl (σ.put 0 (laid (unpack a) ++ [none]), none)) μ := by
  have over (l l') : Function.update (σ.put 0 l) 0 (l' ++ none :: σ 0) = σ.put 0 (l' ++ [none]) :=
    (Function.update_idem ..).trans (by simp [St.put])
  have top : upTo (σ.put 0 (Raw.laid (b', n, q)) 0) = (.replicate (64 * n) false, q.map some ++ [none] ++ σ 0) := by
    simp [upTo_laid]
  rw [value, top, List.append_assoc, List.singleton_append, upTo_append, List.length_replicate,
      Nat.mul_div_cancel_left _ (by decide)]
  simp only [over]

theorem cost_ext : (ext b).cost (σ.put 0 (Raw.laid (b', n, q))) = 1 + 64 * n + q.length := by
  simp [cost, upTo_laid]

theorem value_stamp :
    stamp.value O (σ.put 0 (q.map some ++ [none])) G = O (.inr (pack q)) fun _ => G (.inl (σ, none)) := by
  have top : upTo (σ.put 0 (q.map some ++ [none]) 0) = (q, σ 0) := by simp
  rw [value, top, update_put]

theorem cost_stamp : stamp.cost (σ.put 0 (q.map some ++ [none])) = 1 + q.length := by simp [cost]

theorem value_halt : halt.value O (σ.put 0 (q.map some ++ [none])) G = G (.inr (q, σ)) := by simp [value, update_put]

theorem cost_halt : halt.cost (σ.put 0 (q.map some ++ [none])) = 1 + q.length := by simp [cost]

theorem cost_pos (a : Act) : 1 ≤ a.cost σ := by cases a <;> simp only [cost] <;> omega

variable {O σ G} in
theorem value_le {G' c} (hO : O.Good ⊤) (le : ∀ r μ, G r μ ≤ c + G' r μ) (a : Act) (μ) :
    a.value O σ G μ ≤ c + a.value O σ G' μ := by
  cases a
  case ext => exact hO.le_apply _ _ _ _ (fun _ _ _ => ENNReal.add_iInf ▸ iInf_mono fun _ => le ..) μ
  case stamp => exact hO.le_apply _ _ _ _ (fun _ _ _ => le ..) μ
  all_goals exact le ..

end Act

/-- The empty stacks. -/
@[expose] def St.empty : St := fun _ => []

@[simp] theorem St.empty_apply (j : ℕ) : St.empty j = [] := rfl

/-- The stacks at the start: the input, and below it the number `L` in unary. -/
@[expose] def firstSt (input : List Word) (L : ℕ) : St :=
  St.empty.put 0 (laid (unpack input) ++ none :: ((List.replicate L false).map some ++ [none]))

end QL.Tape
