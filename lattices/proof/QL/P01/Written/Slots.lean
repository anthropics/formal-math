/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Written.Gates
public import QL.Quantum.Texts.Gates.Worded
public import QL.Quantum.Uniform.Calls.QTrial
import QL.Comb.Fun
import QL.Quantum.Stages.Rules.Numbered

/-! # Templates with copies of several circuits and with measurements, written slot by slot

Each copy has a slot of its own: a register and two rows of qubits. Short circuits act on the rows of one slot and read
earlier ones. -/

public section

namespace QL

open Crypto Matrix Staged Function Common

/-- A gate that adds the string `y` to the wires `e p`. -/
theorem Gate.act_adding {ι : Type} [DecidableEq ι] [Lined ι] {m : ℕ} {e : Fin m → ι} {c fuel} {ins : List ι}
    (wf : (Gate.xor c fuel ins (.ofFn e)).WF) {z : ι → Bool} {y} (h : answer c fuel (ins.map z) = y) :
    (Gate.ops ι).run [.xor c fuel ins (.ofFn e)] (Amp.ket z) =
      Amp.ket (Function.extend e (fun p => z (e p) ^^ y.getD p false) z) := by
  have inj := List.nodup_ofFn.1 wf.1
  rw [Gate.run_ops, Circ.act_cons, Circ.act_nil, Gate.act_xor_ket wf]
  refine congrArg _ (inj.extend_eq (fun p => ?_) fun i off => ?_).symm
  · have place := wf.1.idxOf_getElem p (by simp)
    simp only [List.getElem_ofFn, Fin.eta] at place
    simp [Gate.flip, h, place]
  · simp [Gate.flip, off]

namespace Slotted

/-- A circuit on `n` wires, and the program of a gate that writes its input. -/
structure Short : Type where
  n : ℕ
  gates : Circ (Fin n)
  code : BinaryTree
  fuel : ℕ

/-- If the gate reads the bits `bits j`, the circuit carries out `E j` on the codes `c₀` and `c`. -/
structure Short.Does (S : Short) {J : Type} {A B : J → Type} (mine : J → Prop) (bits : J → List Bool)
    (E : ∀ j, Staged (A j) (B j)) (c₀ : ∀ j, A j → BinaryTree) (c : ∀ j, B j → BinaryTree) : Prop where
  wf : S.gates.WF
  src : ∀ j a, mine j → 2 * (c₀ j a).size ≤ S.n + 1
  tgt : ∀ j b, mine j → 2 * (c j b).size ≤ S.n + 1
  apart : ∀ j, (c₀ j).Injective ∧ (c j).Injective
  runs : ∃ mask : J → Fin S.n → Bool, (∀ j, mine j → answer S.code S.fuel (bits j) = .ofFn (mask j)) ∧
    ∀ (X Θ : Type) (ψ : X → J) (τ : X → Θ), (∀ x, mine (ψ x)) → τ.Injective →
      Compiles ((Gate.ops (Fin S.n)).hardware Θ False) S.gates (fun x => E (ψ x))
        (fun a => some (τ a.1, fun p => mask (ψ a.1) p ^^ (c₀ _ a.2).prefixCode.getD p false))
        fun b => some (τ b.1, fun p => mask (ψ b.1) p ^^ (c _ b.2).prefixCode.getD p false)

theorem Short.Does.comp {S : Short} {J J' : Type} {A B : J → Type} {mine bits}
    {E : ∀ j, Staged (A j) (B j)} {c₀ c} (h : S.Does mine bits E c₀ c) (f : J' → J) :
    S.Does (mine <| f ·) (bits <| f ·) (E <| f ·) (c₀ <| f ·) (c <| f ·) :=
  have ⟨mask, masks, run⟩ := h.runs
  ⟨h.wf, fun _ => h.src _, fun _ => h.tgt _, fun _ => h.apart _, (mask <| f ·), fun _ => masks _,
    fun X Θ ψ => run X Θ (f <| ψ ·)⟩

/-- `h` wires for input and output, and `r` slots with two rows of `n` wires each. -/
structure Rows : Type where
  (h r n : ℕ)

namespace Rows

variable (D : Rows)

/-- The wires of the short circuits. -/
abbrev Wire : Type := Fin D.h ⊕ (Fin D.r × Bool) × Fin D.n

/-- The contents of the registers and of the wires. -/
abbrev Place (w : ℕ) : Type := (Fin D.r → BitVec w) × (D.Wire → Bool)

variable {D}

/-- The wires of a row. -/
abbrev row (ρ : Fin D.r × Bool) (p : Fin D.n) : D.Wire := .inr (ρ, p)

theorem row_injective (ρ : Fin D.r × Bool) : (row ρ).Injective := Sum.inr_injective.comp (Prod.mk_right_injective ρ)

/-- The wire belongs to no slot from `s` on. -/
@[expose] def Early (s : ℕ) : D.Wire → Prop
  | .inl _ => True
  | .inr p => p.1.1 < s

/-- The property depends on such wires only. -/
@[expose] def Below (s : ℕ) (P : (D.Wire → Bool) → Prop) : Prop := ∀ z z', (∀ w, Early s w → z w = z' w) → P z → P z'

section
variable {w s s' s'' : ℕ}

theorem Early.mono {i : D.Wire} (h : Early s i) (le : s ≤ s') : Early s' i := by
  cases i
  exacts [trivial, Nat.lt_of_lt_of_le h le]

theorem Below.mono {P} (h : Below (D := D) s P) (le : s ≤ s') : Below s' P :=
  fun z z' same => h z z' fun i low => same i (low.mono le)

variable (s s') in
open Classical in
/-- The slots from `s` to `s' - 1` as in `c`, all else as in `z`. -/
@[expose] noncomputable def splice (c z : D.Place w) : D.Place w :=
  (fun k => if s ≤ k ∧ k < s' then c.1 k else z.1 k, fun i => if ¬Early s i ∧ Early s' i then c.2 i else z.2 i)

variable (s s') in
/-- These slots are blank. -/
@[expose] def Blank (z : D.Place w) : Prop := splice s s' (0, fun _ => false) z = z

theorem splice_low (c z : D.Place w) {i} (low : Early s i) : (splice s s' c z).2 i = z.2 i := by simp [splice, low]

theorem splice_twice (c c' z : D.Place w) : splice s s' c (splice s s' c' z) = splice s s' c z :=
  Prod.ext (funext fun k => by simp only [splice]; grind) (funext fun i => by simp only [splice]; grind)

theorem splice_trans (le : s ≤ s') (le' : s' ≤ s'') (c c' z : D.Place w) :
    splice s s'' (splice s s' c c') z = splice s' s'' c' (splice s s' c z) :=
  Prod.ext (funext fun k => by simp only [splice]; grind)
    (funext fun i => by cases i <;> simp only [splice, Early] <;> grind)

/-- Later slots that are taken from `z` change nothing. -/
private theorem splice_back (le : s ≤ s') (le' : s' ≤ s'') (c z : D.Place w) :
    splice s' s'' z (splice s s' c z) = splice s s' c z := by
  rw [← splice_trans le le']
  exact Prod.ext (funext fun k => by simp only [splice]; grind)
    (funext fun i => by cases i <;> simp only [splice, Early] <;> grind)

theorem Blank.left {z : D.Place w} (h : Blank s s'' z) (le' : s' ≤ s'') : Blank s s' z :=
  Prod.ext (funext fun k => by have := congrFun (congrArg (·.1) h) k; simp only [splice] at *; grind)
    (funext fun i => by have := congrFun (congrArg (·.2) h) i; cases i <;> simp only [splice, Early] at * <;> grind)

theorem Blank.right {z : D.Place w} (h : Blank s s'' z) (le : s ≤ s') (c) : Blank s' s'' (splice s s' c z) :=
  Prod.ext (funext fun k => by have := congrFun (congrArg (·.1) h) k; simp only [splice] at *; grind)
    (funext fun i => by have := congrFun (congrArg (·.2) h) i; cases i <;> simp only [splice, Early] at * <;> grind)

end

/-- The places at the end are apart. -/
theorem apart_splice {w s s' : ℕ} {X : Type} {T : X → Type} {last : ∀ x, T x → Option (D.Place w)} {z : X → D.Place w}
    (inj : z.Injective) (blank : ∀ x, Blank s s' (z x))
    (apart : ∀ x, Apart fun t => (last x t).map (splice s s' · (z x))) :
    Apart fun t : Σ x, T x => (last _ t.2).map (splice s s' · (z t.1)) := by
  rintro ⟨x, t⟩ ⟨x', t'⟩ y hy hy'
  obtain ⟨c, -, rfl⟩ := Option.map_eq_some_iff.1 (id hy)
  obtain ⟨c', -, same⟩ := Option.map_eq_some_iff.1 (id hy')
  have start := congrArg (splice s s' (0, fun _ => false)) same
  rw [splice_twice, splice_twice, blank x, blank x'] at start
  obtain rfl := inj start
  rw [apart _ t t' _ hy hy']

/-! ## Short circuits on a slot -/

/-- The rows of the slot `k` hold the strings `l false` and `l true`, continued by zeros. -/
@[expose] def fill (k : Fin D.r) (l : Bool → List Bool) (z : D.Wire → Bool) : D.Wire → Bool
  | .inl i => z (.inl i)
  | .inr p => if p.1.1 = k then (l p.1.2).getD p.2 false else z (.inr p)

section
variable {k : Fin D.r} {l l' : Bool → List Bool} {z : D.Wire → Bool} {f : Bool} {m : ℕ}

theorem fill_row : fill k l z ∘ row (k, f) = padTo _ (l f) := funext fun _ => ite_eq_left rfl

/-- The first `m` wires of a row get other bits. -/
theorem extend_fill (le : m ≤ D.n) {u : Fin m → Bool} (new : ∀ p, u p = (l' f).getD p false)
    (rest : ∀ p, m ≤ p → (l f).getD p false = (l' f).getD p false) (other : l (!f) = l' (!f)) :
    Function.extend (row (k, f) ∘ Fin.castLE le) u (fill k l z) = fill k l' z := by
  refine ((row_injective _).comp (Fin.castLE_injective le)).extend_eq (fun p => (ite_eq_left rfl).trans (new p).symm) ?_
  rintro (i | ⟨⟨k', f'⟩, p⟩) off
  · rfl
  refine ite_congr rfl (fun (same : k' = k) => ?_) fun _ => rfl
  obtain rfl | rfl := f'.eq_or_eq_not f
  · exact (rest p (not_lt.1 fun lt => off ⟨p, lt⟩ (same ▸ rfl))).symm
  · exact congrArg (·.getD p false) other.symm

theorem map_fill {cs : List D.Wire} (low : ∀ i ∈ cs, Early k i) : cs.map (fill k l z) = cs.map z :=
  List.map_congr_left fun i hi => by
    cases i
    exacts [rfl, ite_eq_right fun same => (low _ hi).ne (congrArg Fin.val same)]

section
variable {w s s' : ℕ} (le : s ≤ k) (lt : k < s') {X : Type} {T : X → Type} {h : ∀ x, T x → BitVec w}
  {l : ∀ x, T x → Bool → List Bool}
include le lt

theorem splice_fill {z : D.Place w} (blank : Blank s s' z) (h) (l) :
    splice s s' (update 0 k h, fill k l fun _ => false) z = (update z.1 k h, fill k l z.2) := by
  refine Prod.ext (funext fun k' => ?_) (funext fun i => ?_)
  · have := congrFun (congrArg (·.1) blank) k'
    simp only [splice, update_apply] at *
    grind
  · have := congrFun (congrArg (·.2) blank) i
    cases i <;> simp only [splice, fill, Early] at * <;> grind

theorem Blank.fill {z : D.Place w} (blank : Blank s s' z) : (update z.1 k 0, fill k (fun _ => []) z.2) = z :=
  (splice_fill le lt blank ..).symm.trans ((congr_arg₂ (splice s s' ⟨·, ·⟩ z) (update_eq_self k 0)
    (funext fun i => by cases i <;> simp [Rows.fill])).trans blank)

theorem splice_row (c z : D.Place w) (f) : (splice s s' c z).2 ∘ row (k, f) = c.2 ∘ row (k, f) :=
  funext fun _ => ite_eq_left ⟨le.not_gt, lt⟩

variable (once : ∀ x t t', h x t = h x t' → (∀ f, padTo D.n (l x t f) = padTo D.n (l x t' f)) → t = t')
include once

theorem apart_last (x) (z : D.Place w) : Apart fun t => Option.map (fun c : D.Place w => splice s s' c z)
    (some (update 0 k (h x t), fill k (l x t) fun _ => false)) := fun t t' _ ht ht' => by
  have same := Option.some.inj (ht.trans ht'.symm)
  refine once x t t' (by simpa [splice, le, lt] using congrFun (congrArg (·.1) same) k) fun f => ?_
  simpa only [splice_row le lt, fill_row] using congrArg (·.2 ∘ row (k, f)) same

theorem apart_fill {z : X → D.Place w} (inj : z.Injective) (blank : ∀ x, Blank s s' (z x)) :
    Apart fun t : Σ x, T x => some (update (z t.1).1 k (h _ t.2), fill k (l _ t.2) (z t.1).2) := by
  simpa only [Option.map_some, splice_fill le lt (blank _)] using
    apart_splice inj blank fun x => apart_last le lt once x _

end

end

/-- The circuit on the second row of the slot `k`; its input is computed from the wires `cs`. -/
@[expose] def onSlot (S : Short) (le : S.n ≤ D.n) (k : Fin D.r) (cs : List D.Wire) : Circ D.Wire :=
  let e := row (k, true) ∘ Fin.castLE le
  [.xor S.code S.fuel cs (.ofFn e)] ++ (S.gates.on e ++ [.xor S.code S.fuel cs (.ofFn e)])

/-- A string that is computed from one row of the slot `k` is added to the row `f`. -/
@[expose] def addRow (c : BinaryTree × ℕ) (k : Fin D.r) (f : Bool) : Gate D.Wire :=
  .xor c.1 c.2 (.ofFn (row (k, !f))) (.ofFn (row (k, f)))

theorem wf_addRow {c k f} : (addRow (D := D) c k f).WF :=
  ⟨List.nodup_ofFn.2 (row_injective _), by cases f <;> simp [List.disjoint_left]⟩

theorem run_addRow {c k f} {l l' : Bool → List Bool} {z y} (h : answer c.1 c.2 (.ofFn (padTo D.n (l (!f)))) = y)
    (new : ∀ p, ((l f).getD p false ^^ y.getD p false) = (l' f).getD p false) (other : l (!f) = l' (!f)) :
    (Gate.ops D.Wire).run [addRow c k f] (Amp.ket (fill k l z)) = Amp.ket (fill k l' z) := by
  refine (Gate.act_adding wf_addRow (y := y) (by rwa [List.map_ofFn, fill_row])).trans (congrArg _ ?_)
  refine (row_injective _).extend_eq (fun p => (ite_eq_left rfl).trans ((new p).symm.trans ?_)) ?_
  · exact congrArg (· ^^ _) (ite_eq_left rfl).symm
  rintro (i | ⟨⟨k', f'⟩, p⟩) off
  · rfl
  refine ite_congr rfl (fun (same : k' = k) => ?_) fun _ => rfl
  obtain rfl | rfl := f'.eq_or_eq_not f
  exacts [(off p (same ▸ rfl)).elim, congrArg (·.getD p false) other.symm]

section
variable {S : Short} {le : S.n ≤ D.n} {k : Fin D.r} {cs : List D.Wire} (low : ∀ i ∈ cs, Early k i)
include low

private theorem wf_input : (Gate.xor S.code S.fuel cs (.ofFn (row (k, true) ∘ Fin.castLE le))).WF :=
  ⟨List.nodup_ofFn.2 ((row_injective _).comp (Fin.castLE_injective le)), fun i hi mem => by
    obtain ⟨p, rfl⟩ := List.mem_ofFn.1 mem
    exact lt_irrefl _ (low _ hi)⟩

theorem wf_onSlot (wf : S.gates.WF) : (onSlot S le k cs).WF := by
  simp [onSlot, wf_input low, wf.on ((row_injective _).comp (Fin.castLE_injective le))]

omit low in
theorem targets_onSlot : ∀ γ ∈ onSlot S le k cs, ∀ i ∈ γ.targets, ∃ p, row (k, true) p = i := by
  have input : ∀ i ∈ List.ofFn (row (k, true) ∘ Fin.castLE le), ∃ p, row (k, true) p = i := by simp
  simp only [onSlot, List.forall_mem_append, List.forall_mem_singleton, Circ.on, List.forall_mem_map]
  refine ⟨input, fun γ _ => ?_, input⟩
  cases γ <;> simp +contextual [Gate.map, Gate.targets]

theorem compiles_onSlot {J X Θ : Type} {A B : J → Type} {mine bits} {E : ∀ j, Staged (A j) (B j)} {c₀ c}
    (h : S.Does mine bits E c₀ c) {ψ : X → J} {θ : X → Θ} {z : X → D.Wire → Bool} (hψ : ∀ x, mine (ψ x))
    (read : ∀ x, cs.map (z x) = bits (ψ x)) (inj : Injective fun x => (θ x, fill k (fun _ => []) (z x))) :
    Compiles ((Gate.ops D.Wire).hardware Θ False) (onSlot S le k cs) (fun x => E (ψ x))
      (fun a => some (θ a.1, fill k (cond · (c₀ _ a.2).prefixCode []) (z a.1)))
      fun b => some (θ b.1, fill k (cond · (c _ b.2).prefixCode []) (z b.1)) := by
  classical
  obtain ⟨mask, masks, run⟩ := h.runs
  let e := row (k, true) ∘ Fin.castLE le
  have he : e.Injective := (row_injective _).comp (Fin.castLE_injective le)
  have placed := (run X X ψ id hψ injective_id).on he (out := fun x => fill k (fun _ => []) (z x)) (tag := θ)
    (fun x x' same tags => inj (Prod.ext tags (funext fun i => ?rest)))
    (.of fun _ _ _ step => Sum.LiftRel.inr ⟨rfl, step⟩)
  case rest =>
    by_cases mem : i ∈ Set.range e
    · obtain ⟨p, rfl⟩ := mem
      exact (ite_eq_left rfl).trans (ite_eq_left rfl).symm
    · exact same i mem
  have coded x {v : BinaryTree} (short : 2 * v.size ≤ S.n + 1) :
      Function.extend e (v.prefixCode.getD · false) (fill k (fun _ => []) (z x)) =
        fill k (cond · v.prefixCode []) (z x) :=
    extend_fill le (fun _ => rfl)
      (fun p far => (List.getD_eq_default v.prefixCode _ (by have := v.length_prefixCode; omega)).symm)
      rfl
  have adds x (u : Fin S.n → Bool) : (Gate.ops _).run [.xor S.code S.fuel cs (.ofFn e)]
      (Amp.ket (Function.extend e u (fill k (fun _ => []) (z x)))) =
        Amp.ket (Function.extend e (fun p => mask (ψ x) p ^^ u p) (fill k (fun _ => []) (z x))) := by
    have outside : cs.map (Function.extend e u (fill k (fun _ => []) (z x))) = bits (ψ x) :=
      (List.map_congr_left fun i hi => extend_apply' _ _ _ fun ⟨p, same⟩ => lt_irrefl _ (same ▸ low i hi :)).trans
        ((map_fill low).trans (read x))
    rw [Gate.act_adding (wf_input low) (outside ▸ masks _ (hψ x)), he.extend_twice]
    exact congrArg (Amp.ket <| Function.extend e · _) (funext fun p => by
      simpa [Bool.xor_comm] using! he.extend_apply u _ p)
  have twice x (u : Fin S.n → Bool) : (fun p => mask (ψ x) p ^^ (mask (ψ x) p ^^ u p)) = u := by simp
  have apart {T : X → Type} {v : ∀ x, T x → BinaryTree} (once : ∀ x, (v x).Injective)
      (short : ∀ x t, 2 * (v x t).size ≤ S.n + 1) (m : X → Fin S.n → Bool) : Apart fun t : Σ x, T x => some (θ t.1,
        Function.extend e (fun p => m t.1 p ^^ (v _ t.2).prefixCode.getD p false) (fill k (fun _ => []) (z t.1))) := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ _ ⟨⟩ same
    obtain ⟨tags, wires⟩ := Prod.mk.inj (Option.some.inj same)
    have rest := congrArg (Function.extend e fun _ => false) wires
    have blank x : Function.extend e (fun _ => false) (fill k (fun _ => []) (z x)) = fill k (fun _ => []) (z x) :=
      extend_fill le (fun _ => rfl) (fun _ _ => rfl) rfl
    rw [he.extend_twice, he.extend_twice, blank, blank] at rest
    obtain rfl := inj (Prod.ext tags rest)
    have bits : (fun p : Fin S.n => (v _ t').prefixCode.getD p false) = fun p : Fin S.n =>
        (v _ t).prefixCode.getD p false :=
      funext fun p => by simpa using congrFun (extend_injective he _ wires) p
    rw [once _ ((parse_ofFn (short _ t)).symm.trans (bits ▸ parse_ofFn (short _ t')))]
  refine .before ⟨.move (apart (fun _ => (h.apart _).1) (fun x _ => h.src _ _ (hψ x)) (mask ∘ ψ)) ?_, nofun⟩
    (.after (placed.places (fun _ => rfl) fun _ => rfl) ⟨.move ?_ ?_, nofun⟩)
  · rintro x a _ ⟨⟩
    exact ⟨_, rfl, (congrArg (Acts.run _ _ <| Amp.ket ·) (coded x (h.src _ a (hψ x))).symm).trans (adds ..)⟩
  · simpa only [Bool.false_xor, fun x b => coded x (h.tgt _ b (hψ x))] using
      apart (fun _ => (h.apart _).2) (fun x _ => h.tgt _ _ (hψ x)) fun _ _ => false
  · rintro x b _ ⟨⟩
    exact ⟨_, rfl, (adds x _).trans (by rw [twice, coded x (h.tgt _ b (hψ x))])⟩

end

end Rows

/-- The qubits of a template: the wires of the rows, then `A` ancillas. -/
structure SlotLayout extends Rows where
  A : ℕ

namespace SlotLayout

open Rows

/-- The number of qubits, without the one that the words for gates borrow. -/
abbrev u (D : SlotLayout) : ℕ := D.h + D.r * 2 * D.n + D.A

variable {D : SlotLayout}

/-- The number of a wire. -/
@[expose] def number : D.Wire → ℕ
  | .inl i => i
  | .inr p => D.h + ((p.1.1 * 2 + p.1.2.toNat) * D.n + p.2)

theorem number_lt (w : D.Wire) : number w < D.h + D.r * 2 * D.n := by
  obtain i | ⟨⟨k, f⟩, p⟩ := w
  · exact i.2.trans_le (Nat.le_add_right ..)
  · have rows : k * 2 + f.toNat + 1 ≤ D.r * 2 := by
      have := k.2
      have := f.toNat_le
      omega
    have := Nat.mul_le_mul_right D.n rows
    have := p.2
    simp only [number, add_mul, one_mul] at *
    omega

@[expose, inherit_doc number] def spot (w : D.Wire) : Fin D.u :=
  ⟨number w, (by exact number_lt w : _ < _).trans_le (Nat.le_add_right ..)⟩

theorem spot_injective : Injective (spot (D := D)) := by
  have rows {p q : (Fin D.r × Bool) × Fin D.n} (same : number (.inr p) = number (.inr q)) : p = q := by
    have split (p : (Fin D.r × Bool) × Fin D.n) : (number (.inr p) - D.h) / D.n = p.1.1 * 2 + p.1.2.toNat ∧
        (number (.inr p) - D.h) % D.n = p.2 := by
      simp [number, Nat.add_comm (_ * D.n), Nat.add_mul_div_right _ _ p.2.pos, Nat.div_eq_of_lt p.2.2,
        Nat.mod_eq_of_lt p.2.2]
    have first := (split p).1.symm.trans (same ▸ (split q).1)
    obtain ⟨⟨k, f⟩, p⟩ := p
    obtain ⟨⟨k', f'⟩, q⟩ := q
    refine Prod.ext ?_ (Fin.ext ((split _).2.symm.trans (same ▸ (split _).2)))
    cases f <;> cases f' <;> simp only [Bool.toNat_true, Bool.toNat_false, Prod.mk.injEq, Fin.ext_iff] at first ⊢ <;>
      grind
  rintro (i | p) (j | q) same <;> replace same := congrArg Fin.val same
  · exact congrArg _ (Fin.ext same)
  · exact (i.2.not_ge (same ▸ Nat.le_add_right ..)).elim
  · exact (j.2.not_ge (same ▸ Nat.le_add_right ..)).elim
  · exact congrArg _ (rows same)

variable (D) in
/-- The ancillas. -/
@[expose] def ancillas : List (Fin D.u) := (List.finRange D.A).map (.natAdd _)

/-- The qubit of a wire. -/
@[expose] def qubit : D.Wire → Fin (D.u + 1) := Fin.castLE D.u.lt_succ_self.le ∘ spot

theorem qubit_injective : Injective (qubit (D := D)) := (Fin.castLE_injective _).comp spot_injective

/-- The basis state of the qubits and the registers. -/
@[expose] noncomputable def place {w : ℕ} (y : D.Place w) : BitVec (D.u + 1) × (Fin D.r → BitVec w) :=
  (wordAt qubit y.2, y.1)

theorem place_injective {w : ℕ} : Injective (place (D := D) (w := w)) := fun _ _ same =>
  Prod.ext (congrArg (·.2) same) (wordAt_injective qubit_injective (congrArg (·.1) same))

theorem getElem_place {w : ℕ} (y : D.Place w) (i : D.Wire) : (place y).1[qubit i] = y.2 i :=
  (getElem_wordAt ..).trans (qubit_injective.extend_apply ..)

theorem getElem_place_of_notMem {w : ℕ} (y : D.Place w) {q : Fin (D.u + 1)} (off : q ∉ Set.range qubit) :
    (place y).1[q] = false :=
  (getElem_wordAt ..).trans (extend_apply' _ _ _ off)

/-! ## Gates, calls and measurements -/

variable {𝒢 : GateSet} (W : 𝒢.Wording)

/-- The steps for the gates of a short circuit. -/
@[expose] noncomputable def gates (C : Circ D.Wire) : List (Template.Step (D.u + 1) D.r 𝒢.Gate) :=
  (C.flatMap (W.write D.u.lt_succ_self spot D.ancillas)).map .gate

variable {W} {G : Type} [Gates G] [Gates.Matrices G] {a o : ℕ} {𝒰 : Several a o G} {which : Fin D.r → ℕ} {X : Type}

theorem run_gates {C : Circ D.Wire} (wf : C.WF) (room : ∀ γ ∈ C, Circ.anc [γ] ≤ D.A) (θ : Fin D.r → BitVec 𝒰.w) (ψ) :
    (gates W C).foldl (fun χ s => s.matrix (𝒰.circuit (s.register.elim 0 which)) *ᵥ χ)
      (Acts.push (fun y => place (θ, y)) ψ) = Acts.push (fun y => place (θ, y)) (C.act ψ) := funext fun p => by
  have fresh i : spot i ∉ D.ancillas := fun mem => by
    obtain ⟨k, -, same⟩ := List.mem_map.1 mem
    exact (number_lt i).not_ge ((Nat.le_add_right ..).trans_eq (congrArg Fin.val same))
  have inj : Injective fun y => place (θ, y) := place_injective.comp (Prod.mk_right_injective θ)
  have part (χ : Amp D.Wire) : (fun v => Acts.push (fun y => place (θ, y)) χ (v, p.2)) =
      if p.2 = θ then funMatrix (wordAt qubit) *ᵥ χ else 0 := funext fun v => by
    split_ifs with here
    · rw [here, ← Acts.push_eq_mulVec (wordAt_injective qubit_injective)]
      by_cases used : ∃ y, wordAt qubit y = v
      · obtain ⟨y, rfl⟩ := used
        exact (inj.extend_apply ..).trans ((wordAt_injective qubit_injective).extend_apply ..).symm
      · exact (extend_apply' _ _ _ fun ⟨y, same⟩ => used ⟨y, congrArg (·.1) same⟩).trans
          (extend_apply' χ (fun _ => 0) _ used).symm
    · exact extend_apply' _ _ _ fun ⟨_, same⟩ => here (congrArg (·.2) same).symm
  rw [gates, List.foldl_map]
  refine (congrFun (List.foldl_map ..).symm p).trans
    ((GateSet.Dictionary.foldl_gates (C := 𝒰.circuit 0) _ _ p).trans ?_)
  refine (congrArg (fun χ => (_ *ᵥ χ) p.1) (part ψ)).trans (.trans ?_ (congrFun (part _) p.1).symm)
  split_ifs
  · exact congrFun (circuitOp_flatMap (fun γ mem => GateSet.Wording.circuitOp_write (wf γ mem) spot_injective
      ((List.nodup_finRange _).map (Fin.natAdd_injective ..)) fresh ((room γ mem).trans_eq (by simp))) ψ) _
  · simp

theorem compiles_gates {A B : X → Type} {E : ∀ x, Staged (A x) (B x)} {C : Circ D.Wire}
    {lay lay'} (h : Compiles ((Gate.ops D.Wire).hardware (Fin D.r → BitVec 𝒰.w) False) C E lay lay') (wf : C.WF)
    (room : ∀ γ ∈ C, Circ.anc [γ] ≤ D.A) : Compiles (Template.hardwareOf 𝒢.Gate _ 𝒰 which) (gates W C) E
      (fun a => (lay a).map place) fun b => (lay' b).map place := by
  let O : Acts (Template.Step (D.u + 1) D.r 𝒢.Gate) (BitVec (D.u + 1) × (Fin D.r → BitVec 𝒰.w)) (Fin (D.u + 1)) :=
    .numbered (fun s => (s.matrix (𝒰.circuit (s.register.elim 0 which))).mulVecLin) (·.1)
  have keeps : Lined.Keeps (qubit (D := D)) := .of <| by
    rintro d _ _ (step | @⟨⟨ρ, p⟩, ⟨ρ', q⟩, ⟨rfl : ρ' = ρ, step : q.1 = p + d⟩⟩)
    · exact step
    · change D.h + (_ + q.1) = D.h + (_ + p.1) + d
      simp only [step, add_assoc]
  have sim : (Gate.ops D.Wire).Hom O False (· ∈ C) (fun γ => gates W [γ]) (fun θ y => place (θ, y)) qubit := .lax
    ⟨fun _ _ _ _ same => by cases place_injective same; exact ⟨rfl, rfl⟩, qubit_injective,
      fun θ y => getElem_place (θ, y), fun _ straight => Lined.Straight.map straight keeps, fun _ j off _ _ _ =>
        (getElem_place_of_notMem _ off).trans (getElem_place_of_notMem _ off).symm, fun _ _ _ _ => trivial⟩
    (fun γ mem θ ψ => (Acts.run_eq_foldl ..).trans
      (run_gates (List.forall_mem_singleton.2 (wf γ mem)) (List.forall_mem_singleton.2 (room γ mem)) θ ψ)) nofun
  have spelt := Acts.compiles_inOrder (h.hom sim (fun _ => id) id (fun _ => ()) fun _ _ same _ =>
      congrArg Prod.fst (place_injective (congrFun same fun _ => false)))
  simpa only [gates, Option.map_map, List.flatMap_singleton, ← List.map_flatMap] using! spelt

variable (𝒰 which) in
/-- Steps and measurements. -/
noncomputable abbrev hardware (𝒢 : GateSet) :=
  (Template.hardwareOf 𝒢.Gate (D.u + 1) 𝒰 which).measuring (·.1)

/-- The operations on the qubits and the registers. -/
abbrev Op (D : SlotLayout) (𝒢 : GateSet) : Type := Template.Step (D.u + 1) D.r 𝒢.Gate ⊕ Fin (D.u + 1)

open Classical in
/-- The basis states get other names. -/
theorem compiles_map {A B : X → Type} {f : ∀ x, A x → B x} {lay : Layout (D.Place 𝒰.w) A} {lay'} (apart : Apart lay')
    (same : ∀ x a, ∀ y ∈ lay ⟨x, a⟩, lay' ⟨x, f x a⟩ = some y) :
    Compiles (Template.hardwareOf 𝒢.Gate _ 𝒰 which) [] (fun x => map (f x)) (fun a => (lay a).map place)
      fun b => (lay' b).map place := by
  refine .step (Hardware.applies_inOrder (f := f) (fun _ _ _ _ => rfl) (apart.map place_injective) fun x a _ hy => ?_)
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact ⟨_, congrArg _ (same x a y hy'), rfl⟩

/-- A copy of the circuit for the register `k`, on the wires `e i` and `e' i`; the rest holds `z x`. -/
theorem compiles_call {k : Fin D.r} {e : Fin a → D.Wire} {e' : Fin o → D.Wire} (inj : e'.Injective)
    (other : ∀ i, e i ∉ Set.range e') {z : X → D.Place 𝒰.w} {lay}
    (lies : ∀ x (p : (Fin o → Bool) × BitVec 𝒰.w),
      lay ⟨x, p⟩ = some (update (z x).1 k p.2, Function.extend e' p.1 (z x).2))
    (apart : Apart lay) :
    Compiles (Template.hardwareOf 𝒢.Gate _ 𝒰 which) [.call false (.ofFn (qubit ∘ e)) (.ofFn (qubit ∘ e')) k]
      (fun x => step (A := _ × BitVec 𝒰.w) (B := _ × BitVec 𝒰.w)
        ((𝒰.circuit (which k)).socket.circuit ((z x).2 ∘ e)).mat)
      (fun a => (lay a).map place) fun b => (lay b).map place := by
  classical
  let put x (p : (Fin o → Bool) × BitVec 𝒰.w) := place (update (z x).1 k p.2, Function.extend e' p.1 (z x).2)
  have ins x p : (List.ofFn (qubit ∘ e)).map ((put x p).1[·]) = .ofFn ((z x).2 ∘ e) :=
    List.map_ofFn.trans (congrArg _ (funext fun i => (getElem_place ..).trans (extend_apply' _ _ _ (other i))))
  have outs x p : (List.ofFn (qubit ∘ e')).map ((put x p).1[·]) = .ofFn p.1 :=
    List.map_ofFn.trans (congrArg _ (funext fun i => (getElem_place ..).trans (inj.extend_apply ..)))
  have agree x p (v : BitVec (D.u + 1) × (Fin D.r → BitVec 𝒰.w)) :
      ((∀ q ∉ List.ofFn (qubit ∘ e'), v.1[q] = (put x p).1[q]) ∧ ∀ k' ≠ k, v.2 k' = (put x p).2 k') ↔
        ∃ p', put x p' = v := by
    have off p p' q (hq : q ∉ List.ofFn (qubit ∘ e')) : (put x p').1[q] = (put x p).1[q] := by
      by_cases wire : q ∈ Set.range qubit
      · obtain ⟨w, rfl⟩ := wire
        have far : ¬∃ i, e' i = w := fun ⟨i, same⟩ => hq (List.mem_ofFn.2 ⟨i, congrArg qubit same⟩)
        simp only [put, getElem_place, extend_apply' _ _ _ far]
      · simp only [put, getElem_place_of_notMem _ wire]
    refine ⟨fun ⟨bits, regs⟩ => ⟨(fun i => v.1[qubit (e' i)], v.2 k), Prod.ext (BitVec.eq_of_getElem_eq fun q hq => ?_)
      (funext fun k' => ?_)⟩, ?_⟩
    · by_cases mem : ⟨q, hq⟩ ∈ List.ofFn (qubit ∘ e')
      · obtain ⟨i, same⟩ := List.mem_ofFn.1 mem
        obtain rfl : (qubit (e' i) : ℕ) = q := congrArg Fin.val same
        exact (getElem_place ..).trans (inj.extend_apply ..)
      · exact (off p _ _ mem).trans (bits _ mem).symm
    · obtain rfl | ne := eq_or_ne k' k
      · exact update_self ..
      · exact (update_of_ne ne ..).trans ((regs k' ne).trans (update_of_ne ne ..)).symm
    · rintro ⟨p', rfl⟩
      exact ⟨off p p', fun k' ne => (update_of_ne ne ..).trans (update_of_ne ne ..).symm⟩
  refine .step ⟨apart.map place_injective, fun x p _ hy => ⟨.univ, put x, by simp, fun q _ => by simp [lies, put], ?_⟩⟩
  obtain rfl : put x p = _ := by simpa [lies] using hy
  have once : Set.InjOn (put x) ↑(Finset.univ : Finset ((Fin o → Bool) × BitVec 𝒰.w)) := fun p _ q _ same =>
    eq_of_heq (Sigma.mk.inj
      (apart ⟨x, p⟩ ⟨x, q⟩ _ (lies ..) ((lies ..).trans (congrArg some (place_injective same).symm)))).2
  funext v
  simp only [← Amp.ket_eq]
  by_cases near : ∃ p', put x p' = v
  · obtain ⟨p', rfl⟩ := near
    rw [Amp.sum_ket_apply once (Finset.mem_univ _), Amp.ket_eq]
    refine (congrFun (mulVec_single_one ..) _).trans ((ite_eq_left ((agree x p _).2 ⟨_, rfl⟩)).trans ?_)
    exact congrArg₂ _ (congr (congrArg₂ _ (ins ..) (outs ..)) (update_self ..))
      (congr (congrArg₂ _ (ins ..) (outs ..)) (update_self ..))
  · rw [Amp.ket_eq]
    refine (congrFun (mulVec_single_one ..) _).trans ((ite_eq_right (mt (agree x p _).1 near)).trans ?_)
    rw [Finset.sum_apply]
    refine (Finset.sum_eq_zero fun p' _ => ?_).symm
    rw [Pi.smul_apply, Amp.ket_apply, ite_eq_right (not_exists.1 near p' ∘ Eq.symm), smul_zero]

/-- The row `ρ` spells `v`, continued by zeros; it is seen and measured. -/
theorem compiles_measured {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay : Layout (D.Place 𝒰.w) A} (apart : Apart lay)
    (ρ : Fin D.r × Bool) (short : ∀ x a, (v x a).prefixCode.length ≤ D.n)
    (spelt : ∀ a, ∀ y ∈ lay a, y.2 ∘ row ρ = padTo _ (v a.1 a.2).prefixCode) :
    Compiles (hardware 𝒰 which 𝒢) [] (fun x => holds (v x)) (fun a => (lay a).map place) (fun a => (lay a).map place) ∧
    Compiles (hardware 𝒰 which 𝒢) ((List.ofFn (qubit ∘ row ρ)).map .inr) (fun x => measured (v x))
      (fun a => (lay a).map place) fun a => (lay a).map place := by
  classical
  have read a y (hy : y ∈ lay a) i :
      ((List.ofFn (qubit ∘ row ρ)).map ((place y).1[·])).getD i false = (v a.1 a.2).prefixCode.getD i false := by
    have bits : ((place y).1[·]) ∘ qubit ∘ row ρ = _ := (funext fun p => getElem_place y (row ρ p)).trans (spelt a y hy)
    rw [List.map_ofFn, bits]
    obtain low | high := lt_or_ge i D.n
    · simp [padTo, low]
    · rw [List.getD_eq_default _ _ (by simpa), List.getD_eq_default _ _ ((short ..).trans high)]
  refine ⟨.holds ⟨rfl, rfl, D.h + (ρ.1 * 2 + ρ.2.toNat) * D.n, 1, D.n, none, one_pos, fun _ _ => trivial,
    fun a _ hs i lt => ?_⟩, .measured ⟨?_, _, rfl, fun a _ hy i => ?_⟩⟩
  · obtain ⟨_, hs', rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs'
    have low := lt.trans_le (short ..)
    have bit := (BitVec.getLsbD_eq_getElem (qubit (row ρ ⟨i, low⟩)).2).trans (getElem_place y _)
    simp only [low, decide_true, Bool.true_and, one_mul, add_assoc]
    exact bit.trans (congrFun (spelt a y hy) _)
  · exact Hardware.applies_inOrder (T := none) (bits := (·.1)) (l := []) (U := fun _ => 1) (f := fun _ => id)
      (lay := fun a => (lay a).map place)
      (fun _ _ _ _ => by simp [one_apply])
      (apart.map place_injective) fun _ _ y hy => ⟨y, hy, rfl⟩
  · obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    exact read a y hy' i

/-! ## Trials on intervals of slots -/

/-- The operation is a gate, a call on a register with `used` or a measurement; it changes or measures only ancillas and
qubits of the slots from `s` to `s' - 1`. -/
@[expose] def Op.Within (a o : ℕ) (used : ℕ → Prop) (s s' : ℕ) : D.Op 𝒢 → Prop
  | .inl g => (∀ q ∈ g.targets, ∀ i, qubit i = q → ¬Early s i ∧ Early s' i) ∧ match g with
    | .gate _ => True
    | .call _ ins outs k => (ins.length = a ∧ outs.length = o ∧ (ins ++ outs).Nodup) ∧ used k ∧ s ≤ k ∧ k < s'
    | _ => False
  | .inr q => ∃ i, qubit i = q ∧ ¬Early s i ∧ Early s' i

/-- The later operation changes no qubit that the first one measures and touches another register. -/
@[expose] def Op.NotDisturbedBy (g g' : D.Op 𝒢) : Prop := (∀ q s, g = .inr q → g' = .inl s → q ∉ s.targets) ∧
  ∀ k ∈ g.getLeft?.bind Template.Step.register, k ∉ g'.getLeft?.bind Template.Step.register

theorem Op.Within.mono {used s s' t t'} {g : D.Op 𝒢} (h : g.Within a o used s s') (le : t ≤ s) (le' : s' ≤ t') :
    g.Within a o used t t' := by
  have wider {i : D.Wire} (h : ¬Early s i ∧ Early s' i) : ¬Early t i ∧ Early t' i :=
    ⟨fun low => h.1 (low.mono le), h.2.mono le'⟩
  obtain g | q := g
  · refine ⟨fun q hq i same => wider (h.1 q hq i same), ?_⟩
    obtain ⟨-, kind⟩ := h
    cases g
    case call => exact have ⟨shape, call, low, high⟩ := kind; ⟨shape, call, le.trans low, high.trans_le le'⟩
    all_goals exact kind
  · exact h.imp fun _ => .imp_right wider

theorem Op.Within.notDisturbedBy {used s s' s''} {g g' : D.Op 𝒢} (h : g.Within a o used s s')
    (h' : g'.Within a o used s' s'') :
    g.NotDisturbedBy g' := by
  refine ⟨?_, fun k hk hk' => ?_⟩
  · rintro q _ rfl rfl target
    obtain ⟨i, rfl, -, low⟩ := h
    exact (h'.1 _ target i rfl).1 low
  · obtain (_ | _ | _ | _ | _) | _ := g <;> cases hk
    obtain (_ | _ | _ | _ | _) | _ := g' <;> cases hk'
    obtain ⟨-, -, -, -, before⟩ := h
    obtain ⟨-, -, -, after, -⟩ := h'
    exact before.not_ge after

theorem within_gates {C : Circ D.Wire} (wf : C.WF) {used s s'} (h : ∀ γ ∈ C, ∀ i ∈ γ.targets, ¬Early s i ∧ Early s' i) :
    ∀ g ∈ (gates W C).map Sum.inl, Op.Within a o used s s' g := by
  simp only [gates, List.forall_mem_map, List.forall_mem_flatMap]
  refine fun γ hγ p hp => ⟨?_, trivial⟩
  rintro _ target i rfl
  have inside := number_lt i
  obtain last | ⟨_, spare, same⟩ | ⟨i', -, same, changed⟩ :=
    GateSet.Wording.mem_write (wf γ hγ) spot_injective hp (target.imp fun _ => And.right)
  · exact ((spot i).2.ne last).elim
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 spare
    exact (inside.not_ge ((Nat.le_add_right ..).trans_eq (congrArg Fin.val same))).elim
  · exact qubit_injective same ▸ h γ hγ i' (changed target)

variable (𝒰 which) (used : ℕ → Prop) in
/-- If the wires satisfy `P x` and the slots from `s` to `s' - 1` are blank, then `l` carries out `R x` and changes
these slots only. The clauses: the operations stay within the slots and do not disturb each other; the contents `last`
of the slots at the end determine the basis state; they satisfy `P' x` with the output; each wire of the slots holds a
constant or a bit that is kept; and `l` compiles every family of such starts. -/
@[expose] def Runs (l : List (D.Op 𝒢)) (s s' : ℕ) {Y : Type} (R : X → Trial Y) (P : X → (D.Wire → Bool) → Prop)
    (P' : X → Y → (D.Wire → Bool) → Prop) : Prop :=
  ((∀ g ∈ l, g.Within a o used s s') ∧ l.Pairwise Op.NotDisturbedBy) ∧ ∃ last : ∀ x, (R x).T → Option (D.Place 𝒰.w),
    (∀ x z, Apart fun t => (last x t).map (splice s s' · z)) ∧
    (∀ x t, ∀ c ∈ last x t, ∀ z, P x z.2 → P' x ((R x).out t) (splice s s' c z).2) ∧
    (∀ i, ¬Early s i → Early s' i → ∃ p : _ ⊕ Bool, ∀ x t, ∀ c ∈ last x t, c.2 i = p.elim ((R x).kept t) id) ∧
    ∀ (X' : Type) (ψ : X' → X) (z : X' → D.Place 𝒰.w), z.Injective → (∀ x, P (ψ x) (z x).2 ∧ Blank s s' (z x)) →
      Compiles (hardware 𝒰 which 𝒢) l (fun x => (R (ψ x)).circuit) (fun a => some (place (z a.1)))
        fun t => ((last _ t.2).map (splice s s' · (z t.1))).map place

namespace Runs

variable {used : ℕ → Prop} {l l' : List (D.Op 𝒢)} {s s' s'' : ℕ} {Y Z : Type} {R : X → Trial Y}
  {P : X → (D.Wire → Bool) → Prop}
  {P' : X → Y → (D.Wire → Bool) → Prop}

theorem comp (h : Runs 𝒰 which used l s s' R P P') {X₁ : Type} (φ : X₁ → X) {P₁ P₁'} (pre : ∀ x z, P₁ x z → P (φ x) z)
    (post : ∀ x y z, P' (φ x) y z → P₁' x y z) : Runs 𝒰 which used l s s' (fun x => R (φ x)) P₁ P₁' :=
  have ⟨tidy, last, apart, good, kept, run⟩ := h
  ⟨tidy, fun x => last (φ x), fun _ => apart _, fun _ t c hc z hz => post _ _ _ (good _ t c hc z (pre _ _ hz)),
    fun i hi hi' => (kept i hi hi').imp fun _ h _ => h _,
    fun _ ψ z inj ok => run _ (φ ∘ ψ) z inj fun x => ⟨pre _ _ (ok x).1, (ok x).2⟩⟩

/-- Only members with `Q` matter. -/
theorem of_sub {Q : X → Prop} (h : Runs 𝒰 which used l s s' (fun x : Subtype Q => R x) (P ·) (P' ·))
    (holds : ∀ x z, P x z → Q x) : Runs 𝒰 which used l s s' R P P' := by
  classical
  obtain ⟨tidy, last, apart, good, kept, run⟩ := h
  refine ⟨tidy, fun x t => if h : Q x then last ⟨x, h⟩ t else none, fun x z => ?_, fun x t c hc z hz => ?_,
    fun i hi hi' => (kept i hi hi').imp fun _ held x t c hc => ?_, fun X' ψ z inj ok => ?_⟩
  · by_cases h : Q x <;> simp only [h, dite_true, dite_false]
    exacts [apart ⟨x, h⟩ z, nofun]
  · exact good ⟨x, holds x _ hz⟩ t c (by simpa [holds x _ hz] using hc) z hz
  · obtain ⟨h, hc⟩ := Option.dite_none_right_eq_some.1 hc
    exact held ⟨x, h⟩ t c hc
  · simpa only [fun x => holds _ _ (ok x).1, dite_true] using run X' (fun x => ⟨ψ x, holds _ _ (ok x).1⟩) z inj ok

/-- What lies on earlier slots stays. -/
theorem frame (h : Runs 𝒰 which used l s s' R P P') (below : ∀ x, Below s (P x)) :
    Runs 𝒰 which used l s s' R P fun x y z => P x z ∧ P' x y z :=
  h.imp_right (.imp fun _ ⟨apart, good, kept, run⟩ => ⟨apart, fun x t c hc z hz =>
    ⟨below x _ _ (fun _ low => (splice_low c z low).symm) hz, good x t c hc z hz⟩, kept, run⟩)

theorem map {f : X → Y → Z} {P' : X → Z → _} (h : Runs 𝒰 which used l s s' R P fun x y => P' x (f x y)) :
    Runs 𝒰 which used l s s' (fun x => (R x).map (f x)) P P' := h

theorem keeping [Enc Y] (h : Runs 𝒰 which used l s s' R P P') :
    Runs 𝒰 which used l s s' (fun x => (R x).keeping) P P' :=
  h.imp_right (.imp fun _ ⟨apart, good, kept, run⟩ => ⟨apart, good, fun i hi hi' => have ⟨p, held⟩ := kept i hi hi'
    ⟨p.map (fun p => (true :: p.1, p.2)) id, by cases p <;> exact held⟩, run⟩)

theorem pure (y : X → Y) : Runs (𝒢 := 𝒢) 𝒰 which used [] s s (fun x => .pure (y x)) P fun x v z => v = y x ∧ P x z := by
  have same (c z : D.Place 𝒰.w) : splice s s c z = z :=
    Prod.ext (funext fun k => ite_eq_right (by omega)) (by simp [splice])
  refine ⟨⟨nofun, .nil⟩, fun _ _ => some (0, fun _ => false), fun _ _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ hz => ⟨rfl, (same ..).symm ▸ hz⟩, fun _ hi hi' => (hi hi').elim, fun _ _ z inj _ => ?_⟩
  simp only [same, Option.map_some]
  exact (compiles_map (lay := fun a => some (z a.1)) (lay' := fun a => some (z a.1))
    (fun _ _ _ p q => Sigma.ext (inj (Option.some.inj (p.trans q.symm))) .rfl) fun _ _ _ => id).measuring
    fun _ => trivial

/-- One trial after the other on the next slots; the second runs on the basis states that occur after the first. -/
theorem bind {L : X → Y → Trial Z} {P''} (h : Runs 𝒰 which used l s s' R P P')
    (h' : Runs 𝒰 which used l' s' s'' (fun p : X × Y => L p.1 p.2) (fun p => P' p.1 p.2) P'') (le : s ≤ s')
    (le' : s' ≤ s'') :
    Runs 𝒰 which used (l ++ l') s s'' (fun x => (R x).bind (L x)) P fun x v z => ∃ y, P'' (x, y) v z := by
  obtain ⟨tidy, mid, apart, good, kept, run⟩ := h
  obtain ⟨tidy', last, apart', good', kept', run'⟩ := h'
  have both {x} {t : ((R x).bind (L x)).T} {c}
      (hc : c ∈ (mid x t.1).bind fun c => (last (x, _) t.2).map (splice s s' c)) :
      ∃ c₁ ∈ mid x t.1, ∃ c₂ ∈ last (x, _) t.2, splice s s' c₁ c₂ = c :=
    have ⟨c₁, h₁, rest⟩ := Option.bind_eq_some_iff.1 hc
    ⟨c₁, h₁, Option.map_eq_some_iff.1 rest⟩
  refine ⟨⟨List.forall_mem_append.2
      ⟨fun g hg => (tidy.1 g hg).mono le_rfl le', fun g hg => (tidy'.1 g hg).mono le le_rfl⟩,
    List.pairwise_append.2 ⟨tidy.2, tidy'.2, fun g hg g' hg' => (tidy.1 g hg).notDisturbedBy (tidy'.1 g' hg')⟩⟩,
    fun x t => (mid x t.1).bind fun c => (last (x, _) t.2).map (splice s s' c), fun x z t t' _ ht ht' => ?apart,
    fun x t _ hc z hz => ?post, fun i hi hi' => ?kept, fun X' ψ z inj ok => ?runs⟩
  · obtain ⟨_, hc, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨_, hc', same⟩ := Option.map_eq_some_iff.1 ht'
    obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := both hc
    obtain ⟨c₁', h₁', c₂', h₂', rfl⟩ := both hc'
    obtain ⟨t, u⟩ := t
    obtain ⟨t', u'⟩ := t'
    have early := congrArg (splice s' s'' z) same
    simp only [splice_trans le le', splice_twice] at same early
    rw [splice_back le le', splice_back le le'] at early
    obtain rfl := apart x z t t' _ (congrArg _ h₁) ((congrArg _ h₁').trans (congrArg some early))
    rw [apart' (x, _) _ u u' _ (congrArg _ h₂) ((congrArg _ h₂').trans (congrArg some (early ▸ same)))]
  · obtain ⟨c₁, h₁, c₂, h₂, rfl⟩ := both hc
    exact ⟨_, splice_trans le le' .. ▸ good' (x, _) _ c₂ h₂ _ (good x _ c₁ h₁ z hz)⟩
  · by_cases early : Early s' i
    · obtain ⟨p, held⟩ := kept i hi early
      refine ⟨p.map (fun p => (false :: p.1, p.2)) id, fun x t _ hc => ?_⟩
      obtain ⟨c₁, h₁, c₂, -, rfl⟩ := both hc
      exact (ite_eq_left ⟨hi, early⟩).trans (by cases p <;> exact held x _ c₁ h₁)
    · obtain ⟨p, held⟩ := kept' i early hi'
      refine ⟨p.map (fun p => (true :: p.1, p.2)) id, fun x t _ hc => ?_⟩
      obtain ⟨c₁, -, c₂, h₂, rfl⟩ := both hc
      exact (ite_eq_right (early ·.2)).trans (by cases p <;> exact held (x, _) _ c₂ h₂)
  have blank x := (ok x).2.left le'
  have between := apart_splice inj blank fun x => apart (ψ x) _
  let Occurs := Σ t : Σ x, (R (ψ x)).T, {c // c ∈ mid _ t.2}
  have once : Injective (Sigma.fst : Occurs → _) := by
    rintro ⟨t, c, hc⟩ ⟨_, c', hc'⟩ ⟨⟩
    cases Option.mem_unique hc hc'
    rfl
  have second := run' Occurs (fun y => (ψ y.1.1, (R _).out y.1.2)) (fun y => splice s s' y.2.1 (z y.1.1))
    (fun y y' same => once (between _ _ _ (congrArg _ y.2.2) ((congrArg _ y'.2.2).trans (congrArg some same.symm))))
    fun y => ⟨good _ _ _ y.2.2 _ (ok _).1, (ok _).2.right le _⟩
  have absent (t : Σ x, (R (ψ x)).T) (off : t ∉ Set.range (Sigma.fst : Occurs → _)) : mid _ t.2 = none :=
    Option.eq_none_iff_forall_not_mem.2 fun c hc => off ⟨⟨t, c, hc⟩, rfl⟩
  refine (run X' ψ z inj fun x => ⟨(ok x).1, blank x⟩).seq (.seq (p := []) ((compiles_map
    (lay' := fun t => (mid _ t.2.1).map (splice s s' · (z t.1)))
    (between.comp (f := fun t : Σ x, Σ _ : (R (ψ x)).T, Unit => ⟨t.1, t.2.1⟩) ?_)
    fun _ _ _ => id).measuring fun _ => trivial) (.ctl (.occurring _ once (second.places ?_ ?_) ?_ ?_)))
  · rintro ⟨_, _, _⟩ ⟨_, _, _⟩ ⟨⟩
    rfl
  · exact fun y => by simp only [show mid _ _ = _ from y.1.2.2, Option.map_some]
  · exact fun y => by
      simp only [show mid _ _ = _ from y.1.2.2, Option.bind_some, Option.map_map, comp_def, splice_trans le le']
  · exact fun y off => by simp only [absent _ off, Option.map_none]
  · exact fun y off => by simp only [absent _ off, Option.bind_none, Option.map_none]

/-- The round `j` acts on the slots from `b j` to `b (j + 1) - 1`. -/
theorem iter {S : ℕ → Type} {R : X → Trial (S 0)} {L : X → ∀ j, S j → Trial (S (j + 1))} {b : ℕ → ℕ}
    {I : X → ∀ j, S j → (D.Wire → Bool) → Prop} (mono : Monotone b)
    (first : Runs (𝒢 := 𝒢) 𝒰 which used [] (b 0) (b 0) R P (I · 0)) {n : ℕ} {ops : Fin n → List (D.Op 𝒢)}
    (next : ∀ j : Fin n, Runs 𝒰 which used (ops j) (b j) (b (j + 1)) (fun p : X × S j => L p.1 j p.2)
      (fun p => I p.1 j p.2) fun p => I p.1 (j + 1)) :
    Runs 𝒰 which used ((List.finRange n).flatMap ops) (b 0) (b n) (fun x => (R x).iter (L x) n) P (I · n) := by
  induction n with
  | zero => exact first
  | succ n ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
    exact ((ih fun j => next j.castSucc).bind (L := (L · n)) (next (.last n)) (mono n.zero_le) (mono n.le_succ)).comp id
      (fun _ _ => id) fun _ _ _ ⟨_, h⟩ => h

/-- Independent executions on consecutive intervals of `d` slots. -/
theorem each [Enc Y] {R : X → ℕ → Trial Y} {P' : X → ℕ → Y → (D.Wire → Bool) → Prop} {n d : ℕ}
    {ops : Fin n → List (D.Op 𝒢)}
    (h : ∀ j : Fin n, Runs 𝒰 which used (ops j) (s + j * d) (s + (j + 1) * d) (R · j) P (P' · j))
    (below : ∀ x, Below s (P x)) (below' : ∀ x j y, Below (s + (j + 1) * d) (P' x j y)) :
    Runs 𝒰 which used ((List.finRange n).flatMap ops) s (s + n * d) (fun x => .each n fun j => R x j) P
      fun x y z => P x z ∧ ∀ j : Fin n, P' x j (y j) z := by
  simp only [Trial.each_eq_iter]
  have all := iter (𝒰 := 𝒰) (which := which) (used := used) (b := fun j => s + j * d)
    (S := fun j => Fin j → Y) (ops := ops) (P := P)
    (L := fun x j y => .keeping ((R x j).map (Fin.snoc (α := fun _ => Y) y)))
    (I := fun x j y z => P x z ∧ ∀ i : Fin j, P' x i (y i) z) (fun _ _ le => by dsimp only; gcongr)
    ((pure fun _ => nofun).keeping.comp id (fun _ _ => id) fun _ _ _ h => ⟨h.2, nofun⟩) fun j => ?_
  · simpa only [zero_mul, add_zero] using! all
  refine ((((h j).comp Prod.fst (P₁ := fun (p : X × (Fin j → Y)) z => P p.1 z ∧ ∀ i : Fin j, P' p.1 i (p.2 i) z)
    (fun _ _ => And.left) fun _ _ _ => id).frame fun p z z' same =>
    .imp ((below _).mono (Nat.le_add_right ..) z z' same) fun held i =>
      (below' _ i _).mono (by have := i.2; gcongr; omega) z z' same (held i)).comp id (fun _ _ => id)
    fun p y z held => ?_).map.keeping
  exact ⟨held.1.1, Fin.lastCases (by simpa using held.2) (by simpa using held.1.2)⟩

end Runs

end SlotLayout

end Slotted

end QL
