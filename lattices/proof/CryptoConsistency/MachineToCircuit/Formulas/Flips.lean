/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.MachineToCircuit.Formulas.Formula
public import CryptoConsistency.MachineToCircuit.Gates.Run

/-! # A formula as reversible gates

A formula is laid on consecutive wires that hold zero, one for each leaf and connective; X, CNOT and Toffoli gates
(`Flip`) write the value of each on its wire, that of the formula on the first (`Formula.run_flips`). Several formulas
are laid one above the other (`Formula.run_flatMap_flips`). -/

namespace Crypto.Complexity.Formulas

/-! ## Flips -/

/-- A gate that flips its last wire if the others are set: X, CNOT, Toffoli. -/
public inductive Flip (W : Type) : Type where
  | x (t : W)
  | cnot (a t : W)
  | ccx (a b t : W)

namespace Flip

/-- The same gate, its wires named in another way. -/
@[expose] public def map {W W' : Type} (f : W → W') : Flip W → Flip W'
  | x t => x (f t)
  | cnot a t => cnot (f a) (f t)
  | ccx a b t => ccx (f a) (f b) (f t)

/-- Its kind among the machine's gates, and its wires. -/
@[expose] public def raw {W : Type} : Flip W → Gate × List W
  | x t => (.x, [t])
  | cnot a t => (.cnot, [a, t])
  | ccx a b t => (.ccx, [a, b, t])

/-- The values `V` with `v` added to that of wire `t`. -/
@[expose] public def xorAt (t : ℕ) (v : Bool) (V : ℕ → Bool) : ℕ → Bool := fun i => if i = t then V i ^^ v else V i

/-- Other wires keep their values. -/
public theorem xorAt_of_ne {i t : ℕ} (h : i ≠ t) (v : Bool) (V : ℕ → Bool) : xorAt t v V i = V i := ite_eq_right h

/-- Adding zero changes nothing. -/
public theorem xorAt_false (t : ℕ) (V : ℕ → Bool) : xorAt t false V = V := by funext i; simp [xorAt]

theorem xorAt_xorAt (t : ℕ) (u v : Bool) (V : ℕ → Bool) : xorAt t v (xorAt t u V) = xorAt t (u ^^ v) V := by
  funext i; by_cases h : i = t <;> simp [xorAt, h]

/-- Adding is undone by adding. -/
public theorem xorAt_eq_iff {t i : ℕ} {v : Bool} {U V : ℕ → Bool} : xorAt t v U i = V i ↔ U i = xorAt t v V i := by
  unfold xorAt; split <;> cases v <;> cases U i <;> cases V i <;> simp

/-- What it does to the values of the wires. -/
@[expose] public def run (V : ℕ → Bool) : Flip ℕ → ℕ → Bool
  | x t => xorAt t true V
  | cnot a t => xorAt t (V a) V
  | ccx a b t => xorAt t (V a && V b) V

end Flip

/-! ## What a computation may change -/

/-- The wires from `lo` on hold zero. -/
@[expose] public def ZeroFrom (lo : ℕ) (V : ℕ → Bool) : Prop := ∀ i, lo ≤ i → V i = false

/-- So do those from a higher wire on. -/
public theorem ZeroFrom.mono {lo hi : ℕ} {V : ℕ → Bool} (h : ZeroFrom lo V) (le : lo ≤ hi) : ZeroFrom hi V :=
  fun i hi => h i (Nat.le_trans le hi)

/-- `V'` is `V` below wire `lo` and zero from wire `hi` on. -/
public structure Confined (lo hi : ℕ) (V V' : ℕ → Bool) : Prop where
  below : ∀ i < lo, V' i = V i
  above : ZeroFrom hi V'

namespace Confined

variable {lo lo' hi hi' : ℕ} {V V' V'' : ℕ → Bool}

/-- Nothing is changed. -/
public theorem refl (z : ZeroFrom hi V) : Confined lo hi V V := ⟨fun _ _ => rfl, z⟩

/-- A second change lies no lower than the first. -/
public theorem trans (h : Confined lo hi V V') (h' : Confined lo' hi' V' V'') (le : lo ≤ lo') : Confined lo hi' V V'' :=
  ⟨fun i hi => (h'.below i (Nat.lt_of_lt_of_le hi le)).trans (h.below i hi), h'.above⟩

/-- A zero wire just below takes the value that is added to it. -/
public theorem xorAt (h : Confined (lo + 1) hi V V') (lt : lo < hi) (zero : V lo = false) (v : Bool) :
    Confined lo hi V (Flip.xorAt lo v V') ∧ Flip.xorAt lo v V' lo = v :=
  ⟨⟨fun i hi => (Flip.xorAt_of_ne hi.ne ..).trans (h.below i (by omega)),
    fun i hi => (Flip.xorAt_of_ne (by omega) ..).trans (h.above i hi)⟩, by simp [Flip.xorAt, h.below, zero]⟩

end Confined

/-- So does the first zero wire. -/
public theorem ZeroFrom.xorAt {lo : ℕ} {V : ℕ → Bool} (z : ZeroFrom lo V) (v : Bool) :
    Confined lo (lo + 1) V (Flip.xorAt lo v V) ∧ Flip.xorAt lo v V lo = v :=
  (Confined.refl (z.mono lo.le_succ)).xorAt lo.lt_succ_self (z lo le_rfl) v

/-! ## The gates of a formula -/

namespace Formula

variable {L W : Type}

/-- The flips that write the value of a formula on wire `t`: a leaf is copied from its wire, the operands of a
connective are laid on the next wires. Wires are numbers, or forms in a plan; `adv t k` is the wire `k` past `t`. -/
@[expose] public def flipsBy (adv : W → ℕ → W) (wire : L → W) : Formula L → W → List (Flip W)
  | leaf l, t => [.cnot (wire l) t]
  | nand a b, t => a.flipsBy adv wire (adv t 1) ++ b.flipsBy adv wire (adv t (1 + a.size)) ++
      [.x t, .ccx (adv t 1) (adv t (1 + a.size)) t]

/-- The flips on numbered wires. -/
public abbrev flips (wire : L → ℕ) (e : Formula L) (t : ℕ) : List (Flip ℕ) := e.flipsBy (· + ·) wire t

/-- Numbering the wires commutes with laying the formula. -/
public theorem map_flipsBy {adv : W → ℕ → W} {φ : W → ℕ} (hadv : ∀ t k, φ (adv t k) = φ t + k) (wire : L → W)
    (e : Formula L) (t : W) : (e.flipsBy adv wire t).map (Flip.map φ) = e.flips (fun l => φ (wire l)) (φ t) := by
  induction e generalizing t <;> simp [flipsBy, Flip.map, *]

variable {wire : L → ℕ} {t : ℕ}

/-- The flips of a formula whose leaves lie below its first wire are gates on distinct wires, and write from there
on. -/
public theorem fits_flips {N : ℕ} (e : Formula L) (low : ∀ l, wire l < t) (ht : t + e.size ≤ N) :
    ∀ f ∈ e.flips wire t, Gates.Fits t N f.raw := by
  induction e generalizing t with
  | leaf l => have := low l; simp [flipsBy, Gates.Fits, Flip.raw, Gate.numQubits, size] at *; omega
  | nand a b iha ihb =>
    have := a.one_le_size; have := b.one_le_size
    simp only [size] at ht
    have high k l : wire l < t + k := Nat.lt_add_right _ (low l)
    rw [flips, flipsBy, List.forall_mem_append, List.forall_mem_append]
    refine ⟨⟨fun f hf => (iha (high _) (by omega) f hf).mono (Nat.le_add_right ..) le_rfl,
      fun f hf => (ihb (high _) (by omega) f hf).mono (Nat.le_add_right ..) le_rfl⟩, ?_⟩
    simp [Gates.Fits, Flip.raw, Gate.numQubits]; omega

/-- Laid on zero wires, a formula leaves its value on the first. -/
public theorem run_flips (e : Formula L) {V : ℕ → Bool} (low : ∀ l, wire l < t) (z : ZeroFrom t V) :
    Confined t (t + e.size) V ((e.flips wire t).foldl Flip.run V) ∧
      (e.flips wire t).foldl Flip.run V t = e.evalBy fun l => V (wire l) := by
  induction e generalizing t V with
  | leaf => exact z.xorAt _
  | nand a b iha ihb =>
    have := a.one_le_size
    have high k l : wire l < t + k := Nat.lt_add_right _ (low l)
    obtain ⟨frame₁, val₁⟩ := iha (high 1) (z.mono t.le_succ)
    obtain ⟨frame₂, val₂⟩ := ihb (high (1 + a.size)) (Nat.add_assoc .. ▸ frame₁.above)
    simp only [frame₁.below _ (high 1 _)] at val₂
    have both := (frame₁.trans frame₂ (by omega)).xorAt (by omega) (z t le_rfl) ((nand a b).evalBy fun l => V (wire l))
    simp only [flipsBy, List.foldl_append, List.foldl, Flip.run, Flip.xorAt_xorAt]
    rw [Flip.xorAt_of_ne (by omega), Flip.xorAt_of_ne (by omega), frame₂.below _ (by omega), val₁, val₂, Bool.true_xor,
      show t + (nand a b).size = t + (1 + a.size) + b.size by simp only [size]; omega]
    exact both

/-- Formulas `e a` laid from the wires `first a`, in order between `lo` and `hi`, that read below `lo`. -/
public theorem run_flatMap_flips {α : Type} {e : α → Formula L} {wire : α → L → ℕ} {first : α → ℕ} {l : List α}
    {lo hi : ℕ} {V : ℕ → Bool} (reads : ∀ a ∈ l, ∀ x, wire a x < lo) (le : lo ≤ hi)
    (inside : ∀ a ∈ l, lo ≤ first a ∧ first a + (e a).size ≤ hi)
    (ordered : l.Pairwise fun a a' => first a + (e a).size ≤ first a') (z : ZeroFrom lo V) :
    let V' := (l.flatMap fun a => (e a).flips (wire a) (first a)).foldl Flip.run V
    Confined lo hi V V' ∧ ∀ a ∈ l, V' (first a) = (e a).evalBy fun x => V (wire a x) := by
  induction l generalizing lo V with
  | nil => exact ⟨.refl (z.mono le), nofun⟩
  | cons a l ih =>
    obtain ⟨above, below⟩ := inside a (.head _)
    have later a' (h : a' ∈ l) x : wire a' x < first a := (reads a' (.tail _ h) x).trans_le above
    obtain ⟨one, value⟩ := (e a).run_flips (fun x => (reads a (.head _) x).trans_le above) (z.mono above)
    obtain ⟨rest, values⟩ := ih (fun a' h x => Nat.lt_add_right _ (later a' h x)) below
      (fun a' h => ⟨List.rel_of_pairwise_cons ordered h, (inside a' (.tail _ h)).2⟩) ordered.of_cons one.above
    rw [List.flatMap_cons, List.foldl_append]
    refine ⟨(Confined.refl (z.mono above)).trans (one.trans rest (Nat.le_add_right ..)) above,
      List.forall_mem_cons.2 ⟨(rest.below _ (Nat.lt_add_of_pos_right (e a).one_le_size)).trans value, fun a' h => ?_⟩⟩
    simp only [values a' h, one.below _ (later a' h _)]

end Formula

end Crypto.Complexity.Formulas
