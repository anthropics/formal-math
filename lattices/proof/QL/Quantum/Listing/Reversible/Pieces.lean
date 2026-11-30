/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Reversible.Lower
public import QL.Circuit.Compile.Gate
import QL.Comb.List.Basic

/-! # The reversible circuit of a program, piece by piece

If the ancillas are given by a formula, each piece is computed from its number without the circuit. -/

public section

namespace QL

variable {ι : Type}

namespace Toff

/-- `add`, where the values of the first `q` gates lie on `a N, a (N + 1), …`. -/
@[expose] def addAt (ins : List ι) (a : ℕ → ι) (N q : ℕ) (pre : List ι) (w : Circuit.Wire) (t : ι) : Toff ι :=
  match w with
  | .gate j => if j < q then [(pre ++ [a (N + j)], t)] else []
  | w => add ins [] pre w t

/-- NAND gate number `q` of `N`. -/
@[expose] def nandAt (ins : List ι) (a : ℕ → ι) (N q : ℕ) (w : List Circuit.Wire) : Toff ι :=
  addAt ins a N q [] (w.getD 0 (.const false)) (a q) ++ addAt ins a N q [a q] (w.getD 1 (.const false)) (a (N + q)) ++
    [([], a (N + q))]

/-- Piece number `p`: the `N` gates, the outputs, the gates backward. -/
@[expose] def piece (c : BinaryTree) (fuel : ℕ) (ins outs : List ι) (a : ℕ → ι) (N p : ℕ) : Toff ι :=
  if p < N then nandAt ins a N p (compile.operands c fuel ins.length outs.length p)
  else if p < N + outs.length then
    addAt ins a N N [] (compile.output c fuel ins.length outs.length (p - N)) (outs.getD (p - N) (a 0))
  else (nandAt ins a N (N + outs.length + N - 1 - p)
    (compile.operands c fuel ins.length outs.length (N + outs.length + N - 1 - p))).reverse

variable {ins outs : List ι} {a : ℕ → ι}

private theorem add_eq {N q pre w t} :
    add ins ((List.range q).map fun j => a (N + j)) pre w t = addAt ins a N q pre w t := by
  cases w with
  | gate j => by_cases h : j < q <;> simp [add, ctl, addAt, h]
  | _ => rfl

theorem length_piece_le {c fuel N p} : (piece c fuel ins outs a N p).length ≤ 3 := by
  have one {q pre w t} : (addAt ins a N q pre w t).length ≤ 1 := by
    rw [← add_eq, add, List.length_map]
    exact Option.length_toList_le
  have three {q w} : (nandAt ins a N q w).length ≤ 3 := by
    simp only [nandAt, List.length_append, List.length_singleton]
    exact Nat.succ_le_succ (Nat.add_le_add one one)
  unfold piece
  split_ifs
  exacts [three, one.trans (by decide), List.length_reverse.trans_le three]

theorem circuit_eq_pieces (c : BinaryTree) (fuel : ℕ) {N K : ℕ} (hN : (compile c fuel ins.length outs.length).card = N)
    (room : 2 * N ≤ K) : circuit (compile c fuel ins.length outs.length) ins outs ((List.range K).map a) =
      (List.range (N + outs.length + N)).flatMap (piece c fuel ins outs a N) := by
  let w := compile.operands c fuel ins.length outs.length
  have shared : share (compile c fuel ins.length outs.length) ((List.range K).map a) =
      (List.range N).map fun q => ((.nand, w q), a q, a (N + q)) := by
    rw [share, compile.gates_eq, hN]
    exact List.ext_getElem (by simp; omega) (by simp [w])
  have forward : eval ins ((List.range N).map fun q => ((.nand, w q), a q, a (N + q))) =
      (List.range N).flatMap fun q => nandAt ins a N q (w q) := by
    have numbered : ((List.range N).map fun q => ((BinaryGate.nand, w q), a q, a (N + q))).zipIdx =
        (List.range N).map fun q => (((.nand, w q), a q, a (N + q)), q) := List.ext_getElem (by simp) (by simp)
    rw [eval, numbered, List.flatMap_map]
    refine List.flatMap_congr fun q hq => ?_
    rw [← List.map_take, List.take_range, min_eq_left (List.mem_range.1 hq).le, List.map_map]
    exact congrArg₂ (· ++ · ++ _) add_eq add_eq
  have outputs : ((List.range outs.length).map (compile.output c fuel ins.length outs.length)).zip outs =
      (List.range outs.length).map fun i => (compile.output c fuel ins.length outs.length i, outs.getD i (a 0)) :=
    List.ext_getElem (by simp) (by simp +contextual)
  have backward : (List.range N).reverse = (List.range N).map (N - 1 - ·) := List.ext_getElem (by simp) (by simp)
  rw [circuit, shared, forward, compile.outputs_eq, outputs, List.reverse_flatMap, backward, List.range_add,
    List.range_add]
  simp only [List.flatMap_append, List.flatMap_map, List.map_map]
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> refine List.flatMap_congr fun q hq => ?_ <;>
    replace hq := List.mem_range.1 hq
  · rw [piece, ite_eq_left hq]
  · rw [piece, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
    exact add_eq
  · rw [piece, ite_eq_right (by omega), ite_eq_right (by omega),
      show N + outs.length + N - 1 - (N + outs.length + q) = N - 1 - q by omega]
    rfl

end Toff

/-- Lists of at most three members are read member by member. -/
theorem filterMap_range_three {α : Type} {l : ℕ → List α} (short : ∀ p, (l p).length ≤ 3) (n : ℕ) :
    ((List.range (3 * n)).filterMap fun k => (l (k / 3))[k % 3]?) = (List.range n).flatMap l := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_add, List.filterMap_append, ih, List.range_succ (n := n), List.flatMap_append]
    have := short n
    have div (r) (h : r < 3) : (3 * n + r) / 3 = n ∧ (3 * n + r) % 3 = r := by omega
    rcases e : l n with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;>
      simp [List.range_succ, div 1, div 2, e] at this ⊢
    omega

namespace Poly

variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Enc (ι i)] {ins outs pre : ∀ i, List (ι i)} {a : ∀ i, ℕ → ι i}
  {N q : Γ.ι → ℕ}

private theorem toff_addAt {w : Γ.ι → Circuit.Wire} {t : ∀ i, ι i} (hi : Poly Γ ins)
    (ha : Poly (Γ.all fun _ => ℕ) fun p => a p.1 p.2.1) (hN : Poly Γ N) (hq : Poly Γ q) (hp : Poly Γ pre)
    (hw : Poly Γ w) (ht : Poly Γ t) : Poly Γ fun i => Toff.addAt (ins i) (a i) (N i) (q i) (pre i) (w i) (t i) := by
  have view : Poly Γ fun i =>
      (match w i with | .input i => .inl i | .gate j => .inr (.inl j) | .const b => .inr (.inr b) :
      ℕ ⊕ ℕ ⊕ Bool) := hw
  have : Poly Γ fun i => Sum.elim (fun k : ℕ => ((ins i)[k]?.map fun x => (pre i ++ [x], t i)).toList)
      (Sum.elim (fun k : ℕ => if k < q i then [(pre i ++ [a i (N i + k)], t i)] else [])
        fun b => bif b then [(pre i, t i)] else [])
      (match w i with | .input i => .inl i | .gate j => .inr (.inl j) | .const b => .inr (.inr b) : ℕ ⊕ ℕ ⊕ Bool) := by
    poly
  refine this.congr fun i => ?_
  rcases w i with k | _ | _ | _ <;> simp [Toff.addAt, Toff.add, Toff.ctl]
  cases (ins i)[k]? <;> rfl

theorem toff_piece {c : Γ.ι → BinaryTree} {fuel p : Γ.ι → ℕ} (hc : Poly Γ c) (hf : PolyU Γ fuel) (hi : Poly Γ ins)
    (ho : Poly Γ outs) (ha : Poly (Γ.all fun _ => ℕ) fun p => a p.1 p.2.1) (hN : Poly Γ N) (hp : Poly Γ p) :
    Poly Γ fun i => Toff.piece (c i) (fuel i) (ins i) (outs i) (a i) (N i) (p i) := by
  have inputs := hi.un_length
  have outputs := ho.un_length
  poly [Toff.piece, Toff.nandAt, toff_addAt]

end Poly

end QL
