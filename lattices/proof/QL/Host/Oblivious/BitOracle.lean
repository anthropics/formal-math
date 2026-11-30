/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import Crypto.Circuit.Bennett
public import QL.Tactic.Small

/-! # An oblivious statement on words that hold one bit each, as a circuit on bits -/

public section

namespace Crypto.Lang

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {R : Ctx} {Q : List Shape} {m n : ℕ}

namespace Circ

/-- Adds each bit of `x` to the lowest bit of a word of `u`. -/
@[expose] circuit spreadBits {n : ℕ} (size n) (wire u : vec n (vec 64)) (wire x : vec n) :=
  for a in u, b in x do CNOT b a[0]

/-- Adds the lowest bit of each word of `u` to a bit of `y`. -/
@[expose] circuit lowBits {n : ℕ} (size n) (wire y : vec n) (wire u : vec n (vec 64)) :=
  for b in y, a in u do CNOT a[0] b

variable {F : Θ.QOracle}

theorem xors_spreadBits : (spreadBits (n := n)).Xors F {} fun q j => ofBV 64 (bitW (q.1 j)) :=
  ⟨.of_plain _ _ rfl, fun u ⟨x, _⟩ _ => by
    run_proc [spreadBits]
    refine (foldl_entry (·, x, _) (fun i a => Function.update a ⟨0, by decide⟩ (a ⟨0, by decide⟩ ^^ x i))
      (fun _ _ => rfl) u).trans (Prod.ext (funext fun i => funext fun ⟨j, hj⟩ => ?_) rfl)
    cases j <;> cases h : (x i : Bool) <;> simp [Fin.ext_iff, h]⟩

theorem xors_lowBits : (lowBits (n := n)).Xors F {} fun q j => q.1 j 0 :=
  ⟨.of_plain _ _ rfl, fun u ⟨x, _⟩ _ => by
    run_proc [lowBits]
    exact foldl_entry (·, x, _) (fun i b => b ^^ x i 0) (fun _ _ => rfl) u⟩

end Circ

namespace Stmt

variable (ξ : Θ.Lift Θ') {F : Θ'.QOracle} {O : (o : Ω) → BitVec (Θ.inW o) → BitVec (Θ.outW o)}
  (S : Stmt Θ (.vec m :: R) [.vec n] Q) (h : S.Oblivious ξ (.cons true (.classical R)))
  (zm : Sz (Modes.classical R).cl [] m) (zn : Sz (Modes.classical R).cl [] n) (pos : 0 < m)

/-- The circuit that adds to its first variable the lowest bits of what `S` returns on the bits of the second. -/
@[expose] def bitOracle : Circ Θ' (Modes.classical R).cl [.bits n, .bits m] :=
  .compute (.vec m .qword) (zm.mul (.lit _)) (by simp [pos]) (.sized zm .spreadBits) <|
    (S.compute ξ _ (by exact valid_oracle) h zn.cells (.sized zn .lowBits)).on
      (.cons .z (Args.map .s (.cons .z (Modes.noWires R))))

variable {ξ S h zm zn pos}

theorem xors_bitOracle (hO : ξ.Agree O F) {r : R.Val} {f : (Fin m → Bool) → Fin n → Bool}
    (hS : ∀ x, ∃ v, (⟦S⟧ (fun j => bitW (x j), r) (fun _ => (0 : Word), ())).eval O = some (v, ()) ∧
      ∀ j, (v j).getLsbD 0 = f x j) :
    (S.bitOracle ξ h zm zn pos).Xors F ((Modes.classical R).cval r) fun q => f q.1 := by
  obtain ⟨φ, inner, hφ⟩ := xors_compute (t := .bits n) (hβ := valid_oracle) (h := h) (z := zn.cells) hO
    (g := fun u j => u j 0) (Circ.xors_lowBits.sized zn)
  refine ((inner.on _ _).compute (Circ.xors_spreadBits.sized zm).rev fun _ => trivial).congr fun q _ => ⟨trivial, ?_⟩
  obtain ⟨v, e, e'⟩ := hS q.1
  have none (R : Ctx) (c : (Modes.classical R).cl.Val) (r : R.Val) {C : Ctx} {Q} (c : C.Val) (q : Basis Q) :
      (Modes.noWires R).wires.val (Wires.get c .nil q) = (Modes.classical R).qval (T := []) () r := by
    induction R with
    | nil => rfl
    | cons _ R ih => exact ih (Modes.cval _ r.2) r.2
  rw [(Circ.xors_spreadBits.sized zm).perm _ _ trivial, Shape.zero_xor, ← funext e']
  exact (congrArg (fun u => φ (_, u)) (none R (Modes.cval _ r) r _ _)).trans ((hφ (_, r) v rfl e).trans (by simp))

end Stmt

end Crypto.Lang
