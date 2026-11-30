/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Enc.Derive
public import QLStatement.P01.Applications
import QL.P01.SharpEnds.Words
public import QL.P01.Exchange.Flags.Orders
public import QL.Quantum.Long.Closings.Words
import QL.P01.Pair.Integral
import QL.Data.ZModule.Vectors
public import QL.P01.Sharp.Circuit.Trusted

/-! # Theorem 40.3: the two `2`-groups, and the queries from the data -/

public section

namespace QL.Iso

open Matrix QL.Pair QL.Exchange

/-- Theorem 40.3 (a), (c), first sentences, in the form of `QLStatement/P01/Applications`. -/
theorem twoGroups : TwoGroups := fun _ h =>
  have := h.nonempty
  ⟨⟨_, rfl, isPGroup_flagGroup h.left h.flag⟩, _, rfl, isPGroup_residueGroup h.left⟩

variable {Γ : Ctx} {m n : Γ.ι → ℕ}

theorem poly_flagOfBases {V : ∀ i, List (Matrix (Fin (m i)) (Fin (m i)) ℤ)} (hm : PolyU Γ m) (hV : Poly Γ V)
    {S π : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℚ} (h : ∀ i, IsPi (S i) (integerVectors _) (π i) (n i))
    (flag : ∀ i, Exchange.IsFlag (integerVectors _) (π i) (flagOfBases (V i))) : Poly Γ fun i => flagOfBases (V i) := by
  refine hV.list_map ((poly_ratL_rows hm.weaken .var).resize_small
    (small_near_std .var (.const 1)) fun p => .of_two_le ?_ ratL_le_std)
  obtain ⟨j, lt, member⟩ := List.getElem_of_mem (List.mem_map_of_mem (f := fun B => ratL (rows B)) p.2.2)
  have le : j ≤ corank (integerVectors _) (π p.1) := Nat.le_of_lt_succ (lt.trans_eq (flag p.1).length)
  exact ((h p.1).two_le.trans ((flag p.1).seq.act_le le)).trans_eq ((List.getD_eq_getElem _ _ lt).trans member)

attribute [fields] encPiData

/-- The rank is read off the Gram matrix. -/
theorem PiData.of_input {x : Γ.ι → PiData}
    {β : Γ.ι → Type} [∀ i, Enc (β i)] {y : ∀ i, β i}
    (h : Poly Γ fun i => ((x i).G, (x i).G', (x i).Z, (x i).Z', (x i).e, (x i).V, y i)) (hε : Poly Γ fun i => (x i).ε) :
    Poly Γ x :=
  have rest := h.snd.snd.snd
  poly_of h.fst.enum_of_matrix.un rest.snd.fst h.fst h.snd.fst h.snd.snd.fst rest.fst rest.snd.snd.fst hε

theorem PiData.poly_query {x : Γ.ι → PiData} (hx : Poly Γ x) (valid : ∀ i, (x i).query.Valid) :
    Poly Γ fun i => (x i).query := by
  have hm := polyU_m hx
  have lattice := (poly_std (.fin hm)).resize_small (small_near_std (poly_G hx) (.const 0)) fun _ => .refl
  have flag := poly_flagOfBases hm (poly_V hx) (valid · |>.left) (valid · |>.flag)
  refine lattice.share ?_
  keep lattice
  exact Exchange.PiQuery.poly_of hm (poly_G hx).matrix_intCast lattice (poly_Z hx).matrix_intCast
    (poly_G' hx).matrix_intCast lattice (poly_Z' hx).matrix_intCast (poly_e hx) flag (poly_ε hx)

end QL.Iso
