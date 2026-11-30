/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Exchange.End
import QL.P01.LongCircuits.Bridge
import QL.Machine.Runs.Halting
import QL.Num.Logs.Basic

/-! # One linear isometry or `none`: the first result of the rounds of Theorem 31.5 -/

public section

namespace QL.Iso

open Matrix QL.Sharp QL.Long QL.Pair QL.Exchange Program
open scoped Function

/-- The first `φ_i` of Theorem 31.5, or `none`. -/
theorem exists_firstIsometry [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) : ∃ᵈ (s : Source₂) (C : ℕ),
    ∀ (q : OrdersQuery) u a, q.Shape u a → ∀ κ input, Gives κ input (q.G, q.G', q.Z, q.Z', q.ε) →
      let isom := LinearIsoms q.G q.Z q.G' q.Z'
      ReturnsWithin (written κ input _) s.prog
        (T C 1 q.m (64 * κ) + flagBound u * ordersW u q.m * T C 0 q.m (64 * κ)) (T C 1 q.m (64 * κ))
        (OneSided (∀ φ ∈ ·, φ ∈ isom) (fun o : Option _ => o = none → ∀ φ, φ ∉ isom) q.ε) := by
  let ι := {q : OrdersQuery // ordersTask.Valid q}
  obtain ⟨hm, both⟩ := poly_ordersInput
  have v (q : ι) := (ordersInput_valid q).1
  have pos (q : ι) := (ordersInput_valid q).2
  have call := both.held.snd.fst
  obtain ⟨_, any⟩ := h.solves_any
  have solves := solves_orders h.solves_hull any
  obtain ⟨_, o, start, given, gauge⟩ := Ready.holding both
  let key (q : ι) := enc (q.1.m, q.1.toPi.u)
  have space := gauge (key := key) (gauge_front (.un_const 1) (hm.le .holding) (fun q => ⟨le_rfl, (pos q).2⟩) _
    fun _ _ e => congrArg (1, ·.1) (Enc.Injective.inj e))
  have size := gauge (key := key) (gauge_ordersW (PiQuery.un_u call v) (hm.le .holding) pos
    fun _ _ e => congrArg Prod.swap (Enc.Injective.inj e))
  obtain ⟨P, C, _, _, -, H⟩ := o.inRounds start (fun _ _ => congrArg Prod.fst) solves (both.held.le given)
    (fun q => q.1.1.2) space space size (.one _)
    (fun q => ⟨T_zero .. ▸ one_le_T_zero, le_rfl, one_le_ordersW (pos _).1 (pos _).2⟩)
    ((PiQuery.poly_bound call v).le given) (w := fun _ y => y.1.elim [] fun φ => (enc (some φ)).prefixCode.tail)
    (by poly) (lead := [true, true]) (by simp) (fun _ => unique_objectCode rfl)
    (value := fun _ r => (r.filterMap (·.1)).head?) fun _ r => by
      induction r with
      | nil => exact ⟨.replicate 62 false, rfl⟩
      | cons y r ih =>
        obtain ⟨_ | φ, α⟩ := y
        · simpa using ih
        · simp [bitsOf_eq, enc, BinaryTree.prefixCode]
  refine ⟨P, C + 1, fun q u a shape _ input ⟨rfl, given⟩ => ?_⟩
  obtain rfl := shape.u_toPi
  let i : ι := ⟨q, _, _, shape⟩
  have two := o.two ⟨(i, input), rfl, given⟩
  let ρ := ordersRounds 𝒞.hull 𝒞.any
  have sure r (out : (ρ.results q).Out runLaws.ans r) := solves.implements.sure _ i.2 _ ⟨r, out, rfl⟩
  refine ((H ⟨(i, input), rfl, given⟩).2 C le_rfl).mono
    (steps_le two Nat.one_le_two_pow (zero_le_one.trans (one_le_ordersW (pos i).1 (pos i).2)))
    (T_mono (C := C) (by omega) le_rfl le_rfl le_rfl (one_le_two.trans two)) fun _ below =>
      succeeds_of_below (t := (ρ.results q).bind fun r => .pure (r.filterMap (·.1)).head?) (L := runLaws)
        (below.of_wp_le fun _ => le_rfl) (mod_cast solves.eps _ i.2)
        (Alg.Sure.bind sure fun _ ok => .pure fun φ mem => ok.1 φ (List.mem_of_mem_head? mem)) ?_
  refine (Alg.prob_mono (t := ρ.results q) fun r _ => mt ?_).trans (solves.implements.prob _ i.2)
  rintro ⟨_, -, -, -, cosets⟩ none φ mem
  obtain ⟨p, -⟩ := cosets φ mem
  exact List.ne_nil_of_length_pos p.1.pos (List.head?_eq_none_iff.1 none)

end QL.Iso
