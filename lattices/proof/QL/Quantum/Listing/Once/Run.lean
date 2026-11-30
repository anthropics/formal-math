/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Once.Basic
public import QL.Quantum.Listing.Units.Single

/-! # A template on one register that returns a counter to its initial state has as many calls in one direction as in
the other -/

public section

namespace QL

open Crypto Quantum Ket
open scoped Kronecker

variable {a o : ℕ}

/-- The box that counts the calls modulo `4`. -/
@[expose, reducible] noncomputable def HBox.counter (a o : ℕ) (E : HEnv := .trivial) : HBox a o where
  W := ZMod 4
  zero := 0
  V _ := 1 ⊗ₖ funMatrix (· + 1)
  unitary _ := IsUnitary.one.kronecker (funMatrix_isometry (add_left_injective 1))
  adv := ket 0
  nsq_adv := nsq_ket 0
  env := E

variable {ι : Type} [DecidableEq ι] {E : HEnv}

private theorem act_counter (C : HCirc ι (Fin 1)) {ψ : HAmp ι (Fin 1) (ZMod 4)} {s} (h : ∀ p, ψ p ≠ 0 → p.2 0 = s) (p)
    (ne : C.act (.counter a o E) ψ p ≠ 0) : p.2 0 = s + C.flags.count false - C.flags.count true := by
  revert ne
  unfold HCirc.act HCirc.flags
  induction C.unroll generalizing ψ s with
  | nil => simpa using h p
  | cons g l ih =>
    intro ne
    have term {κ : Type} [Fintype κ] {c : κ → ℂ} {at' : κ → (ι → Bool) × (Fin 1 → ZMod 4)}
        (sum : ∑ u, c u * ψ (at' u) ≠ 0) : ∃ u, c u ≠ 0 ∧ (at' u).2 0 = s :=
      (Finset.exists_ne_zero_of_sum_ne_zero sum).imp fun u hu =>
        ⟨left_ne_zero_of_mul hu.2, h _ (right_ne_zero_of_mul hu.2)⟩
    cases g with
    | call b ins outs r k =>
      refine (ih (s := s + bif b then -1 else 1) (fun q hq => ?_) ne).trans ?_
      · obtain ⟨u, entry, value⟩ := term (by simpa [HGate.act] using hq)
        obtain rfl := Fin.eq_zero r
        cases b <;> cases k <;> simp_all [HBox.dir, HBox.named, funMatrix_apply]
      · cases b <;> simp [HGate.flag] <;> ring
    | gate g =>
      refine ih (fun q hq => by_contra fun off => hq ?_) ne
      exact (congrArg (g.act (ex := E) · q.1) (funext fun y => not_not.1 (mt (h (y, q.2)) off))).trans
        (congrFun (map_zero _) _)
    | swap c r r' =>
      refine ih (fun q hq => .trans ?_ (h _ hq)) ne
      cases q.1 c <;> simp [Fin.eq_zero]
    | zero =>
      refine ih (fun q hq => ?_) ne
      have last := h _ (by simpa [HGate.act, LinearMap.funLeft_apply] using hq)
      exact last

/-- With the counter in the calls, a run that starts with the register in the state `0` ends so. -/
theorem Plug.Carries.once_of_counter [HMode] [Phase] [Fintype ι] [Lined ι] {D : HCirc ι (Fin 1)} {X : Type}
    {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {rev lay lay'}
    (h : (Plug.single (.counter a o E)).Carries (Θ := Unit) a o rev D C lay lay') (wf : D.WF a o) (calls : D.calls ≤ 3)
    {x u y} (start : lay ⟨x, u⟩ = some ((), y, fun _ => 0))
    (back : ∀ q, (C x).mat q u ≠ 0 → ∀ z ∈ lay' ⟨x, q⟩, z.2.2 0 = 0) : D.Once := by
  obtain ⟨F, z, -, places, run⟩ := (Acts.fuse_forward h).run x u _ start
  have act : D.act ((Plug.single (.counter a o E)).box a o) = D.act (.counter a o E) :=
    eq_of_heq (congr_arg_heq (fun β => D.act β) Plug.box_single)
  rw [Plug.run_list wf, act] at run
  obtain ⟨p, hp⟩ : ∃ p, D.act (.counter a o E) (Amp.ket (y, fun _ => 0)) p ≠ 0 := by
    by_contra! zero
    have one := wf.nsq_act (β := .counter a o E) (Amp.ket (y, fun _ => 0))
    rw [funext zero] at one
    simp [nsq, Amp.ket, Pi.single_apply, apply_ite] at one
  have at' {p y : (ι → Bool) × (Fin 1 → ZMod 4)} (h : Amp.ket y p ≠ 0) : p = y :=
    by_contra fun ne => h (by simp [Amp.ket, ne])
  have count := act_counter D (s := 0) (fun p hp => by rw [at' hp]) p hp
  rw [show D.act (.counter a o E) (Amp.ket (y, fun _ => 0)) = _ from run, Finset.sum_apply] at hp
  obtain ⟨q, mem, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  obtain rfl : p = z q := at' (right_ne_zero_of_mul ne)
  have same := (back q (left_ne_zero_of_mul ne) _ (places q mem)).symm.trans count
  have : D.flags.count false + D.flags.count true = D.flags.length := by
    induction D.flags with
    | nil => rfl
    | cons b l ih => cases b <;> simp <;> omega
  rw [zero_add, eq_comm, sub_eq_zero, ZMod.natCast_eq_natCast_iff'] at same
  exact HCirc.once_of_count (by unfold HCirc.calls at calls; omega) calls

@[inherit_doc Plug.Carries.once_of_counter]
theorem HJob.Runs.once_of_counter [HMode] [Phase] {w : ℕ} {D : HCirc (Fin w) (Fin 1)} {Y : Type} {out : List Bool → Y}
    {R} (h : (HJob.mk w 1 D).Runs (.single (.counter a o E)) a o out R) (wf : D.WF a o) (calls : D.calls ≤ 3)
    (back : ∀ q, R.circuit.mat q ((), fun _ => 0) ≠ 0 → q.2 0 = 0) : D.Once :=
  have ⟨_, carries, reads⟩ := h
  carries.once_of_counter wf calls (x := ()) (u := ((), fun _ => 0)) rfl fun q ne z place =>
    (congrFun (reads q z place).1 0).trans (back q ne)

end QL
