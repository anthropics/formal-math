/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Basic

/-! # Efficient handlers of queries; reductions that execute a party once -/

public section

namespace QL

open Cryptography Process

/-- In a state with `I`, the party `t` is efficient and returns a state with `J` that is longer by a small amount. -/
structure Cryptography.Move (Γ : Ctx) {T : Γ.ι → Interface} [∀ i, InterfaceCode (T i)] {σ α : Γ.ι → Type}
    [∀ i, Enc (σ i)] [∀ i, Enc (α i)] (ex : Γ.ι → Bool) (ans : ∀ i, AllowedAnswers (T i)) (I J : ∀ i, σ i → Prop)
    (t : ∀ i, σ i → Process (T i) (α i × σ i)) : Prop where
  eff : EffI (Γ.ext σ I) (fun p => ex p.1) (fun p => ans p.1) fun p => t p.1 p.2.1
  bound : Γ.Bdd fun i m => ∀ s, I i s → ∀ r, (t i s).CanReturn (ans i) r → J i r.2 ∧ leafCount r.2 ≤ leafCount s + m

/-- An efficient handler of the queries in `ok`, as long as its own queries have answers in `ans`: the invariant `I` is
kept and the state grows by an amount that is small in the query. -/
abbrev Cryptography.HandlingOn (Γ : Ctx) {S T : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (T i)]
    {σ : Γ.ι → Type} [∀ i, Enc (σ i)] (ok : ∀ i, (S i).Query → Prop) (ex : Γ.ι → Bool)
    (ans : ∀ i, AllowedAnswers (T i)) (I : ∀ i, σ i → Prop) (h : ∀ i q, σ i → Process (T i) ((S i).Answer q × σ i)) :
    Prop :=
  Move (Γ.query S ok) (fun p => ex p.1) (fun p => ans p.1) (fun p => I p.1) (fun p => I p.1) fun p => h p.1 p.2.1

/-- A handler of all queries. -/
abbrev Cryptography.Handling (Γ : Ctx) {S T : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (T i)]
    {σ : Γ.ι → Type} [∀ i, Enc (σ i)] (ex : Γ.ι → Bool) (ans : ∀ i, AllowedAnswers (T i)) (I : ∀ i, σ i → Prop)
    (h : ∀ i q, σ i → Process (T i) ((S i).Answer q × σ i)) : Prop :=
  HandlingOn Γ (fun _ _ => True) ex ans I h

/-- The answers that the handler `h` may give. -/
@[expose] def Cryptography.outs {S T : Interface} {σ : Type} (ans : AllowedAnswers T) (I : σ → Prop)
    (h : ∀ q, σ → Process T (S.Answer q × σ)) : AllowedAnswers S :=
  fun q a => ∃ x y, I x ∧ (h q x).CanReturn ans (a, y)

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
  {α β σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {ex ex' : Γ.ι → Bool}
  {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)}

namespace Cryptography.Move

variable {I J : ∀ i, σ i → Prop} {t : ∀ i, σ i → Process (S i) (α i × σ i)}

theorem keeps (h : Move Γ ex ans I J t) (i s) (hs : I i s) (r) (o : (t i s).CanReturn (ans i) r) : J i r.2 :=
  have ⟨_, _, b⟩ := h.bound
  (b i s hs r o).1

local_rules [le, cond, reply_cases] Move

end Cryptography.Move

namespace Cryptography.HandlingOn

variable {ok : ∀ i, (S i).Query → Prop} {I : ∀ i, σ i → Prop} {h : ∀ i q, σ i → Process (S' i) ((S i).Answer q × σ i)}
  {s : ∀ i, σ i} {t : ∀ i, Process (S i) (β i)}

theorem serves (H : HandlingOn Γ ok ex ans' I h) (sure : ∀ i q, ok i q → ∀ a, outs (ans' i) (I i) (h i) q a → ans i q a)
    (i) : ServesI (ans i) (ok i) (ans' i) (h i) (I i) :=
  fun q x hq hx r o => ⟨sure i q hq _ ⟨x, _, hx, o⟩, H.keeps ⟨i, q, hq⟩ x hx r o⟩

/-- The handler is called with a precision `L` at which the errors of `n` calls add up to little. -/
private theorem sim_at (H : HandlingOn Γ ok ex' ans' I h) (ht : EffI Γ ex ans t)
    (hok : ∀ i q, (t i).Asked (ans i) q → ok i q)
    (sure : ∀ i q, ok i q → ∀ a, outs (ans' i) (I i) (h i) q a → ans i q a) (hs : Poly Γ s) (h₀ : ∀ i, I i (s i))
    (fine : ∀ {n}, PBd Γ.prec n → ∃ L, PolyU Γ.prec L ∧ ∀ p, n p * err (ex' p.1) (L p) ≤ err (ex p.1) (p.2.1.n + 1)) :
    EffI Γ ex ans' fun i => (t i).simulate (h i) (s i) := by
  classical
  have serves := H.serves sure
  obtain ⟨u, hu, near⟩ := ht.prec Ctx.Le.refl.ext polyU_prec.un_succ
  obtain ⟨n, hn, calls⟩ := hu.callsOn
  obtain ⟨L, hL, few⟩ := fine hn
  obtain ⟨m, hm, grow⟩ := H.bound
  have forget : (Γ.prec.query (fun p => S p.1) fun p => ok p.1).Le (Γ.query S ok) _ := Ctx.Le.refl.ext.query
  obtain ⟨v, hv, near'⟩ := H.eff.prec_ext (Γ := Γ.query S ok) (ex := fun p => ex' p.1) (ans := fun p => ans' p.1)
    (k := fun p => h p.1 p.2.1) forget (hL.le Ctx.Le.refl.ofQuery)
  let g (p : Γ.prec.ι) q x := if c : ok p.1 q then v ⟨p, q, c⟩ x else h p.1 q x
  have near_g p q x (hq : ok p.1 q) (hx : I p.1 x) :
      Process.Near (ans' p.1) (err (ex' p.1) (L p)) (g p q x) (h p.1 q x) := by
    simp only [g, dite_eq_left hq]
    exact near' ⟨p, q, hq⟩ x hx
  have runs : Runs Γ.prec (fun p => ans' p.1) fun p => (u p).simulate (g p) (s p.1) :=
    hu.sim (fun p => I p.1) (fun p q o => hok _ q ((near p).asked q o)) hs.weaken (fun p => h₀ _)
      (fun p q x hq hx r o => serves _ q x hq hx r ((near_g p q x hq hx).out r o))
      ⟨_, hm.le forget, fun p q hq x hx r o => (grow ⟨_, q, hq⟩ x hx r ((near_g p q x hq hx).out r o)).2⟩
      (hv.congr fun p => by simp only [g, dite_eq_left p.1.2.2])
  refine ⟨_, runs, fun p => .mono ?_ ((add_le_add_right (few p) _).trans (err_succ ..))⟩
  exact (near p).sim (calls p) ((serves _).mono (hok _)) (h₀ _) (err_nonneg ..)
    fun q x hq => near_g p q x (hok _ q hq)

/-- A REDUCTION that executes `t` once and answers its queries by `h`. -/
theorem sim [Γ.Metered] (H : HandlingOn Γ ok ex ans' I h) (ht : EffI Γ ex ans t)
    (hok : ∀ i q, (t i).Asked (ans i) q → ok i q)
    (sure : ∀ i q, ok i q → ∀ a, outs (ans' i) (I i) (h i) q a → ans i q a) (hs : Poly Γ s) (h₀ : ∀ i, I i (s i)) :
    EffI Γ ex ans' fun i => (t i).simulate (h i) (s i) :=
  H.sim_at ht hok sure hs h₀ fun hn =>
    have ⟨_, hN, le⟩ := hn.lg.exists_unary
    ⟨_, polyU_prec.un_succ.un_add hN, fun p => err_add _ _ (le p)⟩

/-- The number of calls need not be known if the handler is exact. -/
theorem sim_exact (H : HandlingOn Γ ok exact ans' I h) (ht : EffI Γ ex ans t)
    (hok : ∀ i q, (t i).Asked (ans i) q → ok i q)
    (sure : ∀ i q, ok i q → ∀ a, outs (ans' i) (I i) (h i) q a → ans i q a) (hs : Poly Γ s) (h₀ : ∀ i, I i (s i)) :
    EffI Γ ex ans' fun i => (t i).simulate (h i) (s i) :=
  H.sim_at ht hok sure hs h₀ fun _ => ⟨_, Poly.un_const 0, fun _ => (mul_zero _).trans_le (err_nonneg ..)⟩

end Cryptography.HandlingOn

namespace EffI

variable {t : ∀ i, Process (S i) (β i)} {h : ∀ i q, Process (S' i) ((S i).Answer q)}

/-- A handler without a state. -/
theorem stateless {ok : ∀ i, (S i).Query → Prop}
    (hh : EffI (Γ.query S ok) (fun p => ex p.1) (fun p => ans' p.1) fun p => h p.1 p.2.1) :
    HandlingOn Γ ok ex ans' ⊤ fun i q (u : Unit) => (h i q).bind fun a => .ret (a, u) :=
  ⟨hh.weaken.bind (ret (Poly.var.mk .unit)), _, .const 0, fun _ _ _ _ _ => ⟨trivial, le_rfl⟩⟩

omit [∀ i, InterfaceCode (S i)] in
theorem of_stateless
    (run : EffI Γ ex ans' fun i => (t i).simulate (fun q (u : Unit) => (h i q).bind fun a => .ret (a, u)) ()) :
    EffI Γ ex ans' fun i => (t i).subst (h i) :=
  (run.bind (ret Poly.var.fst)).congr fun _ => (subst_eq_sim ..).symm

variable (ok : ∀ i, (S i).Query → Prop) (ht : EffI Γ ex ans t) (hok : ∀ i q, (t i).Asked (ans i) q → ok i q)
  (sure : ∀ i q, ok i q → ∀ a, (h i q).CanReturn (ans' i) a → ans i q a)
include ht hok sure

omit ht hok [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] in
private theorem sure_stateless (i q) (hq : ok i q) (a)
    (o : outs (ans' i) ⊤ (fun q (u : Unit) => (h i q).bind fun a => .ret (a, u)) q a) : ans i q a := by
  obtain ⟨_, _, -, o⟩ := o
  obtain ⟨_, out, ⟨⟩⟩ := out_bind.1 o
  exact sure i q hq _ out

theorem subst [Γ.Metered] (hh : EffI (Γ.query S ok) (fun p => ex p.1) (fun p => ans' p.1) fun p => h p.1 p.2.1) :
    EffI Γ ex ans' fun i => (t i).subst (h i) :=
  of_stateless (hh.stateless.sim ht hok (sure_stateless ok sure) .unit fun _ => trivial)

/-- Every query is replaced by a party that is carried out exactly. -/
theorem subst_exact (hh : EffI (Γ.query S ok) exact (fun p => ans' p.1) fun p => h p.1 p.2.1) :
    EffI Γ ex ans' fun i => (t i).subst (h i) :=
  of_stateless ((stateless (ex := exact) hh).sim_exact ht hok (sure_stateless ok sure) .unit fun _ => trivial)

end EffI

end QL
