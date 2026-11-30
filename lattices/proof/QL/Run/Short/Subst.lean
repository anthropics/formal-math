/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Basic
import QL.Run.Short.Refine

/-! # Calls answered by algorithms

The program that answers the calls is built as data, in constantly many steps, from the program `κ` that is given. -/

public section

namespace QL

open QL.BinaryTree Alg

/-- The records of the texts that answer small queries are small. -/
theorem SmallRecords.of_asked {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S' i)]
    {ans : ∀ i, AllowedAnswers (S i)} {P : ∀ i, (S' i).Query → Prop}
    {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    (hh : SmallRecords (Γ.query S' P) (fun p => ans p.1) fun p => h p.1 p.2.1)
    (small : Γ.Bdd fun i K => ∀ q, P i q → (InterfaceCode.q q).size ≤ K) :
    Small Γ (fun _ => BinaryTree) fun i v => ∃ q, P i q ∧ (h i q).Noted (ans i) v :=
  (Ctx.Bdd.of_ext hh small).imp fun _ _ short v ⟨q, hq, noted⟩ => short q hq v noted

namespace Feas

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {β : Γ.ι → Type}
  [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)} {t : ∀ i, Alg (S i) (β i)}
  {pace : Pace} {space : Space}

/-- The bounds of a text in the situations with a small query do not depend on the query. -/
private theorem uniform {P : ∀ i, (S' i).Query → Prop} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    (hh : Feas (Γ.query S' P) (fun p => ans p.1) fun p => h p.1 p.2.1)
    (small : Γ.Bdd fun i K => ∀ q, P i q → (InterfaceCode.q q).size ≤ K) :
    ∃ᵈ d, ∃ M Y A E, PBd Γ M ∧ PBd Γ Y ∧ PBd Γ A ∧ PBd Γ E ∧ ∀ i q, P i q →
      SimZ (ans i) d (Γ.inp i ⫶ InterfaceCode.q q) (h i q) (M i) (Y i) ∧
      ((h i q).Asks (ans i) fun q' => (InterfaceCode.q q').size ≤ A i) ∧
      (pace.timed → (h i q).events (.on (ans i)) ≤ E i) := by
  obtain ⟨d, _, _, hK, hZ, sim⟩ := hh.simZ
  obtain ⟨M, hM, steps⟩ := hK.of_ext small
  obtain ⟨Y, hY, space⟩ := hZ.of_ext small
  obtain ⟨A, hA, short⟩ := hh.asks.of_ext small
  obtain ⟨E, hE, few⟩ := hh.timely.of_ext small
  exact ⟨d, M, Y, A, E, hM, hY, hA, hE, fun i q hq =>
    ⟨(sim ⟨i, q, hq⟩).mono (steps i q hq) (space i q hq), short i q hq, few i q hq⟩⟩

theorem subst {h : ∀ i, ∀ q : (S i).Query, Alg (S' i) ((S i).Answer q)} (ht : Feas Γ ans t)
    (hh : Feas (Γ.query S fun i q => (t i).Asked (ans i) q) (fun p => ans' p.1) fun p => h p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked (ans i) q → (h i q).Sure (ans' i) (ans i q)) (event : ∀ i q, (h i q).Event) :
    Feas Γ ans' fun i => (t i).subst (h i) := by
  obtain ⟨c, K, L, Z, hK, hL, hZ, sim⟩ := ht.simY
  obtain ⟨_, hE, few⟩ := ht.timely
  obtain ⟨d, M, Y, A, F, hM, hY, hA, hF, serve⟩ :=
    uniform hh ht.asks
  obtain ⟨b, s, hs, build⟩ : ConstTime fun v => call v.hd v.tl d ⫶ v.tl := by build
  have program i : SimY (ans' i) (comp b c) (Γ.inp i) ((t i).subst (h i)) (K i + (s + 11)) (L i + 11 + (M i + M i))
      (Z i + (s + 11) + Y i) := by
    refine (sim i).subst (D := fun κ => call κ (Γ.inp i) d) (u := 10 + Y i)
      (fun κ => (build (κ ⫶ _)).andThen c) (by omega) (by omega) (by omega) (sure i) (event i)
      fun _ W κ E ρ hE hH hA q o n k τ μ room => ?_
    have run := SimY.run (serve i q o).1 hE hH hA n k τ μ (room.steps (steps_call ..) (by omega))
    grw [W.steps (steps_call ..) room (by omega) n τ μ, run, ← add_assoc, ← add_assoc]
    refine ((event i q).add_wp_le_apply hE μ).trans (wp_price_mono_apply hE ?_ μ)
    simp only [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
  have records : SmallRecords Γ ans' fun i => (t i).subst (h i) := (ht.records.or (hh.records.of_asked ht.asks)).mono
    fun i => Notes.subst_asked (fun _ => .inl) (sure i) fun q o _ noted => .inr ⟨q, o, noted⟩
  refine paced (intro (hK.add ((hs _).add (.const _))) ((hL.add (.const _)).add (hM.add hM))
    ((hZ.add ((hs _).add (.const _))).add hY) program
    (ht.small.mono fun i => Sure.subst_asked (fun _ => id) (sure i)) hA
    (fun i => .subst_asked (sure i) fun q o => (serve i q o).2.1) records)
    ⟨_, (hF.add (.const 1)).mul hE, fun i timed => ?_⟩
  push_cast
  grw [events_subst_le (sure i) fun q o => (serve i q o).2.2 timed, few i timed]

theorem inl {ans : ∀ i, AllowedAnswers (S i ⊞ S' i)} (ht : Feas Γ (fun i q => ans i (.inl q)) t) :
    Feas Γ ans fun i => (t i).inl :=
  ⟨.to_inl ht.program,
    ht.asks.map (fun _ _ asks => .inl (asks.mono fun _ h => Nat.add_le_add_left h 1)) (PBd.const 1).add,
    ht.records.mono fun _ => Notes.subst_asked (fun _ => id) (fun _ _ _ => id) fun _ _ => .ask,
    ht.timely.imp fun _ _ few timed => (wp_inl _).trans_le (few timed)⟩

theorem inr {ans : ∀ i, AllowedAnswers (S' i ⊞ S i)} (ht : Feas Γ (fun i q => ans i (.inr q)) t) :
    Feas Γ ans fun i => (t i).inr :=
  ⟨.to_inr ht.program, ht.asks.map (fun i _ asks => .subst (fun _ _ h => h) asks fun _ h =>
      .ask (S := S' i ⊞ S i) (Nat.add_le_add_left h 2)) (PBd.const 2).add,
    ht.records.mono fun _ => Notes.subst_asked (fun _ => id) (fun _ _ _ => id) fun _ _ => .ask,
    ht.timely.imp fun _ _ few timed => (wp_inr _).trans_le (few timed)⟩

theorem answer {t : ∀ i, Alg (S i ⊞ S' i) (β i)} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    (ht : Feas Γ (fun i => (ans i).add (ans' i)) t)
    (hh : Feas (Γ.query S' fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q)) (fun p => ans p.1)
      fun p => h p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → (h i q).Sure (ans i) (ans' i q)) :
    Feas Γ ans fun i => (t i).answer (h i) := by
  obtain ⟨a, ha, short⟩ := ht.asks
  obtain ⟨_, hE, few⟩ := ht.timely
  have passed : Γ.Bdd fun i K => ∀ q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → (InterfaceCode.q q).size ≤ K :=
    ⟨a, ha, fun i q o => (Nat.le_add_left ..).trans (short i _ o)⟩
  obtain ⟨A, hA, inner⟩ := hh.asks.of_ext passed
  obtain ⟨F, hF, quick⟩ := hh.timely.of_ext passed
  have asks i : ((t i).answer (h i)).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ max (a i) (A i) :=
    .answer_asked (sure i) (fun q o => le_max_of_le_left ((Nat.le_add_left ..).trans (short i _ o)))
      fun q o => (inner i q o).mono fun _ => le_max_of_le_right
  have records : SmallRecords Γ ans fun i => (t i).answer (h i) := (ht.records.or (hh.records.of_asked passed)).mono
    fun i => Notes.answer_asked (fun _ => .inl) (sure i) fun q o _ noted => .inr ⟨q, o, noted⟩
  have caller := Stk.feas (σ := fun _ => .nil) (w := fun _ => 0) (H := fun _ => ⊤) ht.feas
    (fun _ q _ => by cases q <;> exact ⟨rfl, fun _ => rfl⟩) fun _ _ => le_top
  refine ⟨caller.answer passed (.feas (hh.feas.le Ctx.Le.refl.ext) (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) fun _ _ => le_top)
    sure fun _ => le_rfl, ⟨_, ha.max hA, asks⟩, records, _, (hF.add (.const 2)).mul hE, fun i timed => ?_⟩
  refine (events_subst_le (S := S i ⊞ S' i) (r := 1 + F i) (sure_answer (sure i)) ?_).trans ?_
  · rintro (q | q) o
    · exact (events_ask ..).trans le_self_add
    · exact wp_tick_le.trans (add_le_add_right (quick i q o timed) _)
  · push_cast
    exact mul_le_mul' (le_of_eq (by ring)) (few i timed)

end Feas

local_rules Feas

section
variable {Γ : Ctx} {S S' T : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
  [∀ i, InterfaceCode (T i)] {ans : ∀ i, AllowedAnswers (T i)} {pace : Pace} {space : Space}

/-- The queries to two oracles are treated separately; the type of the output may depend on the query. -/
theorem Feas.query_cases {β : ∀ i, (S i ⊞ S' i).Query → Type} [∀ i q, Enc (β i q)] {P : ∀ i, (S i ⊞ S' i).Query → Prop}
    {h : ∀ i q, Alg (T i) (β i q)}
    (hl : Feas (Γ.query S fun i q => P i (.inl q)) (fun p => ans p.1) fun p => h p.1 (.inl p.2.1))
    (hr : Feas (Γ.query S' fun i q => P i (.inr q)) (fun p => ans p.1) fun p => h p.1 (.inr p.2.1)) :
    Feas (Γ.query (fun i => S i ⊞ S' i) P) (fun p => ans p.1) fun p => h p.1 p.2.1 :=
  reply_cases hl hr

/-- The queries to two oracles are answered separately. -/
theorem Feas.query_add {P : ∀ i, (S i ⊞ S' i).Query → Prop}
    {h : ∀ i, ∀ q : (S i ⊞ S' i).Query, Alg (T i) ((S i ⊞ S' i).Answer q)}
    (hl : Feas (Γ.query S fun i q => P i (.inl q)) (fun p => ans p.1) fun p => h p.1 (.inl p.2.1))
    (hr : Feas (Γ.query S' fun i q => P i (.inr q)) (fun p => ans p.1) fun p => h p.1 (.inr p.2.1)) :
    Feas (Γ.query (fun i => S i ⊞ S' i) P) (fun p => ans p.1) fun p => h p.1 p.2.1 :=
  query_cases (h := h) hl hr

end

end QL
