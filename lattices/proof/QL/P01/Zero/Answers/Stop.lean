/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Answers.Stored
public import QL.P01.Counts.Theorems.ExactTheoremA
import QL.P01.Counts.Theorems.Spaced
public import QL.P01.Zero.Answers.Queries

/-! # The algorithm of Corollary 9.9: Find with the oracle of (Sampler), stopped -/

public section

namespace QL

open Sampler
open Approx (approxN)

/-- A number of the form `2 ^ (C log² m_*) β ^ C`. -/
@[expose] def roomFor (d : Pol) (x : FiltQuery) : ℕ := d.val [unitsA x.n x.k, restA x.n x.k, leafCount x]

/-- The module lattices; time is polynomial in the three numbers of `roomFor`. -/
private abbrev roomCtx : Ctx :=
  @Ctx.mk ModLat (fun x => enc x.1) (fun x => unitsA x.1.n x.1.k + (restA x.1.n x.1.k + leafCount x.1))
    ⟨fun x => [unitsA x.1.n x.1.k, restA x.1.n x.1.k, leafCount x.1], fun _ => by simp⟩

private theorem three_roomCtx :
    roomCtx.Three (fun x => unitsA x.1.n x.1.k) (fun x => restA x.1.n x.1.k) fun x => leafCount x.1 := fun _ => rfl

private theorem poly_roomCtx : Poly roomCtx (·.1) := ⟨.inp, three_roomCtx.trd⟩

private theorem room_roomCtx : Room roomCtx (·.1.n) (·.1.k) := ⟨three_roomCtx.fst, three_roomCtx.snd⟩

theorem un_roomFor {Γ : Ctx} {x : Γ.ι → FiltQuery} (hp : Poly Γ x)
    (hb : Room Γ (fun i => (x i).n) fun i => (x i).k) (d : Pol) : PolyU Γ fun i => roomFor d (x i) :=
  have hn := FiltQuery.poly_n hp
  have hk := hp.un_filtQuery_k.toPoly
  .of_bd ((hb.poly_units hn hk).pol_val (hb.poly_rest hn hk) hp.un_leafCount.toPoly d)
    (hb.units.pol_val hb.rest hp.leafCount d)

open Classical in
/-- Find, its calls answered by the oracle of (Sampler) for the budget `B`. -/
@[expose] noncomputable def Sampler.Pair.find (s : Pair) (B : ℕ) (x : FiltQuery) : Alg LongStore (x.Chain × x.Cert) :=
  if x.Valid then (s.texts B).quantum (x.find approxN) else .pure ([], [])

/-- The algorithm of Corollary 9.9: Find with the oracle of (Sampler), stopped after `2 roomFor a x` calls. -/
@[expose]
noncomputable def stopFind (s : Sampler.Pair) (a : Pol) (x : FiltQuery) : Alg runSig (Option (x.Chain × x.Cert)) :=
  remembering (s.find (2 * roomFor a x) x) (2 * roomFor a x)

/-- The number `roomFor a x` bounds the expected number of calls and rounds. -/
@[expose] def Carried (s : Sampler.Pair) (a : Pol) : Prop :=
  ∀ x : FiltQuery, x.Valid → 1 ≤ x.k → (s.find (2 * roomFor a x) x).events (s.laws (2 * roomFor a x)) ≤ roomFor a x

private theorem small_runAns : Small (@Ctx.of runSig.Query ⟨InterfaceCode.q⟩) runSig.Answer runLaws.ans :=
  .of_le ((PBd.sz.mul (.const 2)).add (.const 1)) fun J l ⟨_, e, h⟩ =>
    (leafCount_le_mul (k := 2) fun b _ => by cases b <;> simp [leafCount]).trans (by
      have : J.b ≤ J.raw.size := by simp [Stream.raw]; omega
      exact Nat.add_le_add_right (Nat.mul_le_mul_right 2 ((Stream.length_of_law (e ▸ h)).le.trans this)) 1)

section Stop

variable {s : Sampler.Pair} (hs : s.Good)
include hs

/-- The expected total number is at most `2 ^ (C log² m_*) β ^ C`: a call takes `T(m_*, (m_* β)^C)`, which
`Room.units_dim` bounds in the scale of `roomFor` (as printed: `ModuleLattices.time_call_le`). -/
theorem exists_carried : ∃ᵈ a : Pol, Carried s a := by
  have hm : PBd roomCtx fun x => ModuleLattices.samplingRank Const.CA x.1.n x.1.k :=
    room_roomCtx.mStar fun x => x.2.1.pow_two
  have hn := room_roomCtx.quasi_pow fun x => x.2.1.pow_two
  obtain ⟨-, hf⟩ := findQuery_spaced (Γ := roomCtx) (·.2.1) (·.2.2) poly_roomCtx hm hn s.cs
  obtain ⟨E, hE, find⟩ := events_findQuery (Γ := roomCtx) (cs := s.cs) (·.2.1) (·.2.2) poly_roomCtx hm hn
  obtain ⟨T, hT, cheap⟩ := hs.exists_cheap hf (·.2.1.find_asks) room_roomCtx.units_dim
  obtain ⟨a, ha⟩ := (((PBd.const 2).add ((PBd.const 2).mul hT)).mul hE).max hT
  refine ⟨a, fun x hx hk => ?_⟩
  have room : max ((2 + 2 * T ⟨x, hx, hk⟩) * E ⟨x, hx, hk⟩) (T ⟨x, hx, hk⟩) < roomFor a x := ha ⟨x, hx, hk⟩
  rw [Pair.find, ite_eq_left hx]
  exact (hs.events_quantum (cheap ⟨x, hx, hk⟩ _ (by omega))).trans
    ((mul_le_mul_right (find ⟨x, hx, hk⟩) _).trans (mod_cast (by omega)))

omit hs in
/-- What Find returns for every sampling oracle is returned, or «failure». -/
theorem stopFind_sure {a} {x : FiltQuery} (hx : x.Valid) {P}
    (hP : (x.find approxN).Sure ⊤ P) : (stopFind s a x).Sure runLaws.ans fun o => ∀ r, o = some r → P r :=
  have e : s.find _ x = _ := ite_eq_left hx
  (sure_remembering (e ▸ Sampler.Pair.asks_quantum)).mono fun _ ho r e' => s.sure_quantum hP r (e ▸ ho r e')

/-- Proof of 9.9, last sentence: the qubits are those that are used in a single call. -/
theorem stopFind_asks {a} {x : FiltQuery} (hx : x.Valid) :
    (stopFind s a x).Asks runLaws.ans (s.InCall (x.find approxN) (2 * roomFor a x)) :=
  asks_remembering (by rw [Sampler.Pair.find, ite_eq_left hx]; exact hs.asks_inCall hx.find_asks)

/-- One program carries out the algorithm; its steps, and the size and the space of a circuit, are at most
`2 ^ (C log² m_*) β ^ C`: only the calls are counted for the stop, and the other steps are bounded in terms of their
number in every execution (Lemma D.5). -/
private theorem timed_stopFind (a : Pol) {Γ : Ctx} {x : Γ.ι → FiltQuery} (hx : ∀ i, (x i).Valid ∧ 1 ≤ (x i).k)
    (hp : Poly Γ x) (hb : Room Γ (fun i => (x i).n) fun i => (x i).k) :
    Long.Prompt Γ fun i => stopFind s a (x i) := by
  have hm : PBd Γ fun i => ModuleLattices.samplingRank Const.CA (x i).n (x i).k :=
    hb.mStar fun i => (hx i).1.pow_two
  have hB : PolyU Γ fun i => 2 * roomFor a (x i) := (Poly.un_const 2).un_mul (un_roomFor hp hb a)
  have asks i := (hx i).1.find_asks
  obtain ⟨⟨_, hR', rounds⟩, hf⟩ := findQuery_spaced (fun i => (hx i).1) (fun i => (hx i).2) hp hm
    (hb.quasi_pow fun i => (hx i).1.pow_two) s.cs
  obtain ⟨_, hR, _, hd, _, hq, bounded⟩ := hs.exists_bounded hf asks hB
  obtain ⟨_, short, mem⟩ := hs.asks_memory hf asks hB
  -- two accesses, `𝒜₀` and `𝒜₁`
  have call := (PBd.const 2).add ((PBd.const 2).mul hR)
  have brisk := (hs.feas_quantum hf asks hB).remembering (un_roomFor hp hb a) ((hR'.mul (call.add (.const 1))).add call)
    (fun i => hs.spaced_quantum (bounded i) (rounds i).count_all (asks i)) (fun _ => Pair.asks_quantum) short
    (fun i q o => (mem i q o).1) (fun i k o => (mem i _ o).2 k rfl) small_runAns
  have same i : s.find (2 * roomFor a (x i)) (x i) = _ := ite_eq_left (hx i).1
  refine Timed.congr ⟨brisk.feas, brisk.events, _, hd, _, hq.mul hb.units_dim, fun i => ?_⟩
    fun i => congrArg (remembering · _) (same i).symm
  exact same i ▸ (stopFind_asks hs (hx i).1).mono fun _ => (bounded i).under

/-- Corollary 9.9, of the algorithm in its proof. -/
theorem Carried.certifies {a} (hc : Carried s a) : Certifies (stopFind s a) where
  sure x hx hk :=
    have ⟨_, out⟩ := exists_find_out
    stopFind_sure hx ((out ⟨x, hx, hk⟩ _ le_rfl).mono fun _ ⟨filtration, _, accepted⟩ => ⟨filtration, accepted⟩)
  short _ x hx hp hm := (small_cert (fun i => (hx i).1) (fun i => (hx i).2) hp hm).mono fun i _ ⟨Y, o⟩ =>
    ⟨Y, stopFind_sure (hx i).1 (P := ((x i).find approxN).Out ⊤) (fun _ o => o) _ o _ rfl⟩
  fail x hx hk :=
    have e : s.find _ x = _ := ite_eq_left hx
    prob_remembering (e ▸ Sampler.Pair.asks_quantum) runAns_of_law (hc x hx hk) le_rfl
  promptIn _ _ hx hp hb := timed_stopFind hs a hx hp hb

end Stop

end QL
