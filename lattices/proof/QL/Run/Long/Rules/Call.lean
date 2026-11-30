/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Long.Stack.Moves.Trees
import QL.Run.Long.Credit.Calls
import QL.Run.Texts.Unroll
public import QL.Run.Long.Rules.Basic
import QL.Text.Alg.Loops.Tab

/-! # Long data: calls, answers and recursion -/

public section

namespace QL

open QL.BinaryTree Alg Tape

/-! ## Programs that answer long queries -/

section
variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {Q : Γ.ι → Type} {A : ∀ i, Q i → Type} [∀ i, Enc (Q i)] [∀ i q, Enc (A i q)]
  {cor : ∀ i, AllowedAnswers (bigSig (Q i) (A i))}

/-- The small machine sees nothing of a long answer. -/
local instance bigSig.encAnswer {Q : Type} {A : Q → Type} (q : Q) : Enc ((bigSig Q A).Answer q) :=
  InterfaceCode.a (S := bigSig Q A) q

/-- One program replaces the query `q` on the stack `1` of a frame by an output of `h i q`. -/
abbrev Handles (Γ : Ctx) (M : Γ.ι → ℕ∞) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
    {Q : Γ.ι → Type} {A : ∀ i, Q i → Type} [∀ i, Enc (Q i)] [∀ i q, Enc (A i q)] (ans : ∀ i, AllowedAnswers (S i))
    (ok : ∀ i, Q i → Prop) (h : ∀ i q, Alg (S i) (A i q)) : Prop :=
  InFrame (Γ.hid Q ok) (fun _ => []) (fun p => M p.1) (fun p => tab [[], seg (enc p.2.1.val)])
    (β := fun p => (bigSig (Q p.1) (A p.1)).Answer p.2.1.val) (fun p => ans p.1)
    (fun p (a : A p.1 p.2.1.val) => tab [[], seg (enc a)]) fun p => h p.1 p.2.1.val

theorem Handles.paid {M : Γ.ι → ℕ∞} {ok : ∀ i, Q i → Prop} {h h' : ∀ i q, Alg (S i) (A i q)} (hh : Handles Γ M ans ok h)
    {K} (hK : PBd (Γ.hid Q ok) K)
    (r : ∀ p : (Γ.hid Q ok).ι, Alg.Refines (ans p.1) (K p) (h p.1 p.2.1.val) (h' p.1 p.2.1.val) fun a => a) :
    Handles Γ M ans ok h' := by
  obtain ⟨w, B, hB, run⟩ := hh
  exact ⟨w, B, hB, run.refine (fun _ a => a) hK.weaken (fun p => r p.1) (fun _ _ _ => ⟨rfl, rfl⟩)
    ⟨_, .const 1, fun _ _ _ => le_rfl⟩⟩

/-- One program for all levels of a recursion. -/
theorem Handles.fix {M : Γ.ι → ℕ∞} {body : ∀ i q, Alg (S i ⊞ bigSig (Q i) (A i)) (A i q)} {ok : ∀ i, Q i → Prop}
    {rank : ∀ i, Q i → ℕ} {D : Γ.ι → ℕ} (hb : Handles Γ M (fun i => (ans i).add (cor i)) ok body) (hD : PBd Γ D)
    (room : FitAll Γ M Q ok)
    (calls : ∀ i q, ok i q → ∀ q', (body i q).Asked ((ans i).add (cor i)) (.inr q') → ok i q' ∧ rank i q' < rank i q)
    (sure : ∀ i q, ok i q → (body i q).Sure ((ans i).add (cor i)) (cor i q)) :
    Handles Γ M ans (fun i q => ok i q ∧ rank i q < D i) fun i => unroll (body i) (D i) := by
  let bare (τ : St × ℕ∞) : Frame := ⟨[], 1, 2, τ.1, τ.2⟩
  let Δ := Γ.hid (fun i => Q i × St × ℕ∞) fun i p => ok i p.1 ∧ (bare p.2).Ok []
  have posed : Δ.Le (Γ.hid Q ok) fun ⟨i, p, hp⟩ => ⟨i, ⟨p.val.1⟩, hp.1⟩ := Ctx.Le.refl.ext.hide ..
  obtain ⟨w, _, ⟨_, hB, leB⟩, program⟩ := hb.use posed (F := fun ⟨_, p, _⟩ => bare p.val.2)
    (.frame_mk .nil (.const 1) (.const 2)) fun ⟨_, _, hp⟩ => hp.2
  obtain ⟨c, _, _, hK, hZ, sim⟩ := program.sim
  obtain ⟨B, hB, leB'⟩ := hB.of_hid
  obtain ⟨K, hK, leK⟩ := hK.of_hid
  obtain ⟨Z, hZ, leZ⟩ := hZ.of_hid
  have level i q (τ : St) h (hq : ok i q) (low : (τ.put 0 (seg (enc q))).Le h) :
      SimB (α := (bigSig (Q i) (A i)).Answer q) ((ans i).add (cor i)) c (Γ.inp i ⫶ nil) (τ.put 0 (seg (enc q))) (2 + w)
        (h + B i * (M i + 1)) (fun a => τ.put 0 (SigBig.a (S := bigSig (Q i) (A i)) q a)) (body i q) (K i) (Z i) := by
    have frame : (bare (τ, h)).Ok [] := ⟨.nil, by simp [bare], by simp [bare], low.of_put⟩
    have height := (leB ⟨i, ⟨q, τ, h⟩, hq, frame⟩).trans (scale_mono (leB' ..) _)
    have run := ((sim ⟨i, ⟨q, τ, h⟩, hq, frame⟩).mono (leK ..) (leZ ..)).wide le_rfl (add_le_add_right height _)
    simp only [frame.over_call] at run
    exact run
  obtain ⟨b, s, hs, installs⟩ := exists_installs
  obtain ⟨R, hR, room⟩ := room
  have query {i q} (hq : ok i q) : ((seg (enc q)).length : ℕ∞) ≤ (2 : ℕ) * (R i * (M i + 1)) := by
    rw [length_seg, Nat.cast_mul]
    gcongr
    exact room i q hq
  let Θ := Γ.hid (fun i => Q i × Frame) fun i p => (ok i p.1 ∧ rank i p.1 < D i) ∧ p.2.Ok []
  have framed : ((Γ.hid Q fun i q => ok i q ∧ rank i q < D i).frame fun _ => []).Le Θ
      fun ⟨⟨i, q, hq⟩, F, hF⟩ => ⟨i, ⟨q.val, F⟩, hq, hF⟩ := Ctx.Le.refl.ext.ext.hide ..
  have levels (i) (p : Hid (Q i × Frame)) (hp : (ok i p.val.1 ∧ rank i p.val.1 < D i) ∧ p.val.2.Ok []) :=
    (SimB.recurse (R := bigSig (Q i) (A i)) (.of_calls (calls i) (sure i)) installs (level i) _ p.val.1 _ _ hp.1.1
      hp.1.2 (hp.2.le.put (l := seg (enc p.val.1)) (add_le_add_right (query hp.1.1) _))).wide
      (Nat.le_add_left _ p.val.2.top) (add_assoc ..).le
  have time := hD.mul (hK.add ((hs _).add (.const 16)))
  have cells := hD.mul (hZ.add (((PBd.const 2).mul (hs _)).add (.const 31)))
  have program := Stk.intro (Γ := Θ) time.weaken time.weaken cells.weaken (fun p => levels p.1 p.2.1 p.2.2)
    ⟨_, .const 1, fun _ _ _ => le_rfl⟩
  exact ⟨2 + w, _, (((FitM.scale hR).mul (.const 2)).add ((FitM.scale hB).mul hD)).weaken⁺,
    (program.le framed).congr (fun _ => rfl) (fun p => p.2.2.over_call.symm) fun p _ _ => p.2.2.over_call.symm⟩

end

/-! ## The rules -/

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {N : Γ.ι → ℕ} {L : Γ.ι → St}
  {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] [∀ i, InterfaceCode (S' i)]
  [∀ i, SigBig (S' i)] {β : Γ.ι → Type} [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)}
  {ans' : ∀ i, AllowedAnswers (S' i)} {t : ∀ i, Alg (S i) (β i)}

attribute [local instance] bigSig.encAnswer

/-- The tree that fills the stack `j` goes to the stack `d`, by way of the stack `4`. -/
private theorem Errand.shift (j d : ℕ) (v : Γ.ι → BinaryTree) (e : ∀ i, L i j = seg (v i) ∧ L i 4 = [])
    (hN : Fit Γ (fun i => N i) fun i => (v i).size) (apart : Distinct [4, j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j []).put d (laid (v i).prefixCode)) N fun _ => () := by
  obtain ⟨⟨j4, d4⟩, jd⟩ : (4 ≠ j ∧ 4 ≠ d) ∧ j ≠ d := by simpa using apart.1
  obtain ⟨hj, hd⟩ : j < 9 ∧ d < 9 := by simpa using apart.2
  refine .seq (.turnSeg j v 4 (fun i => (e i).1) hN (by simp [Distinct, hj, j4.symm]))
    (.ends (.pourCur 4 v d (fun i => by simp [j4, e]) hN (by simp [Distinct, hd, d4])) fun i => ?_)
  ext k : 1
  by_cases kj : k = j <;> by_cases kd : k = d <;> by_cases k4 : k = 4 <;> simp_all

/-- The same above a new mark. -/
private theorem Errand.carry (j d : ℕ) (v : Γ.ι → BinaryTree) (e : ∀ i, L i j = seg (v i) ∧ L i 4 = [])
    (hN : Fit Γ (fun i => N i) fun i => (v i).size) (apart : Distinct [4, j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j []).put d (seg (v i))) N fun _ => () := by
  obtain ⟨⟨-, d4⟩, jd⟩ : (4 ≠ j ∧ 4 ≠ d) ∧ j ≠ d := by simpa using apart.1
  refine .seq (.mark d (apart.2 d (by simp))) ?_
  refine .ends (.shift j d v (fun i => by simp [jd, d4, e]) hN apart) fun i => ?_
  ext k : 1
  by_cases kj : k = j <;> by_cases kd : k = d <;> simp_all [seg]

private theorem asked_hid {S : Interface} {α : Type} {ans : AllowedAnswers S} {t : Alg S α} {q}
    (h : (t.bind fun b => .pure (Hid.mk b)).Asked ans q) : t.Asked ans q := h.elim id fun ⟨_, _, h⟩ => h.elim

namespace Alg

section
variable {S : Interface} {Q : Type} {A : Q → Type} {ans : AllowedAnswers (S ⊞ bigSig Q A)} {n : ℕ} {q : Q}
  {size : A q → ℕ}

theorem out_callBig {a} (h : (callBig n q size).Out ans a) : ans (.inr q) a :=
  have ⟨_, answer, e⟩ := out_after.1 h
  out_charge.1 e ▸ answer

theorem asked_callBig {q'} (h : (callBig n q size).Asked ans q') : q' = .inr q :=
  (asked_after.1 h).elim id fun ⟨_, _, h⟩ => (not_asked_charge h).elim

end

end Alg

namespace Big

theorem call {Q : Γ.ι → Type} {A : ∀ i, Q i → Type} [∀ i, Enc (Q i)] [∀ i q, Enc (A i q)]
    {ans : ∀ i, AllowedAnswers (S i ⊞ bigSig (Q i) (A i))} {q : ∀ i, Q i} {m : ∀ i, A i (q i) → ℕ} (hq : Lng Γ V N M q)
    (time : Γ.Bdd fun i K => ∀ (a : A i (q i)), ans i (.inr (q i)) a → leafCount a ≤ K * (m i a + 1))
    (room : FitAll Γ M (fun i => A i (q i)) fun i a => ans i (.inr (q i)) a) :
    Big Γ V M ans fun i => Alg.callBig (N i) (q i) (m i) := by
  obtain ⟨U, hU, time⟩ := time
  obtain ⟨P, hP, size⟩ := (hq.size.mul (.const 2)).exists_nat
  obtain ⟨B, hB, fits⟩ := hq.sizeM.seg
  have posed : Errand Γ V M (fun _ => tab []) (fun i => (tab []).put 1 (seg (enc (q i)))) N fun _ => () := by
    refine (hq.onto 2 .nil).seq (.fit (.within ?_ (.putSeg .nil 2 hq.sizeM) hq.sizeM) hq.size)
    exact .ends (.carry 2 1 _ (fun _ => by simp [Tape.tab]) .refl) fun _ => by stacks []
  have asked : InFrame Γ V M (fun i => (tab []).put 1 (seg (enc (q i)))) ans
      (fun i (a : Hid (A i (q i))) => (tab []).put 1 (seg (enc a.val)))
      fun i => (ask (S := S i ⊞ bigSig (Q i) (A i)) (.inr (q i))).bind fun a : A i (q i) => .pure ⟨a⟩ := by
    refine (InFrame.ask (L := fun _ => tab []) (ans := ans) (q := fun i => .inr (q i)) (.const ((nil ⫶ nil) ⫶ nil))
      ⟨_, .const 1, fun _ _ _ => le_rfl⟩ (.putSeg .nil 1 hq.sizeM)).refineHid (fun _ a => a.val) (.const 1) ?_
    exact fun _ => .of_le fun _ _ _ _ _ _ _ => le_rfl
  let Δ := Γ.hid (fun i => A i (q i)) fun i a => ans i (.inr (q i)) a
  have read : Errand Δ (fun p => V p.1) (fun p => M p.1) (fun p => (tab []).put 1 (seg (enc p.2.1.val)))
      (fun p => tab [laid (enc p.2.1.val).prefixCode]) (fun p => m p.1 p.2.1.val) fun p => p.2.1 := by
    refine .fit (.within ?_ (.putSeg .nil 1 room.var) room.var) (.of_nat hU.weaken fun p => time _ _ p.2.2)
    refine .of_enc (b := fun _ => ()) ?_ fun _ => rfl
    exact .ends (.shift 1 0 _ (fun _ => by simp [Tape.tab]) .refl) fun _ => by stacks []
  have whole := InFrame.after posed
    (asked.thenHid (f := fun _ => Hid.mk) (L'' := fun _ a => tab [laid (enc a.val).prefixCode]) read)
  refine .mk (whole.refineHid (fun _ b => b) (.const 1) fun _ => .of_le fun _ _ _ _ _ _ _ => by exact le_rfl)
    ⟨_, hP.max hU, fun i => .callBig ((size i).trans (Nat.mul_le_mul_right _ (le_max_left ..)))
      fun a o => (time i a o).trans (Nat.mul_le_mul_right _ (le_max_right ..))⟩ (room.mono fun _ _ => out_callBig)
    ⟨_, hB.max (.const 3), fun i _ o => asked_callBig o ▸ ⟨le_max_right .., ?_⟩⟩
  exact (fits i).trans (scale_mono (le_max_left ..) _)

/-- A call whose answer `a` is about as long as `size a`. -/
theorem call_of_fit {α : Γ.ι → Type} [∀ i, Enc (α i)] {a : ∀ i, α i}
    {ans : ∀ i, AllowedAnswers (S i ⊞ bigSig (α i) fun _ => β i)} {size : ∀ i, β i → ℕ} (query : Lng Γ V N M a)
    (time : Fit (Γ.hid β fun i => ans i (.inr (a i))) (fun p => size p.1 p.2.1.val) fun p => leafCount p.2.1.val)
    (room : Fit (Γ.hid β fun i => ans i (.inr (a i))) (fun p => M p.1) fun p => leafCount p.2.1.val) :
    Big Γ V M ans fun i => Alg.callBig (A := fun _ => β i) (N i) (a i) (size i) := by
  obtain ⟨K, hK, le⟩ := time.of_hid
  exact .call query ⟨K, hK, fun i y hy => mod_cast le ⟨i, ⟨y⟩, hy⟩⟩ (.of_hid room)

/-- A long value is recorded, in linear time. -/
theorem noteLong {v : Γ.ι → BinaryTree} {ans : ∀ i, AllowedAnswers (S i)} (h : Lng Γ V N M v) :
    Big Γ V M ans fun i => .after (N i) (.note (v i)) := by
  have posed : Errand Γ V M (fun _ => tab []) (fun i => (tab []).put 1 (cur (v i))) N fun _ => () := by
    refine (h.onto 2 .nil).seq (.fit (.within ?_ (.putSeg .nil 2 h.sizeM) h.sizeM) h.size)
    exact .ends (.turnSeg 2 v 1 (fun _ => by simp [Tape.tab]; rfl) .refl) fun _ => by stacks []
  have recorded := InFrame.after posed ((InFrame.stamp (ans := ans) h.size).last (f := fun _ => Hid.mk)
    (L'' := fun _ b => tab [laid (enc b.val).prefixCode])
      (.within (.of_enc (.ends (.write 0 (v := fun _ => enc ()) (.const _))
      fun _ => by stacks []) fun _ => rfl) .nil (.const 0)))
  refine ⟨recorded.refineHid (fun _ b => b) (.const 3) fun i ω _ E x f μ _ => ?_,
    ⟨_, .const 1, fun i => .of_bound (fun _ o => (asked_after.1 o).elim) fun _ _ => le_rfl⟩, .of_small .unit,
    ⟨_, .const 0, fun _ _ o => (asked_after.1 o).elim⟩⟩
  simp only [wp_bind, wp_after_apply]
  refine le_add_left ((add_assoc ..).ge.trans (add_le_add_left ?_ _))
  calc _ = (N i + 1) * (2 * x) := by ring
    _ ≤ _ := by gcongr; norm_num

/-- Calls with short queries and answers are answered by long computations, which do not see the long objects. -/
theorem answer {t : ∀ i, Alg (S i ⊞ S' i) (β i)} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    (ht : Big Γ V M (fun i => (ans i).add (ans' i)) t)
    (hh : Big (Γ.query S' fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q)) (fun _ => []) (fun p => M p.1)
      (fun p => ans p.1) fun p => h p.1 p.2.1)
    (short : ∀ i q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → SigBig.Small q)
    (small : Small (Γ.query S' fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q)) (fun p => (S' p.1).Answer p.2.1)
      fun p => ans' p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → (h i q).Sure (ans i) (ans' i q)) :
    Big Γ V M ans fun i => (t i).answer (h i) := by
  obtain ⟨A, hA, asks⟩ := ht.asks
  have queries i q (o : (t i).Asked ((ans i).add (ans' i)) (.inr q)) : (InterfaceCode.q q).size ≤ A i :=
    (Nat.le_add_left ..).trans (asks i _ o).1
  let Δ := Γ.query S' fun i q => ((t i).bind fun b => .pure (Hid.mk b)).Asked ((ans i).add (ans' i)) (.inr q)
  have handler : InFrame Δ (fun _ => []) (fun p => M p.1) (fun p => tab [[], SigBig.q p.2.1]) (fun p => ans p.1)
      (fun p a => tab [[], SigBig.a p.2.1 a]) fun p => h p.1 p.2.1 := by
    have loaded := (hh.toShort (small.mono fun p => sure p.1 p.2.1 p.2.2)).le (Δ := Δ)
      (Ctx.Le.refl.ext.cut .var fun p => asked_hid p.2.2)
    refine (loaded.starts fun p => ?_).ends fun p a _ => ?_
    · rw [(short _ _ (asked_hid p.2.2)).1]; stacks []
    · rw [(short _ _ (asked_hid p.2.2)).2]; stacks []
  have whole := ht.run.answer ⟨A, hA, fun i q o => queries i q (asked_hid o)⟩ handler
    fun i q o => sure i q (asked_hid o)
  exact ⟨whole, ht.pays.map₂ (hh.pays_ext ⟨A, hA, queries⟩) (fun i _ _ pays pays' => pays.answer_asked
      (fun q o => (pays' q o).of_le fun _ _ => Nat.zero_le _) (sure i)) .add,
    ht.fitAll.imp fun i _ fits => Sure.answer_asked fits (sure i),
    ht.asks.map₂ (hh.asks_ext ⟨A, hA, queries⟩) (fun i _ _ asks => asks.answer_fits (sure i)) .max⟩

variable {Q : Γ.ι → Type} {A : ∀ i, Q i → Type} [∀ i, Enc (Q i)] [∀ i q, Enc (A i q)]
  {cor : ∀ i, AllowedAnswers (bigSig (Q i) (A i))}

/-- The query on the stack `2` is removed, the result goes from the stack `3` to the stack `1`. -/
private theorem hand_back {q a : Γ.ι → BinaryTree} : Move Γ (fun i => (tab [[], [], seg (q i)]).put 3 (seg (a i)))
    (fun i => tab [[], seg (a i)]) (fun i => (q i).size + (a i).size) fun _ => () := by
  refine .seq (.dropSeg 2 q (fun _ => by simp [Tape.tab]) (.of_le .refl fun _ => le_self_add)) ?_
  exact .ends (.carry 3 1 a (fun _ => by simp [Tape.tab]) (.of_le .refl fun _ => le_add_self)) fun _ => by stacks []

/-- The query is moved to the stack `2`, the result is written on the stack `3` and moved to the stack `1`. -/
private theorem handles {h : ∀ i, ∀ q : Q i, Alg (S i) (A i q)} {ok : ∀ i, Q i → Prop}
    (hh : Big (Γ.hid Q ok) (fun p => [enc p.2.1.val]) (fun p => M p.1) (fun p => ans p.1) fun p => h p.1 p.2.1.val)
    (room : FitAll Γ M Q ok) : Handles Γ M ans ok fun i q => after (leafCount q) (h i q) := by
  obtain ⟨P, hP, pays⟩ := hh.pays
  have low : Shallow (Γ.hid Q ok) (fun p => M p.1) fun p => tab [[], [], seg (enc p.2.1.val)] :=
    .tab room.var.seg fun _ => by simp
  have moved : Errand (Γ.hid Q ok) (fun _ => []) (fun p => M p.1) (fun p => tab [[], seg (enc p.2.1.val)])
      (fun p => tab [[], [], seg (enc p.2.1.val)]) (fun p => leafCount p.2.1.val) fun _ => () := by
    refine .within ?_ (.tab room.var.seg fun _ => by simp) room.var
    exact .ends (.carry 1 2 _ (fun _ => by simp [Tape.tab]) .refl) fun _ => by stacks []
  have run := hh.onto (V := fun _ => []) (W := fun _ => [_]) [2] 3 (fun _ => .cons rfl .nil) low
  have back := hand_back.within (V := fun _ => []) (low.weaken.putSeg 3 hh.fitAll.var)
    (room.var.weaken.add hh.fitAll.var)
  have whole :
      Handles Γ M ans ok fun i q => after (leafCount q) ((h i q).bind fun a => charge (leafCount q + leafCount a) a) :=
    .after moved (run.thenHid (Γ := Γ.hid Q ok) (γ := fun p => (bigSig (Q p.1) (A p.1)).Answer p.2.1.val)
      (n := fun p (a : A p.1 p.2.1.val) => leafCount p.2.1.val + leafCount a) (f := fun _ a => a)
      (L'' := fun p (a : A p.1 p.2.1.val) => tab [[], seg (enc a)]) (.of_enc back fun _ => rfl))
  exact whole.paid (hP.add (.const 2)) fun p => (pays p).refines_handler

/-- The time for reading a long query is paid by the caller. -/
private theorem answer_handles {t : ∀ i, Alg (S i ⊞ bigSig (Q i) (A i)) (β i)} {h : ∀ i, ∀ q : Q i, Alg (S i) (A i q)}
    (ht : Big Γ V M (fun i => (ans i).add (cor i)) t)
    (hh : Handles Γ M ans (fun i (q : Q i) => (t i).Asked ((ans i).add (cor i)) (.inr q)) fun i q =>
      after (leafCount q) (h i q))
    (sure : ∀ i q, (t i).Asked ((ans i).add (cor i)) (.inr q) → (h i q).Sure (ans i) (cor i q))
    (pays : Γ.Bdd fun i L => ∀ q, (t i).Asked ((ans i).add (cor i)) (.inr q) → (h i q).Pays (ans i) L fun _ => 0)
    (asks : Γ.Bdd fun i L => ∀ q, (t i).Asked ((ans i).add (cor i)) (.inr q) →
      (h i q).Asks (ans i) (QueryFits L (M i))) :
    Big Γ V M ans fun i => (t i).answer (S' := bigSig (Q i) (A i)) (h i) := by
  obtain ⟨_, hK, caller⟩ := ht.pays
  let Δ := Γ.query (fun i => bigSig (Q i) (A i)) fun i q =>
    ((t i).bind fun b => .pure (Hid.mk b)).Asked ((ans i).add (cor i)) (.inr q)
  have outer : Δ.Le Γ (·.1) := Ctx.Le.refl.ofQuery
  have whole := ht.run.answer (S' := fun i => bigSig (Q i) (A i)) (h := fun i (q : Q i) => after (leafCount q) (h i q))
    ⟨_, .const 1, fun _ _ _ => le_rfl⟩ (hh.le (outer.hide (fun p => p.2.1) fun p => asked_hid p.2.2))
    fun i q o a e => sure i q (asked_hid o) a (out_after.1 e)
  have paid i := (caller i).refines_answer (S' := bigSig (Q i) (A i)) (len := fun q : Q i => leafCount q)
    (fun q : Q i => size_le_length_seg (enc q)) (sure i)
  exact ⟨whole.refineHid (fun _ b => b) (hK.add (.const 2)) fun i ω _ E x f => paid i ω _ E x fun a => f ⟨a⟩,
    ht.pays.map₂ pays (fun i _ _ own other => own.answer_asked (S' := bigSig (Q i) (A i)) other (sure i)) .add,
    ht.fitAll.imp fun i _ fits => Sure.answer_asked (S' := bigSig (Q i) (A i)) fits (sure i),
    ht.asks.map₂ asks (fun i _ _ own => own.answer_fits (S' := bigSig (Q i) (A i)) (sure i)) .max⟩

/-- A long query that fits is not longer than the memory. -/
private theorem leafCount_le_of_fits {S : Interface} [InterfaceCode S] [SigBig S] {Q : Type} {A : Q → Type} [Enc Q]
    [∀ q, Enc (A q)] {q : Q} {K : ℕ} {M : ℕ∞} (h : QueryFits (S := S ⊞ bigSig Q A) K M (.inr q)) :
    (leafCount q : ℕ∞) ≤ K * (M + 1) :=
  le_trans (Nat.cast_le.2 (size_le_length_seg (enc q))) h.2

/-- Recursion of depth at most `D`. -/
theorem fix {body : ∀ i q, Alg (S i ⊞ bigSig (Q i) (A i)) (A i q)} {ok : ∀ i, Q i → Prop} (rank : ∀ i, Q i → ℕ)
    {D : Γ.ι → ℕ} (hD : PBd Γ D) (le : ∀ i q, ok i q → rank i q < D i)
    (hb : Big (Γ.hid Q ok) (fun p => [enc p.2.1.val]) (fun p => M p.1) (fun p => (ans p.1).add (cor p.1))
      fun p => body p.1 p.2.1.val)
    (calls : ∀ i q, ok i q → ∀ q', (body i q).Asked ((ans i).add (cor i)) (.inr q') → ok i q' ∧ rank i q' < rank i q)
    (sure : ∀ i q, ok i q → (body i q).Sure ((ans i).add (cor i)) (cor i q)) :
    Big (Γ.hid Q ok) (fun p => [enc p.2.1.val]) (fun p => M p.1) (fun p => ans p.1)
      fun p => unroll (body p.1) (D p.1) p.2.1.val := by
  replace hD : PBd Γ fun i => D i - 1 := hD.sub
  obtain ⟨K, hK, pays⟩ := hb.pays_ext .hid
  obtain ⟨L, hL, asks⟩ := hb.asks_ext .hid
  replace pays i q (o : ok i q) := pays i ⟨q⟩ o
  replace asks i q (o : ok i q) := asks i ⟨q⟩ o
  let good i (q : Q i) := ok i q ∧ (leafCount q : ℕ∞) ≤ L i * (M i + 1)
  have fits : FitAll Γ M Q good := ⟨L, hL, fun _ _ h => h.2⟩
  have called i q (o : ok i q) q' (o' : (body i q).Asked ((ans i).add (cor i)) (.inr q')) :
      good i q' ∧ rank i q' < rank i q :=
    ⟨⟨(calls i q o q' o').1, leafCount_le_of_fits (asks i q o _ o')⟩, (calls i q o q' o').2⟩
  have lower i q (o : ok i q) q' (o' : (body i q).Asked ((ans i).add (cor i)) (.inr q')) : rank i q' < D i - 1 := by
    have := (calls i q o q' o').2
    have := le i q o
    omega
  have level : Handles Γ M (fun i => (ans i).add (cor i)) good fun i q => after (leafCount q) (body i q) :=
    handles (hb.le (Δ := Γ.hid Q good) (Ctx.Le.refl.ext.hide (fun p => p.2.1.val) fun p => And.left p.2.2)) fits
  have levels : Handles Γ M ans (fun i q => good i q ∧ rank i q < D i - 1)
      fun i q => after (leafCount q) (unroll (body i) (D i - 1) q) := by
    refine (level.fix (rank := rank) hD fits (fun i q o q' o' => called i q o.1 q' (asked_after.1 o'))
      fun i q o b e => sure i q o.1 b (out_after.1 e)).paid ((hD.mul (hK.add (.const 1))).add (.const 1)).weaken ?_
    rintro ⟨i, q, ⟨hq, -⟩, deep⟩
    exact refines_unroll (calls i) (sure i) (pays i) _ _ hq deep
  have unfold (p : (Γ.hid Q ok).ι) : (body p.1 p.2.1.val).answer (S' := bigSig (Q p.1) (A p.1))
      (unroll (body p.1) (D p.1 - 1)) = unroll (body p.1) (D p.1) p.2.1.val := by
    obtain ⟨k, e⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt (le _ _ p.2.2))
    rw [e]; rfl
  refine congr (answer_handles (Γ := Γ.hid Q ok) (Q := fun p => Q p.1) (A := fun p => A p.1) (cor := fun p => cor p.1)
    (h := fun p => unroll (body p.1) (D p.1 - 1)) hb ?_ ?_ ⟨_, (hD.mul hK).weaken, ?_⟩ ⟨_, hL.weaken, ?_⟩) unfold
  · let Δ := (Γ.hid Q ok).hid (fun p => Q p.1) fun p q => (body p.1 p.2.1.val).Asked ((ans p.1).add (cor p.1)) (.inr q)
    refine levels.le (Ctx.Le.refl.ext.ext.hide (Δ := Δ) (fun p => p.2.1.val) ?_)
    rintro ⟨⟨i, q, hq⟩, q', asked⟩
    exact ⟨(called i _ hq _ asked).1, lower i _ hq _ asked⟩
  all_goals
    rintro ⟨i, q, hq⟩ q' asked
    have hq' : ok i q' := (calls i _ hq q' asked).1
    have deep : rank i q' < D i - 1 := lower i _ hq q' asked
  · exact ((Descends.of_calls (calls i) (sure i)).recurse hq' deep).sure
  · exact pays_unroll (calls i) (sure i) (pays i) _ q' hq' deep
  · refine (((Descends.of_calls (calls i) (sure i)).and_asks fun q o q' o' => ?_).recurse
      hq' deep).asks
    exact (asks i q o (.inl q') o').imp_left (Nat.le_add_left ..).trans

end Big

end QL
