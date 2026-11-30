/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Linked
public import QL.Given.Interp.Proc
public import QL.Machine.Recorded.Stopped
import QL.Run.Texts.Mimic
import Crypto.Words.Memory
import QL.Machine.Table.Cost
import QL.Machine.Recorded.StoppedLaw

/-! # The interpreter runs any classical program for a number of steps -/

public section

open scoped ENNReal

namespace QL.ProgramTable

open Crypto Prog Alg Machine

/-- An answer as `step` takes it, and the steps in which it was found. -/
abbrev Answer : Type := (ℕ × List Crypto.Word) × ℕ

section
variable {Ω β : Type} {ar : Arity Ω Empty} {S : Interface}

/-- The answer to the call of `o` with the query at `v`; its steps have to be among those that are left. -/
private def reply (h : ∀ o, BitVec (ar.inLen o) → ℕ → Alg S (Option (BitVec (ar.outLen o) × ℕ))) (o : Ω)
    (C : Memory) (v left : ℕ) : Alg S (Option Answer) :=
  (h o (readBits C.word v _) left).bind fun r =>
    .pure ((r.filter (·.2 ≤ left)).map fun r => ((words (ar.inLen o), toWords r.1), r.2))

variable (ar) (answer : Ω → Memory → ℕ → ℕ → Alg S (Option Answer)) (name : ℕ → Option Ω) (T : Table) (M m D : ℕ)

/-- A transition of `k` steps, for which `t` obtains the answer; the state holds the number of steps that are left. -/
private def pay (p : Config × ℕ) (k : ℕ) (t : Alg S (Option Answer)) : Alg S ((Config × ℕ) ⊕ Option β) :=
  if p.2 < k then .pure (.inr none) else
    t.bind fun a => .pure (a.elim (.inr none) fun a => .inl (step T M a.1 p.1, p.2 - k - a.2))

/-- The call of the name with the number `x.1`; `none` is the recorder. -/
private def outer (p : Config × ℕ) (x : ℕ × ℕ) : Alg S ((Config × ℕ) ⊕ Option β) :=
  if (name x.1).isNone then
    pay T M p 1 ((note (enc (readBits p.1.S.word x.2 64).toNat)).bind fun _ =>
      .pure (some ((words 64, toWords (0 : BitVec 0)), 0)))
  else pay T M p ((name x.1).elim 0 (callCost ar))
    ((name x.1).elim (.pure none) (answer · p.1.S x.2 (p.2 - (name x.1).elim 0 (callCost ar))))

/-- The store instructions. -/
private def storing : List Kind := [.const, .op, .aget, .ld, .aset, .aadd, .asub, .acopy, .ald, .st]

/-- The register that the next instruction assigns, or whose address it writes to. -/
private def Config.assignee (s : Config) : ℕ := (s.ins T).elim 0 fun i => if i.kind ∈ storing then i.a else 0

/-- What is recorded when the state `p` is reached and `r` was assigned; `D` steps are left besides those in `p`. -/
private def report (r : ℕ) (p : Config × ℕ) : ℕ × List ℕ :=
  (p.2 + D, [p.1.pc, (p.1.S.reg r).toNat, p.1.S.areg r, (p.1.S.word (p.1.S.areg r)).toNat])

/-- A transition that is no call. -/
private def inner (p : Config × ℕ) : Alg S ((Config × ℕ) ⊕ Option β) :=
  (pay T M p (p.1.cost T) (.pure (some ((0, []), 0)))).bind fun next =>
    (next.getLeft?.elim (.pure ()) fun p' => note (enc (report D (p.1.assignee T) p'))).bind fun _ => .pure next

open Classical in
/-- A transition; at the end, the output and the steps that are left. -/
private noncomputable def round (p : Config × ℕ) : Alg S ((Config × ℕ) ⊕ Option (BitVec m × ℕ)) :=
  if p.1.Fin T then .pure (.inr (some (p.1.out T m, p.2 + D))) else
    (p.1.pending T).elim (inner T M D p) (outer ar answer name T M p)

variable {ar answer name T M m D} [DecidableEq Ω] {num : Ω → ℕ} {ans : AllowedAnswers S}

private theorem Sim.assignee {Ω : Type} {num : Ω → ℕ} {c : Control Ω Empty Unit} {s plan} (h : Sim T num 0 c s plan) :
    Machine.assignee c.a = s.assignee T := by
  obtain ⟨_, act, -⟩ := h
  have ins := act.ins
  rw [Machine.assignee, Config.assignee, act.pc]
  rcases e : c.a.prog.at? s.pc with _ | i <;> rw [e, Option.elim] at ins
  · rw [ins, Option.elim]
  obtain ⟨_, _, ins, -⟩ := ins
  rw [ins, Option.elim]
  rcases i with u | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _
  case atom => cases u <;> rfl
  all_goals rfl

section
variable {left : ℕ} {c : Control (Adjoin Ω) Empty Unit}

variable (ar D left c) in
/-- With `left + D` steps the run is stopped where it is stopped with `left` steps. -/
private def Spare : Prop := D = 0 ∨ IsEmpty Ω ∧ ∃ fuel, (brokenOff ar 0 fuel left c).Total

omit [DecidableEq Ω]

private theorem Spare.silent (spare : Spare ar D left c) (busy : ¬c.Final) {r} (e : c.next (Rec ar) 0 = .done r) :
    (left + D < r.2 ↔ left < r.2) ∧ Spare ar D (left - r.2) r.1 := by
  obtain rfl | ⟨none, _ | fuel, total⟩ := spare
  · exact ⟨.rfl, .inl rfl⟩
  · exact (Comp.not_all_abort _ total).elim
  rw [brokenOff_silent busy e] at total
  split at total
  exacts [(Comp.not_all_abort _ total).elim, ⟨by omega, .inr ⟨none, _, total⟩⟩]

private theorem Spare.record (spare : Spare ar D left c) (busy : ¬c.Final) {x} {k : _ → _}
    (e : c.next (Rec ar) 0 = .ask (.call none) x fun a => .done (k a)) :
    (left + D < 1 ↔ left < 1) ∧ ∀ a, Spare ar D (left - 1) (k a).1 := by
  obtain rfl | ⟨none, _ | fuel, total⟩ := spare
  · exact ⟨.rfl, fun _ => .inl rfl⟩
  · exact (Comp.not_all_abort _ total).elim
  rw [brokenOff_call busy e, Option.elim] at total
  split at total
  exacts [(Comp.not_all_abort _ total).elim, ⟨by omega, fun a => .inr ⟨none, _, total.next a⟩⟩]

end

section
variable (hd : ∀ o, name (o.elim 0 (num · + 1)) = o) {left : ℕ} {c : Control (Adjoin Ω) Empty Unit} {s : Config}
  (sim : Sim T (·.elim 0 (num · + 1)) 0 c s (.laid T)) (due : s.due ≤ M) (room : 64 * left ≤ M)

/-- The state `s'` of the interpreter stands for `c'`. -/
private abbrev InStep (num : Ω → ℕ) (T : Table) (M : ℕ) (c' : Control (Adjoin Ω) Empty Unit) (s' : Config) : Prop :=
  Sim T (·.elim 0 (num · + 1)) 0 c' s' (.laid T) ∧ s'.due ≤ M

omit [DecidableEq Ω]
include sim

private theorem round_final (final : c.Final) :
    round ar answer name T M m D (s, left) = .pure (.inr (some (c.C.result m, left + D))) := by
  have ⟨_, _, _, store, _⟩ := sim
  rw [round, ite_eq_left (sim.final.1 final), Config.out, ite_eq_left (sim.final.1 final), Store.result, store.a,
    store.m]

include hd due

include room in
private theorem round_silent (busy : ¬c.Final) {r} (e : c.next (Rec ar) 0 = .done r) : 0 < r.2 ∧ ∃ s',
    (¬left < r.2 → InStep num T M r.1 s') ∧ Same ans (round ar answer name T M m D (s, left))
      (if left < r.2 then .pure (.inr none) else
        (note (enc (left - r.2 + D, glance r.1 (Machine.assignee c.a)))).bind fun _ =>
          .pure (.inl (s', left - r.2))) := by
  obtain ⟨pending, follows⟩ := sim.silent hd due e
  have path : (c.next (Rec ar) 0).Path [] r := e ▸ .done r
  have cost : r.2 = s.cost T := sim.cost busy pending path
  have need : s.need T ≤ 64 * r.2 := sim.need_le path
  refine ⟨cost ▸ s.cost_pos T, _, fun _ => ⟨follows (by omega), due_step due (by omega)⟩, ?_⟩
  rw [round, ite_eq_right (mt sim.final.2 busy), pending, Option.elim, inner, pay, ← cost]
  dsimp only
  split
  · exact fun _ _ _ _ _ _ _ => rfl
  have ⟨_, act, _, store, _⟩ := follows (by omega)
  rw [glance, act.pc, store.r, store.a, store.m, sim.assignee]
  exact fun _ _ _ _ _ _ _ => rfl

private theorem round_record (busy : ¬c.Final) {x} {k : _ → _}
    (e : c.next (Rec ar) 0 = .ask (.call none) x fun a => .done (k a)) : ∃ s',
    (¬left < 1 → InStep num T M (k (0 : BitVec 0)).1 s') ∧ Same ans (round ar answer name T M m D (s, left))
      (if left < 1 then .pure (.inr none) else
        (note (enc (BitVec.toNat (w := 64) x))).bind fun _ => .pure (.inl (s', left - 1))) := by
  obtain ⟨j, v, pending, named, rfl, need, follows⟩ := sim.asked hd due e
  refine ⟨_, fun _ => ⟨follows 0, due_step due (by omega)⟩, ?_⟩
  rw [round, ite_eq_right (mt sim.final.2 busy), pending, Option.elim, outer]
  dsimp only
  rw [named, ite_eq_left Option.isNone_none, pay]
  split <;> exact fun _ _ _ _ _ _ _ => rfl

private theorem round_call (busy : ¬c.Final) {o q} {k : _ → _}
    (e : c.next (Rec ar) 0 = .ask (.call (some o)) q fun a => .done (k a)) : ∃ v, q = readBits s.S.word v _ ∧
    (¬left < callCost ar o → ∀ a, InStep num T M (k a).1 (step T M (words (ar.inLen o), toWords a) s)) ∧
    round ar answer name T M m D (s, left) = if left < callCost ar o then .pure (.inr none) else
      (answer o s.S v (left - callCost ar o)).bind fun a =>
        .pure (a.elim (.inr none) fun a => .inl (step T M a.1 s, left - callCost ar o - a.2)) := by
  obtain ⟨j, v, pending, named, rfl, need, follows⟩ := sim.asked hd due e
  have : 0 < callCost ar o := ar.askCost_pos (.inl o)
  refine ⟨v, rfl, fun _ a => ⟨follows a, due_step due (by omega)⟩, ?_⟩
  rw [round, ite_eq_right (mt sim.final.2 busy), pending, Option.elim, outer]
  dsimp only
  rw [named, ite_eq_right nofun, pay]
  rfl

end

private theorem lags_carriedOn {h} (hd : ∀ o, name (o.elim 0 (num · + 1)) = o) {fuel left : ℕ}
    {c : Control (Adjoin Ω) Empty Unit} {s} (follows : InStep num T M c s) (sober : Sober c) (room : 64 * left ≤ M)
    (enough : left < fuel) (spare : Spare ar D left c) :
    Lags ans (.loop (round ar (reply (ar := ar) h) name T M m D) (s, left)) (carriedOn h m fuel (left + D) c) := by
  induction fuel generalizing left c s with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨sim, due⟩ := follows
    refine .loop ?_
    by_cases final : c.Final
    · rw [carriedOn_final final, round_final sim final]
      exact Lags.refl.same .pure_bind
    have paid {k} (le : ¬left < k) : left + D - k = left - k + D := by omega
    obtain ⟨r, e, next⟩ | ⟨_ | o, q, k, e, next⟩ := sober.next (ar := recording ar)
    · obtain ⟨pos, s', later, same⟩ := round_silent hd sim due room final e
      obtain ⟨stop, spare⟩ := spare.silent final e
      refine .same ?_ (same.bind fun _ _ => .refl)
      rw [carriedOn_silent sober final e, if_congr stop rfl rfl]
      split
      · exact Lags.refl.same .pure_bind
      rw [paid ‹_›]
      exact (Lags.bind fun _ _ => ih (later ‹_›) next (by omega) (by omega) spare).same fun _ _ _ _ _ _ _ => rfl
    · obtain ⟨s', later, same⟩ := round_record hd sim due final e
      obtain ⟨stop, spare⟩ := spare.record final e
      refine .same ?_ (same.bind fun _ _ => .refl)
      rw [carriedOn_record sober final e next, if_congr stop rfl rfl]
      split
      · exact Lags.refl.same .pure_bind
      rw [paid ‹_›]
      exact (Lags.bind fun _ _ => ih (later ‹_›) (next _) (by omega) (by omega) (spare _)).same
        fun _ _ _ _ _ _ _ => rfl
    · obtain rfl : D = 0 := spare.resolve_right fun none => none.1.elim o
      obtain ⟨v, rfl, later, same⟩ := round_call hd sim due final e
      have : 0 < callCost ar o := ar.askCost_pos (.inl o)
      rw [same, add_zero, carriedOn_call sober final e next]
      split
      · exact Lags.refl.same .pure_bind
      refine .same (.bind ?_) (Same.assoc.trans Same.assoc)
      rintro (_ | a) -
      · exact Lags.refl.same fun _ _ _ _ _ _ _ => rfl
      refine .same ?_ .pure_bind
      by_cases late : left - callCost ar o < a.2
      · rw [Option.filter_some_neg (by simpa), Option.elim_some (a := a), ite_eq_left late]
        exact Lags.refl.same fun _ _ _ _ _ _ _ => rfl
      · rw [Option.filter_some_pos (by simpa using late), Option.elim_some (a := a), ite_eq_right late]
        exact (ih (left := left - callCost ar o - a.2) (later ‹_› a.1) (next _) (by omega) (by omega)
          (.inl rfl)).same fun _ _ _ _ _ _ _ => rfl

omit [DecidableEq Ω]

private theorem out_pay {p k t p'} (o : (pay (β := β) T M p k t).Out ans (.inl p')) :
    ∃ a, t.Out ans (some a) ∧ k ≤ p.2 ∧ p' = (step T M a.1 p.1, p.2 - k - a.2) := by
  unfold pay at o
  split at o
  · cases o
  obtain ⟨_ | a, o, ⟨⟩⟩ := o
  exact ⟨a, o, by omega, rfl⟩

variable (answer ans M) in
/-- Queries and answers have at most `M` words. -/
private def Narrow : Prop := ∀ o C v left a, (answer o C v left).Out ans (some a) → a.1.1 ≤ M ∧ a.1.2.length ≤ M

private theorem narrow_reply {h} (wide : ∀ o, ar.inLen o ≤ M ∧ ar.outLen o ≤ M) :
    Narrow (reply (ar := ar) h) M ans := by
  rintro o C v left _ ⟨_, -, e⟩
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 e.symm
  exact ⟨(words_le _).trans (wide _).1, (length_toWords r.1).trans_le ((words_le _).trans (wide _).2)⟩

private theorem out_round (narrow : Narrow answer M ans) (pos : 0 < M) {p p'}
    (o : (round ar answer name T M m D p).Out ans (.inl p')) :
    ∃ a left, a.1 ≤ M ∧ a.2.length ≤ M ∧ left < p.2 ∧ p' = (step T M a p.1, left) := by
  unfold round at o
  split at o
  · cases o
  rcases pending : p.1.pending T with _ | x <;> rw [pending] at o
  · obtain ⟨_, paid, _, -, ⟨⟩⟩ := o
    obtain ⟨_, ⟨⟩, le, rfl⟩ := out_pay paid
    exact ⟨(0, []), _, M.zero_le, M.zero_le, by have := p.1.cost_pos T; omega, rfl⟩
  rw [Option.elim, outer] at o
  split at o
  · obtain ⟨_, ⟨_, -, ⟨⟩⟩, le, rfl⟩ := out_pay o
    exact ⟨(1, []), _, pos, M.zero_le, by omega, rfl⟩
  · obtain ⟨a, answered, le, rfl⟩ := out_pay o
    rcases named : name x.1 with _ | o <;> simp only [named, Option.elim] at answered le ⊢
    · cases answered
    have : 0 < callCost ar o := ar.askCost_pos (.inl o)
    exact ⟨_, _, (narrow _ _ _ _ _ answered).1, (narrow _ _ _ _ _ answered).2, by omega, rfl⟩

end

section
variable {Ω : Type} {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ar : Γ.ι → Arity Ω Empty}

variable {name : ℕ → Option Ω} {T : Γ.ι → Table} {M m k D n : Γ.ι → ℕ} {p : Γ.ι → Config × ℕ}

variable (Γ ans ar name) in
/-- Given the number of a name, the recorder (`none`) is recognized and the steps of the call are computed; given also
the store, the place of the query and the steps that are left, at most `n`, the call is answered in polynomial time. -/
private structure Metered (answer : ∀ i, Ω → Memory → ℕ → ℕ → Alg (S i) (Option Answer)) (n : Γ.ι → ℕ) : Prop where
  records : Poly (Γ.ext (fun _ => ℕ) fun _ _ => True) fun p => (name p.2.1).isNone
  cost : Poly (Γ.ext (fun _ => ℕ) fun _ _ => True) fun p => (name p.2.1).elim 0 (callCost (ar p.1))
  reply : Brisk (Γ.ext (fun _ => (ℕ × Memory × ℕ) × ℕ) fun i x => x.2 ≤ n i) (fun p => ans p.1)
    fun p => (name p.2.1.1.1).elim (.pure none) (answer p.1 · p.2.1.1.2.1 p.2.1.1.2.2 p.2.1.2)

local_rules [weaken] Metered

/-- The coin and one oracle; the recorder has the number `0`. -/
private theorem metered_ask {W : Γ.ι → ℕ}
    {h : ∀ i o, BitVec ((oracleAndCoin (W i)).inLen o) → ℕ →
      Alg (S i) (Option (BitVec ((oracleAndCoin (W i)).outLen o) × ℕ))} (hW : PolyU Γ W)
    (coin : Brisk (Γ.ext (fun _ => ℕ) fun i left => left ≤ n i) (fun p => ans p.1)
      fun p => h p.1 none (0 : BitVec 0) p.2.1)
    (query : Brisk (Γ.ext (fun i => BitVec (W i) × ℕ) fun i x => x.2 ≤ n i) (fun p => ans p.1)
      fun p => h p.1 (some none) p.2.1.1 p.2.1.2) :
    Metered Γ ans (fun i => oracleAndCoin (W i)) (fun j => if j = 0 then none else some (askName (j - 1)))
      (fun i => reply (h i)) n := by
  let Δ := Γ.ext (fun _ => (ℕ × Memory × ℕ) × ℕ) fun i x => x.2 ≤ n i
  have call : Poly Δ fun p => p.2.1 := .var
  have tossed : Brisk Δ (fun p => ans p.1) fun p => h p.1 none (0 : BitVec 0) p.2.1.2 :=
    coin.le (Ctx.Le.cut (Δ := Δ) Ctx.Le.refl.ext call.snd fun p => p.2.2)
  have toss : Brisk Δ (fun p => ans p.1) fun p => reply (h p.1) none p.2.1.1.2.1 p.2.1.1.2.2 p.2.1.2 :=
    (tossed.bind (.pure ((Poly.var.option_filter (Poly.var.snd.nat_le call.snd.weaken.weaken)).option_map
      (((Poly.const (words 0)).mk (.toWords (.un_const 64) Poly.var.fst)).mk Poly.var.snd)))).congr
      fun p => congrArg (fun q => (h p.1 none q _).bind _) (Subsingleton.elim ..)
  have asked : Brisk Δ (fun p => ans p.1) fun p =>
      h p.1 (some none) (readBits p.2.1.1.2.1.word p.2.1.1.2.2 (W p.1)) p.2.1.2 :=
    query.le (Ctx.Le.cut (Δ := Δ) Ctx.Le.refl.ext
      ((poly_readBits call.fst.snd.fst call.fst.snd.snd hW.weaken).mk call.snd) fun p => p.2.2)
  have ask : Brisk Δ (fun p => ans p.1) fun p => reply (h p.1) (some none) p.2.1.1.2.1 p.2.1.1.2.2 p.2.1.2 :=
    asked.bind (.pure ((Poly.var.option_filter (Poly.var.snd.nat_le call.snd.weaken.weaken)).option_map
      ((hW.toPoly.weaken.weaken.weaken.words.mk (.toWords hW.weaken⁺ Poly.var.fst)).mk Poly.var.snd)))
  have wide : Poly (Γ.ext (fun _ => ℕ) fun _ _ => True) fun p => callCost (oracleAndCoin (W p.1)) (some none) :=
    ((hW.toPoly.words.nat_add hW.toPoly.words).nat_add (.const 2)).weaken
  have first {Δ : Ctx} {j : Δ.ι → ℕ} (hj : Poly Δ j) : Poly Δ fun i => j i - 1 = 0 :=
    (hj.nat_sub (.const 1)).nat_eq_zero
  let answer (o) (p : Δ.ι) := reply (h p.1) o p.2.1.1.2.1 p.2.1.1.2.2 p.2.1.2
  have either : Brisk Δ (fun p => ans p.1) fun p => if p.2.1.1.1 - 1 = 0 then answer none p else answer (some none) p :=
    .ite (first call.fst.fst) toss.weakenSub ask.weakenSub
  refine ⟨(Poly.ite' Poly.var.nat_eq_zero (.const true) (.const false)).congr fun p => ?_,
    (Poly.ite' Poly.var.nat_eq_zero (.const 0)
      (.ite' (first .var) (.const (callCost (oracleAndCoin 0) none)) wide)).congr
      fun p => ?_,
    (Feas.ite (t := fun _ => .pure none)
      (t' := fun p : Δ.ι => if p.2.1.1.1 - 1 = 0 then answer none p else answer (some none) p)
      call.fst.fst.nat_eq_zero (.pure .none) either.weakenSub).congr fun p => ?_⟩
  all_goals
    dsimp only [askName]
    split_ifs <;> rfl

variable {answer : ∀ i, Ω → Memory → ℕ → ℕ → Alg (S i) (Option Answer)} (hT : Poly Γ T) (hM : Poly Γ M)
  (hM' : PBd Γ M) (hp : Poly Γ p)
include hT hM hM' hp

private theorem brisk_pay {β : Γ.ι → Type} [∀ i, Enc (β i)] {t} (hk : Poly Γ k) (ht : Brisk Γ ans t) :
    Brisk Γ ans fun i => pay (β := β i) (T i) (M i) (p i) (k i) (t i) := by
  have next {R} : Poly (Γ.ext (fun _ => Option Answer) R) fun q =>
      (q.2.1.elim (.inr none) fun a => .inl (step (T q.1) (M q.1) a.1 (p q.1).1, (p q.1).2 - k q.1 - a.2) :
        (Config × ℕ) ⊕ Option (β q.1)) := by poly
  have paid : Brisk Γ ans fun i => (t i).bind fun a => .pure
      (a.elim (.inr none) fun a => .inl (step (T i) (M i) a.1 (p i).1, (p i).2 - k i - a.2) : _ ⊕ Option (β i)) :=
    ht.bind (.pure next)
  exact .ite (hp.snd.nat_lt hk) (.pure (.inr .none)) paid.weakenSub

private theorem brisk_outer {β : Γ.ι → Type} [∀ i, Enc (β i)] {x : Γ.ι → ℕ × ℕ} (hx : Poly Γ x)
    (hh : Metered Γ ans ar name answer n) (left : ∀ i, (p i).2 ≤ n i) :
    Brisk Γ ans fun i => outer (β := β i) (ar i) (answer i) name (T i) (M i) (p i) (x i) := by
  have store : Poly Γ fun i => (p i).1.S := by poly
  have record : Brisk Γ ans fun i => (note (enc (readBits (p i).1.S.word (x i).2 64).toNat)).bind fun _ =>
      .pure (some ((words 64, toWords (0 : BitVec 0)), 0)) :=
    .bind (.note (poly_readBits store hx.snd (.un_const 64)).bv_toNat.enc) (.pure (.const _))
  have number := Ctx.Le.refl.cut (P := fun _ _ => True) hx.fst fun _ => trivial
  have cost := hh.cost.le number
  have answered := hh.reply.le (Ctx.Le.refl.cut ((hx.fst.mk (store.mk hx.snd)).mk (hp.snd.nat_sub cost))
    fun i => (Nat.sub_le ..).trans (left i))
  exact .ite (hh.records.le number).eq_true (brisk_pay (β := β) hT hM hM' hp (.const 1) record).weakenSub
    (brisk_pay (β := β) hT hM hM' hp cost answered).weakenSub

private theorem brisk_inner {β : Γ.ι → Type} [∀ i, Enc (β i)] (hD : Poly Γ D) :
    Brisk Γ ans fun i => inner (β := β i) (T i) (M i) (D i) (p i) := by
  have kinds {Δ : Ctx} : Poly Δ fun _ => storing := .const _
  have register : Poly Γ fun i => (p i).1.assignee (T i) := by poly [Config.assignee]
  have said {Δ : Ctx} {D r : Δ.ι → ℕ} {p' : Δ.ι → Config × ℕ} (hD : Poly Δ D) (hr : Poly Δ r) (hp' : Poly Δ p') :
      Poly Δ fun i => report (D i) (r i) (p' i) := by poly [report]
  exact (brisk_pay hT hM hM' hp (by poly) (.pure (.const _))).bind (.bind (.option_elim Poly.var.sum_getLeft?
    (.pure (.const ())) (.note (said hD.weaken⁺ register.weaken⁺ .var).enc)) (.pure Poly.var.weaken))

private theorem brisk_round (hm : PolyU Γ m) (hD : Poly Γ D) (hh : Metered Γ ans ar name answer n)
    (left : ∀ i, (p i).2 ≤ n i) :
    Brisk Γ ans fun i => round (ar i) (answer i) name (T i) (M i) (m i) (D i) (p i) := by
  let β i := BitVec (m i) × ℕ
  classical
  have silent : Brisk Γ ans fun i => inner (β := β i) (T i) (M i) (D i) (p i) := brisk_inner hT hM hM' hp hD
  have busy : Brisk Γ ans fun i => ((p i).1.pending (T i)).elim (inner (β := β i) (T i) (M i) (D i) (p i))
      (outer (ar i) (answer i) name (T i) (M i) (p i)) :=
    .option_elim (by poly) silent.weakenSub (brisk_outer hT.weaken hM.weaken hM'.weaken hp.weaken .var
      hh.weaken fun q => left q.1)
  have output : Poly Γ fun i =>
      (.inr (some ((p i).1.out (T i) (m i), (p i).2 + D i)) : (Config × ℕ) ⊕ Option (β i)) := by poly
  exact .ite (by poly) (.pure output.weakenSub) busy.weakenSub

omit hT hM hM' hp

variable [DecidableEq Ω]

/-- Nothing is broken off the run of a program that halts in time. -/
theorem total_stopped {ar : Arity Ω Empty} {P : Prog Ω Empty} {ps input n m} (halts : HaltsWith ar P ps n input) :
    (stopped ar P ps input n m).Total := by
  have timely := (Tape.haltsWith_iff.1 halts).2.total
  rw [← silence_louder P] at halts ⊢
  rw [stopped_eq halts le_rfl, output]
  exact ITree.all_map.2 (all_tree_louder (Φ := ⊤) timely).total

/-- A program that halts within `n` steps is not stopped, however many steps more it is given. -/
private theorem spare_start {ar : Arity Ω Empty} {P : Prog Ω Empty} {ps input n D}
    (halts : D = 0 ∨ IsEmpty Ω ∧ HaltsWith ar P ps n input) (start : startCost(P, ps) ≤ n + D) :
    startCost(P, ps) ≤ n ∧
      Spare ar D (n - startCost(P, ps)) (.root (louder P) 0 id 0 (.start ps input)) := by
  obtain rfl | ⟨none, halts⟩ := halts
  · exact ⟨start, .inl rfl⟩
  have total : (stopped ar P ps input n 0).Total := total_stopped halts
  unfold stopped at total
  split at total
  exacts [(Comp.not_all_abort _ total).elim, ⟨Nat.le_of_not_lt ‹_›, .inr ⟨none, _, total⟩⟩]

variable {P : Prog Ω Empty} {num : Ω → ℕ} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Crypto.Word} {W : Γ.ι → ℕ}

variable (num P) in
/-- The table of the program with its records. -/
private noncomputable abbrev recordingTable := table (fun o : Adjoin Ω => o.elim 0 (num · + 1)) (louder P)

/-- A bound for the addresses. -/
private abbrev roomFor (ps : List ℕ) (n W : ℕ) : ℕ := ps.sum + (n + 1) * 128 + W

omit [DecidableEq Ω] in
/-- The interpreter makes at most `n + 1` rounds. -/
private theorem brisk_rounds (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input) (hm : PolyU Γ m)
    (hn : PolyU Γ n) (hD : Poly Γ D) (hW : PolyU Γ W) (hh : Metered Γ ans ar name answer n)
    (narrow : ∀ i, Narrow (answer i) (roomFor (ps i) (n i) (W i)) (ans i))
    (known : Listed (numbers fun o : Adjoin Ω => o.elim 0 (num · + 1)) (louder P)) :
    Brisk Γ ans fun i => if n i + D i < P.length + ((ps i).map wt).sum then .pure none else
      .loop (round (ar i) (answer i) name (recordingTable P num).1 (roomFor (ps i) (n i) (W i)) (m i) (D i))
        (Config.start (recordingTable P num).2 (ps i) (input i), n i - (P.length + ((ps i).map wt).sum)) := by
  have tabled := known.table Γ
  have hM : Poly Γ fun i => roomFor (ps i) (n i) (W i) :=
    (hps.nat_list_sum.nat_add ((hn.un_add (.un_const 1)).toPoly.nat_mul (.const _))).nat_add hW.toPoly
  let T := recordingTable P num
  let M i := roomFor (ps i) (n i) (W i)
  let first i := Config.start T.2 (ps i) (input i)
  have rounds : PolyU Γ fun i => n i + 1 := hn.un_add (.un_const 1)
  have hM' : PBd Γ M := (le.add (rounds.bd.mul (.const _))).add hW.bd
  have text : Poly Γ fun _ => T.1 := tabled.fst.fst
  have start : Poly Γ first := Config.start.poly tabled.fst.snd hps hi
  have told : Poly Γ fun i => P.length + ((ps i).map wt).sum :=
    (tabled.snd.congr fun _ => length_louder P).nat_add (hps.list_map (poly_wt .var)).nat_list_sum
  suffices loop : Brisk Γ ans fun i => .loop (round (ar i) (answer i) name T.1 (M i) (m i) (D i))
      (first i, n i - (P.length + ((ps i).map wt).sum)) from
    .ite ((hn.toPoly.nat_add hD).nat_lt told) (.pure .none) loop.weakenSub
  refine .loop_measure (fun i p => ∃ j, j + p.2 ≤ n i ∧ Grown T.1 (M i) (first i) j p.1) (fun _ p => p.2)
    (start.mk (hn.toPoly.nat_sub told))
    (brisk_round text.weaken hM.weaken hM'.weaken .var hm.weaken hD.weaken hh.weaken
      fun q => have ⟨_, steps, _⟩ := q.2.2; le_of_add_le_right steps)
    (((small_grown text hM' rounds.bd start).prod (Small.nat_le rounds.toPoly)).mono
      fun i p ⟨j, steps, grown⟩ => ⟨⟨j, by omega, grown⟩, by omega⟩)
    (hn.bd.of_le fun _ => Nat.sub_le ..) (fun i => ⟨0, by simp, .refl⟩) ?_
  rintro i p _ ⟨j, steps, grown⟩ o
  obtain ⟨a, left, place, short, lt, rfl⟩ := out_round (narrow i) (by unfold roomFor; omega) o
  exact ⟨⟨j + 1, by omega, grown.step (n := n i + 1) (by omega)
    (le_add_right (Nat.add_le_add_right (peak_start ..) _)) place short⟩, lt⟩

/-- A classical program is run for `n + D` steps, those of the answers included, in time polynomial in `n` and `log D`,
if `D = 0` or it calls no oracle and halts within `n` steps. -/
private theorem brisk_forTotal_add (hP : P.Classical)
    {h : ∀ i o, BitVec ((ar i).inLen o) → ℕ → Alg (S i) (Option (BitVec ((ar i).outLen o) × ℕ))}
    (hd : ∀ o, name (o.elim 0 (num · + 1)) = o) (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum) (hi : Poly Γ input)
    (hm : PolyU Γ m) (hn : PolyU Γ n) (hD : Poly Γ D)
    (halts : ∀ i, D i = 0 ∨ IsEmpty Ω ∧ HaltsWith (ar i) P (ps i) (n i) (input i)) (hW : PolyU Γ W)
    (wide : ∀ i o, (ar i).inLen o ≤ W i ∧ (ar i).outLen o ≤ W i) (hh : Metered Γ ans ar name (fun i => reply (h i)) n)
    (known : Listed (numbers fun o : Adjoin Ω => o.elim 0 (num · + 1)) (louder P)) :
    Brisk Γ ans fun i => forTotal (h i) (m i) P (ps i) (input i) (n i + D i) := by
  refine (brisk_rounds hps le hi hm hn hD hW hh
    (fun i => narrow_reply fun o => ⟨le_add_left (wide i o).1, le_add_left (wide i o).2⟩) known).lags fun i => ?_
  rw [forTotal_eq]
  split
  · exact .refl
  obtain ⟨fits, spare⟩ := spare_start (halts i) (Nat.le_of_not_lt ‹_›)
  rw [Nat.sub_add_comm fits]
  exact lags_carriedOn hd ⟨(Plan.laid _).start (laid_table ..) .., Nat.zero_le _⟩ (.root (classical_louder hP) _)
    (by unfold roomFor; omega) (by omega) spare

omit [DecidableEq Ω]

variable {P : Prog Names Empty} (hP : P.Classical) (hps : Poly Γ ps) (le : PBd Γ fun i => (ps i).sum)
  (hi : Poly Γ input) (hm : PolyU Γ m) (hn : PolyU Γ n) (hW : PolyU Γ W)
include hP hps le hi hm hn hW

/-- Any classical program with a coin and one oracle is run for `n` steps in total, those of the answers `h` included,
in polynomial time. A long text is computed (`known`) and not held. -/
theorem brisk_forTotal {h : ∀ i o, BitVec ((oracleAndCoin (W i)).inLen o) → ℕ →
      Alg (S i) (Option (BitVec ((oracleAndCoin (W i)).outLen o) × ℕ))}
    (coin : Brisk (Γ.ext (fun _ => ℕ) fun i left => left ≤ n i) (fun p => ans p.1)
      fun p => h p.1 none (0 : BitVec 0) p.2.1)
    (query : Brisk (Γ.ext (fun i => BitVec (W i) × ℕ) fun i x => x.2 ≤ n i) (fun p => ans p.1)
      fun p => h p.1 (some none) p.2.1.1 p.2.1.2)
    (known : Listed (numbers fun o : Adjoin Names => o.elim 0 (askNumber · + 1)) (louder P) := .const _ _) :
    Brisk Γ ans fun i => forTotal (h i) (m i) P (ps i) (input i) (n i) :=
  brisk_forTotal_add (D := fun _ => 0) hP (by rintro (_ | _ | _ | ⟨⟨⟩⟩) <;> rfl) hps le hi hm hn (.const 0)
    (fun _ => .inl rfl) (hW.un_add (.un_const 64)) (by rintro _ (_ | _ | ⟨⟨⟩⟩) <;> simp [wordBits])
    (metered_ask hW coin query) known

/-- The same for `n` steps of its own. -/
theorem brisk_forSteps
    {h : ∀ i o, BitVec ((oracleAndCoin (W i)).inLen o) → Alg (S i) (Option (BitVec ((oracleAndCoin (W i)).outLen o)))}
    (coin : Brisk Γ ans fun i => h i none (0 : BitVec 0))
    (query : Brisk (Γ.all fun i => BitVec (W i)) (fun p => ans p.1) fun p => h p.1 (some none) p.2.1)
    (known : Listed (numbers fun o : Adjoin Names => o.elim 0 (askNumber · + 1)) (louder P) := .const _ _) :
    Brisk Γ ans fun i => forSteps (h i) (m i) P (ps i) (input i) (n i) :=
  (brisk_forTotal hP hps le hi hm hn hW (coin.weaken.andThen (.pure (Poly.var.mk (.const 0)).some))
    ((query.le (Ctx.Le.refl.ext.cut Poly.var.fst fun _ => trivial)).andThen (.pure (Poly.var.mk (.const 0)).some))
    known).andThen (.pure Poly.var.fst.some)

end

/-! ## The law -/

variable {Ω α : Type} {ar : Arity Ω Empty} {S : Interface} {L : Laws S} {K : OracleLaw ar}
  {h : ∀ o, BitVec (ar.inLen o) → Alg S (Option (BitVec (ar.outLen o)))}
  (answers : ∀ x o q, (h o q).Dist L ((K x o q).map some))
include answers

private theorem dist_recited {n} {t : Comp (Rec ar) α} (brief : Brief n t) (x) :
    (recited h t).Dist L ((Tape.lawOf K (mute t) x).map (·.1)) := by
  induction brief generalizing x with
  | done | abort => exact (Law.pure _).congr (PMF.pure_map Prod.fst (_, x)).symm
  | @call _ o q k _ ih =>
    cases o
    · exact fun f => ih _ x f
    · refine fun f => ((answers x _ q) _).trans ?_
      simp only [mute, Tape.lawOf, PMF.map_bind, PMF.tsum_bind_mul, PMF.tsum_map_mul, Option.elim_some]
      exact tsum_congr fun a => congrArg _ ((ih a _ f).trans (PMF.tsum_map_mul ..))

/-- If `h` answers as the oracle `K` does, the run for `T` steps has the means of the runs that halt in time. -/
theorem wp_forSteps [DecidableEq Ω] {P : Prog Ω Empty} (hP : P.Classical) {ps input} {T m : ℕ} (g : BitVec m → ℝ≥0∞) :
    (forSteps h m P ps input T).wp (L.fn 0) 0 (·.elim 0 g) = K.mean P ps T input fun r => g r.out := by
  rw [(glossed_stopped hP).wp, dist_recited answers (brief_stopped hP) [], PMF.tsum_map_mul,
    mean_eq_stopped hP fun r _ => g r]

/-- The output has a law. -/
theorem dist_forSteps [DecidableEq Ω] {P : Prog Ω Empty} (hP : P.Classical) {ps input} {T m : ℕ} :
    (forSteps h m P ps input T).Dist L ((Tape.lawOf K (mute (stopped ar P ps input T m)) []).map (·.1)) :=
  fun f => ((glossed_stopped hP).wp ..).trans (dist_recited answers (brief_stopped hP) [] f)

end QL.ProgramTable
