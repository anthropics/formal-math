/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Twostep.Correct
public import QL.P01.Adjoint.Decomposition.Groups
public import QL.Quantum.Long.Closings.Pile
import QL.P01.Four.Groups.Steps
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.P01.Sharp.Circuit.Numbers
public import QL.P01.Twostep.Enumerate
import QL.Num.Logs.Basic

/-! # Theorems 41.3 and 31.7 (a), (b): the algorithms, with steps and quantum space

The bounds are the printed ones without the factor `β^C`. The algorithms that are called are hypotheses here. -/

public section

namespace QL.Pair

open Real Alg
open scoped ENNReal

/-- For `D = n²`, `j₀ ≤ 2`, `μ_j = D` and `d ≤ C lg²(4n)` the product `∏_(j<j₀) (μ_j + d)` is at most
`β^(2 (s + 4))`, where `s` is the number of binary digits of `C`. -/
private theorem prod_le {C n β j d : ℕ} (hn : 2 ≤ n) (hβ : n ≤ β) (hj : j ≤ 2) (hd : (d : ℝ) ≤ C * logb 2 (4 * n) ^ 2) :
    ((List.replicate j (n ^ 2)).map (· + d)).prod ≤ β ^ (2 * (C.size + 4)) := by
  have d_le : d ≤ C * (2 * n) ^ 2 := by logs [logb 2 (4 * n) ≤ 2 * n]
  rw [List.map_replicate, List.prod_replicate, mul_comm, pow_mul]
  refine (Nat.pow_le_pow_right (by positivity) hj).trans (Nat.pow_le_pow_left ?_ 2)
  calc n ^ 2 + d ≤ 2 ^ (C.size + 2) * n ^ 2 := by
        rw [pow_add]
        nlinarith [Nat.mul_le_mul_right (n ^ 2) C.lt_size_self]
    _ ≤ β ^ (C.size + 2) * β ^ 2 := by gcongr; omega
    _ = _ := by ring

/-- The calls to the algorithm of Theorem 31.4: `r = n ≥ 2`, `R ≤ 144 n²`, `D = n²` and `f ≤ 3`. -/
private structure IsTwCall (g : GroupQuery) : Prop where
  valid : g.Valid
  two : 2 ≤ g.r
  short : g.R ≤ 144 * g.r ^ 2
  rank : g.toGen.D = g.r ^ 2
  nil : IsNil (rr g.L g.N (endStr g.Ω)) g.q 3

/-- Proof of 41.3 (a), last clause: `μ_j = D` and `j₀ ≤ 2`, so that Lemma 37.15 (b) gives `T_n(n, β)` steps. -/
private theorem served_twCall {tg} (hg : groupsTask.Solves tg (fun q => q.toGen.sz) fun _ => 1) :
    Served (S := groupsSig) IsTwCall groupsTask.small tg (fun g => Iso.T 0 g.r g.r 1) fun _ => 1 := by
  have served := hg.served.mono (ok' := IsTwCall) (fun _ => IsTwCall.valid) (fun c => ⟨c, fun _ _ _ => id⟩)
    (fun _ _ => le_rfl) fun _ _ => le_rfl
  have rank : PBd (.asked groupsSig IsTwCall) fun g => g.1.r := by poly
  obtain ⟨-, steps, C, small⟩ := TimedBy.steps_one rank 1 144 1 (served.timed.by fun g =>
    ⟨_, _, _, g.2.valid.toGen.params, (one_mul _).ge, mod_cast g.2.short, le_rfl, le_rfl,
      by rw [Nat.cast_one, one_mul]⟩) fun g => one_le_two.trans g.2.two
  refine ⟨(steps fun g => ?_).timed.absorb (rank.pow (2 * (C.size + 4))) (fun ⟨g, call⟩ => ?_) fun ⟨g, call⟩ => ?_,
    served.sure, served.event⟩
  · rw [g.2.rank]
    nlinarith
  · have pos := one_le_two.trans call.two
    have depth : g.steps ≤ 2 := (Nat.clog_mono_right 2 call.nil.nilIndex.2).trans (by decide)
    have product :=
      prod_le call.two le_rfl depth (small call.valid.toGen.params pos (one_mul _).ge (mod_cast call.short))
    dsimp only
    rw [show g.toGen.μ = .replicate _ (g.r ^ 2) from congrArg _ call.rank, call.rank, Sharp.T_of_pos pos, pow_zero,
      mul_one, mul_comm, ← sq, ← Nat.cast_pow]
    gcongr
  · exact_mod_cast (mul_one _).ge.trans' (Nat.one_le_pow _ _ (one_le_two.trans call.two))

/-- Theorem 41.3 (a): steps `T_n`, space `T₁`. -/
theorem solves_tw {td tg} (hd : dualTask.Solves td (fun q => Iso.T 0 1 q.m 1) fun q => Iso.T 0 1 q.m 1)
    (hg : groupsTask.Solves tg (fun q => q.toGen.sz) fun _ => 1) :
    twTask.Solves (fun q => tick.bind fun _ => (twGens q).subst (either td tg)) (fun q => Iso.T 0 q.m q.m 1)
      fun q => Iso.T 0 1 q.m 1 := by
  have hq : Poly (.asked twSig twTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  have dual : Poly (.asked twSig twTask.Valid) fun q => (⟨q.1.m, q.1.G, q.1.ε / 2⟩ : FormQuery) := by poly
  refine .of_text_add hd.served (served_twCall hg) (hd.refines.add (hg.refines.mono fun _ => IsTwCall.valid))
    (by rintro _ _ (_ | _) _ <;> exact Task.ans_of_small)
    implements_twGens (fun _ _ => feas_twGens hq Subtype.property) (.const 2) (fun _ => call_le ?_) (.const 1)
    (fun ⟨q, v⟩ => (asks_twGens v).mono ?_) (fun _ v => SmallEps.lt_one v.eps) dual.leafCount
    fun q x o => (congrArg leafCount (asks_twGens q.2 _ o).1).le
  · rintro (_ | _)
    exacts [zero_le, call_le fun _ => zero_le]
  simp only [Nat.cast_one, one_mul]
  rintro (_ | _)
  · rintro ⟨rfl, h⟩
    exact ⟨h, Sharp.T_mono le_rfl v.pos le_rfl le_rfl le_rfl, le_rfl⟩
  · rintro ⟨W, hW, rfl⟩
    obtain ⟨valid, short, rank, nil⟩ := v.call hW
    exact ⟨⟨valid, v.two, short, rank, nil⟩, le_rfl, by simpa using Sharp.pow_le_T (β := 1) (C := 0)⟩

variable {t : ∀ q, Alg runSig (twSig.Answer q)}

variable (t) in
/-- The algorithm of Theorem 41.3 (b), a round for each family. -/
@[expose] noncomputable def twRounds :
    Long.Rounds twIsomSig (fun q => Plan q.m) fun q => List (Matrix (Fin q.m) (Fin q.m) ℚ) where
  pre q := (plan q).subst t
  count _ := Plan.families
  round q := q.retain
  join _ := List.flatten

theorem alg_twRounds (q : IsomQuery) : (twRounds t).alg q = (twIsoms q).subst t := by
  have round h j : (q.retain h j).subst t = q.retain h j := by
    simp only [IsomQuery.retain, bind_eq, pure_eq, subst, subst_step, apply_ite (subst t)]
  exact congrArg (Alg.bind · _) (congrArg (Alg.bind _) (funext fun h =>
    ((subst_collect t).trans (congrArg _ (funext (round h)))).symm))

open Classical in
/-- The lines of the algorithm of Theorem 31.7 (b) before its call. -/
@[expose] noncomputable def oshFront (q : TwoQuery) : Alg runSig (Option IsomQuery) := do
  if ← .step [31, 7, 2, 1] (decide q.Matches) then
    let x ← .step [31, 7, 2, 2] q.call
    return some x
  else return none

open Classical in
/-- Their output. -/
noncomputable abbrev oshCall (q : TwoQuery) : Option IsomQuery := if q.Matches then some q.call else none

open Classical in
variable (t) in
/-- The algorithm of Theorem 31.7 (b). -/
@[expose] noncomputable def oshRounds :
    Long.Rounds oshIsomSig (fun q => Long.Kept (oshCall q) × Plan q.m) fun q => List (Matrix (Fin q.m) (Fin q.m) ℚ) :=
  (twRounds t).comap (X' := oshIsomSig) oshCall oshFront TwoQuery.Matches TwoQuery.call (fun _ => none) fun _ l => l

/-- The rounds show an execution of the text, with its call carried out by the text of Theorem 41.3 (b). -/
theorem shown_oshRounds {q : TwoQuery} {E : Type} {D : Display runSig E} {l a}
    (h : ((oshRounds t).alg q).Shown D l (some a)) :
    ((oshIsoms q).subst fun x => (twIsoms x).subst t).Shown D l (some a) := by
  obtain ⟨_, _, _, _, front, rfl, rfl, rounds⟩ := Long.Rounds.shown_comap _ h
  obtain ⟨_, _, _, test, rest, rfl⟩ := shown_bind.1 front
  obtain ⟨_, -, rfl⟩ := shown_map.1 test
  rw [List.append_assoc]
  refine test.bind ?_
  by_cases same : q.Matches <;> simp only [same, decide_true, decide_false, ite_true, ite_false] at rest rounds ⊢
  · obtain ⟨_, call, -⟩ := shown_map.1 rest
    exact call.bind (alg_twRounds q.call ▸ rounds)
  · obtain ⟨rfl, -⟩ := shown_pure.1 rest
    exact shown_pure.2 ⟨rounds.1, rounds.2 ▸ rfl⟩

variable (h : twTask.Solves t (fun q => Iso.T 0 q.m q.m 1) fun q => Iso.T 0 1 q.m 1)
include h

/-- Part (b) of Theorem 41.3: two calls of (a), then polynomial time for each of at most
`(2n²)^(2 lg n) = n^(4 lg n + 2)` families (`TwQuery.Valid.families`). -/
theorem solves_twIsoms : twIsomTask.SolvesInRounds (twRounds t) (fun q => Iso.T 0 q.m q.m 1) (fun q => Iso.T 0 1 q.m 1)
    (fun q => (2 * q.m ^ 2) ^ (2 * q.m.log2)) 1 1 := by
  have hq : Poly (.asked twIsomSig twIsomTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  have calls q (v : q.Valid) : (plan q).Asks twTask.ans fun x =>
      twTask.Valid x ∧ Iso.T 0 x.m x.m 1 ≤ (1 : ℕ) * Iso.T 0 q.m q.m 1 ∧
        Iso.T 0 1 x.m 1 ≤ (1 : ℕ) * Iso.T 0 1 q.m 1 := by
    refine (asks_plan q).mono ?_
    rintro _ (rfl | rfl)
    exacts [⟨v.first.1, by simp, by simp⟩, ⟨v.first.2, by simp, by simp⟩]
  have valid q (v : q.Valid) : (twIsoms q).Asks twTask.ans twTask.Valid :=
    .bind (.bind ((calls q v).mono fun _ => And.left) fun _ _ => .collect fun _ _ => IsomQuery.asks_retain)
      fun _ _ => .pure
  exact ⟨funext alg_twRounds ▸ implements_twIsoms.subst h.refines valid,
    h.served.subst (fun _ _ _ => Task.ans_of_small) (fun _ => feas_plan hq (·.2)) (.const 2)
      (fun q => events_plan q.1 _) (.const 1) fun q => calls q.1 q.2,
    poly_families (by poly) .var (·.1.2.pos) fun p => h.refines.sure_subst p.1.2.count _ p.2.2,
    fun _ v => h.refines.sure_subst v.count,
    ⟨feas_retain hq.weaken⁺ (.weaken .var) .var fun p => p.1.1.2,
      ⟨_, .const 0, fun _ => by simp [twRounds, IsomQuery.retain, Alg.events]⟩, _, .const 0, _, .const 0,
      fun _ => IsomQuery.asks_retain⟩, fun _ v => v.eps.1.le⟩

/-- Part (a) of Theorem 31.7: the algorithm. -/
theorem solves_osh :
    oshTask.Solves (fun q => tick.bind fun _ => (oshGens q).subst t) (fun q => Iso.T 0 q.m q.m 1)
      fun q => Iso.T 0 1 q.m 1 :=
  of_calls 1 h implements_oshGens (fun _ => feas_oshGens ⟨.inp, .sz⟩ Subtype.property)
    (fun _ _ => call_le fun _ => zero_le)
    (fun _ v => .step_bind (.ask ⟨valid_osh v, le_rfl, le_rfl⟩)) fun _ v => v.1.eps

open Classical in
/-- Part (b) of Theorem 31.7. -/
theorem solves_oshIsoms : oshIsomTask.SolvesInRounds (oshRounds t) (fun q => Iso.T 0 q.m q.m 1)
    (fun q => Iso.T 0 1 q.m 1) (fun q => (2 * q.m ^ 2) ^ (2 * q.m.log2)) 1 1 := by
  have hq : Poly (.asked oshIsomSig oshIsomTask.Valid) fun q => q.1 := ⟨.inp, .sz⟩
  have test := TwoQuery.Matches.poly hq
  have front : Feas (.asked oshIsomSig oshIsomTask.Valid) (fun _ => runLaws.ans) fun q => oshFront q.1 :=
    .step_share test.decide fun test => .ite test.eq_true (.bind (.step _ (poly_twoCall hq.weaken⁺ (·.1.1.2)
      fun p => of_decide_eq_true p.2)) (.pure Poly.var.some)) (.pure .none)
  have silent q ok : (oshFront q).Asks runLaws.ans ok := .step_bind (by split_ifs; exacts [.step_bind .pure, .pure])
  have value q : (oshFront q).Sure runLaws.ans (· = oshCall q) := .step_bind <| by
    by_cases same : q.Matches <;> simp only [oshCall, same, decide_true, decide_false, ite_true, ite_false]
    exacts [.step_bind (.pure rfl), .pure rfl]
  let known := (Ctx.asked oshIsomSig oshIsomTask.Valid).ext _ fun q => (· = oshCall q.1)
  have some_iff (p : known.ι) : p.2.1.isSome ↔ p.1.1.Matches := by simp [p.2.2, oshCall]
  let same := known.sub fun p => p.1.1.Matches
  have kept : Poly same fun p => p.1.2.1 := Poly.var.weakenSub
  have found (p : same.ι) : p.1.2.1 = some p.1.1.1.call := p.1.2.2.trans (ite_eq_left p.2)
  have call : Poly same fun p => p.1.1.1.call :=
    (kept.option_get (h := fun p : same.ι => found p ▸ rfl)).congr fun p => Option.get_of_eq_some _ (found p)
  exact (solves_twIsoms h).comap (T' := oshIsomTask)
    ⟨front, ⟨_, .const 0, fun _ => by simp [oshFront, Alg.events]⟩, _, .const 0, _, .const 0, fun _ => silent _ _⟩
    value (Poly.var.option_isSome.eq_true.congr fun p => propext (some_iff p)) call .none (fun _ => TwoQuery.Valid.call)
    (fun _ _ v same ok => ⟨fun φ mem => (v.wanted_call same).1 (ok φ mem),
      fun all φ wanted => all φ ((v.wanted_call same).2 wanted)⟩)
    (fun _ v differ => ⟨nofun, fun _ wanted => (differ (wanted.matches v)).elim⟩) fun _ v => ⟨v.eps.1.le, le_rfl⟩

end QL.Pair
