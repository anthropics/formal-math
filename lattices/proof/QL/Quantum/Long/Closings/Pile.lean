/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Long.Closings.Typed
public import QL.Quantum.Long.Closings.Written
import QL.Machine.Runs.Halting
public import QL.Quantum.Long.Closings.Chain
import QL.Text.Alg.Loops.Counter
public import QL.Close.Format.Marks

/-! # Programs with a long output: a short algorithm, then a loop over a counter whose results are written one after the
other -/

public section

namespace QL.Long

open Alg Machine MLWE Program
open Crypto (Word)
open scoped ENNReal

/-- The blocks begin with the strings and a word of zeros. -/
private theorem prefix_blocks {w R : ℕ} {lead : List Bool} {l : List (List Bool)} (room : lead.length ≤ 64 * w)
    (fit : ∀ y ∈ l, y.length ≤ 64 * w) (few : l.length ≤ R) :
    lead ++ l.flatten ++ .replicate 64 false <+: bitList (word (64 * (w * (R + 1) + 1)) (blocks w lead l)) := by
  obtain ⟨z, e⟩ := blocks_eq room fit
  have short : (lead ++ l.flatten).length + 64 ≤ 64 * (w * (R + 1) + 1) := by
    have := List.sum_le_length_nsmul (l.map List.length) (64 * w) (List.forall_mem_map.2 fit)
    simp only [List.length_append, List.length_flatten, List.length_map, smul_eq_mul] at *
    nlinarith
  rw [e, bitList_word]
  generalize lead ++ l.flatten = u, 64 * (w * (R + 1) + 1) = m at *
  refine List.prefix_iff_getElem.2 ⟨by simpa using short, fun i h => ?_⟩
  rw [List.getElem_eq_getD false, List.getElem_eq_getD false, List.getD_takeD (by simp at h; omega)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
  grind

/-- One bound for all results of the first part and all rounds. -/
private theorem bound_all {Γ : Ctx} {H : Γ.ι → Type} [∀ i, Enc (H i)] {P : ∀ i, H i → Prop}
    {R : (Γ.ext H P).ι → ℕ → Prop} (results : Small Γ H P) (rounds : Small (Γ.ext H P) (fun _ => ℕ) R) {n}
    (hn : PBd ((Γ.ext H P).ext (fun _ => ℕ) R) n) : ∃ m, PBd Γ m ∧ ∀ p, n p ≤ m p.1.1 :=
  have ⟨_, hn, le⟩ := hn.of_ext rounds
  have ⟨m, hm, le'⟩ := hn.of_ext results
  ⟨m, hm, fun p => (le _ _ p.2.2).trans (le' _ _ p.1.2.2)⟩

/-- One program for `pre` followed by `collect`; the steps of `pre` and those of the at most `R` rounds add. Behind
`lead` it writes the strings `w i x` for the results `x`, which spell the output. -/
theorem Opens.collect {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Word} (o : Opens Γ ps input)
    (found : Found Γ ps input) {same} (told : Indifferent same ps) {M W M' W' S S' T T' : Γ.ι → ℝ}
    (hM : Gauge Γ M S same) (hW : Gauge Γ W S' same)
    (hM' : Gauge Γ M' T same) (hW' : Gauge Γ W' T' same)
    (le : ∀ i, T' i ≤ S' i ∧ S' i ≤ S i ∧ T' i ≤ T i) {H : Γ.ι → Type} [∀ i, Enc (H i)] {k R : Γ.ι → ℕ}
    {pre : ∀ i, Alg runSig (H i)} {B : ∀ i, H i → ℕ}
    {β γ : Γ.ι → Type} {f : ∀ i, H i → ℕ → Alg runSig (β i)} {w : ∀ i, β i → List Bool}
    (h : Timed Γ runAll pre M W) (hB : Poly (Γ.ext H fun i => (pre i).Out runLaws.ans) fun p => B p.1 p.2.1)
    (hf : Timed ((Γ.ext H fun i => (pre i).Out runLaws.ans).ext (fun _ => ℕ) fun p j => j < B p.1 p.2.1) runAll
      (fun p => (f p.1.1 p.1.2.1 p.2.1).bind fun x => .pure (w p.1.1 x)) (fun p => M' p.1.1) fun p => W' p.1.1)
    (hR : Poly Γ R) (leB : ∀ i, (pre i).Sure runLaws.ans fun y => B i y ≤ R i)
    (hk : PolyU Γ k) {lead : List Bool} (room : ∀ i, lead.length ≤ 64 * k i)
    (fit : ∀ i y j, (pre i).Out runLaws.ans y → j < B i y →
      (f i y j).Sure runLaws.ans fun x => (w i x).length ≤ 64 * k i)
    {code : ∀ i, γ i → List Bool} (unique : ∀ i, Setting.Unique ⟨ps i, input i, code i⟩) {value : ∀ i, List (β i) → γ i}
    (spelt : ∀ i r, code i (value i r) <+: lead ++ r.flatMap (w i) ++ .replicate 64 false) :
    ∃ᵈ (P : Source₂) (C : ℕ), ∃ Λ Λ', (Levels same Λ ∧ Levels same Λ') ∧ ∀ i,
      let s : Setting (γ i) := ⟨ps i, input i, code i⟩
      (∀ D D', Sees D (Λ i) → Sees D' (Λ' i) → Program.Executes s P.prog fun l y =>
        ∃ r, ShownThen (pre i) (fun y => Alg.collect (B i y) (f i y)) D D' l (some r) ∧ y = some (value i r)) ∧
      ∀ C' ≥ C, ReturnsWithin s P.prog ((S i + (R i + 1) * T i) * Γ.sz i ^ C') (S' i * Γ.sz i ^ C') (Below
        (((pre i).bind fun y => Alg.collect (B i y) (f i y)).bind fun l => .pure (some (value i l))) runLaws) := by
  have sm : Small (Γ.ext H fun i => (pre i).Out runLaws.ans) (fun _ => ℕ) fun p j => j < B p.1 p.2.1 :=
    .of_le ((PBd.const 2).mul hB.leafCount) fun _ _ h => leafCount_nat_mono h.le
  obtain ⟨E, hE, ev⟩ := h.events
  obtain ⟨_, hF, ev'⟩ := hf.events
  obtain ⟨F, hF, lF⟩ := bound_all h.feas.small sm hF
  obtain ⟨D, hD, _, hq, under⟩ := h.fits
  obtain ⟨_, hD', _, hq', under'⟩ := hf.fits
  obtain ⟨D', hD', lD⟩ := bound_all h.feas.small sm hD'
  obtain ⟨_, hq', lq⟩ := bound_all h.feas.small sm hq'
  obtain ⟨m, v, hm, hw, sizes, d, acts, cells, fits⟩ := o.exists_fits hM hW hq told
  obtain ⟨m', w', hm', hw', sizes', d', acts', cells', fits'⟩ := o.exists_fits hM' hW' hq' told
  obtain ⟨lv, x, front, L, work, hL, up, short, start⟩ := found
  obtain ⟨s, l₀, back⟩ := o.scaled told hL up short
  have l₁ : ((sized L work (Γ.allow L).sz).ext H fun i => (pre i).Out runLaws.ans).Le
      (Γ.ext H fun i => (pre i).Out runLaws.ans) id := l₀.ext.cut .var (·.2.2)
  have l₂ : (((sized L work (Γ.allow L).sz).ext H fun i => (pre i).Out runLaws.ans).ext (fun _ => ℕ)
      fun p j => j < B p.1 p.2.1).Le
      ((Γ.ext H fun i => (pre i).Out runLaws.ans).ext (fun _ => ℕ) fun p j => j < B p.1 p.2.1) id :=
    l₁.ext.cut .var (·.2.2)
  obtain ⟨P, p, hp, Λ, Λ', hΛ, HP⟩ :=
    (h.feas.le l₀).exists_collect (f := fun i y j => (f i y j).bind fun a => .pure (w i a)) lead (start · |>.1)
    (start · |>.2) s ((hm.mk hw).le l₀) ((hm'.mk hw').le l₀) (hR.le l₀) (hk.le l₀) (hB.le l₁) (hf.feas.le l₂)
    ((hE.max hF).le l₀) ((hD.max hD').le l₀) leB room
    (fun i y o j hj => (fit i y j o hj).bind fun _ short => .pure short)
    (fun i => ⟨(ev i).trans (Nat.cast_le.2 (le_max_left ..)),
      (under i).mono fun J u => fits i _ J (u.mono (le_max_left ..) le_rfl)⟩)
    (fun i y o j hj =>
      ⟨(ev' ⟨⟨i, y, o⟩, j, hj⟩).trans (Nat.cast_le.2 ((lF _).trans (le_max_right ..))),
        (under' ⟨⟨i, y, o⟩, j, hj⟩).mono fun J u => fits' i _ J (u.mono ((lD _).trans (le_max_right ..)) (lq _))⟩)
    (sizes.mk (sizes'.mk (Spans.indifferent (start · |>.1) told)))
  obtain ⟨C, scaled⟩ := o.exists_time (back hp)
  have reads i y l (first : (pre i).Out runLaws.ans y) (out : (Alg.collect (B i y) (f i y)).Out runLaws.ans l) :
      code i (value i l) <+: bitList (word _ (blocks (k i) lead (l.map (w i)))) :=
    have ⟨len, short⟩ := Sure.collect (P := fun _ x => (w i x).length ≤ 64 * k i) (fit i y · first) l out
    (spelt i l).trans (prefix_blocks (R := R i) (room i)
      (List.forall_mem_map.2 (List.forall_mem_iff_forall_getElem.2 short))
      ((List.length_map _).trans_le (len.trans_le (leB i y first))))
  refine ⟨P, C + (d + d' + 2), Λ, Λ', hΛ, fun i => ⟨fun D D' hD hD' =>
    .of_spells ((HP i).2 (k i * (R i + 1) + 1) D D' hD hD' _ le_rfl) ?_, fun C' hC => ?_⟩⟩
  · rintro _ _ _ ⟨_, y, _, first, rest, rfl⟩ rfl
    obtain ⟨_, written, rfl⟩ := shown_map.1 rest
    obtain ⟨l, results, rfl⟩ := written.of_collect_map
    exact ⟨_, ⟨l, ⟨_, y, _, first, results, rfl⟩, rfl⟩,
      reads i y l (first.out hD.answers_display) (results.out hD'.answers_display)⟩
  have up {x : ℕ} {y : ℝ} {e : ℕ} (h : x + 1 ≤ y * Γ.sz i ^ e) (hy : 0 < y) (he : e ≤ d + d') :
      x + 1 ≤ y * Γ.sz i ^ (d + d') := h.trans (by gcongr; exact_mod_cast one_le_two.trans (o.two i))
  have first := up (acts i) (hM.pos i) (by omega)
  have space := up (cells i) (hW.pos i) (by omega)
  have round := up (acts' i) (hM'.pos i) (by omega)
  have space' := up (cells' i) (hW'.pos i) (by omega)
  refine Machine.Performs.returnsWithin (s := ⟨ps i, input i, code i⟩) (m := 64 * (k i * (R i + 1) + 1))
    (t := (pre i).bind fun y => Alg.collect (B i y) (f i y)) (w := fun l => blocks (k i) lead (l.map (w i)))
    (unique i) (fun l ⟨y, first, rest⟩ => reads i y l first rest) (scaled i ?_ hC)
    (scaled i (add_le (o.two i) space space' (le i).1).1 (by omega))
    { (HP i).1 with mean := fun N m hN g => ((HP i).1.mean N m hN g).trans ?_ }
  · have early := (add_le (o.two i) first space (le i).2.1).1
    have late := (add_le (o.two i) round space' (le i).2.2).1
    have two : (2 : ℝ) ≤ Γ.sz i := mod_cast o.two i
    have once : (m i + v i + 1 + (R i + 1) * (m' i + w' i + 1) : ℕ) ≤
        (S i + (R i + 1) * T i) * Γ.sz i ^ (d + d' + 1) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add_one (R _), add_mul (S i), mul_assoc]
      exact add_le_add early (mul_le_mul_of_nonneg_left late (by positivity))
    rw [pow_succ _ (d + d' + 1), ← mul_assoc]
    have twice (a r b : ℕ) : a + (r + 1 + 1) * b ≤ (a + (r + 1) * b) * 2 := by nlinarith
    exact le_trans (mod_cast twice ..) (mul_le_mul once two zero_le_two (once.trans' (by positivity)))
  exact wp_mono (runLaws.good 0) fun y _ => wp_collect_map (runLaws.good 0) ..

/-- A list is spelt by its members, each after a one, and a zero. -/
theorem bitsOf_list {β : Type} [Enc β] (l : List β) : bitsOf l = l.flatMap mark ++ [false] := by
  induction l with
  | nil => rfl
  | cons a l ih => simpa [mark, bitsOf_eq, ← ih] using by rfl

/-! ## Tasks with a long output -/

/-- An algorithm in rounds: a first part returns `h`, the rounds `0, …, count h - 1` follow, and the output is put
together from their results. -/
structure Rounds (X : Interface) (H R : X.Query → Type) : Type 1 where
  pre : ∀ q, Alg runSig (H q)
  count : ∀ q, H q → ℕ
  round : ∀ q, H q → ℕ → Alg runSig (R q)
  join : ∀ q, List (R q) → X.Answer q

/-- A place that holds the value `a`. -/
structure Kept {α : Type} (a : α) : Type

instance {α : Type} [Enc α] {a : α} : Enc (Kept a) := ⟨fun _ => enc a⟩

namespace Rounds

variable {X X' : Interface} {H R : X.Query → Type} (ρ : Rounds X H R)

/-- All rounds. -/
abbrev rounds (q : X.Query) (h : H q) : Alg runSig (List (R q)) := collect (ρ.count q h) (ρ.round q h)

/-- The results of the rounds. -/
@[expose] def results (q : X.Query) : Alg runSig (List (R q)) :=
  (ρ.pre q).bind fun h => collect (ρ.count q h) (ρ.round q h)

/-- The whole algorithm. -/
@[expose] def alg (q : X.Query) : Alg runSig (X.Answer q) := (ρ.results q).bind fun r => .pure (ρ.join q r)

/-- `a` is the result of some round. -/
@[expose] def Result (q : X.Query) (a : R q) : Prop :=
  ∃ h, (ρ.pre q).Out runLaws.ans h ∧ ∃ j < ρ.count q h, (ρ.round q h j).Out runLaws.ans a

/-- After `front`, whose output `v q` is kept, the algorithm is called on `c q` if `P q` holds; otherwise there is no
round. -/
@[expose] def comap {V : X'.Query → Type} (v : ∀ q, V q) (front : ∀ q, Alg runSig (V q)) (P : X'.Query → Prop)
    [DecidablePred P] (c : X'.Query → X.Query) (idle : ∀ q, H (c q)) (out : ∀ q, X.Answer (c q) → X'.Answer q) :
    Rounds X' (fun q => Kept (v q) × H (c q)) fun q => R (c q) where
  pre q := (front q).bind fun _ => (if P q then ρ.pre (c q) else .pure (idle q)).bind fun h => .pure (⟨⟩, h)
  count q h := if P q then ρ.count (c q) h.2 else 0
  round q h := ρ.round (c q) h.2
  join q r := out q (ρ.join (c q) r)

/-- An execution shows `front`, and then the algorithm on `c q` or nothing. -/
theorem shown_comap {V : X'.Query → Type} {v : ∀ q, V q} {front P} {_ : DecidablePred P} {c idle}
    {out : ∀ q, X.Answer (c q) → X'.Answer q} {E : Type} {D : Display runSig E} {q l a}
    (h : ((ρ.comap v front P c idle out).alg q).Shown D l (some a)) :
    ∃ early x later b, (front q).Shown D early (some x) ∧ l = early ++ later ∧ a = out q b ∧
      if P q then (ρ.alg (c q)).Shown D later (some b) else later = [] ∧ b = ρ.join _ [] := by
  obtain ⟨r, results, rfl⟩ := shown_map.1 h
  obtain ⟨_, _, later, pre, rounds, rfl⟩ := shown_bind.1 results
  obtain ⟨_, x, early, lines, first, rfl⟩ := shown_bind.1 pre
  obtain ⟨o, call, rfl⟩ := shown_map.1 first
  refine ⟨_, x, early ++ later, _, lines, List.append_assoc .., rfl, ?_⟩
  by_cases p : P q <;> simp only [comap, p, ite_true, ite_false] at call rounds ⊢
  · exact shown_map.2 ⟨r, call.bind rounds, rfl⟩
  · obtain ⟨rfl, -⟩ := shown_pure.1 call
    cases rounds with
    | last round => exact ⟨(shown_pure.1 round).1, Sum.inr.inj (shown_pure.1 round).2 ▸ rfl⟩
    | more round _ => cases (shown_pure.1 round).2

end Rounds

section
variable {X X' : Interface} [InterfaceCode X] [InterfaceCode X'] {H R : X.Query → Type} [∀ q, Enc (H q)]
  [∀ q, Enc (R q)]

/-- A valid query and a result of the first part are given. -/
abbrev Rounds.begun (ρ : Rounds X H R) (ok : X.Query → Prop) : Ctx :=
  (Ctx.asked X ok).ext (fun q => H q.1) fun q => (ρ.pre q.1).Out runLaws.ans

/-- The algorithm `ρ` keeps the promise of `T`. The circuits of its first part have size at most `M poly` and space at
most `W poly`, there are at most `n` rounds, and their circuits have size at most `M' poly` and space at most
`W' poly`. -/
structure _root_.QL.Task.SolvesInRounds (T : Task X) (ρ : Rounds X H R) (M W : X.Query → ℝ) (n : X.Query → ℕ)
    (M' W' : X.Query → ℝ) : Prop where
  implements : T.Implements runLaws.ans runLaws ρ.alg
  pre : Timed (.asked X T.Valid) runAll (fun q => ρ.pre q.1) (fun q => M q.1) fun q => W q.1
  count : Poly (ρ.begun T.Valid) fun p => ρ.count p.1.1 p.2.1
  count_le : ∀ q, T.Valid q → (ρ.pre q).Sure runLaws.ans (ρ.count q · ≤ n q)
  round : Timed ((ρ.begun T.Valid).ext (fun _ => ℕ) fun p j => j < ρ.count p.1.1 p.2.1) runAll
    (fun p => ρ.round p.1.1.1 p.1.2.1 p.2.1) (fun p => M' p.1.1.1) fun p => W' p.1.1.1
  eps : ∀ q, T.Valid q → 0 ≤ T.eps q

variable {T : Task X} {ρ : Rounds X H R} {M W M' W' : X.Query → ℝ} {n : X.Query → ℕ}

/-- An algorithm that ends with a call of `ρ`, if `P` holds, and otherwise returns what `ρ` makes of no results. The
test and the query are computed from the output of `front`. -/
theorem _root_.QL.Task.SolvesInRounds.comap (h : T.SolvesInRounds ρ M W n M' W') {T' : Task X'} {V : X'.Query → Type}
    [∀ q, Enc (V q)] {v : ∀ q, V q} {front : ∀ q, Alg runSig (V q)} {P : X'.Query → Prop} [DecidablePred P]
    {c : X'.Query → X.Query} {idle : ∀ q, H (c q)} {out : ∀ q, X.Answer (c q) → X'.Answer q}
    (hf : Timed (.asked X' T'.Valid) runAll (fun q => front q.1) (fun q => M (c q.1)) fun q => W (c q.1))
    (value : ∀ q, (front q).Sure runLaws.ans (· = v q))
    (hP : Poly ((Ctx.asked X' T'.Valid).ext _ fun q => (· = v q.1)) fun p => P p.1.1)
    (hc : PolyT (((Ctx.asked X' T'.Valid).ext _ fun q => (· = v q.1)).sub fun p => P p.1.1)
      fun p => InterfaceCode.q (c p.1.1.1))
    (hi : Poly ((Ctx.asked X' T'.Valid).sub fun q => ¬P q.1) fun q => idle q.1.1)
    (valid : ∀ q, T'.Valid q → P q → T.Valid (c q))
    (called : ∀ q a, T'.Valid q → P q → T.Ok (c q) a → T'.Ok q (out q a) ∧ (T.Good (c q) a → T'.Good q (out q a)))
    (skipped : ∀ q, T'.Valid q → ¬P q → T'.Ok q (out q (ρ.join _ [])) ∧ T'.Good q (out q (ρ.join _ [])))
    (eps : ∀ q, T'.Valid q → 0 ≤ T'.eps q ∧ T.eps (c q) ≤ T'.eps q) :
    T'.SolvesInRounds (ρ.comap v front P c idle out) (fun q => M (c q)) (fun q => W (c q)) (fun q => n (c q))
      (fun q => M' (c q)) fun q => W' (c q) := by
  let ρ' := ρ.comap v front P c idle out
  let known := (Ctx.asked X' T'.Valid).ext _ fun q => (· = v q.1)
  have begins q y (p : P q) (o : (ρ'.pre q).Out runLaws.ans y) : (ρ.pre (c q)).Out runLaws.ans y.2 := by
    obtain ⟨_, -, _, o, rfl⟩ := o
    rwa [ite_eq_left p] at o
  have holds q y j (lt : j < ρ'.count q y) : P q := by_contra fun p => by simp [ρ', Rounds.comap, p] at lt
  have call : (known.sub fun p => P p.1.1).Le (.asked X T.Valid) fun p => ⟨c p.1.1.1, valid _ p.1.1.2 p.2⟩ :=
    .of_sz hc.1 hc.2
  let after := (Ctx.asked X' T'.Valid).ext _ fun q => (front q.1).Out runLaws.ans
  have made : after.Le known fun p => ⟨p.1, p.2.1, value _ _ p.2.2⟩ := Ctx.Le.refl.ext.cut .var _
  have kept : (ρ'.begun T'.Valid).Le known fun p => ⟨p.1, v p.1.1, rfl⟩ :=
    have place : Poly (ρ'.begun T'.Valid) fun p => p.2.1.1 := Poly.var.fst
    have content : Poly (ρ'.begun T'.Valid) fun p => v p.1.1 := place.of_enc fun _ => rfl
    Ctx.Le.refl.ext.cut content fun _ => rfl
  have begun {Γ : Ctx} {φ : Γ.ι → (ρ'.begun T'.Valid).ι} (l : Γ.Le (ρ'.begun T'.Valid) φ) (p : ∀ i, P (φ i).1.1) :
      Γ.Le (ρ.begun T.Valid)
        fun i => ⟨⟨c (φ i).1.1, valid _ (φ i).1.2 (p i)⟩, (φ i).2.1.2, begins _ _ (p i) (φ i).2.2⟩ :=
    (((l.trans kept).toSub p).trans call).cut (Poly.var.snd.le l) _
  have called_alg q (p : P q) : ρ'.alg q =
      (((front q).bind fun _ => (ρ.pre (c q)).bind fun y => .pure (Kept.mk, y)).bind
      fun y : Kept (v q) × _ => collect (ρ.count _ y.2) (ρ.round _ y.2)).bind fun r => .pure (out q (ρ.join _ r)) := by
    simp only [ρ', Rounds.alg, Rounds.results, Rounds.comap, p, ite_true]
  have skipped_alg q (v : ¬P q) : (ρ'.alg q).Sure runLaws.ans (· = out q (ρ.join _ [])) := by
    rintro _ ⟨r, ⟨y, -, hr⟩, rfl⟩
    have len := (Sure.collect (P := fun _ _ => True) (fun _ _ _ _ => trivial) r hr).1
    rw [List.length_eq_zero_iff.1 (len.trans (ite_eq_right v))]
    rfl
  have first : Timed after runAll (fun p => if P p.1.1 then ρ.pre (c p.1.1) else .pure (idle p.1.1))
      (fun p => M (c p.1.1)) fun p => W (c p.1.1) :=
    .ite (hP.le made) (h.pre.le ((made.sub.toSub (·.2)).trans call)) (.pure (hi.le (Ctx.Le.refl.ext.sub.toSub (·.2))))
  have stored : Poly after fun p => (⟨⟩ : Kept (v p.1.1)) := Poly.var.of_enc fun p => congrArg enc (value _ _ p.2.2)
  refine ⟨⟨fun q v => ?_, fun q v => ?_⟩, hf.bind (fun _ _ ⟨_, h, e⟩ => h _ e) (first.map (stored.weaken.mk .var)),
    .ite (hP.le kept) (h.count.le (begun Ctx.Le.refl.sub (·.2))) (.const 0), fun q v y o => ?_, ?_,
    fun q v => (eps q v).1⟩
  · by_cases p : P q
    · rw [called_alg q p]
      rintro _ ⟨r, ⟨_, ⟨_, -, y, o, rfl⟩, hr⟩, rfl⟩
      exact (called q _ v p (h.implements.sure _ (valid q v p) _ ⟨r, ⟨y, o, hr⟩, rfl⟩)).1
    · exact (skipped_alg q p).mono fun _ e => e ▸ (skipped q v p).1
  · by_cases p : P q
    · rw [called_alg q p]
      have fails : (ρ.results (c q)).prob runLaws (fun r => ¬T'.Good q (out q (ρ.join _ r))) ≤ .ofReal (T.eps (c q)) :=
        (prob_mono fun r o => mt (called q _ v p (h.implements.sure _ (valid q v p) _ ⟨r, o, rfl⟩)).2).trans
          (h.implements.prob _ (valid q v p))
      exact (wp_le_const (t := front q) fun _ _ => fails).trans (ENNReal.ofReal_le_ofReal (mod_cast (eps q v).2))
    · exact (prob_eq_zero ((skipped_alg q p).mono fun _ e => not_not.2 (e ▸ (skipped q v p).2))).trans_le zero_le
  · by_cases p : P q
    · exact (ite_eq_left p).trans_le (h.count_le _ (valid q v p) _ (begins q y p o))
    · exact (ite_eq_right p).trans_le (Nat.zero_le _)
  · have v (p : ((ρ'.begun T'.Valid).ext (fun _ => ℕ) fun p j => j < ρ'.count p.1.1 p.2.1).ι) := holds _ _ _ p.2.2
    exact h.round.le ((begun Ctx.Le.refl.ext v).cut .var fun p => p.2.2.trans_eq (ite_eq_left (v p)))

end

/-- One program forms the query `q i` once, carries out the first part and the rounds, and writes, behind `lead`, the
strings `w i x` for their results `x`, which spell the output. -/
theorem Opens.inRounds {Γ : Ctx} {ps : Γ.ι → List ℕ} {input : Γ.ι → List Word} (o : Opens Γ ps input)
    (found : Found Γ ps input) {same} (told : Indifferent same ps) {X : Interface} [InterfaceCode X]
    {H R : X.Query → Type} [∀ q, Enc (H q)] [∀ q, Enc (R q)] {T : Task X}
    {ρ : Rounds X H R} {M W M' W' : X.Query → ℝ} {n : X.Query → ℕ} (h : T.SolvesInRounds ρ M W n M' W')
    {q : Γ.ι → X.Query} (hq : PolyT Γ fun i => InterfaceCode.q (q i)) (valid : ∀ i, T.Valid (q i)) {S S' U U' : Γ.ι → ℝ}
    (hM : Gauge Γ (fun i => M (q i)) S same) (hW : Gauge Γ (fun i => W (q i)) S' same)
    (hM' : Gauge Γ (fun i => M' (q i)) U same) (hW' : Gauge Γ (fun i => W' (q i)) U' same)
    (le : ∀ i, U' i ≤ S' i ∧ S' i ≤ S i ∧ U' i ≤ U i)
    (hn : Poly Γ fun i => n (q i)) {w : ∀ i, R (q i) → List Bool}
    (hw : Poly (Γ.ext _ fun i => ρ.Result (q i)) fun p => w p.1 p.2.1)
    {lead : List Bool} (room : lead.length ≤ 64) {γ : Γ.ι → Type} {code : ∀ i, γ i → List Bool}
    (unique : ∀ i, Setting.Unique ⟨ps i, input i, code i⟩) {value : ∀ i, List (R (q i)) → γ i}
    (spelt : ∀ i r, code i (value i r) <+: lead ++ r.flatMap (w i) ++ .replicate 64 false) :
    ∃ᵈ (P : Source₂) (C : ℕ), ∃ Λ Λ', (Levels same Λ ∧ Levels same Λ') ∧ ∀ i,
      let s : Setting (γ i) := ⟨ps i, input i, code i⟩
      (∀ B B', Sees B (Λ i) → Sees B' (Λ' i) → Program.Executes s P.prog fun l y =>
        ∃ r, ShownThen (ρ.pre (q i)) (ρ.rounds (q i)) B B' l (some r) ∧ y = some (value i r)) ∧
      ∀ C' ≥ C, ReturnsWithin s P.prog ((S i + (n (q i) + 1) * U i) * Γ.sz i ^ C') (S' i * Γ.sz i ^ C')
        (Below ((ρ.results (q i)).bind fun l => .pure (some (value i l))) runLaws) := by
  let first x := (ρ.pre x).bind fun y => .pure ((⟨⟩ : Kept (InterfaceCode.q x)), y)
  let begun := Γ.ext _ fun i => (first (q i)).Out runLaws.ans
  let round := begun.ext (fun _ => ℕ) fun p j => j < ρ.count (q p.1) p.2.1.2
  have begins {x y} (out : (first x).Out runLaws.ans y) : (ρ.pre x).Out runLaws.ans y.2 :=
    have ⟨_, out, e⟩ := out
    e ▸ out
  have query : PolyT (.asked X T.Valid) fun x => InterfaceCode.q x.1 := ⟨.inp, .sz⟩
  have stored : Poly (.asked X T.Valid) fun x => (⟨⟩ : Kept (InterfaceCode.q x.1)) := query
  have formed : Γ.Le (.asked X T.Valid) fun i => ⟨q i, valid i⟩ := .of_sz hq.1 hq.2
  have keeps : Timed (.asked X T.Valid) runAll (fun x => first x.1) (fun x => M x.1) fun x => W x.1 :=
    h.pre.map (stored.weaken.mk .var)
  have pre := keeps.le formed
  have kept : Poly begun fun p => p.2.1.1 := Poly.var.fst
  have asked : begun.Le (.asked X T.Valid) fun p => ⟨q p.1, valid _⟩ := .of_sz kept.1 kept.2
  have toBegun : begun.Le (ρ.begun T.Valid) fun p => ⟨⟨q p.1, valid _⟩, _, begins p.2.2⟩ := asked.cut Poly.var.snd _
  have count := h.count.le toBegun
  have rounds := h.round.le (Δ := round) (toBegun.ext.cut .var (·.2.2))
  have counter : Small begun (fun _ => ℕ) fun p j => j < ρ.count (q p.1) p.2.1.2 :=
    .of_le ((PBd.const 2).mul count.leafCount) fun _ _ h => leafCount_nat_mono h.le
  have results := counter.bind (β := fun p : begun.ι => R (q p.1)) rounds.feas.small
  have few i y (out : (first (q i)).Out runLaws.ans y) : ρ.count (q i) y.2 ≤ n (q i) :=
    h.count_le _ (valid i) _ (begins out)
  obtain ⟨_, hz, short⟩ := hw.un_length.bd.of_ext ((pre.feas.small.bind results).mono
    fun _ _ ⟨y, out, j, lt, hx⟩ => ⟨(⟨⟩, y), ⟨y, out, rfl⟩, j, lt, hx⟩)
  obtain ⟨e, he⟩ := o.exists_pow hz
  obtain ⟨P, C, Λ, Λ', hΛ, HP⟩ := o.collect found told hM hW hM' hW' le (H := fun i => Kept _ × H (q i))
    (B := fun i y => ρ.count (q i) y.2) (f := fun i y j => ρ.round (q i) y.2 j) pre count
    (rounds.map (hw.le (Ctx.Le.refl.ext.ext.ext.cut .var fun p => ⟨_, begins p.1.1.2.2, _, p.1.2.2, p.2.2⟩))) hn few
    (o.un_pow e) (fun i => room.trans (Nat.le_mul_of_pos_right _ (pow_pos (two_pos.trans_le (o.two i)) e)))
    (fun i y j out lt x hx => ((short i x ⟨_, begins out, j, lt, hx⟩).trans (he e le_rfl i)).trans
      (Nat.le_mul_of_pos_left _ (by norm_num : 0 < 64))) unique spelt
  refine ⟨P, C, Λ, Λ', hΛ, fun i => ⟨fun B B' hB hB' => ((HP i).1 B B' hB hB').mono ?_, fun C' hC =>
    ((HP i).2 C' hC).mono le_rfl le_rfl fun _ below => below.of_wp_le fun _ => le_rfl⟩⟩
  rintro _ _ ⟨r, ⟨_, _, _, before, rest, rfl⟩, output⟩
  obtain ⟨y, lines, rfl⟩ := shown_map.1 before
  exact ⟨r, ⟨_, y, _, lines, rest, rfl⟩, output⟩

/-- If the rounds run no circuits, their level is not seen. -/
theorem Rounds.shown_of_quiet {X : Interface} {H R : X.Query → Type} {ρ : Rounds X H R} {q : X.Query}
    (quiet : ∀ x j, (ρ.round q x j).Asks ⊤ ⊥) {B B' l r} (h : ShownThen (ρ.pre q) (ρ.rounds q) B B' l (some r)) :
    (ρ.alg q).Shown (display B) l (some (ρ.join q r)) := by
  obtain ⟨_, x, l, first, rounds, rfl⟩ := h
  have silent : (ρ.rounds q x).Asks ⊤ ⊥ := .collect fun j _ => quiet x j
  have rounds : (ρ.rounds q x).Shown (display B) l (some r) := by
    simpa using rounds.rename (φ := id) (good := ⊤) (ans := ⊤) (D' := display B) (fun _ _ _ _ => trivial)
      (fun J asked => (silent J asked).elim) (by simp [Display.onMachine]) fun _ _ => trivial
  exact shown_map.2 ⟨r, first.bind rounds, rfl⟩

end QL.Long
