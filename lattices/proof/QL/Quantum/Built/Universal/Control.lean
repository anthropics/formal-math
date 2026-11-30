/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Party.Control
public import QL.Quantum.Texts.Calls.Fast
import QL.Comb.List.Blocks

/-! # The control of the universal template (proof of P03 Lemma 18.8, first step)

A configuration consists of the outcomes so far and the number of steps of the present job that are done; the records,
the present job and the saved run of the algorithm are held beside it. A job is carried out on a work block of `B + 1`
wires and `B + 1` registers: the registers are exchanged with fresh ones, the gates are applied, the wires are read. A
step of the schedule is `none` (no call) or `some (k, b)` (a copy of the first or the second subroutine, or of its
inverse, is applied); a call waits for its copy. -/

public section

namespace QL

open Next

namespace Hole

variable {Y : Type} {a o B : ℕ}

/-! ## The directions of the calls -/

/-- For the calls in the jobs among the events in turn, whether the inverse is applied. -/
@[expose] def flagsOf (l : List ((HJob × List Bool) ⊕ BinaryTree)) : List Bool :=
  (l.filterMap Sum.getLeft?).flatMap fun e => e.1.gates.flags

theorem length_flagsOf (l) : (flagsOf l).length = ((l.filterMap Sum.getLeft?).map fun e => e.1.calls).sum :=
  List.length_flatMap

/-! ## Configurations -/

/-- A register is exchanged with a fresh one, or a gate is applied. -/
abbrev Op (B : ℕ) : Type := Fin (B + 1) ⊕ HGate (Fin (B + 1)) (Fin (B + 1))

/-- Whether the second subroutine is called and whether the inverse is applied, if the step is a call. -/
@[expose] def Op.flag : Op B → Option (Bool × Bool) := Sum.elim (fun _ => none) fun g => g.flag.map (g.second, ·)

/-- The gate is well formed. -/
@[expose] def Op.WF [HMode] [Phase] (a o : ℕ) : Op B → Prop := Sum.elim (fun _ => True) (HGate.WF a o)

/-- A wire or register of the work block. -/
@[expose] def spot (B i : ℕ) : Fin (B + 1) := ⟨min i B, Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

/-- The gate that does nothing. -/
@[expose] def idle {ι ρ : Type} : HGate ι ρ := .gate (.xor .nil 0 [] [])

/-- After a call one step is idle, so that a block of applications serves one call (P03, proof of Lemma 18.8). -/
@[expose] def spaced {ι ρ : Type} (l : List (HGate ι ρ)) : List (HGate ι ρ) :=
  l.flatMap fun g => g :: if g.flag.isSome then [idle] else []

theorem flip_idle {ι : Type} [DecidableEq ι] (x : ι → Bool) : Gate.flip .nil 0 [] [] x = x := funext fun _ => by
  simp [Gate.flip]

/-- The steps of a job. -/
@[expose] def prog (B : ℕ) (J : HJob) : List (Op B) :=
  (List.finRange (B + 1)).map .inl ++ (spaced (J.gates.on (spot B ·) (spot B ·)).unroll).map .inr

/-- The outcomes so far and the number of steps of the present job that are done. -/
abbrev Cfg : Type := List (List Bool) × UnaryNumber

section
variable (B) (nx : Next holeAns Y)

/-- The step that is next. -/
@[expose] def cur (c : Cfg) : Option (Op B) := (nx c.1).elim (fun _ => none) fun J => (prog B J)[c.2.n]?

/-- The step that is carried out at the step `σ` of the schedule. -/
@[expose] def go (σ : Option (Bool × Bool)) (c : Cfg) : Option (Op B) := (cur B nx c).filter fun g => g.flag = σ

/-- The job is done, the wires are read. -/
@[expose] def rd (c : Cfg) : Bool := (nx c.1).isRight && (cur B nx c).isNone

/-- The next configuration, if the wires hold `x`. -/
@[expose] def nxt (σ : Option (Bool × Bool)) (c : Cfg) (x : Fin (B + 1) → Bool) : Cfg :=
  if rd B nx c then (c.1 ++ [(List.ofFn x).take ((nx c.1).elim (fun _ => 0) HJob.w)], ⟨0⟩)
  else if (go B nx σ c).isSome then (c.1, ⟨c.2.n + 1⟩) else c

/-- Whatever is read, the algorithm has halted at the end of the schedule. -/
@[expose] def Done : List (Option (Bool × Bool)) → Cfg → Prop
  | [], c => (nx c.1).isLeft
  | σ :: s, c => ∀ x, Done s (nxt B nx σ c x)

/-- The configurations that may occur. -/
@[expose] def Live (c : Cfg) : Prop := Seen nx c.1 ∧ c.2.n ≤ 3 * B + 1

end

/-- At most `B` jobs, which are well formed and take at most `B` steps each. -/
structure Meek [HMode] [Phase] (a o B : ℕ) (nx : Next holeAns Y) : Prop where
  wf : ∀ u J, Seen nx u → nx u = .inr J → J.WF a o ∧ J.cost ≤ B
  jobs : ∀ u, Seen nx u → u.length ≤ B

/-- The copies in the directions `l` of the first subroutine and, if there are `two`, of the second one. -/
@[expose] def block (two : Bool) (l : List Bool) : List (Option (Bool × Bool)) :=
  l.map (fun b => some (false, b)) ++ bif two then l.map fun b => some (true, b) else []

/-- For each member of `p`, `t` steps without calls and an application in its direction, or a pair; then `t` steps. -/
@[expose] def schedule (two keep : Bool) (t : ℕ) (p : List Bool) : List (Option (Bool × Bool)) :=
  (p.flatMap fun b => List.replicate t none ++ block two (bif keep then [b] else [false, true])) ++
    List.replicate t none

/-- The number of applications. -/
@[expose] def applications (keep : Bool) (p : List Bool) : ℕ := bif keep then p.length else 2 * p.length

theorem directions_schedule (t p) : (schedule false true t p).reduceOption.map Prod.snd = p := by
  induction p <;> simp_all [schedule, block, List.reduceOption]

theorem count_schedule (two keep t p k) : (schedule two keep t p).reduceOption.countP
    (fun x => (two && x.1) == k) = (bif k then two.toNat else 1) * applications keep p := by
  induction p <;> cases two <;> cases keep <;> cases k <;>
    simp_all [schedule, block, applications, List.reduceOption] <;> omega

variable {nx : Next holeAns Y}

theorem Meek.length_prog [HMode] [Phase] (h : Meek a o B nx) {u J} (hu : Seen nx u) (e : nx u = .inr J) :
    (prog B J).length ≤ 3 * B + 1 := by
  have := (h.wf u J hu e).2
  have := J.gates.length_unroll_le
  have twice {ι ρ : Type} (l : List (HGate ι ρ)) : (spaced l).length ≤ l.length * 2 :=
    List.length_flatMap_le_mul fun _ _ => by split_ifs <;> simp
  have := twice (J.gates.on (spot B ·) (spot B ·)).unroll
  simp only [prog, List.length_append, List.length_map, List.length_finRange, HCirc.unroll_on, HJob.cost] at *
  omega

private theorem cur_eq {c : Cfg} {J} (e : nx c.1 = .inr J) : cur B nx c = (prog B J)[c.2.n]? := by rw [cur, e]; rfl

private theorem nxt_halt {c : Cfg} {y} (e : nx c.1 = .inl y) (σ x) : nxt B nx σ c x = c := by simp [nxt, rd, go, cur, e]

private theorem nxt_read {c : Cfg} {J} (e : nx c.1 = .inr J) (e' : (prog B J)[c.2.n]? = none) (σ x) :
    nxt B nx σ c x = (c.1 ++ [(List.ofFn x).take J.w], ⟨0⟩) := by simp only [nxt, rd, cur_eq e, e, e']; rfl

private theorem nxt_op {c : Cfg} {J g} (e : nx c.1 = .inr J) (e' : (prog B J)[c.2.n]? = some g) (σ x) :
    nxt B nx σ c x = if g.flag = σ then (c.1, ⟨c.2.n + 1⟩) else c := by
  by_cases h : g.flag = σ <;> simp [nxt, rd, go, cur_eq e, e', h]

theorem Meek.length_take [HMode] [Phase] (h : Meek a o B nx) {u J} (hu : Seen nx u) (e : nx u = .inr J)
    (x : Fin (B + 1) → Bool) : ((List.ofFn x).take J.w).length = J.w := by
  have := (h.wf u J hu e).2
  simp only [HJob.cost, List.length_take, List.length_ofFn] at *
  omega

theorem Meek.live_nxt [HMode] [Phase] (h : Meek a o B nx) {c} (hc : Live B nx c) (σ x) :
    Live B nx (nxt B nx σ c x) := by
  cases e : nx c.1 with
  | inl y => rwa [nxt_halt e]
  | inr J =>
    cases e' : (prog B J)[c.2.n]? with
    | none => rw [nxt_read e e']; exact ⟨hc.1.snoc e (h.length_take hc.1 e x), Nat.zero_le _⟩
    | some g =>
      rw [nxt_op e e']
      split
      exacts [⟨hc.1, (List.getElem?_eq_some_iff.1 e').1.trans_le (h.length_prog hc.1 e)⟩, hc]

theorem spot_injective {n : ℕ} (h : n ≤ B) : Function.Injective fun i : Fin n => spot B i := fun i j e => by
  have := congrArg Fin.val e
  simp only [spot] at this
  omega

private theorem Meek.wf_prog [HMode] [Phase] (h : Meek a o B nx) {u J} (hu : Seen nx u) (e : nx u = .inr J) :
    ∀ g ∈ prog B J, g.WF a o := by
  intro g hg
  obtain ⟨wf, le⟩ := h.wf _ J hu e
  rw [HJob.cost] at le
  obtain hg | hg := List.mem_append.1 hg <;> obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hg
  · trivial
  · obtain ⟨g', mem, rfl | wait⟩ : ∃ g' ∈ _, g = g' ∨ _ := by
      simpa only [spaced, List.mem_flatMap, List.mem_cons] using hg'
    · exact (HCirc.WF.on wf (spot_injective (by omega)) (spot_injective (by omega))).unroll g mem
    · split_ifs at wait <;> simp at wait
      exact wait ▸ ⟨.nil, nofun⟩

theorem Meek.go [HMode] [Phase] (h : Meek a o B nx) {c} (hc : Seen nx c.1) {σ g} (e : go B nx σ c = some g) :
    g.flag = σ ∧ g.WF a o := by
  obtain ⟨e, e'⟩ := Option.filter_eq_some_iff.1 e
  refine ⟨by simpa using e', ?_⟩
  cases e₁ : nx c.1 with
  | inl y => simp [cur, e₁] at e
  | inr J => exact h.wf_prog hc e₁ g (List.mem_of_getElem? (cur_eq e₁ ▸ e))

private theorem flags_prog (J : HJob) :
    ((prog B J).filterMap Op.flag).map Prod.snd = J.gates.flags := by
  have e (g : HGate (Fin J.w) (Fin J.r)) : (g.map (fun i => spot B i.1) fun i => spot B i.1).flag = g.flag := by
    cases g <;> rfl
  have flags {ι ρ : Type} (l : List (HGate ι ρ)) : (spaced l).filterMap HGate.flag = l.filterMap HGate.flag := by
    induction l with
    | nil => rfl
    | cons g l ih =>
      rw [spaced, List.flatMap_cons, List.filterMap_append, ← spaced, ih]
      cases e : g.flag <;> simp [e, show (idle : HGate ι ρ).flag = none from rfl]
  simp [prog, List.filterMap_map, List.map_filterMap, Function.comp_def, Op.flag, flags, HCirc.unroll_on,
    HCirc.flags, e]

/-- What the steps for the jobs among the events wait for; the last step of a job reads the wires. -/
private def waits (B : ℕ) (l : List ((HJob × List Bool) ⊕ BinaryTree)) : List (Option (Bool × Bool)) :=
  (l.filterMap Sum.getLeft?).flatMap fun e => (prog B e.1).map Op.flag ++ [none]

private theorem Done.of_halt {c : Cfg} {y} (e : nx c.1 = .inl y) (s) : Done B nx s c := by
  induction s with
  | nil => simp [Done, e]
  | cons σ s ih => exact fun x => (nxt_halt e σ x).symm ▸ ih

/-- After the outcomes `u` the control is that of `w`, and what the steps to come wait for occurs in turn in `s`. -/
private theorem Meek.done_of_sublist [HMode] [Phase] (h : Meek a o B nx) {w : Cryptography.Text holeSig Y} {u s}
    (rest : ∀ v, nx (u ++ v) = w.control holeAns v) (seen : Seen nx u)
    (H : ∀ v, Seen nx (u ++ v) → (waits B (w.log v)).Sublist s) : Done B nx s (u, ⟨0⟩) := by
  induction w using Cryptography.Process.text_induction generalizing u s with
  | ret y => exact .of_halt (u.append_nil ▸ rest []) s
  | record v k ih => exact ih () rest seen H
  | draw μ k ih => exact ih _ rest seen H
  | put J k ih =>
    have job : nx u = .inr J := u.append_nil ▸ rest []
    suffices ∀ n, (∀ (l : List Bool) v, Seen nx (u ++ l :: v) → (((prog B J).drop n).map Op.flag ++
        none :: waits B (Cryptography.Process.log (k l) v)).Sublist s) → Done B nx s (u, ⟨n⟩) from
      this 0 fun l v seen => by simpa [waits, Cryptography.Process.log] using H (l :: v) seen
    clear H
    induction s with
    | nil => exact fun n H => by simpa using H _ [] (seen.snoc job (List.length_replicate (a := false)))
    | cons σ s later =>
      intro n H x
      cases next : (prog B J)[n]? with
      | none =>
        rw [nxt_read (c := (u, ⟨n⟩)) job next]
        rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.1 next)] at H
        exact ih _ (fun v => (congrArg nx (List.append_assoc ..)).trans (rest (_ :: v)))
          (seen.snoc job (h.length_take seen job x))
          fun v seen => (H _ v (by simpa using seen)).of_cons_cons
      | some g =>
        obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 next
        rw [nxt_op (c := (u, ⟨n⟩)) job next]
        split
        · exact later _ fun l v seen => (List.drop_eq_getElem_cons lt ▸ H l v seen :).of_cons_cons
        · refine later _ fun l v seen => ?_
          have waiting := H l v seen
          rw [List.drop_eq_getElem_cons lt] at waiting ⊢
          exact waiting.of_cons_of_ne ‹_›

/-- At most `t` steps, whose calls find their directions, seen through `φ`, in turn in `p`: for each member `b` of `p`
the applications `block b` serve one call. -/
private theorem sublist_blocks {K : Type} {φ : K → Bool} {block : Bool → List (Option K)} {t : ℕ}
    {L : List (Option K)} (serves : ∀ k, some k ∈ L → some k ∈ block (φ k)) (short : L.length ≤ t) {p}
    (calls : (L.reduceOption.map φ).Sublist p) :
    L.Sublist ((p.flatMap fun b => List.replicate t none ++ block b) ++ List.replicate t none) := by
  have free {L : List (Option K)} (short : L.length ≤ t) (none : ∀ x ∈ L, x = none) :
      L.Sublist (List.replicate t .none) := List.sublist_replicate_iff.2 ⟨_, short, List.eq_replicate_iff.2 ⟨rfl, none⟩⟩
  induction p generalizing L with
  | nil => exact free short (by simpa [List.reduceOption] using calls)
  | cons b p ih =>
    rw [List.flatMap_cons, List.append_assoc]
    obtain skip | ⟨_, first, rest⟩ := List.sublist_cons_iff.1 calls
    · exact (ih serves short skip).trans (List.sublist_append_right ..)
    obtain ⟨b', _, found, rfl, rfl⟩ := List.map_eq_cons_iff.1 first
    obtain ⟨L₁, _, L₂, rfl, none, ⟨⟩, rfl⟩ := List.filterMap_eq_cons_iff.1 found
    rw [List.length_append, List.length_cons] at short
    exact List.append_cons .. ▸ ((free (by omega) none).append
      (List.singleton_sublist.2 (serves b' (by simp_all)))).append
      (ih (fun k mem => serves k (by simp [mem])) (by omega) rest)

/-- P03, proof of Lemma 18.8: a call is delayed until an application of its direction comes, or «the `i`-th call is
delayed until the `i`-th of these pairs of applications». -/
theorem Meek.done_schedule [HMode] [Phase] {w : Cryptography.Text holeSig Y} {T : Alg holeSig Y}
    (unrolls : w.Unrolls holeAns T) (h : Meek a o B (w.control holeAns)) {two keep p} (modes : HMode.two → two = true)
    (H : ∀ l y, T.Shown (.aloud holeAns) l y → ((flagsOf l).map (keep && ·)).Sublist p) {t}
    (ht : (3 * B + 2) * B ≤ t) : Done B (w.control holeAns) (schedule two keep t p) ([], ⟨0⟩) := by
  refine h.done_of_sublist (fun _ => rfl) .nil fun v (seen : Seen _ v) => ?_
  have small : ∀ e ∈ w.called v, ((prog B e.1).map Op.flag ++ [none]).length ≤ 3 * B + 2 ∧
      ∀ g ∈ prog B e.1, g.WF a o := by
    induction seen with
    | nil => simp [Cryptography.Process.called_nil]
    | snoc seen job _ ih =>
      rw [Cryptography.Process.called_concat job, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨ih, by simpa using h.length_prog seen job, h.wf_prog seen job⟩
  have jobs : (w.called v).length ≤ B := by simpa using (congrArg List.length seen.called.1).trans_le (h.jobs v seen)
  have short : (waits B (w.log v)).length ≤ t :=
    calc _ ≤ (w.called v).length * (3 * B + 2) := List.length_flatMap_le_mul fun e he => (small e he).1
      _ ≤ (3 * B + 2) * B := (mul_comm ..).trans_le (Nat.mul_le_mul_left _ jobs)
      _ ≤ t := ht
  have calls : ((waits B (w.log v)).reduceOption.map (keep && ·.2)).Sublist p := by
    simpa [waits, flagsOf, List.reduceOption, List.filterMap_flatMap, List.filterMap_map, ← flags_prog (B := B),
      List.map_flatMap, Function.comp_def] using H _ _ (unrolls.shown seen.called.2)
  refine sublist_blocks (fun k mem => ?_) short calls
  obtain ⟨e, he, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨g, hg, flag⟩ : ∃ g ∈ prog B e.1, g.flag = some k := by simpa using mem
  have second : k.1 = true → two = true := fun alt => by
    have wf := (small e he).2 g hg
    rcases g with _ | _ | _ | _ | _ <;> cases flag
    exact modes (wf.1 alt).2
  revert second
  obtain ⟨_ | _, _ | _⟩ := k <;> cases keep <;> cases two <;> decide

end Hole

open Hole
variable {Γ Δ : Ctx} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {a o B : Γ.ι → ℕ} {nx : ∀ i, Next holeAns (Y i)}

theorem Poly.hole_schedule (two keep : Bool) {t : Γ.ι → ℕ} {p : Γ.ι → List Bool} (ht : PolyU Γ t) (hp : Poly Γ p) :
    Poly Γ fun i => schedule two keep (t i) (p i) := by poly [schedule, block]

private theorem Hole.Meek.seen [HMode] [Phase] {Y : Type} {a o B : ℕ} {nx : Next holeAns Y} (h : Meek a o B nx) {u}
    (hu : Seen nx u) : u.length ≤ B ∧ ∀ l ∈ u, l.length ≤ B := by
  refine ⟨h.jobs u hu, fun l hl => ?_⟩
  obtain ⟨v, J, hv, e, hy⟩ := hu.mem l hl
  have : 2 * J.w + _ + _ ≤ B := (h.wf v J hv e).2
  exact hy.le.trans (by omega)

omit [∀ i, Enc (Y i)] in
theorem Small.hole_live [HMode] [Phase] (hB : PBd Γ B) (h : ∀ i, Meek (a i) (o i) (B i) (nx i)) :
    Small Γ (fun _ => Cfg) fun i => Live (B i) (nx i) := by
  have bit : Small Γ (fun _ => Bool) fun _ _ => True := .of_le (.const 2) fun _ b _ => by cases b <;> simp [leafCount]
  have number : PBd Γ fun i => 3 * B i + 1 := by poly
  refine (((bit.list hB).list hB).prod (.un number)).mono fun i _ ⟨seen, steps⟩ => ?_
  obtain ⟨few, short⟩ := (h i).seen seen
  exact ⟨⟨few, fun l hl => ⟨short l hl, fun _ _ => trivial⟩⟩, steps⟩

private theorem Poly.hole_prog {J : Γ.ι → HJob} (hB : PolyU Γ B) (hJ : Poly Γ J) (le : ∀ i, (J i).cost ≤ B i) :
    Poly Γ fun i => prog (B i) (J i) := by
  have hC : Poly Γ fun i => (J i).gates.on (fun k => UnaryNumber.mk k) fun k => UnaryNumber.mk k :=
    PolyT.tl (PolyT.tl hJ)
  have cl {P} : Poly (Γ.ext (fun _ => UnaryNumber) P) fun p => spot (B p.1) p.2.1.n := by poly [spot]
  have hD : Poly Γ fun i => (J i).gates.on (spot (B i) ·) (spot (B i) ·) :=
    (hC.hcirc_on (e := fun i k => spot (B i) k.n) (f := fun i k => spot (B i) k.n) cl cl).congr fun i => by
      simp only [HCirc.on, List.map_map, Function.comp_def]
      refine List.map_congr_left fun b _ => congrArg _ (List.map_congr_left fun g _ => ?_)
      rcases g with (_ | _ | _) | _ | _ | _ <;> simp [HGate.map, Gate.map]
  refine (hB.un_succ.list_finRange.list_map Poly.var.inl).list_append
    (((hD.hcirc_unroll (hB.bd.of_le fun i => ?_)).list_flatMap (by poly [idle])).list_map
      Poly.var.inr)
  exact HCirc.length_unroll_le.trans ((HCirc.cost_on ..).trans_le ((Nat.le_add_left ..).trans (le i)))

private derive_poly Op.flag

omit [∀ i, Enc (Y i)] in
private theorem Poly.go_of_cur {φ : Δ.ι → Γ.ι} {c : Δ.ι → Cfg} {σ : Δ.ι → Option (Bool × Bool)}
    (current : Poly Δ fun k => cur (B (φ k)) (nx (φ k)) (c k)) (hσ : Poly Δ σ) :
    Poly Δ fun k => go (B (φ k)) (nx (φ k)) (σ k) (c k) := by
  refine (current.option_bind (f := fun k g => if g.flag = σ k then .some g else .none) (by poly)).congr fun k => ?_
  rw [go]
  cases cur (B (φ k)) (nx (φ k)) (c k) <;> simp [Option.filter]

variable [HMode] [Phase] (hB : PolyU Γ B) (h : ∀ i, Meek (a i) (o i) (B i) (nx i))
  {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {c : Δ.ι → Cfg} (hc : Poly Δ c) (seen : ∀ k, Seen (nx (φ k)) (c k).1)
  {σ : Δ.ι → Option (Bool × Bool)}
include hB h hφ hc seen

section
variable (job : Poly Δ fun k => nx (φ k) (c k).1)
include job

private theorem Poly.hole_cur : Poly Δ fun k => cur (B (φ k)) (nx (φ k)) (c k) :=
  job.sum_elim .none ((Poly.hole_prog (hB.le hφ).weaken .var
    fun p => ((h _).wf _ _ (seen p.1) p.2.2).2).list_getElem?_un hc.snd.weaken)

theorem Poly.hole_go (hσ : Poly Δ σ) : Poly Δ fun k => go (B (φ k)) (nx (φ k)) (σ k) (c k) :=
  (hole_cur hB h hφ hc seen job).go_of_cur hσ

theorem Poly.hole_rd : Poly Δ fun k => rd (B (φ k)) (nx (φ k)) (c k) :=
  job.sum_isRight.bool_and (hole_cur hB h hφ hc seen job).option_isNone

end

/-- The next configuration with what is held beside it: the saved run is resumed only if the wires are read. -/
theorem Next.Saves.nxt {K : Type} [Enc K] {mk : Γ.ι → List (List Bool) → List BinaryTree}
    {save : Γ.ι → List (List Bool) → K} (once : Saves Γ nx mk save)
    (now : Poly Δ fun k => memory (nx (φ k)) (mk (φ k)) (save (φ k)) (c k).1)
    (hσ : Poly Δ σ) {x : ∀ k, Fin (B (φ k) + 1) → Bool} (hx : Poly Δ x) :
    Poly Δ fun k => (memory (nx (φ k)) (mk (φ k)) (save (φ k)) (nxt (B (φ k)) (nx (φ k)) (σ k) (c k) (x k)).1,
      nxt (B (φ k)) (nx (φ k)) (σ k) (c k) (x k)) := by
  have current := Poly.hole_cur hB h hφ hc seen now.snd.fst
  refine current.share ?_
  keep current
  let outcome k := (List.ofFn (x k)).take ((nx (φ k) (c k).1).elim (fun _ => 0) HJob.w)
  have job : Poly Δ fun k => nx (φ k) (c k).1 := now.snd.fst
  have width : PolyU Δ fun k => (nx (φ k) (c k).1).elim (fun _ => 0) HJob.w :=
    (job.sum_elim (f := fun _ _ => UnaryNumber.mk 0) (g := fun _ J => UnaryNumber.mk J.w) (.const _)
      (HJob.polyU_w Poly.var)).congr
      fun k => by dsimp only; cases nx (φ k) (c k).1 <;> rfl
  have read : Poly Δ outcome := .list_take_un width hx.ofFn_fun
  have answers k (done : rd (B (φ k)) (nx (φ k)) (c k) = true) :
      ∃ J, nx (φ k) (c k).1 = .inr J ∧ (outcome k).length = J.w := by
    obtain ⟨J, e⟩ := Sum.isRight_iff.1 (Bool.and_eq_true_iff.1 done).1
    exact ⟨J, e, by simpa only [outcome, e, Sum.elim_inr] using (h _).length_take (seen k) e (x k)⟩
  let kept k := memory (nx (φ k)) (mk (φ k)) (save (φ k))
  have done : Poly Δ fun k => rd (B (φ k)) (nx (φ k)) (c k) := job.sum_isRight.bool_and current.option_isNone
  let Ξ := Δ.sub fun k => rd (B (φ k)) (nx (φ k)) (c k) = true
  have answered :
      Poly Ξ fun k => (kept k.1 ((c k.1).1 ++ [outcome k.1]), (c k.1).1 ++ [outcome k.1], UnaryNumber.mk 0) :=
    (read.weakenSub (R := fun k => rd (B (φ k)) (nx (φ k)) (c k) = true)).share fun read =>
      (once.later hφ.sub.ext (fun k => ⟨seen k.1.1, answers k.1.1 k.1.2⟩) now.weakenSub.weaken read).mk
        ((hc.fst.weakenSub.weaken.list_append (read.cons .nil)).mk (.const _))
  let within k : Cfg := if (go (B (φ k)) (nx (φ k)) (σ k) (c k)).isSome then ((c k).1, ⟨(c k).2.n + 1⟩) else c k
  have advanced : Poly Δ within :=
    (current.go_of_cur hσ).option_isSome.eq_true.ite' (hc.fst.mk hc.snd.un_n.un_succ) hc
  refine (done.eq_true.ite (b := fun k => (kept k ((c k).1 ++ [outcome k]), (c k).1 ++ [outcome k], UnaryNumber.mk 0))
    (b' := fun k => (kept k (c k).1, within k)) answered (now.mk advanced).weakenSub).congr fun k => ?_
  unfold Hole.nxt within
  split_ifs <;> rfl

end QL
