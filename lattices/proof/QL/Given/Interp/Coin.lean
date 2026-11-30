/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Short.ToPoly
public import QL.Machine.Runs.Priced
import QL.Host.Stacks.Given
public import QL.Machine.Table.Tabled
public import QL.Machine.Table.Itinerary
public import QL.Close.Format.Reading

/-! # The output of a program that halts in time; a deterministic program is run until it halts -/

public section

namespace QL

open Crypto ITree Tape

theorem lawOf_map {Ω α β : Type} {ar : Arity Ω Empty} {K : OracleLaw ar} (f : α → β) (t : Comp ar.qsig α) (x) :
    lawOf K (t.map f) x = (lawOf K t x).map (Prod.map (Option.map f) id) := by
  induction t generalizing x with
  | done => simp [lawOf, PMF.pure_map]
  | ask e q k ih => cases e <;> simp [lawOf, ih, PMF.map_bind, PMF.pure_map]

theorem TimeWithOracles.within {Ω α β : Type} [DecidableEq Ω] [Enc α] [Enc β] {ar : Arity Ω Empty}
    {P : Prog Ω Empty} {x : α} {T S : ℝ} {ok : β → Prop} {n : ℕ} (h : TimeWithOracles ar P x T (space := S) ok)
      (hT : T ≤ n) :
    P.Within ar [(wordsOf x).length] 0 n (· = wordsOf x) :=
  Prog.within_iff.2 fun _ e => e ▸ h.halts hT

/-- A deterministic program has one output. -/
theorem DeterministicTime.exists_output {α β : Type} [Enc α] [Enc β] {M : Prog Empty Empty} {x : α} {T S : ℝ}
    {good : β → Prop} (h : DeterministicTime M x T (space := S) good) :
      ∃ y, good y ∧ DeterministicTime M x T (space := S) (· = y) := by
  obtain ⟨hM, N, h⟩ := h
  obtain ⟨r, only, -⟩ := runsWith_classical hM [(wordsOf x).length] N (wordsOf x) (ar := .empty) nofun N
  obtain ⟨halted, time, space, y, hy, written⟩ := h nofun r (only ▸ List.mem_singleton_self r)
  refine ⟨y, hy, hM, N, fun O r' hr => ?_⟩
  obtain rfl : O = nofun := funext nofun
  obtain rfl : r' = r := List.mem_singleton.1 (only ▸ hr)
  exact ⟨halted, time, space, y, rfl, written⟩

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
  {T S : Γ.ι → ℝ} {ok : ∀ i, β i → Prop} {n : Γ.ι → ℕ}

/-- The output has been written after `n` transitions. -/
theorem DeterministicTime.says_result {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {x : α} {T S : ℝ}
    {ok : β → Prop} {n : ℕ} (h : DeterministicTime P x T (space := S) ok) (hT : T ≤ n)
      (hok : ∀ y, ok y → bitSize y < n) :
    ∃ y, ok y ∧ Says (P.result .empty nofun [(wordsOf x).length] (wordsOf x) n n) y := by
  obtain ⟨_, ends, -⟩ := (h.within hT).tree_eq_final h.1 rfl
  rw [(h.within hT).result_eq_final h.1 rfl]
  exact (ends ▸ h.all_tree hT hok).result

/-- The output does not depend on the bounds. -/
theorem DeterministicTime.unique {α β : Type} [Enc α] [Enc β] [Enc.Injective β] {P : Prog Empty Empty} {x : α}
    {T S T' S' : ℝ} {y y' : β} (h : DeterministicTime P x T (space := S) (· = y))
      (h' : DeterministicTime P x T' (space := S') (· = y')) :
    y = y' := by
  let n := ⌈T⌉₊ + ⌈T'⌉₊ + bitSize y + bitSize y' + 1
  have written {T S : ℝ} {z : β} (run : DeterministicTime P x T (space := S) (· = z)) (timely : ⌈T⌉₊ ≤ n)
      (short : bitSize z < n) :=
    run.says_result (Nat.ceil_le.1 timely) fun _ e => e ▸ short
  obtain ⟨_, rfl, first⟩ := written h (by omega) (by omega)
  obtain ⟨_, rfl, second⟩ := written h' (by omega) (by omega)
  exact first.unique second

/-! ## A given program is run until it halts: the bound for its time is proved, not computed -/

open ProgramTable

/-- One transition; lengths are cut at the greatest one that has been named so far. -/
private def stride (T : Table) (p : ℕ × Config) : ℕ × Config :=
  (max p.1 (p.2.need T), step T (max p.1 (p.2.need T)) (0, []) p.2)

/-- The number of transitions until the main program has halted. -/
private noncomputable def span (T : Table) (s : Config) : ℕ := sInf {k | ((stride T)^[k] (0, s)).2.Fin T}

/-- The states of the program on `x`, until it has halted. -/
noncomputable def course {α : Type} [Enc α] (P : Prog Empty Empty) (x : α) : List Snapshot :=
  let s := Config.start (table Empty.elim P).2 [(wordsOf x).length] (wordsOf x)
  (List.iterate (stride (table Empty.elim P).1) (0, s) (span (table Empty.elim P).1 s + 1)).map (·.2.snapshot)

/-- The bits of the output, as many as the cells can fill with the string of an object. -/
@[expose] def ProgramTable.Memory.written (C : Memory) : BitVec (128 * C.mem.length) := readBits C.word (C.areg 0) _

theorem ProgramTable.Memory.says_written {β : Type} [Enc β] {C : Memory} {m} {y : β}
    (spelt : Says (readBits C.word (C.areg 0) m) y) : Says C.written y := by
  have cells a (ne : C.word a ≠ 0) : a ∈ (C.mem.map (·.1)).toFinset := by_contra fun absent => ne <| by
    rw [Memory.word, ProgramTable.get, List.lookup_eq_none_iff.2 fun p mem => ?_, Option.getD_none]
    exact bne_iff_ne.2 fun e => absent (List.mem_toFinset.2 (e ▸ List.mem_map_of_mem mem))
  exact (shows_of_says spelt).says (((shows_of_says spelt).bitSize_lt cells).trans_le
    (Nat.mul_le_mul_left _ ((List.toFinset_card_le _).trans_eq (List.length_map _))))

theorem ProgramTable.Memory.polyU_cells {C : Γ.ι → Memory} (hC : Poly Γ C) :
    PolyU Γ fun i => 128 * (C i).mem.length := by
  poly

/-- What the written bits spell after the first one. -/
def ProgramTable.Memory.output (C : Memory) : BinaryTree := .parse (bitList C.written).tail

theorem ProgramTable.Memory.output_eq {C : Memory} {m} {y : BinaryTree}
    (spelt : Says (readBits C.word (C.areg 0) m) y) :
    C.output = y := by
  obtain ⟨rest, spelled⟩ := C.says_written spelt
  exact (congrArg (BinaryTree.parse ·.tail) (bitsOf_eq y ▸ spelled).symm).trans
    (BinaryTree.parse_prefixCode_append y rest)

@[poly] theorem ProgramTable.Memory.output.poly {C : Γ.ι → Memory} (hC : Poly Γ C) : Poly Γ fun i => (C i).output := by
  poly [Memory.output, Memory.written]

/-- What the last state spells. -/
def output (l : List Snapshot) : BinaryTree :=
  let s := (l.getLastD (0, [], [], [])).2
  Memory.output ⟨s.1, s.2.1, s.2.2⟩

section
variable {T : Table} {num} {P : Prog Empty Empty} {j n : ℕ} {ps input} (h : DescribesAt T num P j) (hP : P.Classical)
  (halts : P.Within .empty ps 0 n (· = input))
include h hP halts

/-- No length is cut. -/
private theorem iterate_stride {M} (room : 64 * n ≤ M) (k : ℕ) :
    ∃ a ≤ M, (stride T)^[k] (0, .start j ps input) = (a, (step T M (0, []))^[k] (.start j ps input)) ∧
      ((step T M (0, []))^[k] (.start j ps input)).due ≤ a := by
  induction k with
  | zero => exact ⟨0, M.zero_le, rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨a, le, same, due⟩ := ih
    have cut := max_le le (h.need_le hP halts room k)
    simp only [Function.iterate_succ_apply', same, stride,
      step_congr (le_max_of_le_left due) (le_max_right ..) le_rfl cut]
    exact ⟨_, cut, rfl, due_step (le_max_of_le_left due) (le_max_right ..)⟩

private theorem span_spec : span T (.start j ps input) ≤ n ∧
    ((stride T)^[span T (.start j ps input)] (0, .start j ps input)).2.Fin T := by
  obtain ⟨_, -, same, -⟩ := iterate_stride h hP halts le_rfl n
  have fin : n ∈ {k | ((stride T)^[k] (0, .start j ps input)).2.Fin T} :=
    (congrArg (·.2.Fin T) same).mpr (h.fin hP halts le_rfl)
  exact ⟨Nat.sInf_le fin, Nat.sInf_mem ⟨n, fin⟩⟩

end

/-- The list is that of the states, and the last one holds the output. -/
theorem course_spec {α : Type} [Enc α] {P : Prog Empty Empty} {x : α} {n : ℕ} (hP : P.Classical)
    (halts : P.Within .empty [(wordsOf x).length] 0 n (· = wordsOf x)) :
    Itinerary P x (course P x) ∧ ∀ m (y : BinaryTree),
      Says (P.result .empty nofun [(wordsOf x).length] (wordsOf x) m n) y → output (course P x) = y := by
  have h := at_table Empty.elim P
  obtain ⟨early, fin⟩ := span_spec h hP halts
  have same k : ((stride _)^[k] _).2 = (step _ (64 * n) _)^[k] _ :=
    (iterate_stride h hP halts le_rfl k).elim fun _ h => congrArg Prod.snd h.2.1
  rw [same] at fin
  have listed := h.passage hP halts le_rfl fin
  have result := h.result hP halts le_rfl
  unfold Itinerary course
  generalize Config.start .. = s, (table Empty.elim P).1 = T at *
  have states k : (List.iterate (stride T) (0, s) k).map (·.2.snapshot) =
      (List.iterate (step T (64 * n) (0, [])) s k).map (·.snapshot) :=
    List.ext_getElem (by simp) fun k _ _ => by simp [same]
  refine ⟨states _ ▸ listed, fun m y spelt => ?_⟩
  obtain ⟨k, more⟩ := Nat.exists_eq_add_of_le' early
  have last : (step T (64 * n) (0, []))^[n] s = (step T (64 * n) (0, []))^[span T s] s := by
    rw [← Function.iterate_fixed (step_fin fin _) k, ← Function.iterate_add_apply, ← more]
  replace spelt := result m ▸ spelt
  rw [last, Config.out, ite_eq_left fin] at spelt
  rw [states, List.iterate_add, List.map_append, output, List.iterate, List.iterate, List.map_singleton,
    List.getLastD_concat]
  exact Memory.output_eq spelt

theorem Poly.output {l : Γ.ι → List Snapshot} (hl : Poly Γ l) : Poly Γ fun i => output (l i) :=
  have last := (hl.list_getLastD (.const (0, [], [], []))).snd
  Memory.output.poly (last.of_enc (b := fun _ => Memory.mk ..) fun _ => rfl)

/-- A classical program whose time is polynomially bounded is run until it halts; it is given by its table. -/
theorem Poly.course {P : Γ.ι → Prog Empty Empty} (table : Poly Γ fun i => table Empty.elim (P i)) (hx : Poly Γ x)
    (hn : PBd Γ n) (hP : ∀ i, (P i).Classical)
    (halts : ∀ i, (P i).Within .empty [(QL.wordsOf (x i)).length] 0 (n i) (· = QL.wordsOf (x i))) :
    Poly Γ fun i => course (P i) (x i) := by
  classical
  have input := hx.wordsOf
  let T i := (ProgramTable.table Empty.elim (P i)).1
  let s i := Config.start (ProgramTable.table Empty.elim (P i)).2 [(QL.wordsOf (x i)).length] (QL.wordsOf (x i))
  let M i := (QL.wordsOf (x i)).length + n i * 128
  let after i j := (stride (T i))^[j] (0, s i)
  have hT : Poly Γ T := table.fst
  have hs : Poly Γ s := Config.start.poly table.snd (input.list_length.cons .nil) input
  have hM : PBd Γ M := (PBd.length input).add (hn.mul (.const _))
  have room i : (s i).peak + n i * 128 ≤ M i := Nat.add_le_add_right ((peak_start ..).trans_eq List.sum_singleton) _
  have uncut i j : ∃ a ≤ M i, after i j = (a, (step (T i) (M i) (0, []))^[j] (s i)) ∧ _ :=
    iterate_stride (at_table _ _) (hP i) (halts i) (by have := room i; omega) j
  have ends i : span (T i) (s i) ≤ n i ∧ (after i (span (T i) (s i))).2.Fin (T i) :=
    span_spec (at_table _ _) (hP i) (halts i)
  have grown i j (hj : j ≤ n i) : Grown (T i) (M i) (s i) j ((step (T i) (M i) (0, []))^[j] (s i)) := by
    induction j with
    | zero => exact .refl
    | succ j ih => exact Function.iterate_succ_apply' .. ▸ (ih (by omega)).step hj (room i) zero_le zero_le
  let G i (p : ℕ × Config) := p.1 ≤ 2 ^ M i ∧ ∃ j ≤ n i, Grown (T i) (M i) (s i) j p.2
  have small : Small Γ _ G := (Small.nat_le_two_pow hM).prod (small_grown hT hM hn hs)
  have good i j (hj : j ≤ span (T i) (s i)) : G i (after i j) :=
    have ⟨_, le, same, _⟩ := uncut i j
    same ▸ ⟨le.trans Nat.lt_two_pow_self.le, j, hj.trans (ends i).1, grown i j (hj.trans (ends i).1)⟩
  let I i (q : List (ℕ × Config) × ℕ × Config) :=
    (q.1.length ≤ n i ∧ ∀ p ∈ q.1, G i p) ∧ G i q.2 ∧ (stride (T i) q.2).1 ≤ M i
  have state : Poly (Γ.ext _ I) fun p => p.2.1.2 := Poly.var.snd.resize_small small.weaken fun p => p.2.2.2.1
  have cut : Poly (Γ.ext _ I) fun p => (stride (T p.1) p.2.1.2).1 :=
    state.fst.nat_max (Config.need.poly hT.weaken state.snd)
  have next : Poly (Γ.ext _ I) fun p => stride (T p.1) p.2.1.2 :=
    cut.mk (step.poly hT.weaken (.const _) state.snd (hM.weaken.of_le fun p => p.2.2.2.2) cut)
  have run : Poly Γ fun i => List.iterate (stride (T i)) (0, s i) (span (T i) (s i) + 1) := by
    refine .loop (I := I)
      (fun i q => if q.2.2.Fin (T i) then .inr (q.1 ++ [q.2]) else .inl (q.1 ++ [q.2], stride (T i) q.2))
      (fun i j => (List.iterate (stride (T i)) (0, s i) j, after i j)) (hn.of_le fun i => (ends i).1)
      (Poly.nil.mk ((Poly.const 0).mk hs)) (fun i j hj => ?_)
      (((small.list hn).prod small).mono fun _ _ h => ⟨h.1, h.2.1⟩) (fun i j hj => ?_) (fun i => ?_) (by poly)
    · refine ⟨⟨by simpa using hj.trans (ends i).1, fun p mem => ?_⟩, good i j hj, ?_⟩
      · obtain ⟨k, lt, rfl⟩ := List.mem_iterate.1 mem
        exact good i k (lt.le.trans hj)
      · obtain ⟨_, le, same, -⟩ := uncut i (j + 1)
        exact ((congrArg Prod.fst ((Function.iterate_succ_apply' ..).symm.trans same)).trans_le le :)
    · have busy : ¬(after i j).2.Fin (T i) := Nat.notMem_of_lt_sInf hj
      simp only [busy, ite_false, List.iterate_add, after, Function.iterate_succ_apply']
      rfl
    · rw [ite_eq_left (ends i).2, List.iterate_add]
      rfl
  exact (run.list_map (f := fun _ p => p.2.snapshot) (Config.snapshot.poly Poly.var.snd) :)

/-- The output is not much longer than the input and the time. -/
theorem DeterministicTime.pbd_leafCount {P : Prog Empty Empty} {T : Γ.ι → ℕ} {f : ∀ i, β i}
    (h : ∀ i, DeterministicTime P (x i) (T i) (space := S i) (· = f i)) (hx : Poly Γ x) (hT : PBd Γ T) :
    PBd Γ fun i => leafCount (f i) := by
  refine ((PBd.const 128).mul (hT.add (.length hx.wordsOf))).of_le fun i => ?_
  obtain ⟨_, out, all⟩ := (h i).bitSize_le_time.exists_out
  obtain ⟨_, _, ⟨same, short⟩, -⟩ := all.exists
  exact (leafCount_le_length_bitsOf _).trans (same ▸ short)

section
variable {α β : Type} [Enc α] [Enc β] {P : Prog Empty Empty} {x : α} {y : β} {T : ℕ} {S : ℝ}

theorem DeterministicTime.output_course (h : DeterministicTime P x T (space := S) (· = y)) :
    output (course P x) = enc y :=
  have timely : (T : ℝ) ≤ (T + bitSize y + 1 : ℕ) := Nat.cast_le.2 (by omega)
  have ⟨_, same, spelt⟩ := h.says_result timely fun _ e => e ▸ by omega
  (course_spec h.1 (h.within timely)).2 _ (enc y) (same ▸ spelt :)

end

/-- One run of a deterministic program gives the states and the output; the programs are given by their tables. -/
theorem DeterministicTime.poly_course_of_table {P : Γ.ι → Prog Empty Empty}
    (hP : Poly Γ fun i => table Empty.elim (P i)) {T : Γ.ι → ℕ} {f : ∀ i, β i}
    (h : ∀ i, DeterministicTime (P i) (x i) (T i) (space := S i) (· = f i)) (hx : Poly Γ x) (hT : PBd Γ T) :
    Poly Γ fun i => (course (P i) (x i), f i) :=
  have states := Poly.course hP hx hT (fun i => (h i).1) fun i => (h i).within le_rfl
  states.mk (states.output.of_enc fun i => (h i).output_course)

/-- The same for one program. -/
theorem DeterministicTime.poly_course {P : Prog Empty Empty} [tabled : Tabled nofun P] {T : Γ.ι → ℕ} {f : ∀ i, β i}
    (h : ∀ i, DeterministicTime P (x i) (T i) (space := S i) (· = f i)) (hx : Poly Γ x) (hT : PBd Γ T) :
    Poly Γ fun i => (course P (x i), f i) :=
  DeterministicTime.poly_course_of_table ((tabled.poly Γ).congr fun _ => congrArg (table · P) (funext nofun)) h hx hT

/-- A deterministic program whose time is polynomially bounded is run until it halts. -/
theorem DeterministicTime.poly {P : Prog Empty Empty} [Tabled nofun P] {T : Γ.ι → ℕ} {f : ∀ i, β i}
    (h : ∀ i, DeterministicTime P (x i) (T i) (space := S i) (· = f i)) (hx : Poly Γ x) (hT : PBd Γ T) : Poly Γ f :=
  (DeterministicTime.poly_course h hx hT).snd.resize (DeterministicTime.pbd_leafCount h hx hT)

/-- A program that is given by its description is run for `n` steps; it halts within them and its result spells `f`. -/
theorem Poly.of_described_within {f : ∀ i, β i} {d : Γ.ι → Table × ℕ} (hd : Poly Γ d) (hn : PolyU Γ n) (hx : Poly Γ x)
    (h : ∀ i, ∃ P, DescribesAt (d i).1 nofun P (d i).2 ∧ P.Classical ∧
      P.Within .empty [(QL.wordsOf (x i)).length] 0 (n i) (· = QL.wordsOf (x i)) ∧
      Says (P.result .empty nofun [(QL.wordsOf (x i)).length] (QL.wordsOf (x i)) (n i) (n i)) (f i)) :
    Poly Γ f := by
  have input : Poly Γ fun i => QL.wordsOf (x i) := hx.wordsOf
  have run : Poly Γ fun i => (step (d i).1 ((QL.wordsOf (x i)).length + n i * 128) (0, []))^[n i]
      (.start (d i).2 [(QL.wordsOf (x i)).length] (QL.wordsOf (x i))) :=
    poly_iterate hd.fst (by poly) (by poly) hn (by poly)
      fun _ => Nat.add_le_add_right ((peak_start ..).trans_eq List.sum_singleton) _
  refine .of_says hn (Config.out.poly hd.fst hn run) fun i => ?_
  obtain ⟨P, described, classical, halts, spelt⟩ := h i
  exact described.result classical halts (by omega : _ ≤ (QL.wordsOf (x i)).length + n i * 128) (n i) ▸ spelt

/-- A program that is given by its description is run for the given time. -/
theorem Poly.of_described {f : ∀ i, β i} {d : Γ.ι → Table × ℕ} {T : Γ.ι → ℕ} (hd : Poly Γ d) (hT : PolyU Γ T)
    (hx : Poly Γ x)
    (h : ∀ i, ∃ P S, DescribesAt (d i).1 nofun P (d i).2 ∧ DeterministicTime P (x i) (T i) (space := S) (· = f i)) :
    Poly Γ f := by
  have input : Poly Γ fun i => QL.wordsOf (x i) := hx.wordsOf
  refine .of_described_within (n := fun i => 128 * (T i + (QL.wordsOf (x i)).length) + 1) hd (by poly) hx fun i => ?_
  obtain ⟨P, S, described, runs⟩ := h i
  have timely : (T i : ℝ) ≤ (128 * (T i + (QL.wordsOf (x i)).length) + 1 : ℕ) := Nat.cast_le.2 (by omega)
  obtain ⟨y, ⟨rfl, -⟩, spelt⟩ := DeterministicTime.says_result runs.bitSize_le_time timely
    fun _ hy => Nat.lt_succ_of_le hy.2
  exact ⟨P, described, runs.1, runs.within timely, spelt⟩

end QL
