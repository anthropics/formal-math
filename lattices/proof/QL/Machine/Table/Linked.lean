/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Sim.Tree
public import QL.Machine.Text.Code
public import QL.Machine.Text.Respells
public import QL.Poly.Given.Arguments

/-! # Tables that are computed

The instructions of a long program are computed from those of its parts. The predicates hold of every program (`const`);
the rules matter for the program that is read off the proof, which computes the table instead of writing it. -/

public section

namespace QL

open Crypto Prog

namespace ProgramTable

/-- The target of a jump is moved by `n`. -/
@[expose] def Instruction.shift (n : ℕ) (i : Instruction) : Instruction :=
  if i.kind = .aje then { i with c := i.c + n } else if i.kind = .jmp then { i with a := i.a + n } else
    if i.kind = .jz then { i with b := i.b + n } else i

/-- The lists of instructions one after the other; each is moved by the length of those before it. -/
@[expose] def link (ls : List (List Instruction)) : List Instruction :=
  ls.zipIdx.flatMap fun x => x.1.map (Instruction.shift (ls.take x.2).flatten.length)

derive_poly Instruction.shift

/-- The sum of the numbers in an instruction, each counted one more. -/
@[expose] def Instruction.total (i : Instruction) : ℕ :=
  i.a + i.b + i.c + i.d + i.e + i.f + 6 + (i.registers.map (· + 1)).sum +
    (i.ports.map fun p => p.queryWidth + p.answerWidth + p.text + p.pass + 4).sum

/-- There are at most `b` instructions, and the numbers in each add up to at most `b`. -/
@[expose] def Within (b : ℕ) (l : List Instruction) : Prop := l.length ≤ b ∧ ∀ i ∈ l, i.total ≤ b

/-- A bound that is read off a short text. -/
@[expose] def extent (l : List Instruction) : ℕ := l.length + (l.map Instruction.total).sum

private theorem within_extent (l : List Instruction) : Within (extent l) l :=
  ⟨Nat.le_add_right .., fun _ hi => le_add_left (List.le_sum_of_mem (List.mem_map_of_mem hi))⟩

private theorem Within.mono {b b' : ℕ} {l : List Instruction} (h : Within b l) (le : b ≤ b' := by omega) :
    Within b' l := h.imp (·.trans le) fun h i hi => (h i hi).trans le

private theorem Within.flatten_append {b b' : ℕ} {X X' : Table} (h : Within b X.flatten) (h' : Within b' X'.flatten) :
    Within (b + b') (X ++ X').flatten :=
  List.flatten_append ▸ ⟨by simpa using Nat.add_le_add h.1 h'.1,
    List.forall_mem_append.2 ⟨fun i hi => le_add_right (h.2 i hi), fun i hi => le_add_left (h'.2 i hi)⟩⟩

private theorem Within.append {b b' : ℕ} {l l' : List Instruction} (h : Within b l) (h' : Within b' l') :
    Within (b + b') (l ++ l'.map (Instruction.shift l.length)) := by
  have moved (i : Instruction) : (i.shift l.length).total ≤ l.length + i.total := by
    unfold Instruction.shift
    split_ifs <;> simp only [Instruction.total] <;> omega
  refine ⟨by simpa using Nat.add_le_add h.1 h'.1, List.forall_mem_append.2 ⟨fun i hi => le_add_right (h.2 i hi), ?_⟩⟩
  exact List.forall_mem_map.2 fun i hi => (moved i).trans (Nat.add_le_add h.1 (h'.2 i hi))

/-- The distance of a jump has few digits. -/
private theorem poly_shift {α : Type} [Enc α] {x : α} (hx : ∀ Γ, Poly Γ fun _ => x) {Γ : Ctx} {n : Γ.ι → ℕ}
    (hn : Poly Γ n) (le : ∀ i, n i ≤ leafCount x) {l : Γ.ι → List Instruction} (hl : Poly Γ l) :
    Poly Γ fun i => (l i).map (Instruction.shift (n i)) := by
  obtain ⟨d, lt⟩ := (hx (.bare Unit)).leafCount.exists_lt
  have digits (i) : leafCount (n i) ≤ 2 * d.1 + 1 :=
    (leafCount_nat_le _).trans (by gcongr; exact Nat.size_le.2 ((le i).trans_lt (by simpa using lt ())))
  replace hn := hn.resize ((PBd.const _).of_le digits)
  poly

private theorem poly_link {ls : List (List Instruction)} (h : ∀ Γ, Poly Γ fun _ => ls) (Γ : Ctx) :
    Poly Γ fun _ => link ls := by
  refine (h Γ).share fun all => (all.list_zipIdx (.const 0)).list_flatMap (poly_shift h ?_ (fun p => ?_) Poly.var.fst)
  · exact (Poly.var.snd.list_take all.weaken).list_flatten.list_length
  · exact ((List.take_sublist ..).flatten.length_le.trans (length_lt_leafCount _).le).trans (leafCount_flatten_le ls)

private theorem shift_shift (m n : ℕ) (i : Instruction) : (i.shift m).shift n = i.shift (n + m) := by
  unfold Instruction.shift
  split_ifs <;> simp_all [Nat.add_assoc, Nat.add_comm m]

private theorem link_cons (l : List Instruction) (ls : List (List Instruction)) :
    link (l :: ls) = l ++ (link ls).map (Instruction.shift l.length) := by
  have zero : Instruction.shift 0 = id := funext fun i => by simp [Instruction.shift]
  simp [link, List.zipIdx_succ, zero, List.flatMap_map, List.map_flatMap, Function.comp_def, shift_shift]

private theorem within_link {m n : ℕ} {ls : List (List Instruction)} (h : ∀ l ∈ ls, Within m l)
    (count : ls.length ≤ n) :
    Within (n * m) (link ls) := by
  induction ls generalizing n with
  | nil => exact ⟨Nat.zero_le _, fun _ hi => absurd hi List.not_mem_nil⟩
  | cons l ls ih =>
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (Nat.ne_zero_of_lt count)
    rw [link_cons, add_one_mul, Nat.add_comm]
    exact (h l (.head _)).append (ih (fun l hl => h l (.tail _ hl)) (Nat.le_of_succ_le_succ count))

/-! ## The table depends on the texts that stand in it already by their number only -/

/-- `f` appends to the table, and reads only its length. -/
private def Appends {γ : Type} (f : Table → Table × γ) : Prop :=
  ∀ T T', T.length = T'.length → ∃ X, (f T).1 = T ++ X ∧ (f T').1 = T' ++ X ∧ (f T).2 = (f T').2

section
variable {β γ δ : Type} {f : Table → Table × γ}

private theorem Appends.pure (c : γ) : Appends fun T => (T, c) := fun _ _ _ => ⟨[], by simp⟩

private theorem Appends.line (l : List Instruction) (c : γ) : Appends fun T => (T ++ [l], c) :=
  fun _ _ _ => ⟨[l], by simp⟩

private theorem Appends.bind {g : γ → Table → Table × δ} (h : Appends f) (h' : ∀ c, Appends (g c)) :
    Appends fun T => g (f T).2 (f T).1 := by
  intro T T' same
  obtain ⟨X, left, right, value⟩ := h T T' same
  obtain ⟨Y, left', right', value'⟩ := h' (f T).2 (T ++ X) (T' ++ X) (by simp [same])
  exact ⟨X ++ Y, by simp [left, left'], by simp [right, ← value, right'], by simp only [left, right, ← value, value']⟩

private theorem Appends.map (h : Appends f) (g : γ → δ) : Appends fun T => ((f T).1, g (f T).2) :=
  h.bind (g := fun c T => (T, g c)) fun _ => .pure _

private theorem Appends.push {f : Table → Table × List Instruction} (h : Appends f) : Appends fun T => push (f T) :=
  h.bind (g := fun l T => ProgramTable.push (T, l)) fun l _ _ same => ⟨[l], rfl, rfl, same⟩

private theorem Appends.along {f : β → Table → Table × γ} (h : ∀ o, Appends (f o)) (os : List β) :
    Appends (along f os) := by
  induction os with
  | nil => exact .pure _
  | cons o os ih => exact (h o).bind fun c => ih.map (c :: ·)

/-- What is appended to a table of `n` texts is read off the result on `n` empty texts. -/
private theorem Appends.const (h : Appends f) {n x} (hx : x = f (.replicate n [])) :
    n + (x.1.drop n).length = x.1.length ∧ ∀ T : Table, T.length = n → f T = (T ++ x.1.drop n, x.2) := by
  obtain ⟨X, -, right, -⟩ := h _ (.replicate n []) rfl
  refine ⟨by simp [hx, right], fun T len => ?_⟩
  obtain ⟨X, left, right, value⟩ := h T (.replicate n []) (by simp [len])
  exact Prod.ext (by simp [hx, left, right]) (hx ▸ value)

end

mutual
private theorem appends_lay {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ} : (P : Prog Ω Ξ) → Appends (lay num P)
  | .nil => .pure _
  | .cons i P => (appends_layI i).bind fun c => (appends_lay P).map (instructionOf num c.1 c.2 i :: ·)
private theorem appends_layI {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ} : (i : Instr Ω Ξ) → Appends (layI num i)
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq _) _ =>
    have bound o : Appends (Sum.elim (fun o => layB num (h o) .inl) (fun o => layB num (hq o) .inr) o) :=
      o.casesOn (fun o => appends_layB _ (h o)) fun o => appends_layB _ (hq o)
    ((appends_lay A).push.bind fun k => .line (listing (widthRegs wid)) k).bind fun k =>
      (Appends.along (fun o => (bound o).map fun x => Port.of wid emb o x.1 x.2) _).map (k, ·)
  | .call (.name _) _ | .qcall .. | .atom _ | .aje .. | .qgate .. | .measure .. | .jmp _ | .jz .. => .pure _
private theorem appends_layB {Ω Ξ N : Type} {num : Ω ⊕ Ξ → Option ℕ} (tag : N → Ω ⊕ Ξ) :
    (b : Binding Ω Ξ N) → Appends (layB num b tag)
  | .code P => (appends_lay P).push.map (·, 0)
  | .same _ => .pure _
end

/-! ## The table of texts that are put one after the other -/

section
variable {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ}

private theorem lay_append : (P Q : Prog Ω Ξ) → (T : Table) → lay num (P.append Q) T =
    ((lay num Q (lay num P T).1).1, (lay num P T).2 ++ (lay num Q (lay num P T).1).2)
  | .nil, _, _ => rfl
  | .cons i P, Q, T => by simp only [Prog.append, lay, lay_append P Q, List.cons_append]

private theorem lay_later (n : ℕ) : (P : Prog Ω Ξ) → (T : Table) →
    lay num (P.later n) T = ((lay num P T).1, (lay num P T).2.map (Instruction.shift n))
  | .nil, _ => rfl
  | .cons i P, T => by
    have same : layI num (i.later n) T = layI num i T := by cases i <;> rfl
    have moved k hs : instructionOf num k hs (i.later n) = (instructionOf num k hs i).shift n := by
      rcases i with u | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> first | rfl | cases u <;> rfl
    simp only [Prog.later, lay, lay_later n P, same, moved, List.map_cons]

private theorem length_lay : (P : Prog Ω Ξ) → (T : Table) → (lay num P T).2.length = P.size
  | .nil, _ => rfl
  | .cons _ P, _ => congrArg (· + 1) (length_lay P _)

private theorem lay_andThen {P Q : Prog Ω Ξ} {T T' T'' l l'} (h : lay num P T = (T', l))
    (h' : lay num Q T' = (T'', l')) : lay num (P.andThen Q) T = (T'', l ++ l'.map (Instruction.shift l.length)) := by
  have size : P.size = l.length := by rw [← length_lay (num := num) P T, h]
  simp only [Prog.andThen, lay_append, lay_later, h, h', size]

private theorem lay_of_flat : (P : Prog Ω Ξ) → P.flat → ∀ T, lay num P T = (T, (lay num P []).2)
  | .nil, _, _ => rfl
  | .cons i P, h, T => by
    rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _ <;> simp only [Prog.flat, Bool.false_eq_true] at h <;>
      simp only [lay, layI, layC, lay_of_flat P h T]

private theorem lay_chain {ι : Type} {P : ι → Prog Ω Ξ} (h : ∀ i, (P i).flat) (is : List ι) (T : Table) :
    lay num (chain (is.map P)) T = (T, link (is.map fun i => (lay num (P i) []).2)) := by
  induction is with
  | nil => rfl
  | cons i is ih => exact (lay_andThen (lay_of_flat _ (h i) T) ih).trans (congrArg _ (link_cons ..).symm)

end

/-! ## Texts whose instructions are computed -/

variable {Ω Ξ : Type} {num : Ω ⊕ Ξ → Option ℕ} {P Q : Prog Ω Ξ}

/-- Behind `n` texts: the texts `X` that `P` calls, its instructions `l` and its length are computed together;
`b` bounds the instructions of both. -/
@[expose] def Listed (num : Ω ⊕ Ξ → Option ℕ) (P : Prog Ω Ξ) : Prop :=
  ∀ n : ℕ, ∃ᵈ (n' : ℕ) (b : ℕ), ∃ (X : Table) (l : List Instruction), (∀ Γ, Poly Γ fun _ => (X, l, P.length)) ∧
    n + X.length = n' ∧ (Within b l ∧ Within b X.flatten) ∧ ∀ T : Table, T.length = n → lay num P T = (T ++ X, l)

namespace Listed

/-- A short text is held as a constant. -/
theorem const (num : Ω ⊕ Ξ → Option ℕ) (P : Prog Ω Ξ) : Listed num P := by
  intro n
  obtain ⟨x, hx⟩ : ∃ᵈ x, x = lay num P (.replicate n []) := ⟨_, rfl⟩
  have alike := (appends_lay P).const hx
  exact ⟨x.1.length, extent x.2 + extent (x.1.drop n).flatten, _, _,
    fun _ => (Poly.const (x.1.drop n)).mk ((Poly.const x.2).mk (.const _)), alike.1,
    ⟨(within_extent _).mono, (within_extent _).mono⟩, alike.2⟩

theorem andThen (h : Listed num P) (h' : Listed num Q) : Listed num (P.andThen Q) := by
  intro n
  obtain ⟨n', b, X, l, hP, count, small, first⟩ := h n
  obtain ⟨n'', b', X', l', hQ, count', small', second⟩ := h' n'
  refine ⟨n'', b + b', X ++ X', _, fun Γ => ?_, ?_,
    ⟨small.1.append small'.1, small.2.flatten_append small'.2⟩, fun T h => ?_⟩
  · have front := hP Γ
    have back := hQ Γ
    have moved := poly_shift (fun Δ => (hP Δ).snd.fst) front.snd.fst.list_length (fun _ => (length_lt_leafCount l).le)
      back.snd.fst
    exact (front.fst.list_append back.fst).mk ((front.snd.fst.list_append moved).mk
      ((front.snd.snd.nat_add back.snd.snd).congr fun _ => (length_andThen ..).symm))
  · rw [List.length_append, ← Nat.add_assoc, count, count']
  · exact (lay_andThen (first T h) (second _ (by simp [h, count]))).trans (by simp)

/-- At most `k` short texts that call no text, in an order in which their instructions are computed; `all` lists those
that occur. -/
theorem chain {ι : Type} {P : ι → Prog Ω Ξ} (flat : ∀ i, (P i).flat) {is : List ι} (all : List ι)
    (occur : ∀ i ∈ is, i ∈ all) {k : ℕ} (count : is.length ≤ k)
    (h : ∀ Γ, Poly Γ fun _ => is.map fun i => (lay num (P i) []).2) : Listed num (chain (is.map P)) := fun n =>
  have each i (hi : i ∈ is) : Within (all.map fun i => extent (lay num (P i) []).2).sum (lay num (P i) []).2 :=
    have le := List.le_sum_of_mem (List.mem_map_of_mem (f := fun i => extent (lay num (P i) []).2) (occur i hi))
    (within_extent _).imp (·.trans le) fun h j hj => (h j hj).trans le
  have length : (link (is.map fun i => (lay num (P i) []).2)).length = (Prog.chain (is.map P)).length := by
    clear h each count occur
    induction is with
    | nil => rfl
    | cons i is ih =>
      simpa [link_cons, Prog.chain, length_andThen, length_lay, length_of_flat _ (flat i)] using ih
  ⟨n, _, [], _, fun Γ => (poly_link h Γ).share fun linked => Poly.nil.mk
      (linked.mk (linked.list_length.congr fun _ => length)), rfl,
    ⟨within_link (List.forall_mem_map.2 each) ((List.length_map _).trans_le count), (within_extent []).mono zero_le⟩,
    fun T _ => by rw [lay_chain flat, List.append_nil]⟩

/-- The table of a main program, and the length of the program. -/
theorem table {num : Ω → ℕ} {P : Prog Ω Empty} (h : Listed (numbers num) P) (Γ : Ctx) :
    Poly Γ fun _ => (table num P, P.length) := by
  obtain ⟨k, -, X, l, hP, -, -, laid⟩ := h 0
  refine (hP Γ).share fun parts => Poly.mk ?_ parts.snd.snd
  exact ((parts.fst.list_append (parts.snd.fst.cons .nil)).mk parts.fst.list_length).congr fun _ => by
    simp [ProgramTable.table, push, laid [] rfl]

end Listed

/-! ## Guests -/

section
variable {Ω' Ξ' : Type}

private theorem calls_append (Q : Prog Ω Ξ) : (P : Prog Ω Ξ) → calls (P.append Q) = calls P ++ calls Q
  | .nil => rfl
  | .cons i P => by simp only [append, calls, calls_append Q P, List.append_assoc]

private theorem calls_later (k : ℕ) : (P : Prog Ω Ξ) → calls (P.later k) = calls P
  | .nil => rfl
  | .cons i P => by
    have same : callsI (i.later k) = callsI i := by cases i <;> rfl
    simp only [Prog.later, calls, same, calls_later k P]

private theorem calls_andThen (P Q : Prog Ω Ξ) : calls (P.andThen Q) = calls P ++ calls Q := by
  rw [andThen, calls_append, calls_later]

theorem calls_seq (c d : Asm.Code Ω Ξ) : calls (c.seq d).text = calls c.text ++ calls d.text := by
  rw [Asm.Code.text_seq, calls_andThen]

theorem calls_assemble (c : Asm.Code Ω Ξ) : calls c.assemble = calls c.text := by
  rw [Asm.Code.assemble_eq, andThen, calls_append, calls_later]
  induction c.pool.load with
  | nil => rfl
  | cons _ _ ih => exact ih

section
variable [Fintype Ω'] [Fintype Ξ'] (wid : Ω' → ℕ × ℕ) (emb : Ξ' → Ω') (h : Ω' → Binding Ω Ξ Ω)
  (hq : Ξ' → Binding Ω Ξ Ξ)

variable (num) in
/-- Behind `n` texts: the handlers of the names `os` and their ports are computed, and the length of all handlers;
`b` bounds their instructions. -/
@[expose] def Handled (os : List (Ω' ⊕ Ξ')) : Prop :=
  ∀ n : ℕ, ∃ᵈ (n' : ℕ) (b : ℕ) (ports : List Port), ∃ X : Table,
    (∀ Γ, Poly Γ fun _ => (X, ∑ o, bindingLength (h o) + ∑ o, bindingLength (hq o))) ∧ n + X.length = n' ∧
      Within b X.flatten ∧ ∀ T : Table, T.length = n →
        along (fun o T => (Sum.elim (fun o => layB num (h o) .inl) (fun o => layB num (hq o) .inr) o T).map id
          fun x => Port.of wid emb o x.1 x.2) os T = (T ++ X, ports)

/-- Short handlers are held as constants. -/
theorem Handled.const (os : List (Ω' ⊕ Ξ')) : Handled num wid emb h hq os := by
  intro n
  let port o (x : ℕ × ℕ) := Port.of wid emb o x.1 x.2
  let f o T := (Sum.elim (fun o => layB num (h o) .inl) (fun o => layB num (hq o) .inr) o T).map id (port o)
  obtain ⟨x, hx⟩ : ∃ᵈ x, x = along f os (.replicate n []) := ⟨_, rfl⟩
  have bound o : Appends (Sum.elim (fun o => layB num (h o) .inl) (fun o => layB num (hq o) .inr) o) :=
    o.casesOn (fun o => appends_layB _ (h o)) fun o => appends_layB _ (hq o)
  have alike := (Appends.along (f := f) (fun o => (bound o).map (port o)) os).const hx
  exact ⟨x.1.length, extent (x.1.drop n).flatten, x.2, _, fun _ => (Poly.const (x.1.drop n)).mk (.const _), alike.1,
    within_extent _, alike.2⟩

variable [DecidableEq Ω'] [DecidableEq Ξ'] {wid emb h hq}

/-- The call of a text `A` that calls the names `os`. -/
theorem Listed.guest {A : Prog Ω' Ξ'} (os : List (Ω' ⊕ Ξ')) (names : (calls A).dedup = os)
    (text : Listed (numberIn os) A) (handlers : Handled num wid emb h hq os) (fr : Callee.Frame) (r : ℕ) :
    Listed num (.cons (.call (.text wid emb A h hq fr) r) .nil) := by
  intro n
  obtain ⟨k, b, X, l, hA, count, small, laid⟩ := text n
  obtain ⟨k', b', ports, Y, hY, count', small', served⟩ := handlers (k + 2)
  let i : Instruction :=
    { kind := .callText, a := r, b := fr.ℓ, c := fr.n, d := fr.lv, e := k, f := fr.k.elim 0 (· + 1), ports := ports }
  have own := Within.flatten_append (X := [l]) (X' := [listing (widthRegs wid)]) (by simpa using small.1)
    (within_extent _)
  refine ⟨k', extent [i] + (b + (b + extent [listing (widthRegs wid)].flatten) + b'),
    X ++ [l, listing (widthRegs wid)] ++ Y, _, fun Γ => ?_, ?_, ⟨(within_extent [i]).mono,
      ((small.2.flatten_append own).flatten_append small').mono⟩, fun T len => ?_⟩
  · have called := hA Γ
    have serving := hY Γ
    have texts := (called.fst.list_append (called.snd.fst.cons (.const [listing (widthRegs wid)]))).list_append
      serving.fst
    exact texts.mk ((Poly.const [i]).mk ((((Poly.const 1).nat_add called.snd.snd).nat_add serving.snd).congr
      fun _ => by simp [Prog.length, Nat.add_assoc]))
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have first : (push (T ++ X, l)).1 ++ [listing (widthRegs wid)] = T ++ X ++ [l, listing (widthRegs wid)] := by
      simp [push]
    simp only [lay, layI, layC, names, laid T len, first]
    rw [served _ (by simp [len]; omega)]
    simp [push, instructionOf, i, len, count]

end

end

/-! ## Code whose text is computed -/

variable {Ω' : Type} {φ : Prog Ω Ξ → Prog Ω' Ξ} {f : Ω → Option Ω'} {num : Ω' ⊕ Ξ → Option ℕ} {c d : Asm.Code Ω Ξ}

/-- The literals of the code `c` are known, and its text, rewritten by `φ`, is computed. -/
@[expose] def Spelled (φ : Prog Ω Ξ → Prog Ω' Ξ) (num : Ω' ⊕ Ξ → Option ℕ) (c : Asm.Code Ω Ξ) : Prop :=
  ∃ᵈ p : Asm.Pool, c.pool = p ∧ Listed num (φ c.text)

namespace Spelled

open Asm.Code

/-- A short code is held as a constant. -/
theorem const (φ : Prog Ω Ξ → Prog Ω' Ξ) (num : Ω' ⊕ Ξ → Option ℕ) (c : Asm.Code Ω Ξ) : Spelled φ num c :=
  ⟨_, rfl, .const num _⟩

theorem seq (hφ : Respells φ f) (h : Spelled φ num c) (h' : Spelled φ num d) : Spelled φ num (c ;; d) :=
  have ⟨p, pool, laid⟩ := h
  have ⟨q, pool', laid'⟩ := h'
  ⟨p ∪ q, congrArg₂ (· ∪ ·) pool pool', ((congrArg φ (text_seq c d)).trans (hφ.andThen ..)).symm ▸ laid.andThen laid'⟩

/-- The call of a text that calls the names `os` and that `φ` leaves alone; the handlers are short. -/
theorem guest {Ω₁ Ξ₁ : Type} [Fintype Ω₁] [Fintype Ξ₁] [DecidableEq Ω₁] [DecidableEq Ξ₁] {A : Prog Ω₁ Ξ₁}
    (os : List (Ω₁ ⊕ Ξ₁)) (names : (calls A).dedup = os) (text : Listed (numberIn os) A) {s : Asm.Site Ω Ξ Ω₁ Ξ₁}
    {b wid emb h hq fr r} (same : φ (s.run A b).text = .cons (.call (.text wid emb A h hq fr) r) .nil) :
    Spelled φ num (s.run A b) :=
  ⟨(s.run .nil b).pool, rfl, (congrArg (Listed num) same).mpr (text.guest os names (.const _ _ _ _ _) _ _)⟩

/-- The call of a text without names. -/
theorem call (hφ : Respells φ f) {A : Prog Empty Empty} (text : Listed (numbers Empty.elim) A) (wid emb h hq)
    (fr : Asm.Frame) (b : Asm.AOp) : Spelled φ num (host wid emb A h hq fr b) :=
  guest [] (List.eq_nil_iff_forall_not_mem.2 isEmptyElim) ((congrArg (Listed · A) (funext isEmptyElim)).mp text)
    (s := { wid, emb, h, hq, frame := fr })
    (hφ.nil ▸ hφ.text _ emb A (fun o => (h o).emit) (fun o => (hq o).emit) _ _ _ nofun)

/-- At most `k` short codes that call no text, in an order in which their instructions are computed; `all` lists those
that occur. -/
theorem chain (hφ : Respells φ f) {ι : Type} {c : ι → Asm.Code Ω Ξ} (flat : ∀ i, (c i).text.flat) {is : List ι}
    (all : List ι) (occur : ∀ i, i ∈ all ↔ i ∈ is) {k : ℕ} (count : is.length ≤ k)
    (h : ∀ Γ, Poly Γ fun _ => is.map fun i => (lay num (φ (c i).text) []).2) :
    Spelled φ num (is.foldr (c · ;; ·) skip) := by
  have text : φ (is.foldr (c · ;; ·) skip).text = Prog.chain (is.map fun i => φ (c i).text) := by
    rw [text_foldr, hφ.chain, List.map_map]
    rfl
  exact ⟨(all.foldr (c · ;; ·) skip).pool, pool_foldr occur,
    text.symm ▸ Listed.chain (fun i => (hφ.flat _).trans (flat i)) all (fun i => (occur i).2) count h⟩

/-- The program. -/
theorem assemble (φ : Prog Ω Ξ → Prog Ω' Ξ) (hφ : Respells φ f) (num : Ω' ⊕ Ξ → Option ℕ) (h : Spelled φ num c) :
    Listed num (φ c.assemble) :=
  have ⟨p, pool, laid⟩ := h
  ((congrArg φ (pool ▸ assemble_eq c)).trans (hφ.andThen ..)).symm ▸ (Listed.const num (φ (atoms p.load))).andThen laid

end Spelled

/-- The codes have the same literals and, rewritten by `φ`, call the same names. -/
structure SameCalls (φ : Prog Ω Ξ → Prog Ω' Ξ) (c d : Asm.Code Ω Ξ) : Prop where
  pool : c.pool = d.pool
  names : calls (φ c.text) = calls (φ d.text)

namespace SameCalls

open Asm.Code

variable {c' d' : Asm.Code Ω Ξ} (hφ : Respells φ f)

theorem refl : SameCalls φ c c := ⟨rfl, rfl⟩

include hφ

theorem seq (h : SameCalls φ c c') (h' : SameCalls φ d d') : SameCalls φ (c ;; d) (c' ;; d') :=
  ⟨congrArg₂ (· ∪ ·) h.1 h'.1, by simp only [text_seq, hφ.andThen, calls_andThen, h.2, h'.2]⟩

/-- Two texts that call the same names, at the same site. -/
theorem guest {Ω₁ Ξ₁ : Type} [Fintype Ω₁] [Fintype Ξ₁] [DecidableEq Ω₁] [DecidableEq Ξ₁] {A B : Prog Ω₁ Ξ₁}
    (same : calls A = calls B) (s : Asm.Site Ω Ξ Ω₁ Ξ₁) (b) (own : ∀ o o', (s.h o).emit = .same o' → f o' ≠ none) :
    SameCalls φ (s.run A b) (s.run B b) := by
  have text (A : Prog Ω₁ Ξ₁) := congrArg calls (hφ.text (fun o => ((s.wid o).1.lower, (s.wid o).2.lower)) s.emb A
    (fun o => (s.h o).emit) (fun o => (s.hq o).emit) s.frame.lower b.lower .nil own)
  exact ⟨rfl, (text A).trans (.trans (by simp only [calls, callsI, callsC, same]) (text B).symm)⟩

theorem assemble (h : SameCalls φ c d) : calls (φ c.assemble) = calls (φ d.assemble) := by
  simp only [assemble_eq, hφ.andThen, calls_andThen, h.1, h.2]

end SameCalls

/-- The code `c` between `pre` and `post`. The parts of `c` that are short are moved to these. -/
abbrev Framed (φ : Prog Ω Ξ → Prog Ω' Ξ) (num : Ω' ⊕ Ξ → Option ℕ) (pre c post : Asm.Code Ω Ξ) : Prop :=
  Spelled φ num (.seq pre (.seq c post))

namespace Framed

open Asm Code

variable {pre post u : Code Ω Ξ}

private theorem of_eq (h : Spelled φ num d) (pool : c.pool = d.pool) (text : c.text = d.text) : Spelled φ num c :=
  have ⟨p, known, laid⟩ := h
  ⟨p, pool.trans known, text.symm ▸ laid⟩

theorem spelled (h : Framed φ num skip c skip) : Spelled φ num c :=
  of_eq h (Std.Commutative.comm (op := (· ∪ ·)) ∅ c.pool) (by simp only [text, emit, Code.size, Nat.add_zero])

theorem right (h : Framed φ num (pre ;; u) c post) : Framed φ num pre (u ;; c) post :=
  of_eq h (by simp only [pool]; ac_rfl) (by simp only [text, emit, Code.size, Nat.add_assoc])

theorem left (h : Framed φ num pre c (u ;; post)) : Framed φ num pre (c ;; u) post :=
  of_eq h (by simp only [pool]; ac_rfl) (by simp only [text, emit, Code.size, Nat.add_assoc])

theorem andThen {b : Block} (h : Framed φ num (pre ;; b.code) c post) : Framed φ num pre (b.andThen c) post :=
  of_eq h.right (congrArg (fun p => pre.pool ∪ (p ∪ post.pool)) (pool_andThen b c))
    (congrArg (pre.emit 0) ((emit_andThen ..).trans (by rw [size_andThen]; rfl)))

theorem intro (hφ : Respells φ f) (num : Ω' ⊕ Ξ → Option ℕ) (pre post : Code Ω Ξ) (h : Spelled φ num c) :
    Framed φ num pre c post :=
  (Spelled.const φ num pre).seq hφ (h.seq hφ (.const φ num post))

end Framed

end ProgramTable

end QL
