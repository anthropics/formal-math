/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Carrying.Stream
public import QL.Quantum.Stream.Term.Orders
public import QL.Quantum.Player.Runs
public import QL.Quantum.Stages.Cut
import QL.Quantum.Stages.Rules.Mat
import QL.Quantum.Stream.Rules.Sem
public import QL.Quantum.Listing.Reversible.Typed

/-! # The gates and the orders that spell a list of steps carry out the same stages -/

public section

namespace QL

open Matrix Staged

theorem Ins.split_trace {l : List Ins} {x p q} (h : p ++ q = trace l x) :
    ∃ l₁ l₂, l = l₁ ++ l₂ ∧ p = trace l₁ x ∧ q = trace l₂ (last l₁ x) := by
  induction p generalizing l x with
  | nil => exact ⟨[], l, rfl, rfl, h⟩
  | cons i p ih =>
    obtain _ | ⟨j, l⟩ := l
    · cases h
    · obtain ⟨rfl, rest⟩ := List.cons.inj h
      obtain ⟨l₁, l₂, rfl, rfl, rfl⟩ := ih rest
      exact ⟨j :: l₁, l₂, rfl, rfl, rfl⟩

section
variable [Extra]
attribute [local instance] Sockets.allowed

/-- The second gate does not write on the wires whose measurement the first one marks. -/
@[expose] def Gate.Spares {ι : Type} (kept : ι → Prop) (γ γ' : Gate ι) : Prop :=
  ∀ w ∈ γ.probed, kept w → w ∉ γ'.targets

omit [Extra] in
theorem Gate.probed_subset_wires {ι : Type} (γ : Gate ι) : γ.probed ⊆ γ.wires := by
  rcases γ with _ | _ | ⟨_, _, _, _ | _⟩ | _ <;> simp [probed, wires]

namespace Ins

variable {b : ℕ} {l l' : List Ins} {o : List (Option Ins)}

/-- The list `o` does not end with a pause. -/
private def Tight (b : ℕ) (l : List Ins) (o : List (Option Ins)) : Prop := Spelled b l o ∧ o.getLast? ≠ some none

private theorem Spelled.pauses (h : Spelled b [] o) : ∀ i ∈ o, i = none := by
  generalize e : [] = l at h
  induction h with
  | nil => nofun
  | skip _ ih => exact List.forall_mem_cons.2 ⟨rfl, ih e⟩
  | cons => cases e

private theorem Tight.eq_nil (h : Tight b [] o) : o = [] := by
  by_contra ne
  exact h.2 ((List.getLast?_eq_some_getLast ne).trans (congrArg _ (h.1.pauses _ (List.getLast_mem ne))))

private theorem Spelled.split (h : Spelled b (l ++ l') o) : ∃ o₁ o₂, o = o₁ ++ o₂ ∧ Tight b l o₁ ∧ Spelled b l' o₂ := by
  cases l with
  | nil => exact ⟨[], o, rfl, ⟨.nil, nofun⟩, h⟩
  | cons i l =>
    induction o generalizing i l with
    | nil => cases h
    | cons _ o ih =>
      cases h with
      | skip h =>
        obtain ⟨_ | ⟨j, o₁⟩, o₂, rfl, h₁, h₂⟩ := ih _ _ h
        · cases h₁.1
        · exact ⟨none :: j :: o₁, o₂, rfl, ⟨.skip h₁.1, h₁.2⟩, h₂⟩
      | @cons _ i' _ _ like narrow h =>
        cases l with
        | nil => exact ⟨[some i'], o, rfl, ⟨.cons like narrow .nil, nofun⟩, h⟩
        | cons j l =>
          obtain ⟨_ | ⟨j, o₁⟩, o₂, rfl, h₁, h₂⟩ := ih _ _ h
          · cases h₁.1
          · exact ⟨some i' :: j :: o₁, o₂, rfl, ⟨.cons like narrow h₁.1, h₁.2⟩, h₂⟩

private theorem Spelled.head (h : Spelled b l o) (p : ℕ × ℕ) : (reached o p).1 = last l p.1 := by
  induction h generalizing p with
  | nil => rfl
  | skip _ ih => exact ih _
  | cons like _ _ ih => exact (ih _).trans (congrArg (last _) (congrFun like.next_eq _))

private theorem Spelled.heads (h : Spelled b l o) (x top) : ∀ a ∈ track o x top, ∃ u, u <+: l ∧ a.2.1 = last u x := by
  induction h generalizing x top with
  | nil => nofun
  | skip _ ih => exact List.forall_mem_cons.2 ⟨⟨[], List.nil_prefix, rfl⟩, ih _ _⟩
  | @cons i _ _ _ like _ _ ih =>
    refine List.forall_mem_cons.2 ⟨⟨[], List.nil_prefix, rfl⟩, fun a ha => ?_⟩
    obtain ⟨u, early, e⟩ := ih _ _ a ha
    exact ⟨i :: u, List.cons_prefix_cons.2 ⟨rfl, early⟩, e.trans (congrArg (last u) (congrFun like.next_eq x))⟩

variable [NeZero b]

variable (b) in
/-- The steps as operations on cells of `b` qubits; gates that read trash cells and write on no wire mark
measurements. -/
@[expose] noncomputable def slots (defers : Prop := False) (watch : Bool := true) : Ops At (Slot b) where
  act a := (a.circ b).act
  inv _ := []
  row r := Site.Row fun i => (r i).map Slot.site
  plain a := ∀ γ ∈ a.circ b, (Gate.ops (Slot b) False (·.site.kept)).plain γ
  plain_inv _ _ := nofun
  observes l := (Gate.ops (Slot b) False (·.site.kept)).observes (l.flatMap (At.circ b))
  defers := defers
  writes := bif watch then some fun a s => ∃ γ ∈ a.circ b, s ∈ γ.targets else none
  writes_inv _ _ _ := nofun

private theorem run_slots {defers watch} (l : List At) : (slots b defers watch).run l =
    Circ.act (l.flatMap (At.circ b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact LinearMap.ext fun ψ => (LinearMap.congr_fun ih _).trans (Circ.act_append _).symm

private theorem plain_circ {i : Option Ins} (ne : i ≠ some observe) (p) : (slots b).plain (i, p) := by
  refine List.forall_mem_cons.2 ⟨nofun, fun γ hγ w read => ?_⟩
  rcases i with _ | C | _ | _ | _ <;> simp [circ] at hγ ne
  · obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hγ
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (γ.probed_map _ ▸ read)
    simp [Slot.site]
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne b)
    obtain rfl | rfl | rfl := hγ <;> simp [Slot.add, Slot.row, Gate.probed, List.finRange_succ] at read

private theorem Spelled.plain (h : Spelled b l o) (plain : observe ∉ l) (x top) :
    ∀ a ∈ track o x top, (slots b).plain a := by
  induction h generalizing x top with
  | nil => nofun
  | skip _ ih => exact List.forall_mem_cons.2 ⟨plain_circ (i := none) nofun _, ih plain _ _⟩
  | @cons i i' _ _ like _ _ ih =>
    refine List.forall_mem_cons.2 ⟨plain_circ ?_ _, ih (List.not_mem_of_not_mem_cons plain) _ _⟩
    rintro ⟨⟩
    cases i <;> simp [Like] at like plain

omit [Extra] in
private theorem eq_head {a : At} {γ} (hγ : γ ∈ a.circ b) {w} (hw : w ∈ γ.wires) (kept : w.site.kept) :
    w.1.2 = a.2.1 := by
  obtain ⟨_ | C | ⟨_ | _, _⟩ | _ | _, x, top⟩ := a <;> simp [At.circ, circ] at hγ
  case some.gates =>
    obtain rfl | hγ := hγ
    · cases hw
    obtain ⟨γ, -, rfl⟩ := List.mem_map.1 hγ
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 (γ.wires_map _ ▸ hw)
    cases kept
  all_goals
    (try casesm* _ ∨ _) <;> subst γ <;> simp [Gate.probe, Gate.wires, Slot.add, Slot.row, cell] at hw <;>
      grind [Slot.site]

/-- No gate writes on a cell that has been measured. -/
theorem Spelled.spares (h : Spelled b l o) {x D lo top} (above : Above D l x lo top) (top') :
    ((track o x top').flatMap (At.circ b)).Pairwise (Gate.Spares (·.site.kept)) := by
  have plain {a rest} (h : (slots b).plain a) (ih : List.Pairwise (Gate.Spares fun s : Slot b => s.site.kept) rest) :
      (a.circ b ++ rest).Pairwise (Gate.Spares (·.site.kept)) := List.pairwise_append.2
    ⟨List.pairwise_of_forall_mem_list fun γ hγ _ _ w hw kept => (h γ hγ w hw kept).elim, ih,
      fun γ hγ _ _ w hw kept => (h γ hγ w hw kept).elim⟩
  induction h generalizing x lo top top' with
  | nil => exact .nil
  | skip _ ih => exact plain (plain_circ (i := none) nofun _) (ih above _)
  | @cons i i' _ _ like _ rest ih =>
    have later := ih (x := i'.next x) (like.next_eq ▸ above.2) (max top' (x + 1))
    by_cases seen : i' = observe
    swap
    · exact plain (plain_circ (by simpa) _) later
    obtain rfl : i = i' := by cases i <;> simp_all [Like]
    refine List.pairwise_append.2 ⟨seen ▸ .cons (fun _ _ => nofun) (List.pairwise_singleton ..), later,
      fun γ hγ γ' hγ' w hw kept written => ?_⟩
    obtain ⟨a, ha, hγ'⟩ := List.mem_flatMap.1 hγ'
    obtain ⟨u, early, there⟩ := rest.heads _ _ a ha
    have beyond : x < last u (i.next x) := seen ▸ (above.2.le_last early).1
    exact beyond.ne ((eq_head hγ (γ.probed_subset_wires hw) kept).symm.trans
      ((eq_head hγ' (γ'.targets_subset_wires written) kept).trans there))

private theorem Like.writes {i i' : Ins} (like : i.Like i') (narrow : i'.Narrow b) {p} {w : Slot b}
    (hit : ∃ γ ∈ At.circ b (some i', p), w ∈ γ.targets) : (i.op p.1).Writes w.site := by
  obtain ⟨γ, spelt, hit⟩ := hit
  obtain rfl | hγ := List.mem_cons.1 spelt
  · cases hit
  obtain C' | ⟨z, t⟩ | _ | _ := i'
  · obtain C | _ | _ | _ := i <;> try cases like
    obtain ⟨γ', own, rfl⟩ := List.mem_map.1 hγ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (γ'.targets_map _ ▸ hit)
    obtain ⟨γ₀, mem, target⟩ := List.mem_flatMap.1 (‹∀ w ∈ C'.flatMap _, _› u (List.mem_flatMap.2 ⟨γ', own, hu⟩))
    refine ⟨_, List.mem_map_of_mem mem, γ₀.targets_map _ ▸ List.mem_map.2 ⟨u, target, ?_⟩⟩
    simp [Wire.loc, Slot.site, Fin.ofNat,
      Nat.mod_eq_of_lt (narrow u (List.mem_flatMap.2 ⟨γ', own, γ'.targets_subset_wires hu⟩))]
  · obtain rfl : i = swap z t := by cases i <;> exact like
    simp only [Option.elim, circ, List.mem_cons, List.not_mem_nil, or_false] at hγ
    obtain rfl | rfl | rfl := hγ <;> obtain ⟨k, -, rfl⟩ := List.mem_map.1 hit
    exacts [.inr rfl, .inl rfl, .inr rfl]
  · cases hγ
  · obtain rfl := List.mem_singleton.1 hγ
    cases hit

/-- The gates write on the wires on which the steps write. -/
private theorem Spelled.writes (h : Spelled b l o) (x top) : ∀ a ∈ track o x top, ∀ w : Slot b,
    (∃ γ ∈ a.circ b, w ∈ γ.targets) → ∃ i ∈ trace l x, i.Writes w.site := by
  induction h generalizing x top with
  | nil => nofun
  | skip _ ih => exact List.forall_mem_cons.2 ⟨by simp [At.circ, Gate.probe, Gate.targets], ih _ _⟩
  | cons like narrow _ ih =>
    refine List.forall_mem_cons.2 ⟨fun w hit => ⟨_, .head _, like.writes narrow hit⟩, fun a ha w hit => ?_⟩
    obtain ⟨i, hi, hit⟩ := ih _ _ a ha w hit
    exact ⟨i, .tail _ (like.next_eq ▸ hi), hit⟩

/-- A measurement is marked on the cell under the head. -/
private theorem Tight.observes (h : Tight b [observe] o) (x top : ℕ) :
    (slots b).observes (track o x top) ((Slot.row (.trash, x))[·]?) := by
  induction o generalizing top with
  | nil => cases h.1
  | cons _ o ih =>
    cases h.1 with
    | skip rest =>
      obtain _ | ⟨j, o⟩ := o
      · cases rest
      obtain ⟨l, ws, e, plain, row⟩ := ih ⟨rest, h.2⟩ _
      exact ⟨.probe [] :: l, ws, congrArg _ e, List.forall_mem_cons.2 ⟨rfl, plain⟩, row⟩
    | cons like _ rest =>
      obtain rfl := like
      obtain rfl := Tight.eq_nil ⟨rest, fun e => h.2 (by cases o <;> simp_all)⟩
      exact ⟨[.probe []], _, rfl, by simp [Gate.probe, Gate.probed], by simpa [Slot.row] using NeZero.ne b,
        by simp [Slot.row, Slot.site], rfl⟩

omit [Extra] [NeZero b]

variable (b) in
/-- A basis state on cells of `b` qubits. -/
noncomputable abbrev narrowed : Ops.Place Unit Site → Option (Ops.Place Unit (Slot b)) := Ops.Place.inside Slot.site

theorem mem_narrowed {z} {w : Option (Ops.Place Unit Site)} : z ∈ w.bind (narrowed b) ↔
    w = some ((), Function.extend Slot.site z.2 fun _ => false) := by
  simp only [Option.mem_def, Option.bind_eq_some_iff, Ops.Place.inside_eq_some Slot.site_injective]
  exact ⟨fun ⟨_, e, e'⟩ => e' ▸ e, fun e => ⟨_, e, rfl⟩⟩

private theorem apart_narrowed {A : Type} {lay : A → Option (Ops.Place Unit Site)} (h : Apart lay) :
    Apart fun a => (lay a).bind (narrowed b) := fun _ _ _ hc hc' => h _ _ _ (mem_narrowed.1 hc) (mem_narrowed.1 hc')

/-- The part of a row that lies within the width of the cells. -/
private theorem exists_row {r : ℕ → Option Site} {way} (readable : RowFor Site.Row r way) (apart : Apart r) :
    ∃ r' : ℕ → Option (Slot b), RowFor (fun r => Site.Row fun i => (r i).map Slot.site) r' way ∧ Apart r' ∧
      (∀ i, ∀ w ∈ r' i, w.site ∈ r i) ∧ ∀ (u : Slot b → Bool) i,
        (r' i).elim false u = (r i).elim false (Function.extend Slot.site u fun _ => false) := by
  have back {i w} : w ∈ (r i).bind (Function.partialInv (Slot.site (b := b))) ↔ w.site ∈ r i := by
    simp [Option.bind_eq_some_iff, Slot.site_injective.isPartialInv _ _]
  have closed : Lined.Closed (Slot.site (b := b)) := .of fun d ⟨_, k⟩ j ⟨e, (apart : j.2.1 = k + d)⟩ =>
    ⟨(j.1, ⟨k, by omega⟩), Prod.ext e rfl, rfl, apart⟩
  refine ⟨fun i => (r i).bind (Function.partialInv Slot.site), readable.bind ⟨fun i s hs => ?_,
    (readable.1.2.comap Slot.site_injective closed).map (.of fun _ _ _ => id)⟩, fun i i' s hi hi' =>
      apart _ _ _ (back.1 hi) (back.1 hi'), fun _ _ => back.1, fun u i => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 hs
    exact readable.1.1 i _ (back.1 hw)
  · dsimp only
    obtain _ | s := r i
    · rfl
    by_cases h : ∃ w : Slot b, w.site = s
    · obtain ⟨w, rfl⟩ := h
      simp [Function.partialInv_left Slot.site_injective, Slot.site_injective.extend_apply]
    · simp [Function.partialInv, h]

variable [Extra] [Sockets] [NeZero b] {e x top : ℕ} {X : Type} {A B : X → Type} {defers watch}

private theorem Spelled.applies (h : Spelled b l o) (keeps : Keeps e l x) {U : ∀ x, Matrix (B x) (A x) ℂ}
    {lay lay' strict} (H : (Op.ops defers watch).Applies (Θ := Unit) (trace l x) U lay lay' strict) :
    (slots b defers watch).Applies (track o x top) U (fun a => (lay a).bind (narrowed b))
      (fun c => (lay' c).bind (narrowed b)) strict := by
  refine ⟨apart_narrowed H.apart, fun k a y hy => ?_,
    fun st a occ => h.plain (plain_trace.1 (H.plain st a (Option.isSome_of_isSome_bind occ))) x top⟩
  obtain ⟨F, z, all, at_z, eq⟩ := H.run k a _ (mem_narrowed.1 hy)
  change Ins.run l x _ = _ at eq
  rw [← Amp.ext_ket Slot.site_injective, (h.unroll keeps top).2] at eq
  obtain ⟨v, narrow, eq'⟩ :=
    Acts.exists_of_push_eq_sum (Function.extend_injective Slot.site_injective _) (H.apart.injOn at_z) eq
  refine ⟨F.filter (U k · a ≠ 0), v, fun c ne => Finset.mem_filter.2 ⟨all c ne, ne⟩, fun c hc => mem_narrowed.2 ?_,
    run_slots (b := b) (track o x top) ▸ eq'⟩
  rw [narrow c hc]
  exact at_z c (Finset.mem_filter.1 hc).1

private theorem Tight.compiles (h : Tight b l o) {rev} (keeps : Keeps e l x) {C : ∀ x, Staged (A x) (B x)} {lay lay'}
    (H : Compiles ((Op.ops defers watch).hardware Unit rev) (trace l x) C lay lay') :
    Compiles ((slots b defers watch).hardware Unit False) (track o x top) C (fun a => (lay a).bind (narrowed b))
      fun c => (lay' c).bind (narrowed b) := by
  refine H.divide (H' := (slots b defers watch).hardware Unit False) (next := fun _ _ => ())
    (see := fun _ => (·.bind (narrowed b)))
    (R := fun _ p p' => ∃ l x o top, Keeps e l x ∧ Tight b l o ∧ p = trace l x ∧ p' = track o x top)
    (fun _ _ _ => rfl) (fun _ => id) Acts.onward (fun _ _ _ => rfl)
    (fun _ _ _ _ r => ⟨_, rfl, r⟩) ?_ ?_ ?_ ?_ (s := ()) ⟨l, x, o, top, keeps, h, rfl, rfl⟩ (.inr ?_)
    (guards := ?_)
  · rintro _ _ _ _ ⟨_, x, o, top, keeps, h, cut, rfl⟩
    obtain ⟨l, l', rfl, rfl, rfl⟩ := split_trace cut
    obtain ⟨o₁, o₂, rfl, h₁, h₂⟩ := h.1.split
    refine ⟨_, _, by rw [track_append, h₁.1.head]; rfl, ⟨_, _, _, _, (keeps_append.1 keeps).1,
      h₁, rfl, rfl⟩, _, _, _, _, (keeps_append.1 keeps).2, ⟨h₂, fun e => ?_⟩, rfl, rfl⟩
    exact h.2 (by rw [List.getLast?_append, e]; rfl)
  · rintro _ _ _ _ _ _ U lay lay' ⟨l, x, o, top, keeps, h, rfl, rfl⟩ H
    exact ⟨h.1.applies keeps H.1, nofun⟩
  · rintro _ _ _ _ v lay ⟨_ | _, x, o, top, -, h, rfl, rfl⟩ ⟨⟨⟩, apart, r, path, row, distinct, H⟩
    obtain ⟨r', row', distinct', -, same⟩ := exists_row (b := b) row distinct
    exact ⟨rfl, h.eq_nil ▸ rfl, apart_narrowed apart, r', path, row', distinct', fun a y hy =>
      (H a _ (mem_narrowed.1 hy)).congr fun i => same ..⟩
  · rintro _ _ _ _ v alike lay ⟨_ | _, x, o, top, -, h, rfl, rfl⟩ ⟨⟨⟩, apart, H⟩
    exact ⟨rfl, h.eq_nil ▸ rfl, apart_narrowed apart, H.view
      (V := fun y z => y.2 = Function.extend Slot.site z.2 fun _ => false) (fun a z hz => ⟨_, mem_narrowed.1 hz, rfl⟩)
      (fun w => .inl ⟨w.site, fun y z hy => (hy ▸ Slot.site_injective.extend_apply .. : y.2 _ = _).symm⟩)
      fun _ _ _ _ _ _ _ => ⟨rfl, trivial⟩⟩
  · rintro _ _ _ _ _ v lay lay' ⟨l, x, o, top, keeps, h, rfl, rfl⟩
      (⟨lax, still, -⟩ | ⟨-, still, _, ⟨_, one, rfl⟩, read⟩)
    · exact .inl ⟨lax, h.1.applies keeps still, nofun⟩
    obtain _ | ⟨_ | _ | _ | _, _ | _⟩ := l <;> cases one
    refine .inr ⟨not_false, h.1.applies keeps still, _, h.observes x top, fun a z hz i => ?_⟩
    rw [← read a _ (mem_narrowed.1 hz) i]
    by_cases lt : i < b
    · simpa [Slot.row, lt] using! (Slot.site_injective.extend_apply z.2 (fun _ => false)
        ((Zone.trash, x), ⟨i, lt⟩)).symm
    · simpa [Slot.row, lt] using! Function.extend_apply' z.2 (fun _ => false) ((Zone.trash, x), i) fun ⟨w, e⟩ =>
        lt ((congrArg Prod.snd e).ge.trans_lt w.2.2)
  · rintro _ _ _ _ v lay ⟨l, x, o, top, -, h, rfl, rfl⟩ H
    refine and_self_iff.2 ?_
    cases watch <;> rintro _ ⟨⟩
    obtain ⟨r, path, row, distinct, wires, H⟩ := H _ rfl
    obtain ⟨r', row', distinct', from', same⟩ := exists_row (b := b) row distinct
    refine ⟨r', path, row', distinct', fun i w mem a ha hit => ?_, fun a y hy =>
      (H a _ (mem_narrowed.1 hy)).congr fun i => same ..⟩
    obtain ⟨j, hj, hit⟩ := h.1.writes x top a ha w hit
    exact wires i _ (from' i w mem) j hj hit

/-- The steps on cells of bounded width carry out the same stages. -/
private theorem Spelled.compiles (h : Spelled b l o) {rev} (keeps : Keeps e l x) {C : ∀ x, Staged (A x) (B x)}
    {lay lay'}
    (H : Compiles ((Op.ops defers watch).hardware Unit rev) (trace l x) C lay lay') :
    Compiles ((slots b defers watch).hardware Unit False) (track o x top) C (fun a => (lay a).bind (narrowed b))
      fun c => (lay' c).bind (narrowed b) := by
  obtain ⟨o₁, o₂, rfl, tight, pauses⟩ := Spelled.split (l' := []) (l.append_nil.symm ▸ h)
  rw [track_append]
  have main := tight.compiles (top := top) keeps H
  refine main.after ⟨.idle (Acts.fuse_forward main).apart (fun y => ?_) fun _ _ _ => pauses.plain nofun _ _, nofun⟩
  have := (pauses.unroll (e := 0) trivial (reached o₁ (x, top)).2 (x := (reached o₁ (x, top)).1)).2 y
  rw [run_slots]
  exact funext fun u => by
    simpa [run, Amp.ext_extend Slot.site_injective] using (congrFun this
      (Function.extend Slot.site u fun _ => false)).symm

/-- So do their gates, with the marks of the measurements. -/
theorem Spelled.compiles_gates (h : Spelled b l o) {rev} (keeps : Keeps e l x) {C : ∀ x, Staged (A x) (B x)} {lay lay'}
    (H : Compiles ((Op.ops False).hardware Unit rev) (trace l x) C lay lay') :
    Compiles ((Gate.ops Site False Site.kept).hardware Unit False)
      (Circ.on ((track o x top).flatMap (At.circ b)) Slot.site) C
      (fun a => ((lay a).bind (narrowed b)).map (Prod.map id (Function.extend Slot.site · fun _ => false)))
      fun c => ((lay' c).bind (narrowed b)).map (Prod.map id (Function.extend Slot.site · fun _ => false)) := by
  have := (h.compiles (top := top) keeps H).fixed (O' := Gate.ops Site False Site.kept) (wire := Slot.site) (ok := ⊤)
    (v := (Function.extend Slot.site · fun _ => false)) (f := fun a => (a.circ b).on Slot.site)
    { inj _ _ _ _ e := ⟨rfl, Function.extend_injective Slot.site_injective _ e⟩
      wires := Slot.site_injective
      bit _ y i := (Slot.site_injective.extend_apply y (fun _ => false) i :)
      rows _ row := row.2
      other _ j off _ _ _ := by simp [Function.extend_apply' _ _ j off]
      rest _ _ _ _ := trivial
      act a _ _ ψ := (Gate.run_ops (ι := Site) ..).symm ▸ Circ.act_on_push Slot.site_injective ..
      back := nofun
      plain a _ plain := List.forall_mem_map.2 fun γ hγ _ hw =>
        have ⟨w, read, e⟩ := List.mem_map.1 (γ.probed_map _ ▸ hw); e ▸ plain γ hγ w read
      plain_back := nofun
      defers := id
      observes l r := by
        rintro ⟨l₀, ws, e, silent, ne, kept, rfl⟩
        refine .inl ⟨Circ.on l₀ Slot.site, ws.map Slot.site, ?_, List.forall_mem_map.2 fun γ hγ => by
          rw [Gate.probed_map, silent γ hγ]; rfl, by simpa, List.forall_mem_map.2 kept, funext fun _ => by simp⟩
        simpa [Circ.on, List.map_flatMap, Gate.probe, Gate.map] using congrArg (Circ.on · Slot.site) e
      writes := by
        rintro _ ⟨⟩
        refine ⟨_, rfl, fun _ _ => List.forall_mem_map.2 fun γ hγ w hit => ⟨γ, hγ, ?_⟩⟩
        exact (List.mem_map_of_injective Slot.site_injective).1 (γ.targets_map _ ▸ hit) } fun _ _ => trivial
  simpa only [Circ.on, List.map_flatMap] using! this

end Ins

end

/-! ## The orders -/

namespace Ins

variable {b : ℕ} [NeZero b]

/-- A basis state on the wires of the player. -/
private noncomputable abbrev placed (b : ℕ) (y : Option (Ops.Place Unit Site)) : Option (Ops.Place Unit Spot) :=
  (y.bind (narrowed b)).map (Prod.map id (Function.extend (·.site.address b) · fun _ => false))

private theorem hom_orders {defers watch} : (slots b defers watch).Hom Order.ops False
    (fun a => (a.circ b).WF ∧ (a.circ b).on Slot.site = .probe [] :: spelt b a.1 a.2.1) (At.orders b)
    (fun _ : Unit => (Function.extend (·.site.address b) · fun _ => false)) (·.site.address b) := by
  refine .lax ⟨fun _ _ _ _ e => ⟨rfl, Function.extend_injective Slot.address_injective _ e⟩, Slot.address_injective,
    fun _ y i => (Slot.address_injective.extend_apply y (fun _ => false) i :), fun r ⟨off, d, pos, steps⟩ =>
      ⟨fun i w hw => ?_, 3 * d, by omega,
      fun i w hw => ?_⟩, fun _ j off _ _ _ => by simp [Order.ops, Function.extend_apply' _ _ j off],
    fun _ _ _ _ => trivial⟩ (fun a ok _ ψ => Order.run_ops _ ▸ At.act_orders ok.1 ok.2 ψ) nofun
  all_goals obtain ⟨⟨⟨z, c⟩, k⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 hw
  · cases z
    exacts [rfl, rfl, (off i _ (Option.mem_map_of_mem _ hs) rfl).elim]
  obtain ⟨_, before, same, step⟩ := steps i _ (Option.mem_map_of_mem _ hs)
  obtain ⟨⟨_, k'⟩, hs', rfl⟩ := Option.map_eq_some_iff.1 before
  obtain rfl : (z, c) = _ := same
  replace step : k.1 = k' + d := step
  refine ⟨_, Option.mem_map_of_mem _ hs', ?_⟩
  cases z
  exacts [⟨rfl, show 3 * (_ + k.1) = 3 * (_ + k'.1) + _ by omega⟩,
    ⟨rfl, show 3 * (_ + k.1) + 2 = 3 * (_ + k'.1) + 2 + _ by omega⟩, (off _ _ (Option.mem_map_of_mem _ hs) rfl).elim]

omit [NeZero b] in
private theorem mem_placed {z y} : z ∈ placed b y ↔ ∃ u : Slot b → Bool,
    y = some ((), Function.extend Slot.site u fun _ => false) ∧
      z = ((), Function.extend (·.site.address b) u fun _ => false) := by
  simp only [Option.mem_def, Option.map_eq_some_iff]
  exact ⟨fun ⟨u, hu, e⟩ => ⟨u.2, mem_narrowed.1 hu, e.symm⟩, fun ⟨u, hu, e⟩ => ⟨((), u), mem_narrowed.2 hu, e.symm⟩⟩

omit [NeZero b] in
private theorem placed_word {l : List Bool} (low : ∀ i, strided 0 1 l i → i < b) :
    placed b (some ((), Site.word 0 0 1 l)) = some ((), Spot.word l) := by
  refine mem_placed.2 ⟨Site.word 0 0 1 l ∘ Slot.site, congrArg (fun y => some ((), y)) (funext fun s => ?_),
    congrArg _ (funext fun ⟨ring, k⟩ => ?_)⟩ <;> rw [Bool.eq_iff_iff]
  · rw [extend_blank_iff Slot.site_injective]
    refine ⟨fun set => ?_, fun ⟨_, e, set⟩ => e ▸ set⟩
    obtain ⟨i, rfl, bit⟩ := Site.word_iff.1 set
    exact ⟨((.loc, 0), ⟨i, low i bit⟩), rfl, set⟩
  · have third : strided 0 3 l k ↔ ∃ i, k = 3 * i ∧ strided 0 1 l i := by
      simpa using strided_within (c := 0) (e := 3) (a := 0) (d := 1)
    simp only [extend_blank_iff Slot.address_injective, Function.comp, Site.word_iff, Spot.word, Bool.and_eq_true,
      Bool.not_eq_true', third]
    constructor
    · rintro ⟨rfl, i, rfl, bit⟩
      exact ⟨((.loc, 0), ⟨i, low i bit⟩), by simp [Site.address, Slot.site], i, rfl, bit⟩
    · rintro ⟨⟨_, j⟩, e, _, ⟨⟩, bit⟩
      simpa [Site.address, Slot.site, ← (Prod.mk.inj e).1, ← (Prod.mk.inj e).2] using bit

omit [NeZero b] in
/-- The trash lies on the ring. -/
private theorem erased_placed {Y : Type} {F : InputTrial Y} {lay} (h : F.Erased (·.2) Site.trashed lay) :
    F.Erased (·.2) Spot.ring fun t => placed b (lay t) := by
  have wire (j : Spot) : (∃ w : Slot b, w.site.address b = j ∧ ∀ u : Slot b → Bool,
      Function.extend (·.site.address b) u (fun _ => false) j = Function.extend Slot.site u (fun _ => false) w.site) ∨
        ∀ u : Slot b → Bool, Function.extend (·.site.address b) u (fun _ => false) j = false := by
    by_cases used : ∃ w : Slot b, w.site.address b = j
    · obtain ⟨w, rfl⟩ := used
      exact .inl ⟨w, rfl, fun u => (Slot.address_injective.extend_apply ..).trans
        (Slot.site_injective.extend_apply ..).symm⟩
    · exact .inr fun u => Function.extend_apply' _ _ _ used
  have still {j} (off : ∀ u : Slot b → Bool, Function.extend (·.site.address b) u (fun _ => false) j = false) y y' z z'
      (hz : z ∈ placed b (some y)) (hz' : z' ∈ placed b (some y')) : z.2 j = z'.2 j := by
    obtain ⟨u, -, rfl⟩ := mem_placed.1 hz
    obtain ⟨u', -, rfl⟩ := mem_placed.1 hz'
    exact (off u).trans (off u').symm
  refine h.view (V := fun y z => z ∈ placed b (some y)) (fun t z hz => ?_) (fun j => ?_) fun k => ?_
  · obtain ⟨u, hu, rfl⟩ := mem_placed.1 hz
    exact ⟨_, hu, mem_placed.2 ⟨u, rfl, rfl⟩⟩
  · refine (wire j).imp (fun ⟨w, _, same⟩ => ⟨w.site, fun _ _ hz => ?_⟩) still
    obtain ⟨u, ⟨⟩, rfl⟩ := mem_placed.1 hz
    exact same u
  · refine (wire (true, k)).imp (fun ⟨⟨⟨z, c⟩, i⟩, e, same⟩ => ⟨(c, i), fun _ _ hz => ?_⟩) still
    obtain ⟨u, ⟨⟩, rfl⟩ := mem_placed.1 hz
    cases z
    exacts [(nomatch e), (nomatch e), same u]

end Ins

section
variable {J : Stream} {b e : ℕ} {w l : List Ins} (keeps : Ins.Keeps e (w ++ l) 0) {Y : Type} {F : InputTrial Y}
  (fits : F.FitsIn 0 1 b) {defers : Prop} {watch : Bool}
  (write : (Op.ops defers watch).Applies (Θ := Unit) (Ins.trace w 0) (fun _ : Unit => (1 : Matrix Unit Unit ℂ))
    (fun _ => some ((), fun _ => false)) (fun _ => some ((), Site.word 0 0 1 (F.bits F.input))) False)
  {rev : Prop} {lay : Layout (Ops.Place Unit Site) fun x => (F.R x).T}
  (H : Compiles ((Op.ops defers watch).hardware Unit rev) (Ins.trace l (Ins.last w 0)) (fun x => (F.R x).circuit)
    (fun s => some ((), Site.word 0 0 1 (F.bits s.1))) lay) (erased : F.Erased (·.2) Site.trashed lay)
  (stays : F.Stays (fun y k => y.2 ((.loc, 0), k)) lay) {dec : List Bool → Y}
  (out : ∀ t, ∀ y ∈ lay ⟨F.input, t⟩, dec ((List.range b).map fun k => y.2 ((.loc, 1), k)) = (F.R F.input).out t)
include keeps fits write H erased stays out

/-- The steps `w` write the input on the local tape 0, the steps `l` carry out `F`, and `dec` reads the output off
the first `b` positions of the local tape 1; so do the orders that spell them. -/
private theorem Ins.Spelled.run {o₁ o₂ B} (pos : b ≠ 0) (hp : 2 * b ≤ B) (first : Ins.Spelled b w o₁)
    (second : Ins.Spelled b l o₂) : Order.Run (orders b (track o₁ 0 0))
      (orders b (track o₂ (reached o₁ (0, 0)).1 (reached o₁ (0, 0)).2)) B (fun l => dec ((l.drop b).take b)) F := by
  have : NeZero b := ⟨pos⟩
  obtain ⟨keeps₁, keeps₂⟩ := Ins.keeps_append.1 keeps
  have blank := Ins.placed_word (b := b) (l := []) (by simp)
  have written := hom_orders.toSees.applies (out := fun _ => ()) (tag := id) (fun _ _ _ => id)
    (first.applies (top := 0) keeps₁ write) (fun θ => Acts.run_flatMap (hom_orders.act · · θ) (first.unroll keeps₁ 0).1)
    (fun _ _ _ => trivial) fun _ : True => .inr inferInstance
  rw [first.head]
  have main := (second.compiles (top := (reached o₁ (0, 0)).2) keeps₂ H).fixed hom_orders (second.unroll keeps₂ _).1
  simp only [Site.word_nil, Spot.word_nil] at blank
  simp only [Ins.placed_word fun _ => fits.lt] at main
  replace written : Order.ops.Applies _ _ (fun _ => placed b _) fun _ => placed b _ := written
  simp only [Ins.placed_word fun _ => fits.lt, blank] at written
  have bit (u : Slot b → Bool) t k (lt : k < b) : Function.extend (·.site.address b) u (fun _ => false)
      (false, 3 * (t * b + k)) = Function.extend Slot.site u (fun _ => false) ((.loc, t), k) :=
    (Slot.address_injective.extend_apply u _ ((.loc, t), ⟨k, lt⟩)).trans
      (Slot.site_injective.extend_apply u _ ((.loc, t), ⟨k, lt⟩)).symm
  refine ⟨⟨one_pos, fun x k hk => (fits.2 x k hk).trans_le (by omega)⟩, written, _, main,
    ⟨Ins.erased_placed erased, fun t y hy k hk => ?_⟩, fun t y hy => ?_⟩
  all_goals obtain ⟨u, hu, rfl⟩ := Ins.mem_placed.1 hy
  · rw [← stays t _ hu k hk]
    simpa using bit u 0 k (by simpa using fits.2 t.1 k hk)
  rw [← out t _ hu]
  refine congrArg dec (List.ext_getElem (by simp [Stream.outs]; omega) fun k _ hk => ?_)
  simpa [Stream.outs] using bit u 1 k (by simpa using hk)

theorem Stream.Spells.runsOn (h : J.Spells b (w ++ l)) : J.RunsOn (fun l => dec ((l.drop b).take b)) F := by
  obtain ⟨pos, hp, o, spell, lists⟩ := h
  obtain ⟨o₁, o₂, rfl, ⟨first, -⟩, second⟩ := spell.split
  exact ⟨_, _, List.flatMap_append ▸ Ins.track_append .. ▸ lists,
    first.run keeps fits write H erased stays out pos hp second⟩

theorem Stream.SpellsAfter.runsAfter {τ} (h : J.SpellsAfter b w l τ) :
    J.RunsAfter τ (fun l => dec ((l.drop b).take b)) F :=
  have ⟨pos, hp, _, _, first, second, begins, lists⟩ := h
  ⟨_, _, begins, List.flatMap_append ▸ Ins.track_append .. ▸ lists,
    first.run keeps fits write H erased stays out pos hp second⟩

end

end QL
