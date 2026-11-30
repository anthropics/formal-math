/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Law
import QL.Comb.Fun
import QL.Num.Logs.Basic
import Crypto.Util.List

/-! # The box is a unit: copies of the unit are put in the place of the calls, tests for zero and exchanges -/

public section

namespace QL

open Crypto Matrix Ket Function

variable {ι κ ρ σ : Type} {a o a' o' a'' o'' : ℕ}

namespace HUnit

variable (T : HUnit a' o')

/-- The wires that come with a copy of `T`: its further wires and a flag for each register; the partial conjunctions. -/
abbrev Hid : Type := Fin (T.w + T.r) ⊕ Fin (T.w + T.r + 1)

/-- The last wire is set if the further wires and the registers hold zero. -/
@[expose] def tests : List (HGate T.Hid (Fin T.r)) :=
  ((List.finRange T.r).flatMap fun j => [.zero j (.inl (j.natAdd _)), .ccx [] (.inl (j.natAdd _))]) ++
    .ccx [] (.inr 0) ::
    (List.finRange (T.w + T.r)).flatMap fun k =>
      [.ccx [.inr k.castSucc] (.inr k.succ), .ccx [.inr k.castSucc, .inl k] (.inr k.succ)]

/-- The wires of the copy `r` of `T` in a call. -/
@[expose] def place (ins outs : List ι) (r : ρ) : Fin a' ⊕ Fin o' ⊕ Fin T.w → ι ⊕ ρ × T.Hid :=
  Sum.elim (fun k => (ins.map .inl).getD k (.inr (r, .inr 0)))
    (Sum.elim (fun k => (outs.map .inl).getD k (.inr (r, .inr 0))) fun j => .inr (r, .inl (j.castAdd _)))

/-- What stands in the place of a gate. -/
@[expose] def piece : HGate ι ρ → HCirc (ι ⊕ ρ × T.Hid) (ρ × Fin T.r)
  | .gate g => .of [.gate (g.map .inl)]
  | .call b ins outs r _ => (bif b then T.gates.adj else T.gates).on (T.place ins outs r) (r, ·)
  | .zero r t => .of (T.tests.map (.map (fun k => .inr (r, k)) (r, ·)) ++ .ccx [.inr (r, .inr (.last _))] (.inl t) ::
      T.tests.reverse.map (.map (fun k => .inr (r, k)) (r, ·)))
  | .swap c r r' => .of (((List.finRange (T.w + T.r)).flatMap fun k => [.ccx [.inr (r', .inl k)] (.inr (r, .inl k)),
      .ccx [.inl c, .inr (r, .inl k)] (.inr (r', .inl k)), .ccx [.inr (r', .inl k)] (.inr (r, .inl k))]) ++
      (List.finRange T.r).map fun j => .swap (.inl c) (r, j) (r', j))

/-- The basis state in which the copies of `T` hold what the registers hold. -/
@[expose] def spread {W : Type} (p : (ι → Bool) × (ρ → (Fin T.w → Bool) × (Fin T.r → W))) :
    (ι ⊕ ρ × T.Hid → Bool) × (ρ × Fin T.r → W) :=
  (Sum.elim p.1 fun q => Sum.elim (Fin.append (p.2 q.1).1 fun _ => false) (fun _ => false) q.2,
    fun q => (p.2 q.1).2 q.2)

end HUnit

/-- The template with a copy of `T` for each register. -/
@[expose] def HCirc.fill (C : HCirc ι ρ) (T : HUnit a' o') : HCirc (ι ⊕ ρ × T.Hid) (ρ × Fin T.r) :=
  C.flatMap fun b => if b.1 = 1 then b.2.flatMap T.piece else HCirc.rep b.1 (b.2.flatMap T.piece)

/-! ## Gates that permute the basis states -/

namespace HGate

/-- The gate is a controlled NOT, a test for zero or an exchange. -/
private def Permutes : HGate ι ρ → Prop
  | ccx .. | zero .. | swap .. => True
  | _ => False

private theorem Permutes.map {g : HGate ι ρ} (h : g.Permutes) (e : ι → κ) (f : ρ → σ) : (g.map e f).Permutes := by
  rcases g with (_ | _) | _ <;> exact h

private theorem Permutes.inv {g : HGate ι ρ} (h : g.Permutes) : g.inv = [g] := by
  rcases g with (_ | _) | _ <;> first | rfl | exact h.elim

private theorem Permutes.cost {g : HGate ι ρ} (h : g.Permutes) : g.cost = 1 := by
  rcases g with (_ | _) | _ <;> first | exact h.elim | rfl

private theorem Permutes.elem {g : HGate ι ρ} (h : g.Permutes) : g.Elem := by
  rcases g with (_ | _) | _ <;> first | exact h.elim | trivial

variable [DecidableEq ι] [DecidableEq ρ] {W : Type} [DecidableEq W]

/-- The permutation of the basis states, if `z` is the zero of the registers. -/
private def perm (z : W) : HGate ι ρ → (ι → Bool) × (ρ → W) → (ι → Bool) × (ρ → W)
  | ccx cs t, p => (update p.1 t (p.1 t ^^ cs.all p.1), p.2)
  | zero r t, p => (update p.1 t (p.1 t ^^ decide (p.2 r = z)), p.2)
  | swap c r r', p => (p.1, bif p.1 c then p.2 ∘ Equiv.swap r r' else p.2)
  | _, p => p

private theorem perm_ccx (z : W) (cs : List ι) (t y) (h : ρ → W) :
    perm z (ccx cs t) (y, h) = (update y t (y t ^^ cs.all y), h) := rfl

private theorem perm_zero (z : W) (r : ρ) (t : ι) (y h) :
    perm z (zero r t) (y, h) = (update y t (y t ^^ decide (h r = z)), h) := rfl

private theorem act_of {β : HBox a o} {l : List (HGate ι ρ)} (h : ∀ g ∈ l, g.Permutes) (ψ : HAmp ι ρ β.W) (p) :
    (HCirc.of l).act β ψ p = ψ (l.foldr (perm β.zero) p) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [List.forall_mem_cons] at h
    rw [HCirc.act_of_cons, ih h.2]
    rcases g with (_ | _) | _ <;> first | exact h.1.elim | rfl

private theorem flags {n : ℕ} (z : W) {f : Fin n → ι} (hf : f.Injective) {l : List (Fin n)} (hl : l.Nodup)
    (u : ι → Bool) (h : Fin n → W) :
    (l.flatMap fun j => [zero j (f j), ccx [] (f j)]).foldl (fun p g => perm z g p) (u, h) =
      (fun i => u i ^^ decide (∃ j ∈ l, f j = i ∧ h j ≠ z), h) := by
  induction l generalizing u with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, perm_ccx, perm_zero, ih hl.2]
    congr 1
    funext i
    by_cases e : f j = i
    · subst e; by_cases h j = z <;> simp [hf.eq_iff, *]
    · simp [e, update_of_ne (Ne.symm e)]

private theorem chain (z : W) {n : ℕ} {c : Fin (n + 1) → ι} {b : Fin n → ι} (hc : c.Injective) (ne : ∀ i k, c i ≠ b k)
    (u : ι → Bool) (hu : ∀ k : Fin n, u (c k.succ) = false) (h : ρ → W) :
    (((List.finRange n).flatMap fun k => [ccx [c k.castSucc] (c k.succ), ccx [c k.castSucc, b k] (c k.succ)]).foldl
      (fun p g => perm z g p) (u, h)).1 (c (.last n)) = (u (c 0) && decide (∀ k, u (b k) = false)) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have := ih (c := c ∘ Fin.succ) (b := b ∘ Fin.succ) (hc.comp (Fin.succ_injective _)) (fun _ _ => ne _ _)
      (update u (c 1) (u (c 0) && !u (b 0))) fun k => by
        rw [update_of_ne fun e => by simpa [Fin.ext_iff] using hc e]; exact hu _
    have fresh : u (c 1) = false := hu 0
    have e : c 0 ≠ c 1 := fun e => by simpa using hc e
    simp only [List.finRange_succ, List.flatMap_cons, List.flatMap_map, List.foldl_append, List.foldl_cons,
      List.foldl_nil, perm_ccx]
    refine Eq.trans ?_ (this.trans ?_)
    · refine congrArg (fun v : ι → Bool => Prod.fst (β := ρ → W) (List.foldl _ (v, h) _) _) ?_
      cases h₀ : u (c 0) <;> cases h₂ : u (b 0) <;> simp [update_of_ne (ne _ _).symm, *]
    · simp [update_of_ne (ne _ _).symm, Fin.forall_fin_succ, Bool.and_assoc]

private theorem fredkin (z : W) {c a b : ι} (hab : a ≠ b) (ha : c ≠ a) (y : ι → Bool) (h : ρ → W) :
    perm z (ccx [b] a) (perm z (ccx [c, a] b) (perm z (ccx [b] a) (y, h))) =
      (bif y c then y ∘ Equiv.swap a b else y, h) := by
  simp only [perm, Prod.mk.injEq, and_true]
  funext i
  cases hc : y c <;> cases h₁ : y a <;> cases h₂ : y b <;> grind

/-- The steps `F j` in turn, the last one first; `S l` is the state when those in `l` are done. -/
private theorem foldr_each {J : Type} {z : W} {F : J → List (HGate ι ρ)} (S : List J → (ι → Bool) × (ρ → W))
    (step : ∀ j l, j ∉ l → (F j).foldr (perm z) (S l) = S (j :: l)) {l : List J} (hl : l.Nodup) :
    (l.flatMap F).foldr (perm z) (S []) = S l := by
  induction hl with
  | nil => rfl
  | cons fresh _ ih => rw [List.flatMap_cons, List.foldr_append, ih, step _ _ fun mem => fresh _ mem rfl]

end HGate

namespace HUnit

open HGate HCirc
open Gate (read put put_read)

variable {T : HUnit a' o'} {g : HGate ι ρ}

private theorem tests_spec [HMode] [Phase] (h : HMode.allow) : ∀ g ∈ T.tests, g.Permutes ∧ g.WF a o := by
  simp +contextual [h, tests, Permutes, HGate.WF, Gate.WF, or_imp, forall_and, Fin.ext_iff]

private theorem length_tests : T.tests.length = 2 * T.w + 4 * T.r + 1 := by
  simp [tests]; omega

/-- The gates for a test and for an exchange. -/
private theorem exists_permutes (h : g.Permutes) :
    ∃ l, T.piece g = .of l ∧ (∀ g ∈ l, g.Permutes) ∧ l.length ≤ 8 * (1 + T.w + T.r) := by
  cases g with
  | call => exact h.elim
  | gate g => exact ⟨_, rfl, List.forall_mem_singleton.2 (by cases g <;> exact h), by simp; omega⟩
  | zero =>
    have := fun g hg => (T.tests_spec (a := 0) (o := 0) trivial g hg).1
    exact ⟨_, rfl, by simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_reverse]; exact
      ⟨fun g hg => (this g hg).map .., trivial, fun g hg => (this g hg).map ..⟩, by simp [length_tests]; omega⟩
  | swap => exact ⟨_, rfl, by simp +contextual [Permutes, or_imp], by simp; omega⟩

theorem length_piece_of_flag (h : g.flag = none) : (T.piece g).unroll.length ≤ 8 * (1 + T.w + T.r) := by
  by_cases hc : g.Permutes
  · obtain ⟨l, e, -, le⟩ := T.exists_permutes hc
    rwa [e, unroll_of]
  · cases g <;> simp [Permutes, flag, piece] at *
    omega

theorem cost_piece {m : ℕ} (pos : 1 ≤ m) (h : ∀ g', g = gate g' → g'.cost ≤ m) :
    (T.piece g).cost ≤ m * (8 * (1 + T.cost)) := by
  refine le_trans ?_ (show max m (8 * (1 + T.cost)) ≤ _ from
    max_le (Nat.le_mul_of_pos_right _ (by omega)) (Nat.le_mul_of_pos_left _ pos))
  by_cases hc : g.Permutes
  · obtain ⟨l, e, permutes, le⟩ := T.exists_permutes hc
    rw [e, HCirc.cost, unroll_of, List.map_congr_left fun g hg => (permutes g hg).cost]
    simp [cost] at *; omega
  · cases g with
    | gate g => exact le_max_of_le_left (le_trans
      (by cases g <;> simp [piece, HCirc.cost, HGate.cost, Gate.cost, Gate.map]) (h g rfl))
    | call b =>
      have := cost_adj_le (C := T.gates)
      cases b <;> simp [piece, cost] <;> omega
    | _ => exact (hc trivial).elim

theorem length_piece : (T.piece g).unroll.length ≤ 8 * (1 + T.cost) := by
  cases h : g.flag with
  | none => exact (length_piece_of_flag h).trans (by simp [cost]; omega)
  | some => exact length_unroll_le.trans ((cost_piece le_rfl (by rintro _ rfl; cases h)).trans_eq (one_mul _))

theorem elem_piece (h : g.Elem) (hT : T.gates.All Elem) : (T.piece g).All Elem := by
  by_cases hc : g.Permutes
  · obtain ⟨l, e, permutes, -⟩ := T.exists_permutes hc
    exact e ▸ all_of.2 fun g hg => (permutes g hg).elem
  · cases g with
    | gate g => cases g <;> first | exact h.elim | simp [piece, Gate.map, Elem]
    | call b =>
      refine elem_on ?_ _ _
      cases b
      exacts [hT, hT.adj fun g hg => by
        rcases g with (_ | _ | _) | _ | _ | _ <;> simp_all [HGate.inv, Gate.inv, Elem]]
    | _ => exact (hc trivial).elim

theorem place_injective {ins outs : List ι} {r : ρ} (h : Gate.Ports a' o' ins outs) :
    (T.place ins outs r).Injective := by
  obtain ⟨rfl, rfl, hi, ho, hd⟩ := h
  have := fun (i : Fin ins.length) (j : Fin outs.length) (e : ins[i] = outs[j]) =>
    hd (List.getElem_mem i.2) (e ▸ List.getElem_mem j.2)
  rintro (i | i | i) (j | j | j) <;> simp [place, hi.getElem_inj_iff, ho.getElem_inj_iff, Fin.ext_iff]
  exacts [this _ _, fun e => this _ _ e.symm]

theorem wf_piece [HMode] [Phase] (h : g.WF a' o') (hT : T.WF a o) : (T.piece g).WF a o := by
  cases g with
  | gate g => exact all_of.2 (List.forall_mem_singleton.2 (Gate.WF.map h Sum.inl_injective))
  | call b => exact WF.on (by cases b; exacts [hT.wf, hT.wf.adj]) (place_injective h.2) (Prod.mk_right_injective _)
  | zero r =>
    have := all_of.1 (WF.on (C := .of T.tests) (a := a) (o := o) (all_of.2 fun g hg => (tests_spec h g hg).2)
      (e := fun k => (.inr (r, k) : ι ⊕ ρ × T.Hid)) (Sum.inr_injective.comp (Prod.mk_right_injective r))
      (Prod.mk_right_injective r : Injective (r, ·)))
    refine all_of.2 (List.forall_mem_append.2 ⟨this, List.forall_mem_cons.2 ⟨by simp [HGate.WF, Gate.WF], ?_⟩⟩)
    simpa only [List.map_reverse, List.mem_reverse] using this
  | swap =>
    obtain ⟨allow, ne⟩ := h
    exact all_of.2 (by simp +contextual [HGate.WF, Gate.WF, or_imp, allow, ne, ne.symm])

theorem reads_piece [HMode] [Phase] {S : ι → Prop} (h : ∀ i ∈ g.targets, ¬S i) (hT : T.WF a o) :
    (T.piece g).Reads (Sum.elim S fun _ => False) := by
  cases g with
  | gate g => exact all_of.2 (by cases g <;> simp_all [targets, Gate.targets, Gate.map])
  | call b ins outs =>
    refine Reads.on (S := (·.isLeft)) (by cases b; exacts [hT.reads, hT.reads.adj]) _ ?_
    rintro (i | i | i) hi
    · rfl
    · by_cases hl : i.1 < outs.length
      · exact (h _ (List.getElem_mem hl) (by simpa [place, hl] using hi)).elim
      · simp [place, hl] at hi
    · exact hi.elim
  | zero r =>
    have := all_of.1 (Reads.on (C := .of T.tests) (S := fun _ => False) (S' := Sum.elim S fun _ => False)
      (fun _ _ _ _ _ _ => id) (e := fun k => .inr (r, k)) (r, ·) fun _ => id)
    refine all_of.2 (List.forall_mem_append.2 ⟨this, List.forall_mem_cons.2 ⟨by simpa [targets] using h, ?_⟩⟩)
    simpa only [List.map_reverse, List.mem_reverse] using this
  | swap => exact all_of.2 (by simp +contextual [targets, or_imp])

theorem spread_injective {W : Type} : (T.spread (ι := ι) (ρ := ρ) (W := W)).Injective := fun p q e =>
  Prod.ext (funext fun i => congrFun (congrArg Prod.fst e) (.inl i)) (funext fun r => Prod.ext (funext fun j => by
    simpa [spread] using congrFun (congrArg Prod.fst e) (.inr (r, .inl (j.castAdd _))))
    (funext fun j => congrFun (congrArg Prod.snd e) (r, j)))

variable [DecidableEq ι] [DecidableEq ρ]

private theorem run_tests {W : Type} [DecidableEq W] (z : W) (u : Fin T.w → Bool) (v : Fin T.r → W) :
    (T.tests.foldl (fun p g => perm z g p) (Sum.elim (Fin.append u fun _ => false) fun _ => false, v)).1
      (.inr (.last _)) =
      decide ((u, v) = (fun _ => false, fun _ => z)) := by
  rw [tests, List.foldl_append, HGate.flags z (f := fun j => (.inl (j.natAdd T.w) : T.Hid))
    (Sum.inl_injective.comp (Fin.natAdd_injective ..)) (List.nodup_finRange _), List.foldl_cons, perm_ccx]
  refine (chain z (c := (.inr · : _ → T.Hid)) (b := .inl) Sum.inr_injective (fun _ _ => Sum.inr_ne_inl) _
    (fun k => by simp [Fin.succ_ne_zero]) v).trans ?_
  simp [Fin.forall_fin_add, funext_iff, (Fin.castAdd_ne_natAdd _ _).symm]

private theorem act_piece_call [HMode] [Phase] {b} {ins outs : List ι} {r : ρ} (h : Gate.Ports a' o' ins outs)
    (hT : T.WF a o) (β : HBox a o) :
    Pulls ((T.piece (call b ins outs r)).act β) T.spread ((call b ins outs r).act (T.box hT β)) := by
  intro χ
  funext ⟨y, v⟩
  have he := place_injective (T := T) (r := r) h
  have key (u : (Fin o' → Bool) × (Fin T.w → Bool) × (Fin T.r → β.W)) :
      (extend (T.place ins outs r) (T.at' (read a' ins y) u).1
      (T.spread (y, v)).1, extend (r, ·) (T.at' (read a' ins y) u).2 (T.spread (y, v)).2) =
      T.spread (put outs u.1 y, update v r u.2) := by
    obtain ⟨rfl, rfl, hi, ho, hd⟩ := h
    refine Prod.ext (he.extend_eq ?_ ?_) ((Prod.mk_right_injective r).extend_eq (by simp [spread, at']) ?_)
    · rintro (i | i | i) <;> simp [place, spread, at', Gate.read, put, ho.idxOf_getElem]
      exact fun h => (hd (List.getElem_mem _) h).elim
    · rintro (i | ⟨s, k | k⟩) hk
      · refine ite_eq_right fun hi => ?_
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
        exact hk (.inr (.inl ⟨j, hj⟩)) (by simp [place])
      · by_cases e : s = r
        · subst e
          induction k using Fin.addCases with
          | left k => exact (hk (.inr (.inr k)) rfl).elim
          | right k => simp [spread]
        · simp [spread, e]
      · rfl
    · rintro ⟨s, k⟩ hk
      simp [spread, update_of_ne fun e : s = r => hk k (e ▸ rfl)]
  have start := key (read o' outs y, v r)
  rw [put_read h.2.1, update_eq_self] at start
  refine Eq.trans ?_ (act_call (β := T.box hT β) ..).symm
  rw [Function.comp_apply, ← start, piece, act_on_extend he (Prod.mk_right_injective r)]
  cases b
  exacts [(congrFun (hT.act_at β _ _) _).trans (congrArg ((_ *ᵥ ·) · _) (funext fun u => congrArg χ (key u))),
    (congrFun (hT.adj_act_at β _ _) _).trans (congrArg ((_ *ᵥ ·) · _) (funext fun u => congrArg χ (key u)))]

/-- The test for zero: the tests are computed, their result is copied, and they are uncomputed. -/
private theorem act_piece_zero [HMode] [Phase] {r : ρ} {t : ι} (h : (zero r t).WF a' o') (hT : T.WF a o)
    (β : HBox a o) : Pulls ((T.piece (zero r t)).act β) T.spread ((zero r t).act (T.box hT β)) := by
  intro χ
  funext ⟨y, v⟩
  have permutes g hg := (T.tests_spec (a := a) (o := o) h g hg).1
  set e : T.Hid → ι ⊕ ρ × T.Hid := fun k => .inr (r, k)
  have he : e.Injective := Sum.inr_injective.comp (Prod.mk_right_injective r)
  have hf : Injective fun j : Fin T.r => (r, j) := Prod.mk_right_injective r
  have wf : ((HCirc.of T.tests).on e (r, ·)).WF a o := WF.on (all_of.2 fun g hg => (tests_spec h g hg).2) he hf
  set B := (HCirc.of T.tests.reverse).on e fun j => (r, j)
  have adj : B.act β = ((HCirc.of T.tests).on e (r, ·)).adj.act β := act_congr β (by
    rw [unroll_adj, unroll_on, unroll_on, unroll_of, unroll_of, ← List.map_reverse, List.flatMap_map,
      List.flatMap_congr (g := fun g => [g.map e (r, ·)]) fun g hg => ((permutes g (List.mem_reverse.1 hg)).map ..).inv,
      ← List.map_eq_flatMap])
  set R := T.tests.foldl (fun p g => perm β.zero g p) (Sum.elim (Fin.append (v r).1 fun _ => false) fun _ => false,
    (v r).2)
    with hR
  have run (ψ : HAmp _ _ β.W) (z : ι → Bool) : B.act β ψ (T.spread (z, v)) =
      ψ (extend e R.1 (T.spread (z, v)).1, extend (r, ·) R.2 (T.spread (z, v)).2) := by
    have := act_on_extend (C := .of T.tests.reverse) he hf ψ
      (Sum.elim (Fin.append (v r).1 fun _ => false) fun _ => false)
      (v r).2 (T.spread (z, v)).1 (T.spread (z, v)).2
    rw [act_of fun g hg => permutes g (List.mem_reverse.1 hg), List.foldr_reverse] at this
    exact (congrArg _ (Prod.ext (he.extend_eq (fun _ => rfl) fun _ _ => rfl) (hf.extend_eq (fun _ => rfl)
      fun _ _ => rfl)).symm).trans this
  rw [Function.comp_apply,
    act_congr β (D := (HCirc.of T.tests).on e (r, ·) ++ (.of [.ccx [e (.inr (.last _))] (.inl t)] ++ B))
    (by simp [piece, unroll_on, B, e]), act_append, act_append, run]
  change _ = χ (T.spread (update y t (y t ^^ decide (v r = (fun _ => false, fun _ => β.zero))), v))
  refine .trans ?_ ((run _ _).symm.trans (congrFun (adj ▸ wf.act_adj_act χ) _))
  refine congrArg ((HCirc.act β _ χ) <| ·) (Prod.ext (he.extend_eq ?_ ?_).symm rfl)
  · intro k; simp [e, he.extend_apply]
  · have : extend e R.1 (T.spread (y, v)).1 (.inl t) = y t := extend_apply' _ _ _ (by simp [e])
    intro k hk
    simp only [List.all_cons, List.all_nil, he.extend_apply, this, Bool.and_true]
    rw [update_apply, extend_apply' _ _ _ (not_exists.2 hk), show R.1 _ = _ from run_tests ..]
    rcases k with k | k
    · simp only [spread, Sum.elim_inl, update_apply, Sum.inl.injEq]
    · rfl

/-- The piece that is put in the place of a gate acts as the gate. -/
theorem act_piece [HMode] [Phase] (h : g.WF a' o') (hT : T.WF a o) (β : HBox a o) :
    Pulls ((T.piece g).act β) T.spread (g.act (T.box hT β)) := by
  intro χ
  funext ⟨y, v⟩
  have e (z : ι → Bool) : extend .inl z (T.spread (y, v)).1 = (T.spread (z, v)).1 :=
    Sum.inl_injective.extend_eq (fun _ => rfl) (by rintro (i | i) hi; exacts [(hi i rfl).elim, rfl])
  cases g with
  | gate g =>
    have := Gate.act_map (ex := β.env) g Sum.inl_injective (fun z => χ (z, (T.spread (y, v)).2)) y
      (T.spread (y, v)).1
    simp only [e] at this
    exact this
  | call _ _ _ _ k => cases k <;> exact congrFun (act_piece_call h.2 hT β χ) _
  | zero => exact congrFun (act_piece_zero h hT β χ) _
  | swap c r r' =>
    change _ = χ (T.spread (y, bif y c then v ∘ Equiv.swap r r' else v))
    let moved {J : Type} [DecidableEq J] (l : List J) (p : ρ × J) : ρ × J :=
      (if y c ∧ p.2 ∈ l then Equiv.swap r r' p.1 else p.1, p.2)
    let S (l : List (Fin (T.w + T.r))) (l' : List (Fin T.r)) : (ι ⊕ ρ × T.Hid → Bool) × (ρ × Fin T.r → β.W) :=
      (Sum.elim y fun p => p.2.elim (fun k => (T.spread (y, v)).1 (.inr ((moved l (p.1, k)).1, .inl k))) fun _ => false,
        (T.spread (y, v)).2 ∘ moved l')
    have start : T.spread (y, v) = S [] [] :=
      Prod.ext (funext (by rintro (_ | ⟨_, _ | _⟩) <;> simp [S, moved, spread])) (funext (by simp [S, moved]))
    rw [Function.comp_apply, piece, act_of (by simp +contextual [Permutes, or_imp]), List.foldr_append, start,
      List.map_eq_flatMap, foldr_each (S []) (fun j l fresh => ?_) (List.nodup_finRange _),
      foldr_each (S · _) (fun j l fresh => ?_) (List.nodup_finRange _)]
    · refine congrArg χ (Prod.ext (funext ?_) (funext fun p => ?_))
      · rintro (_ | ⟨_, _ | _⟩) <;> cases e : y c <;> simp [S, moved, spread, e]
      · cases e : y c <;> simp [S, moved, spread, e]
    · refine (fredkin _ (by simpa using h.2) (by simp) ..).trans (Prod.ext (funext ?_) rfl)
      rintro (_ | ⟨s, k | _⟩) <;> cases e : y c <;> simp [S, moved, e, Equiv.swap_apply_def]; grind
    · refine Prod.ext rfl (funext fun ⟨s, k⟩ => ?_)
      cases e : y c <;> simp [S, moved, perm, e, Equiv.swap_apply_def]
      grind

end HUnit

namespace HCirc

variable {C : HCirc ι ρ} {T : HUnit a' o'}

theorem unroll_fill : (C.fill T).unroll = C.unroll.flatMap fun g => (T.piece g).unroll := by
  rw [fill, unroll_flatMap, show C.unroll = C.flatMap _ from rfl, List.flatMap_assoc]
  refine List.flatMap_congr fun b _ => ?_
  split
  · simp [unroll_flatMap, *]
  · rw [unroll_rep, unroll_flatMap, Hole.flatten_replicate_flatMap]

theorem all_fill {P Q} (h : C.All P) (H : ∀ g, P g → (T.piece g).All Q) : (C.fill T).All Q :=
  All.flatMap fun b hb => by
    have : All (b.2.flatMap T.piece) Q := All.flatMap fun g hg => H g (h b hb g hg)
    split
    exacts [this, this.rep _]

theorem WF.fill [HMode] [Phase] (h : C.WF a' o') (hT : T.WF a o) : (C.fill T).WF a o :=
  all_fill h fun _ hg => HUnit.wf_piece hg hT

theorem Reads.fill [HMode] [Phase] {S} (h : C.Reads S) (hT : T.WF a o) : (C.fill T).Reads (Sum.elim S fun _ => False) :=
  all_fill h fun _ hg => HUnit.reads_piece hg hT

theorem elem_fill (h : C.All HGate.Elem) (hT : T.gates.All HGate.Elem) : (C.fill T).All HGate.Elem :=
  all_fill h fun _ hg => HUnit.elem_piece hg hT

theorem uses_fill : (C.fill T).uses = C.uses.flatMap fun u =>
    (bif u.1 then T.gates.uses.reverse else T.gates.uses).map fun v => (u.1 ^^ v.1, u.2, v.2) := by
  rw [uses, unroll_fill, show C.uses = C.unroll.filterMap _ from rfl]
  induction C.unroll with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    cases g with
    | call b =>
      refine congrArg₂ (· ++ ·) ((uses_on ..).trans ?_) rfl
      cases b <;> simp [uses_adj, Function.comp_def, Prod.map]
    | _ =>
      refine (congrArg₂ (· ++ ·) ?_ rfl).trans (List.nil_append _)
      simp [HUnit.piece, HUnit.tests, HGate.use, HGate.map, List.filterMap_flatMap, List.map_flatMap,
        List.filterMap_map, Function.comp_def]
      try rintro _ (⟨_, rfl | rfl⟩ | rfl | ⟨_, rfl | rfl⟩ | rfl | ⟨_, rfl | rfl⟩) <;> rfl

theorem calls_fill : (C.fill T).calls = C.calls * T.calls := by
  simp [← length_uses, HUnit.calls, uses_fill, List.length_flatMap, apply_ite List.length]

theorem cost_fill_le : (C.fill T).cost ≤ C.cost * (8 * (1 + T.cost)) := by
  rw [cost, unroll_fill, sum_map_flatMap, cost, ← List.sum_map_mul_right]
  exact List.sum_le_sum fun g _ => HUnit.cost_piece g.cost_pos (by rintro _ rfl; rfl)

/-- On the states in which the ancillas hold zero the copies act as the box. -/
theorem WF.pulls_fill [HMode] [Phase] [DecidableEq ι] [DecidableEq ρ] (h : C.WF a' o') (hT : T.WF a o) (β : HBox a o) :
    Pulls ((C.fill T).act β) T.spread (C.act (T.box hT β)) :=
  pulls_of_unroll (β := T.box hT β) (G := T.spread) unroll_fill fun g hg => by
    rw [act_congr β (D := T.piece g) unroll_of]
    exact HUnit.act_piece (h.unroll g hg) hT β

end HCirc

/-! ## Jobs and units with copies of a unit -/

/-- The repeated blocks are written out. -/
@[expose] def HJob.flat (J : HJob) : HJob := ⟨J.w, J.r, .of J.gates.unroll⟩

/-- No call stands in a block that is repeated. -/
@[expose] def HCirc.Loose {ι ρ : Type} (C : HCirc ι ρ) : Prop := ∀ b ∈ C, b.1 = 1 ∨ ∀ g ∈ b.2, g.flag = none

/-- The numbers of the wires: those of the template first, then those of the copies of `T`. -/
@[expose]
def HUnit.wire (T : HUnit a' o') {w r : ℕ} (k : Fin w ⊕ Fin r × T.Hid) : Fin (w + r * (T.w + T.r + (T.w + T.r + 1))) :=
  finSumFinEquiv (k.map id fun p => finProdFinEquiv (p.1, finSumFinEquiv p.2))

@[expose, inherit_doc HUnit.wire]
def HUnit.wire' (T : HUnit a' o') {w r : ℕ} : (Fin a'' ⊕ Fin o'' ⊕ Fin w) ⊕ Fin r × T.Hid →
    Fin a'' ⊕ Fin o'' ⊕ Fin (w + r * (T.w + T.r + (T.w + T.r + 1))) :=
  Sum.elim (Sum.map id (Sum.map id fun j => T.wire (.inl j))) fun p => .inr (.inr (T.wire (.inr p)))

/-- The job with copies of `T`; its first wires are those of `J`. -/
@[expose] def HJob.fill (J : HJob) (T : HUnit a' o') : HJob := ⟨_, _, (J.gates.fill T).on T.wire finProdFinEquiv⟩

/-- The unit with copies of `T`. -/
@[expose] def HUnit.fill (S : HUnit a'' o'') (T : HUnit a' o') : HUnit a'' o'' :=
  ⟨_, _, (S.gates.fill T).on T.wire' finProdFinEquiv⟩

/-- The first `n` input wires become further wires. -/
@[expose] def Hole.fixWire (n a o w : ℕ) : Fin (n + a) ⊕ Fin o ⊕ Fin w → Fin a ⊕ Fin o ⊕ Fin (n + w) :=
  Sum.elim (fun k => (finSumFinEquiv.symm k).elim (fun i => .inr (.inr (i.castAdd w))) .inl)
    fun k => .inr (k.map id (Fin.natAdd n))

/-- The first input bits are fixed. -/
@[expose] def HUnit.fix {n : ℕ} (T : HUnit (n + a') o') (x : Fin n → Bool) : HUnit a' o' := ⟨n + T.w, T.r,
  .of ((((List.finRange n).filter x).map fun i => .inr (.inr (i.castAdd T.w))).map (.ccx [])) ++
    T.gates.on (Hole.fixWire n a' o' T.w) id⟩

namespace HUnit

variable {T : HUnit a' o'} {w r : ℕ} {W : Type}

theorem wire_injective : (T.wire (w := w) (r := r)).Injective := finSumFinEquiv.injective.comp
  (injective_id.sumMap (finProdFinEquiv.injective.comp (injective_id.prodMap finSumFinEquiv.injective)))

theorem wire'_injective : (T.wire' (a'' := a'') (o'' := o'') (w := w) (r := r)).Injective := by
  rintro ((i | i | i) | i) ((j | j | j) | j) <;> simp [wire', wire_injective.eq_iff]

/-- The basis state of the numbered wires and registers in which the copies of `T` hold what the registers hold. -/
@[expose]
noncomputable def lay (T : HUnit a' o') (z : W) (p : (Fin w → Bool) × (Fin r → (Fin T.w → Bool) × (Fin T.r → W))) :
    (Fin (w + r * (T.w + T.r + (T.w + T.r + 1))) → Bool) × (Fin (r * T.r) → W) :=
  (extend T.wire (T.spread p).1 fun _ => false, extend finProdFinEquiv (T.spread p).2 fun _ => z)

theorem lay_injective (z : W) : (T.lay (w := w) (r := r) z).Injective := fun _ _ e => spread_injective
  (Prod.ext (extend_injective wire_injective _ (congrArg Prod.fst e :))
    (extend_injective finProdFinEquiv.injective _ (congrArg Prod.snd e :)))

theorem lay_fst (z : W) (p) : (T.lay (w := w) (r := r) z p).1 = (fun _ => false) ↔
    p.1 = (fun _ => false) ∧ ∀ j, (p.2 j).1 = fun _ => false := by
  refine ⟨fun h => ⟨funext fun i => ?_, fun j => funext fun i => ?_⟩, fun h => wire_injective.extend_eq ?_
    fun _ _ => rfl⟩
  · simpa [lay, wire_injective.extend_apply, spread] using congrFun h (T.wire (.inl i))
  · simpa [lay, wire_injective.extend_apply, spread] using congrFun h (T.wire (.inr (j, .inl (i.castAdd _))))
  · rintro (i | ⟨j, k | k⟩)
    · simp [spread, h.1]
    · induction k using Fin.addCases <;> simp [spread, h.2]
    · rfl

theorem lay_zero (z : W) : T.lay (w := w) (r := r) z (fun _ => false, fun _ => (fun _ => false, fun _ => z)) =
    (fun _ => false, fun _ => z) :=
  Prod.ext ((lay_fst ..).2 ⟨rfl, fun _ => rfl⟩) (finProdFinEquiv.injective.extend_eq (fun _ => rfl) fun _ _ => rfl)

/-- The first wires are those of the template. -/
theorem take_lay (z : W) (p) : (List.ofFn (T.lay (w := w) (r := r) z p).1).take w = .ofFn p.1 :=
  take_ofFn_castLE (Nat.le_add_right ..) fun i => wire_injective.extend_apply (T.spread p).1 (fun _ => false) (.inl i)

theorem at'_lay {S : HUnit a'' o''} (z : W) (x) (q : _ × (Fin S.w → Bool) × _) : (S.fill T).at' x (q.1, T.lay z q.2) =
    (extend T.wire' (T.spread (S.at' x q)).1 fun _ => false,
      extend finProdFinEquiv (T.spread (S.at' x q)).2 fun _ => z) := by
  refine Prod.ext (wire'_injective.extend_eq ?_ ?_).symm rfl
  · rintro ((i | i | i) | i)
    exacts [rfl, rfl, (wire_injective.extend_apply (T.spread q.2).1 (fun _ => false) (.inl i) :),
      (wire_injective.extend_apply (T.spread q.2).1 (fun _ => false) (.inr i) :)]
  · rintro (i | i | i) hi
    exacts [(hi (.inl (.inl i)) rfl).elim, (hi (.inl (.inr (.inl i))) rfl).elim,
      extend_apply' (f := T.wire) (T.spread q.2).1 (fun _ => false) i (by
      rintro ⟨j | j, rfl⟩; exacts [hi (.inl (.inr (.inr j))) rfl, hi (.inr j) rfl])]

private theorem start_lay (z : W) (φ : W → ℂ) :
    tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => φ) ∘ T.lay (w := w) (r := r) z =
    tensorOfTwo (ket fun _ => false)
      (tensorOfFamily fun _ => tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => φ)) := by
  funext p
  simp only [Function.comp_apply, tensorOfTwo_apply, tensorOfFamily_apply, Pi.single_apply, lay_fst, ←
    finProdFinEquiv.prod_comp,
    Finset.prod_mul_distrib, Fintype.prod_ite_zero, Fintype.prod_prod_type]
  simp only [lay, finProdFinEquiv.injective.extend_apply, spread]
  split_ifs <;> simp_all

end HUnit

/-- The wires, registers and gates of a template with copies of a unit of cost `c` are counted. -/
theorem cost_filled_le {x w r g c m s : ℕ} (h : s ≤ c) (hm : m ≤ g * (8 * (1 + c))) {t : ℕ} (ht : t ≤ s) :
    x + 2 * (w + r * (s + (s + 1))) + r * t + m ≤ 16 * (x + w + r + g) * (1 + c) := by logs

namespace HJob

variable {J : HJob} {T : HUnit a' o'}

theorem WF.flat [HMode] [Phase] (h : J.WF a o) : J.flat.WF a o := HCirc.all_of.2 (HCirc.All.unroll h)

theorem loose_flat : J.flat.gates.Loose := List.forall_mem_singleton.2 (.inl rfl)

@[simp] theorem calls_flat : J.flat.calls = J.calls := by
  simp [calls, flat, HCirc.calls, HCirc.flags]

@[simp] theorem cost_flat : J.flat.cost = J.cost := by
  simp [cost, flat, HCirc.cost]

@[simp] theorem law_flat (β : HBox a o) : J.flat.law β = J.law β :=
  congrArg (fun L : _ →ₗ[ℂ] _ => (born (L _)).map _) (HCirc.act_congr β HCirc.unroll_of)

theorem WF.fill [HMode] [Phase] (h : J.WF a' o') (hT : T.WF a o) : (J.fill T).WF a o :=
  (HCirc.WF.fill h hT).on HUnit.wire_injective finProdFinEquiv.injective

theorem le_w_fill : J.w ≤ (J.fill T).w := Nat.le_add_right ..

theorem r_fill : (J.fill T).r = J.r * T.r := rfl

theorem calls_fill : (J.fill T).calls = J.calls * T.calls := (HCirc.calls_on ..).trans HCirc.calls_fill

theorem cost_fill_le : (J.fill T).cost ≤ 16 * J.cost * (1 + T.cost) := by
  have := cost_filled_le (x := 0) (w := J.w) (r := J.r) (s := T.w + T.r) (by simp [HUnit.cost]; omega)
    (HCirc.cost_fill_le (C := J.gates) (T := T)) (Nat.le_add_left ..)
  refine le_trans (by simpa [cost, fill] using this) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))
  simp [cost]; omega

theorem pulls_fill [HMode] [Phase] (h : J.WF a' o') (hT : T.WF a o) (β : HBox a o) :
    Pulls ((J.fill T).gates.act β) (T.lay β.zero) (J.gates.act (T.box hT β)) :=
  (HCirc.pulls_on HUnit.wire_injective finProdFinEquiv.injective _ _).trans (HCirc.WF.pulls_fill h hT β)

theorem law_fill [HMode] [Phase] (h : J.WF a' o') (hT : T.WF a o) (β : HBox a o) :
    ((J.fill T).law β).map (·.take J.w) = J.law (T.box hT β) := by
  have : born ((J.fill T).state β) = _ := HCirc.WF.born_of_pulls (β := T.box hT β) h (h.fill hT)
    (HUnit.lay_injective β.zero) (pulls_fill h hT β) (HUnit.start_lay β.zero β.adv)
  rw [law, this, PMF.map_comp]
  exact (PMF.map_comp ..).trans (congrArg (PMF.map · _) (funext fun p => HUnit.take_lay ..))

end HJob

namespace HUnit

variable {S : HUnit a'' o''} {T : HUnit a' o'}

theorem WF.fill [HMode] [Phase] (h : S.WF a' o') (hT : T.WF a o) : (S.fill T).WF a o :=
  ⟨(h.wf.fill hT).on wire'_injective finProdFinEquiv.injective,
    (h.reads.fill hT).on _ (by rintro ((i | i | i) | i) h <;> first | rfl | cases h)⟩

theorem r_fill : (S.fill T).r = S.r * T.r := rfl

theorem calls_fill : (S.fill T).calls = S.calls * T.calls := (HCirc.calls_on ..).trans HCirc.calls_fill

theorem cost_fill_le : (S.fill T).cost ≤ 16 * S.cost * (1 + T.cost) := by
  have := cost_filled_le (x := a'' + o'') (w := S.w) (r := S.r) (s := T.w + T.r) (by simp [HUnit.cost]; omega)
    (HCirc.cost_fill_le (C := S.gates) (T := T)) (Nat.le_add_left ..)
  refine le_trans ?_ this
  simp [cost, fill]; omega

theorem elem_fill (h : S.gates.All HGate.Elem) (hT : T.gates.All HGate.Elem) : (S.fill T).gates.All HGate.Elem :=
  HCirc.elem_on (HCirc.elem_fill h hT) _ _

/-- The gates `D` on copies of the wires and registers of `T` simulate `S`. -/
theorem emb_pieces [HMode] [Phase] {D : HCirc _ (Fin S.r × Fin T.r)} (h : S.WF a' o')
    (h' : (mk _ _ (D.on T.wire' finProdFinEquiv) : HUnit a'' o'').WF a o) {β : HBox a o}
    {V unitary zero adv nsq env alt}
    (pulls : Pulls (D.act β) T.spread (S.gates.act ⟨_, zero, V, unitary, adv, nsq, env, alt⟩))
    (hz : zero = (fun _ => false, fun _ => β.zero))
    (ha : adv = tensorOfTwo (ket fun _ => false) (tensorOfFamily fun _ => β.adv))
    (he : β.env = env) :
    (S.box h ⟨_, zero, V, unitary, adv, nsq, env, alt⟩).Emb (box _ h' β) (T.lay β.zero) := by
  subst hz ha
  exact h.emb h' (lay_injective _) (G := fun p => (extend T.wire' (T.spread p).1
    fun _ => false, extend finProdFinEquiv (T.spread p).2 fun _ => β.zero)) (fun x q => at'_lay ..)
    ((HCirc.pulls_on wire'_injective finProdFinEquiv.injective _ _).trans pulls) (lay_zero _) (start_lay ..) he

theorem emb_lay [HMode] [Phase] (h : S.WF a' o') (hT : T.WF a o) (β : HBox a o) :
    (S.box h (T.box hT β)).Emb ((S.fill T).box (h.fill hT) β) (T.lay β.zero) :=
  emb_pieces h (h.fill hT) (h.wf.pulls_fill hT β) rfl rfl rfl

theorem emb_fill [HMode] [Phase] (h : S.WF a' o') (hT : T.WF a o) (β : HBox a o) :
    ∃ e, (S.box h (T.box hT β)).Emb ((S.fill T).box (h.fill hT) β) e := ⟨_, emb_lay h hT β⟩

variable {n : ℕ} {T : HUnit (n + a') o'} {x : Fin n → Bool}

theorem fixWire_injective {w} : (Hole.fixWire n a' o' w).Injective := by
  rintro (i | i | i) (j | j | j) <;> (try induction i using Fin.addCases) <;> (try induction j using Fin.addCases) <;>
    simp [Hole.fixWire, Fin.castAdd_ne_natAdd, (Fin.castAdd_ne_natAdd _ _).symm]

theorem WF.fix [HMode] [Phase] (h : T.WF a o) (x) : (T.fix x).WF a o :=
  ⟨HCirc.all_append.2 ⟨HCirc.wf_nots _, h.wf.on fixWire_injective injective_id⟩,
      HCirc.all_append.2
        ⟨HCirc.all_of.2 (List.forall_mem_map.2 (List.forall_mem_map.2 fun _ _ => List.forall_mem_singleton.2 nofun)),
          h.reads.on _ (by rintro (i | i) h; exacts [rfl, nomatch h])⟩⟩

theorem calls_fix : (T.fix x).calls = T.calls := by
  simp only [calls, fix, HCirc.calls_append, HCirc.calls_on]
  simp [HCirc.calls, HCirc.flags, HGate.flag]

theorem cost_fix_le : (T.fix x).cost ≤ 3 * T.cost := by
  have := List.length_filter_le x (List.finRange n)
  simp only [cost, fix, HCirc.cost_append, HCirc.cost_on]
  simp [HCirc.cost, HGate.cost, comp_def] at *
  omega

theorem law_fix [HMode] [Phase] (h : T.WF a o) (β : HBox a o) (y : Fin a' → Bool) :
    ((T.fix x).box (h.fix x) β).law y = (T.box h β).law (Fin.append x y) := by
  rw [law_box, law_box, fix, (HCirc.flips_nots (((List.nodup_finRange n).filter _).map fun _ _ => by simp)).law_left]
  refine (h.wf.map_law_on fixWire_injective injective_id β _ (fun y k => y (.inr (.inl k))) fun _ => rfl).trans ?_
  refine congrArg (fun u => (T.gates.law β u).map _) (funext ?_)
  rintro (i | i | i)
  · induction i using Fin.addCases <;> simp [Hole.fixWire]
  · simp [Hole.fixWire]
  · simp [Hole.fixWire, Fin.castAdd_ne_natAdd]

end HUnit

/-- A job for the box of `T` is run with copies of `T`. -/
@[expose] def Hole.fill (T : HUnit a' o') (J : HJob) : Alg holeSig (List Bool) := (J.fill T).run (·.take J.w)

theorem StandsFor.hole_fill [HMode] [Phase] {T : HUnit a' o'} (hT : T.WF a o) (β : HBox a o) :
    StandsFor holeAns (holeLaws β) (Hole.fill T) holeAns (holeLaws (T.box hT β)) (HJob.WF a' o') :=
  ⟨holeAns_of_laws, fun _ _ ⟨_, o, e⟩ => e ▸ List.length_take_of_le (HJob.le_w_fill.trans_eq (Eq.symm o)),
    fun _ wf _ => (HJob.wp_run ..).trans_le (HJob.law_fill wf hT β ▸ Laws.le_fn (p := 0) rfl)⟩

/-- A unit in the place of the box. -/
theorem Alg.Law.hole_fill [HMode] [Phase] {α : Type} {t : Alg holeSig α} {T : HUnit a' o'} {hT : T.WF a o}
    {β : HBox a o} {μ} (h : t.Dist (holeLaws (T.box hT β)) μ) (wf : t.Asks holeAns (HJob.WF a' o')) :
    (t.subst (Hole.fill T)).Dist (holeLaws β) μ :=
  Alg.Law.subst (S := holeSig) (O := fun J : HJob => J.law (T.box hT β)) h fun J asked f => by
    rw [Hole.fill, HJob.wp_run, HJob.law_fill (wf J (asked.mono holeAns_of_laws)) hT β, Pi.zero_apply, zero_add]

end QL
