/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Rules.Frame
public import QL.Quantum.Uniform.Runs

/-! # A term is repeated a number of times that is given in binary -/

public section

namespace QL

open Matrix QL.BinaryTree

/-- The term for `n > 0` repetitions of `t`, `o` cells apart, the program `k` computing those for `n / 2`. -/
private def Tm.twice (p : BinaryTree × (Tm × ℕ) × ℕ) : Tm :=
  let c := Tm.call p.1 (enc (p.2.1, p.2.2.div2))
  let c' := c.lift (⟨0⟩, p.2.2.div2 * p.2.1.2)
  if p.2.2.div2 = 0 then p.2.1.1 else if p.2.2.bodd = true then
    .seq c (.seq c' (p.2.1.1.lift (⟨0⟩, (p.2.2.div2 + p.2.2.div2) * p.2.1.2))) else .seq c c'

private theorem Tm.poly_twice : Poly (.of (BinaryTree × (Tm × ℕ) × ℕ)) Tm.twice :=
  have v : Poly (.of (BinaryTree × (Tm × ℕ) × ℕ)) fun p => p := .self
  have half := v.snd.snd.nat_div2
  have c := v.fst.tm_call (v.snd.fst.mk half).enc
  have c' := ((Poly.const (UnaryNumber.mk 0)).mk (half.nat_mul v.snd.fst.snd)).tm_lift c
  have last := ((Poly.const (UnaryNumber.mk 0)).mk ((half.nat_add half).nat_mul v.snd.fst.snd)).tm_lift v.snd.fst.fst
  half.nat_eq_zero.ite' v.snd.fst.fst (v.snd.snd.nat_bodd.eq_true.ite' (c.tm_seq (c'.tm_seq last)) (c.tm_seq c'))

private theorem Tm.unf_twice {k t τ b v d s u m o a l n}
    (h : ∀ x ≤ o, Eval k (k ⫶ enc ((t, a), x)) (enc (twice (k, (t, a), x))) τ ∧ leafCount (twice (k, (t, a), x)) ≤ m)
    (hm : m ≤ b) (near : o * a ≤ 2 ^ v) (ht : Unf τ b v d s u t l n) (x : ℕ) (pos : 0 < x) (le : x ≤ o) :
    Unf τ b v (x.size + d) (x.size * m + s) u (call k (enc ((t, a), x))) (Ins.stagger a (.replicate x l))
      (x * (n + 4) - 3) := by
  induction x using Nat.strong_induction_on with | _ x ih => ?_
  have e := Nat.bodd_add_div2 x
  have digits : x.size = x.div2.size + 1 := by
    conv_lhs => rw [← Nat.bit_bodd_div2 x]
    exact Nat.size_bit (by rw [Nat.bit_bodd_div2]; omega)
  have ht' := ht.mono le_rfl le_rfl le_rfl (d.le_add_left x.div2.size) (s.le_add_left (x.div2.size * m)) le_rfl le_rfl
  rw [digits, Nat.add_right_comm]
  refine (Unf.call (x := x.div2.size * m + s) (n := x * (n + 4) - 4) (h x le).1 ((h x le).2.trans hm)
    (by have := (h x le).2; rw [Nat.succ_mul]; omega) ?_).steps
      (by have := Nat.mul_le_mul_right (n + 4) pos; omega)
  simp only [twice]
  generalize x.div2 = y at *
  split_ifs with h₀ h₁
  · obtain rfl : x = 1 := by have := x.bodd.toNat_le; omega
    simpa [Ins.stagger] using ht'.steps (by omega)
  all_goals
    replace ih := ih y (by omega) (by omega) (by omega)
    have := Nat.mul_le_mul_right (n + 4) (Nat.pos_of_ne_zero h₀)
    have shift {z} (hz : z ≤ x) : z * a ≤ 2 ^ v := (Nat.mul_le_mul_right a (hz.trans le)).trans near
  · obtain rfl : x = y + y + 1 := by simp [h₁] at e; omega
    rw [List.replicate_succ', Ins.stagger_concat, List.length_replicate, List.replicate_add, Ins.stagger_append,
      List.length_replicate, List.append_assoc]
    exact (ih.seq ((ih.lift (s := 0) (shift (by omega))).seq (ht'.lift (s := 0) (shift (by omega))))).steps
      (by simp only [add_mul]; omega)
  · obtain rfl : x = y + y := by simp [h₁] at e; omega
    rw [List.replicate_add, Ins.stagger_append, List.length_replicate]
    exact (ih.seq (ih.lift (s := 0) (shift (by omega)))).steps (by simp only [add_mul]; omega)

section
variable {Γ : Ctx} {Z : Γ.ι → Reach} {H N q o a : Γ.ι → ℕ} {l : Γ.ι → List Ins}

/-- The call that repeats a term at least once. -/
private theorem Unfolds.exists_call (h : Unfolds Γ Z H N q l) (ho : Poly Γ o) (ha : Poly Γ a) :
    ∃ (c : Γ.ι → Tm) (m : Γ.ι → Reach), Poly Γ c ∧ Reach.Bd Γ m ∧ ∀ i, 0 < o i →
      Tm.Within ((m i).over (Z i)) (c i) (Ins.stagger (a i) (.replicate (o i) (l i)))
        (o i * ((N i + 1) * q i + H i + 4) - 3) := by
  obtain ⟨t, z, ht, hz, h⟩ := h
  obtain ⟨k, s, hs, e⟩ := Tm.poly_twice.1
  have arg : Poly (Γ.ext (fun _ => ℕ) fun i x => x ≤ o i) fun p => (k, (t p.1, a p.1), p.2.1) := by poly
  obtain ⟨m, hm, le⟩ := ((hs.max Tm.poly_twice.2).via _ arg.leafCount).of_ext (Small.nat_le ho)
  let z' i : Reach := { z i with
    time := max (m i) (z i).time, size := max (m i) (z i).size, width := max (leafCount (o i * a i)) (z i).width
    depth := leafCount (o i) + (z i).depth, stack := leafCount (o i) * m i + (z i).stack }
  refine ⟨fun i => .call k (enc ((t i, a i), o i)), z', (Poly.const k).tm_call ((ht.mk ha).mk ho).enc, { hz with
    time := hm.max hz.time, size := hm.max hz.size, width := (ho.nat_mul ha).leafCount.max hz.width
    depth := ho.leafCount.add hz.depth, stack := (ho.leafCount.mul hm).add hz.stack }, fun i pos => ?_⟩
  have := size_lt_leafCount (o i)
  have := Nat.mul_le_mul_right (m i) this.le
  have twice := Tm.unf_twice (τ := max (max (m i) (z i).time) (Z i).time) (b := max (max (m i) (z i).size) (Z i).size)
    (v := max (max (leafCount (o i * a i)) (z i).width) (Z i).width)
    (fun x hx => have ⟨time, size⟩ := max_le_iff.1 (le i x hx)
      ⟨(e (k, (t i, a i), x)).mono (le_max_of_le_left (le_max_of_le_left time)), size⟩) (by omega)
    (Nat.size_le.1 ((size_lt_leafCount _).le.trans (le_max_of_le_left (le_max_left ..)))).le
    ((h i).mono (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) le_rfl le_rfl le_rfl le_rfl) _ pos
    le_rfl
  exact twice.mono le_rfl le_rfl le_rfl (by simp only [z']; omega) (by simp only [z']; omega) le_rfl le_rfl

/-- A term is repeated, each time `a` cells further to the right. -/
theorem Unfolds.rep (h : Unfolds Γ Z H N q l) (ho : Poly Γ o) (ha : Poly Γ a) : Unfolds Γ Z (fun i => o i * H i)
    (fun i => o i * (N i + 1)) (fun i => q i + 4) fun i => .gates [] :: Ins.stagger (a i) (.replicate (o i) (l i)) := by
  obtain ⟨c, m, hc, hm, call⟩ := h.exists_call ho ha
  refine ⟨fun i => if o i = 0 then .gates [] else .seq (.gates []) (c i), m,
    ho.nat_eq_zero.ite' (.const _) ((Poly.const _).tm_seq hc), hm, fun i => ?_⟩
  beta_reduce
  split_ifs with h₀
  · simpa [h₀, Ins.stagger] using (Tm.Unf.skip (n := 0)).steps (by omega)
  · refine ((Tm.Unf.skip (n := 0)).seq (call i (Nat.pos_of_ne_zero h₀))).steps ?_
    ring_nf
    omega

theorem Tm.Unf.seqs {τ b v d x u c c₀ s l₀} {α : Type} {L : List α} {P : α → Tm} {l : α → List Ins}
    (h₀ : Unf τ b v d x u s l₀ c₀) (h : ∀ a ∈ L, Unf τ b v d x u (P a) (l a) c) :
    Unf τ b v d x u (s.seqs (L.map P)) (l₀ ++ L.flatMap l) (c₀ + L.length * (c + 1)) := by
  induction L generalizing s l₀ c₀ with
  | nil => simpa [Tm.seqs] using h₀
  | cons a L ih =>
    rw [List.flatMap_cons, ← List.append_assoc, List.length_cons, Nat.succ_mul]
    exact (ih (h₀.seq (h a (.head _))) fun a ha => h a (.tail _ ha)).steps (by omega)

/-- The lists one after the other. -/
theorem Unfolds.flatten {n : Γ.ι → ℕ} {l : ∀ i, Fin (n i) → List Ins} (hn : PolyU Γ n)
    (h : Unfolds (Γ.ext (fun i => Fin (n i)) fun _ _ => True) (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1)
      (fun p => q p.1) fun p => l p.1 p.2.1) :
    Unfolds Γ Z (fun i => n i * H i) (fun i => n i * (N i + 1)) (fun i => q i + 1)
      fun i => .gates [] :: (List.ofFn (l i)).flatten := by
  obtain ⟨P, m, hP, hm, h⟩ := h.of_ext (PolyEnum.fin hn).small
  have terms := Poly.list_ofFn (f := fun i k => P ⟨i, k, trivial⟩) hn hP
  refine ⟨_, m, (Poly.const (Tm.gates [])).tm_seqs terms, hm, fun i => ?_⟩
  simp only [List.ofFn_eq_map, ← List.flatMap_def]
  refine ((Tm.Unf.skip (n := 0)).seqs (c := (N i + 1) * q i + H i) fun k _ => h ⟨i, k, trivial⟩).steps ?_
  rw [List.length_finRange]
  ring_nf
  omega

/-- The lists one after the other, each `o` cells further to the right. -/
theorem Unfolds.stagger {n : Γ.ι → ℕ} {l : ∀ i, Fin (n i) → List Ins} (hn : PolyU Γ n) (ho : Poly Γ o)
    (h : Unfolds (Γ.ext (fun i => Fin (n i)) fun _ _ => True) (fun p => Z p.1) (fun p => H p.1) (fun p => N p.1)
      (fun p => q p.1) fun p => l p.1 p.2.1) :
    Unfolds Γ Z (fun i => n i * H i) (fun i => n i * (N i + 1)) (fun i => q i + 2)
      fun i => .gates [] :: Ins.stagger (o i) (List.ofFn (l i)) :=
  (flatten (l := fun i k => (l i k).map (.lift 0 (k * o i))) hn
    (h.lift 0 (Poly.var.fin_val.nat_mul ho.weaken))).congr fun _ => by rw [Ins.stagger_ofFn]

/-- A short list is repeated. -/
theorem Unfolds.times (h : Unfolds Γ Z (fun _ => 0) (fun _ => 0) q l) (ho : Poly Γ o) (ha : Poly Γ a) :
    Unfolds Γ Z (fun _ => 0) o (fun i => q i + 4) fun i => .gates [] :: Ins.stagger (a i) (.replicate (o i) (l i)) :=
  (h.rep ho ha).mono (by simp) (by simp) fun _ => le_rfl

/-- The head moves by a number of cells that is given in binary. -/
theorem Unfolds.moves (ho : Poly Γ o) (fwd : Bool) :
    Unfolds Γ Z (fun _ => 0) o (fun _ => 5) fun i => .gates [] :: Ins.moves (o i) fwd :=
  ((move fwd).times ho (.const 0)).congr (by simp [Ins.moves])

end

variable [Extra]

/-- The contents of two local tapes are put on one. -/
theorem Moves.cons [Phase] {Q : QCtx} (hQ : Q.Ok) {κ : Type} {φ : κ → Q.all.ι} {x u v : κ → BinaryTree}
    (h : PBd (Q.all.pull φ x) fun k => (v k ⫶ u k).size) :
    Moves Q φ (fun k => tapes [x k, u k, v k]) fun k => tapes [x k, v k ⫶ u k] := by
  have two : PBd (Q.all.pull φ x) fun k => ((v k ⫶ u k) ⫶ v k ⫶ u k).size := h.add h
  have inp : PolyT (Q.all.pull φ fun k => (v k ⫶ u k) ⫶ v k ⫶ u k) _ := ⟨.inp, two⟩
  have swap : PBd (Q.all.pull φ x) fun k => (u k ⫶ v k).size := h.of_le fun _ => (Nat.add_comm ..).le
  have inp' : PolyT (Q.all.pull φ fun k => u k ⫶ v k) _ := ⟨.inp, swap⟩
  refine .trans (T' := fun k => tapes [x k, u k, v k, v k ⫶ u k]) ?_
    (.trans (T' := fun k => tapes [x k, nil, v k, v k ⫶ u k])
    (.symm ?_) (.trans (T' := fun k => tapes [x k, nil, nil, v k ⫶ u k]) (.symm ?_)
    (.trans (T' := fun k => tapes [x k, v k ⫶ u k, nil, v k ⫶ u k]) ?_ (.symm ?_))))
  · exact .write hQ (s := 1) (s' := 2) (t := 3) nofun nofun (fun _ => rfl) (inp'.tl.cons inp'.hd) swap
      fun _ => by tapes_rfl
  · exact .write hQ (s := 3) (s' := 3) (t := 1) nofun nofun (fun _ => rfl) inp.hd.tl two fun _ => by tapes_rfl
  · exact .write hQ (s := 3) (s' := 3) (t := 2) nofun nofun (fun _ => rfl) inp.hd.hd two fun _ => by tapes_rfl
  · exact .write hQ (s := 3) (s' := 3) (t := 1) nofun nofun (fun _ => rfl) inp.hd two fun _ => by tapes_rfl
  · exact .write hQ (s := 1) (s' := 1) (t := 3) nofun nofun (fun _ => rfl) inp.hd two fun _ => by tapes_rfl

namespace LImpl

open Ins

variable {B C : Type} [Enc B] {γ : Lay C} {x : BinaryTree} {o N : ℕ} {D E : Circ Wire}

open Classical in
private theorem run_collect
    (hD : ∀ (l : List B) (b : B), l.length < N → D.act (.ket (lay (tapes [x, enc l, enc b]))) =
      .ket (lay (tapes [x, enc (b :: l)]))) {n : ℕ} (f : Fin n → B) (le : n ≤ N) {u : Site → Bool} (h : ℕ)
    (cells : ∀ k : Fin n, ∀ i, u ((.work, k * (o + 1) + 1), i) = Lay.code (enc (f k)) i) :
    run (stagger (o + 1) (.replicate n [swap (some 1) 2, gates D])) h (.ket (setLoc (tapes [x]) u)) =
      .ket (setLoc (tapes [x, enc (List.ofFn f).reverse])
        fun s => if ∃ k < n, s.1 = (.work, k * (o + 1) + 1) then false else u s) := by
  induction n with
  | zero => simpa [stagger] using congrArg (Amp.ket <| setLoc · u) (show tapes [x] = tapes [x, nil] by tapes_rfl)
  | succ n ih =>
    have last : last (stagger (o + 1) (.replicate n [swap (some 1) 2, gates D])) h = h := by
      clear * -
      induction n <;> simp_all [List.replicate_succ', stagger_concat, stagger, onto]
    rw [List.replicate_succ', stagger_concat, run_append, ih (Fin.init f) (by omega) fun k => cells k.castSucc, last,
      List.ofFn_succ_last, List.reverse_concat]
    simp only [List.map, onto_gates]
    simp only [onto, run_swap_ket, run_gates, run_nil, Nat.add_zero, List.length_replicate]
    refine .trans (congrArg ((D.on Wire.loc).act <| Amp.ket ·) (funext fun ⟨⟨z, c⟩, i⟩ => ?_))
      (Circ.act_setLoc (hD _ _ (by simp; omega)) _)
    have := cells (.last n) i
    have := congrFun Lay.code_nil i
    have new (k) (hk : k < n) : n * (o + 1) ≠ k * (o + 1) := (Nat.mul_lt_mul_of_pos_right hk o.succ_pos).ne'
    clear ih hD cells last
    cases z <;> simp only [Function.comp, Prod.map, Equiv.swap_apply_def, cell, Option.map, id_eq, setLoc]
    · rcases c with _ | _ | _ | c <;> simp_all +contextual [lay, tapes, Lay.code, Fin.init_def]
    · by_cases here : c = n * (o + 1) + 1
      · simpa [here, setLoc, show ∃ k ≤ n, n = k ∨ o + 1 = 0 from ⟨n, le_rfl, .inl rfl⟩, Nat.lt_succ_iff]
      · simp [here, Nat.lt_succ_iff_lt_or_eq, or_and_right, exists_or, -Order.lt_add_one_iff]
    · simp

theorem collect [Fintype B] [Fintype C] [DecidableEq B] [DecidableEq C] (hγ : γ.w = o) (wf : D.WF) (wf' : E.WF)
    (hD : ∀ (l : List B) (b : B), l.length < N → D.act (.ket (lay (tapes [x, enc l, enc b]))) =
      .ket (lay (tapes [x, enc (b :: l)])))
      (hE : ∀ f : Fin N → B, E.act (.ket (lay (tapes [x, enc (List.ofFn f).reverse]))) =
        .ket (lay (tapes [x, enc f]))) :
    LImpl (gates [] :: stagger (o + 1) (.replicate N [swap (some 1) 2, gates D]) ++ [gates E, swap (some 0) 1]) x
      (N * (o + 1) + 1) 0
      ((Lay.cell.prod (((Lay.cell (A := B)).prod γ).pi N)).comap fun x : Fin N → B × C => ((), x))
      ((Lay.cell.prod (((Lay.cell (A := Unit)).prod γ).pi N)).comap
        fun x : Fin N → B × C => (fun k => (x k).1, fun k => ((), (x k).2))) 1 := by
  have box {w g w'} (src tgt) : LBox (gates [] :: stagger (o + 1) (.replicate N [swap (some 1) 2, gates D]) ++
      [gates E, swap (some 0) 1]) (N * (o + 1) + 1) 0 w g w' g := .still (by
    rw [← List.ofFn_const, stagger_ofFn]
    simp only [List.map, onto_gates]
    simp +contextual [onto, Inside, or_imp, wf.ok, wf'.ok, forall_and]) src tgt
  have wide {A} [Enc A] : ((Lay.cell (A := A)).prod γ).w = o + 1 := by simp [Lay.prod, Lay.cell, hγ, add_comm]
  refine moved (box (by simp [Lay.comap, Lay.prod, Lay.pi, Lay.cell, hγ, add_comm])
    (by simp [Lay.comap, Lay.prod, Lay.pi, Lay.cell, hγ, add_comm])) fun f => ?_
  have last {g} : last (gates [] :: stagger (o + 1) (.replicate N [swap (some 1) 2, gates D])) g = g := by
    simpa using (box (g := g) (Nat.zero_le _) (Nat.zero_le _)).last
  have place (k : Fin N) : (k * (o + 1)) / (o + 1) = k ∧ k * (o + 1) % (o + 1) = 0 ∧ k * (o + 1) < N * (o + 1) :=
    ⟨Nat.mul_div_cancel _ o.succ_pos, Nat.mul_mod_left .., Nat.mul_lt_mul_of_pos_right k.2 o.succ_pos⟩
  rw [run_append, last, run_gates, ← setLoc_seat _ (tapes [x])]
  erw [run_collect hD (fun k => (f k).1) le_rfl _ fun k i => by
    simp [Lay.seat, Lay.comap, Lay.prod, Lay.pi, Lay.cell, hγ, add_comm 1, place k]]
  rw [Circ.act_setLoc (hE _), run_swap_ket, run_nil]
  refine congrArg _ (funext fun ⟨⟨z, c⟩, i⟩ => ?_)
  have : Lay.code (enc ()) i = false := congrFun Lay.code_nil i
  have := congrFun Lay.code_nil i
  clear hD hE box last
  cases z <;> simp only [Function.comp, Prod.map, Equiv.swap_apply_def, cell, id_eq, setLoc]
  · rcases c with _ | _ | c <;> simp_all [Lay.seat, Lay.comap, Lay.prod, Lay.cell, lay, tapes, Lay.code]
  · obtain _ | c := c
    · simp [Lay.seat, Lay.comap, Lay.prod, Lay.cell, lay, tapes, Lay.code]
    have at_cell : (∃ k < N, c = k * (o + 1)) ↔ c / (o + 1) < N ∧ c % (o + 1) = 0 :=
      ⟨by rintro ⟨k, hk, rfl⟩; simp [hk], fun h => ⟨_, h.1, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h.2)).symm⟩⟩
    simp [Lay.seat, Lay.comap, Lay.prod, Lay.pi, Lay.cell, hγ, add_comm 1, at_cell]
    by_cases first : c % (o + 1) = 0 <;> by_cases inside : c / (o + 1) < N <;> simp [*]
  · simp [Lay.seat, Lay.comap, Lay.prod, Lay.pi, Lay.cell]

end LImpl

end QL
