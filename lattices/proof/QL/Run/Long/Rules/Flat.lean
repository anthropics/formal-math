/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Inside.Basic
public import QL.Text.Alg.Memory.Array.Basic
import QL.Run.Texts.Records
import QL.Run.Inside.Det
public import QL.Run.Long.Rules.Basic
import QL.Data.Index.List

/-! # Long computations that are short

A program with stacks that makes polynomially many steps is run by the interpreter, which keeps the stacks in a list.
Its calls are passed on, or answered from a memory. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Function

variable {w : ℕ}

/-- The contents of the first stacks. -/
private abbrev Pile : Type := List (List Sym)

/-- The first `w` of the stacks `st`. -/
private def pile (w : ℕ) (st : St) : Pile := (List.range w).map fun j => st j

private theorem getD_pile {st : St} {j} (hj : j < w) : (pile w st).getD j [] = st j := by simp [pile, hj]

private theorem set_pile {st st' : St} {j x} (top : st' j = x) (rest : ∀ k ≠ j, st' k = st k) :
    (pile w st).set j x = pile w st' :=
  List.ext_getElem (by simp [pile]) fun k _ _ => by by_cases e : j = k <;> simp_all [pile, eq_comm (a := j)]

/-- The bits down to the first mark, and what lies below the mark. -/
private def cut (x : List Sym) : List Bool × List Sym :=
  ((x.takeWhile (· ≠ none)).map (· == some true), (x.dropWhile (· ≠ none)).tail)

private theorem cut_bits (l : List Bool) (x : List Sym) : cut (l.map some ++ [none] ++ x) = (l, x) := by
  induction l with
  | nil => simp [cut]
  | cons b l ih => cases b <;> simpa [cut] using ih

/-- The instructions for stacks, on the list. -/
private def Pile.push (p : Pile × ℕ × Sym) : Unit × Pile := ((), p.1.set p.2.1 (p.2.2 :: p.1.getD p.2.1 []))

@[inherit_doc Pile.push]
private def Pile.pop (p : Pile × ℕ) : Sym × Pile := ((p.1.getD p.2 []).headD none, p.1.set p.2 (p.1.getD p.2 []).tail)

@[inherit_doc Pile.push]
private def Pile.record (p : Pile × Unit) : List Bool × Pile :=
  ((cut (p.1.getD 0 [])).1, p.1.set 0 (cut (p.1.getD 0 [])).2)

private theorem pile_push {j} (hj : j < w) (a : Sym) (st) :
    Pile.push (pile w st, j, a) = ((), pile w (st.put j [a])) := by
  rw [← set_pile (st := st) (j := j) rfl fun _ => St.put_ne, Pile.push, getD_pile hj, St.put_self]
  rfl

private theorem pile_pop {j} (hj : j < w) (st) : Pile.pop (pile w st, j) = (st.top j, pile w (st.pop j)) := by
  rw [← set_pile (st := st) (st' := st.pop j) (j := j) rfl fun _ ne => by simp [ne], Pile.pop, getD_pile hj,
    St.pop_self]
  rfl

private theorem pile_cut (hw : 0 < w) (l : List Bool) (st : St) :
    Pile.record (pile w (st.put 0 (l.map some ++ [none])), ()) = (l, pile w st) := by
  rw [← set_pile (st := st.put 0 (l.map some ++ [none])) (j := 0) rfl fun _ ne => (St.put_ne ne).symm, Pile.record,
    getD_pile hw, St.put_self, cut_bits]

section
variable {S S' : Interface} {α σ : Type} [Enc α] {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {t : Alg S α}
  {host : BinaryTree → σ → Alg S' (Option (BinaryTree × σ))} {c x v l : BinaryTree} {τ : St} {s : σ}

attribute [local instance] Marking.beside in
variable (ans ans' t host) in
/-- The calls of `t` are answered by `host` from the memory `s` on, as `val` values them; so `t` is worth at most
`u`. -/
structure Lodged [InterfaceCode S] (val : ∀ {ω : Type}, FnT S' ω → FnT S (σ × ω)) (s : σ) (u : Alg S' α) : Prop where
  good : ∀ {ω} {E : FnT S' ω}, E.Good ans' → (val E).Good ans
  serves : ∀ {ω} [Marking (ω → ℝ≥0∞)] {E : FnT S' ω} y, E.Good ans' → ∀ q, t.Asked ans q →
    ∀ (f : BinaryTree → σ × ω → ℝ≥0∞) μ,
      (host (InterfaceCode.q q) μ.1).wp E y (fun o m => o.elim ⊤ fun r => f r.1 (r.2, m)) μ.2 ≤
      val E q (fun a => f (enc a)) μ
  cheap : ∀ {ω} [Marking (ω → ℝ≥0∞)] {E : FnT S' ω}, E.Good ans' → ∀ f μ,
    t.wp (val E) 0 (fun a ν => f a ν.2) (s, μ) ≤ u.wp E 0 f μ

/-! ## The number of steps that remain -/

variable (ans' host v c l τ s) in
/-- What can follow the instruction `c`: a configuration, or `none` if the host gives up. -/
private def Follows (p : Option (BinaryTree × BinaryTree × St × σ)) : Prop :=
  if c.Own then p = some ((next v c l).1, (next v c l).2, τ, s)
  else if c = circ then ∃ o, (host v s).Out ans' o ∧ p = o.map fun r => (r.1, l, τ, r.2)
  else if c = pushC then ∃ (j : ℕ) (y : Sym), v = enc (j, y) ∧ p = some (nil, l, τ.put j [y], s)
  else if c = popC then ∃ j : ℕ, v = enc j ∧ p = some (enc (τ.top j), l, τ.pop j, s)
  else c = stampC ∧ p = some (nil, l, τ.set 0 (cut (τ 0)).2, s)

variable (ans' host) in
/-- The greatest number of steps among the next `n`; `⊤` if the host may give up. -/
private noncomputable def remaining : ℕ → BinaryTree → BinaryTree → St → σ → ℝ≥0∞
  | n + 1, v, c ⫶ l, τ, s => ⨆ (p) (_ : Follows ans' host c v l τ s p),
      p.elim ⊤ fun p => 1 + remaining n p.1 p.2.1 p.2.2.1 p.2.2.2
  | _, _, _, _, _ => 0

private theorem remaining_mono {n} : remaining ans' host n v l τ s ≤ remaining ans' host (n + 1) v l τ s := by
  induction n generalizing v l τ s with
  | zero => simp [remaining]
  | succ n ih => cases l; exacts [le_rfl, iSup₂_mono fun | none, _ => le_rfl | some _, _ => add_le_add_right ih _]

private theorem set_cut (l : List Bool) :
    (τ.put 0 (l.map some ++ [none])).set 0 (cut (τ.put 0 (l.map some ++ [none]) 0)).2 = τ := by
  rw [St.put_self, cut_bits]
  exact funext fun j => by by_cases e : j = 0 <;> simp [e]

variable (ans' host v l τ s) in
/-- The stacks do not grow beyond `B`, nor the memory, by `m` in a step, beyond `z`. -/
private def Tight [Enc σ] (B m z : ℕ) : Prop := ∀ n, (∀ j, (τ j).length + remaining ans' host n v l τ s ≤ B) ∧
  leafCount s + remaining ans' host n v l τ s * m ≤ z

private theorem Tight.next [Enc σ] {B m z v' l' τ' s'} (h : Tight ans' host v (c ⫶ l) τ s B m z)
    (e : Follows ans' host c v l τ s (some (v', l', τ', s'))) (high : ∀ j, (τ' j).length ≤ (τ j).length + 1)
    (grow : leafCount s' ≤ leafCount s + m := by exact le_self_add) : Tight ans' host v' l' τ' s' B m z := fun n =>
  have less : 1 + remaining ans' host n v' l' τ' s' ≤ remaining ans' host (n + 1) v (c ⫶ l) τ s :=
    le_iSup₂_of_le _ e le_rfl
  ⟨fun j => le_trans (by grw [high j, ← less, Nat.cast_succ, add_assoc]) ((h (n + 1)).1 j),
    le_trans (by grw [grow, ← less, Nat.cast_add, one_add_mul, add_assoc]) (h (n + 1)).2⟩

private theorem Tight.low [Enc σ] {B m z} (h : Tight ans' host v l τ s B m z) (j) : (τ j).length ≤ B :=
  Nat.cast_le.1 (le_self_add.trans ((h 0).1 j))

private theorem Tight.small [Enc σ] {B m z} (h : Tight ans' host v l τ s B m z) : leafCount s ≤ z :=
  Nat.cast_le.1 (le_self_add.trans (h 0).2)

private theorem Tight.served [Enc σ] {B m z} (h : Tight ans' host v (circ ⫶ l) τ s B m z) : ¬(host v s).Out ans' none :=
  fun o => ENNReal.natCast_ne_top B (top_le_iff.1 (le_trans (le_add_left (le_iSup₂_of_le none ⟨none, o, rfl⟩ le_rfl))
    ((h 1).1 0)))

/-! ## The interpreter -/

/-- The state is `(κ ⫶ x) ⫶ s ⫶ L` for the memory `s` of the host `d` and a list `L` of stacks, on which `f`, `g` and
`h` push, pop, and take a record. -/
private abbrev Piles (d f g h : BinaryTree) : BinaryTree → ℕ → Prop :=
  Interprets special
    (fun x v c => if c.foreign = nil then c ⫶ v else if c.pastCall = nil then d ⫶ x.hd.hd ⫶ x.hd.tl ⫶ v ⫶ x.tl.hd else
      (if c.pastPush = nil then f else if c.pastPop = nil then g else comp h (.pair (comp fst noteC) snd)) ⫶
        x.tl.tl ⫶ v)
    (fun x _ c l r => if c.foreign = nil then x ⫶ r ⫶ l else if c.pastCall = nil then
      (x.hd ⫶ r.tl.tl ⫶ x.tl.tl) ⫶ r.tl.hd ⫶ l else (x.hd ⫶ x.tl.hd ⫶ r.tl) ⫶ r.hd ⫶ l) fun _ v => v

variable [InterfaceCode S] [SigBig S] {st : α → St} {K Z N : ℕ} {A : ℕ∞} {u : Alg S' α}
  {val : ∀ {ω : Type}, FnT S' ω → FnT S (σ × ω)} (H : SimB ans c x (fun _ => []) w A st t K Z)
  (short : t.Asks ans SigBig.Small) (lodged : Lodged ans ans' t host val s u) (events : t.events (.on ans) ≤ N)
include H short lodged events

/-- The events pay for the run, in a world whose calls cost `a` and are worth what `val` says. -/
private theorem le_lodged {ω} [mk : Marking (ω → ℝ≥0∞)] {E : FnT S' ω} (hE : E.Good ans') (W : Tape.World (σ × ω))
    (marks : W.marking = mk.beside σ) (hw : w ≤ W.width) (hA : A ≤ W.height) {a n k μ g}
    (answers : ∀ q n l τ p, t.Asked ans q → W.Room (InterfaceCode.q q) (circ ⫶ l) 0 →
      W.T n (InterfaceCode.q q) (circ ⫶ l) τ p ≤ a + val E q (fun b => W.T n (enc b) l τ) p)
    (room : W.Room (circ ⫶ x) (c ⫶ k) (16 * Z))
    (halt : ∀ b, t.Out ans b → ∀ p, W.T n (enc b) k (st b) p ≤ a + g b p.2) :
    W.T n (circ ⫶ x) (c ⫶ k) (fun _ => []) (s, μ) ≤ K * W.τ + (a + ((K * W.τ + a) * N + u.wp E 0 g μ)) := by
  have valued := lodged.good hE
  refine (H _ W circ (fun q f p => ⨅ _ : t.Asked ans q, (val E).price a q f p) 0
    (.of_ok fun q _ => (valued.price _).le q) hw hA
    (fun q n l τ p fits _ => ?_) n k (s, μ) room).trans (add_le_add_right ?_ _)
  · refine le_iInf fun o => ?_
    simpa only [(short q o).1, (short q o).2, St.put_nil] using! answers q n l τ p o fits
  rw [marks]
  let _ := mk.beside σ
  have paid : t.wp ((val E).price _) _ _ _ ≤ _ :=
    wp_price_le_add valued events (K * W.τ + a) (fun b p => g b p.2) (s, μ)
  rw [Fn.price_zero] at paid
  exact (wp_le_apply (valued.price _) le_self_add (fun q o _ _ => (add_le_add_right (iInf_le _ o) _).trans_eq
    (add_assoc ..).symm) halt _).trans (add_le_add_right (paid.trans (add_le_add_right (lodged.cheap hE g μ) _)) _)

private theorem remaining_le (n) :
    remaining ans' host n (circ ⫶ x) (c ⫶ stopC ⫶ x) (fun _ => []) s ≤ (K + 1 + (K + 1) * N : ℕ) := by
  let W : Tape.World (σ × Unit) :=
    { T n v l τ p := remaining ans' host n v l τ p.1, τ := 1, width := w, marking := Marking.unseen.beside σ
      zero _ _ _ _ := by simp [remaining]
      mono _ _ _ _ _ := remaining_mono
      step _ _ _ _ _ _ hc _ _ := iSup₂_le fun _ m => by rw [(ite_eq_left hc).mp m]; exact le_rfl
      note _ _ _ _ _ _ _ := iSup₂_le fun _ m => by
        rw [show _ = _ from m]
        exact add_le_add_left (by norm_cast; simp [noteCost]) _
      push _ _ _ _ _ _ _ _ _ := iSup₂_le (by rintro _ ⟨_, _, e, rfl⟩; cases Enc.Injective.inj e; exact le_rfl)
      pop _ _ _ _ _ _ _ := iSup₂_le (by rintro _ ⟨_, e, rfl⟩; cases Enc.Injective.inj e; exact le_rfl)
      stamp _ _ _ _ _ _ _ := iSup₂_le (by
        rintro _ ⟨-, rfl⟩
        rw [set_cut]
        exact add_le_add_left (by norm_cast; omega) _) }
  have good := (good_on ans' 0).toT
  refine (le_lodged H short lodged events (mk := .unseen) good W rfl le_rfl le_top (a := 1) (g := 0) (μ := ()) ?_
    ⟨le_top, le_top, nofun⟩ fun _ _ _ => ?_).trans_eq ?_
  · rintro q (_ | n) l τ p o -
    · exact (W.zero ..).trans_le zero_le
    refine iSup₂_le ?_
    rintro _ ⟨r, out, rfl⟩
    refine le_trans ?_ (add_le_add_right ((out.le_wp_on.trans_eq (wp_toT _ _).symm).trans
      (lodged.serves 0 good q o (fun v p => W.T (n + 1) v l τ p) p)) _)
    cases r
    exacts [le_add_self, add_le_add_right remaining_mono _]
  · cases n
    exacts [zero_le, iSup₂_le fun _ m => absurd m.1 (by decide)]
  · rw [show u.wp ((Laws.on ans').fn 0).toT 0 0 () = 0 from (wp_toT _ 0).trans wp_zero]
    simp [W, add_assoc]

private theorem Piles.simZ [InterfaceCode S'] [Enc σ] {d f g h J} {e m P R L Y z : ℕ} (M : Piles d f g h J e)
    (small : t.Sure ans (leafCount · ≤ z)) {B} (hB : B = K + 1 + (K + 1) * N)
    (grow : ∀ v s, (host v s).Sure ans' fun o => ∀ r ∈ o, leafCount r.2 ≤ leafCount s + m)
    (served : ∀ v s', leafCount s' ≤ leafCount s + B * m → ¬(host v s').Out ans' none →
      SimZ ans' d (x ⫶ v ⫶ enc s') (host v s') L Y ∧ (host v s').Sure ans' (leafCount · ≤ Y))
    (size : ∀ τ : St, (∀ j, (τ j).length ≤ B) → leafCount (pile w τ) ≤ R)
    (hf : ∀ p : Pile × ℕ × Sym, leafCount p.1 ≤ R → p.2.1 < w → Eval f (enc p) (enc (Pile.push p)) P)
    (hg : ∀ p : Pile × ℕ, leafCount p.1 ≤ R → p.2 < w → Eval g (enc p) (enc (Pile.pop p)) P)
    (hh : ∀ p : Pile × Unit, leafCount p.1 ≤ R → Eval h (enc p) (enc (Pile.record p)) P) :
    SimZ ans' (entering J c) (x ⫶ enc s ⫶ enc (pile w fun _ => [])) u ((K + 1) * (N + 1) * (2 * e + P + L + 300) + 40)
      (2 * Z + 2 * Y + R + P + (leafCount s + B * m) + 4 * B + c.size + J.size + z + 2 * e + 80) := by
  refine SimY.intro fun ω W κ E ρ hE hH hκ n k μ r => ?_
  let cap := c.size + 16 * Z + z + 40
  let D : Inside σ W J c κ x (enc s ⫶ enc (pile w fun _ => [])) k e cap (leafCount s + B * m + R + 1)
      (17 * Y + ρ + 15 * P + R + 64 * B + 400) :=
    { rep p v l τ y τ' := Tight ans' host v l τ p B m (leafCount s + B * m) ∧ y = enc p ⫶ enc (pile w τ) ∧ τ' = .nil
      base := r.mono (by omega)
      small h := h.2.1 ▸ ((New.size ..).mono h.1.small).cons ((New.size ..).mono (size _ h.1.low))
      step hc := .imp_left fun tight => tight.next ((ite_eq_left hc).mpr rfl) fun _ => le_self_add }
  let τ := (2 * e + P + L + 300 : ℕ) * W.τ
  have more {j : ℕ} (le : j ≤ 2 * e + P + L + 300) : j * W.τ ≤ τ := mul_le_mul_left (Nat.cast_le.2 le) _
  have cost {j : ℕ} (le : j ≤ P + L) y : e * W.τ + (j * W.τ + (e * W.τ + y)) ≤ τ + y := by
    rw [← add_assoc, ← add_assoc, ← add_mul, ← add_mul, ← Nat.cast_add, ← Nat.cast_add]
    exact add_le_add_left (more (by omega)) _
  have new {a : BinaryTree} {σ : St} (low : ∀ j, (σ j).length ≤ B) (h : New x a cap) :
      New x (a ⫶ enc (pile w σ)) (cap + (17 * Y + ρ + 15 * P + R + 64 * B + 400)) :=
    (h.cons ((New.size ..).mono (size σ low))).mono (by omega)
  let _ := W.marking
  let V : Tape.World (σ × ω) :=
    { D.world M special_eq_nil τ (more (by omega)) with
      width := w, marking := W.marking.beside _
      note _ _ _ _ _ fits cheap := (Inside.note (B := D) M {}
        (fun _ _ => And.imp_left fun tight => tight.next rfl fun _ => le_self_add)
        (le_self_add.trans fits) (Nat.cast_le.1 cheap)).trans
          (add_le_add_left (mul_le_mul_right (more (by omega)) _) _)
      push n j y l σ ν lt _ fits := by
        refine (Inside.hand_succ M (by decide) (by decide) fits ?_).trans (cost le_self_add _)
        rintro _ _ R ⟨tight, rfl, rfl⟩ ⟨near, -, -, after⟩
        have next := tight.next ⟨j, y, rfl, rfl⟩ fun i => by rw [St.put_apply]; split <;> simp
        exact (W.steps (pile_push lt y σ ▸ hf (pile w σ, j, y) (size σ tight.low) lt R :) near (by omega) ..).trans
          (add_le_add_right (after ⟨next, rfl, rfl⟩ rfl (new next.low)) _)
      pop n j l σ ν lt fits := by
        refine (Inside.hand_succ M (by decide) (by decide) fits ?_).trans (cost le_self_add _)
        rintro _ _ R ⟨tight, rfl, rfl⟩ ⟨near, -, -, after⟩
        have next := tight.next ⟨j, rfl, rfl⟩ fun i => by rw [St.pop_apply]; split <;> simp; omega
        exact (W.steps (pile_pop lt σ ▸ hg (pile w σ, j) (size σ tight.low) lt R :) near (by omega) ..).trans
          (add_le_add_right (after ⟨next, rfl, rfl⟩ rfl (new next.low)) _)
      stamp n v l σ ν wide fits := by
        have cost y : e * W.τ + ((P + 4 + noteCost v + 3 + e : ℕ) * W.τ + y) ≤
            (1 + v.prefixCode.length : ℕ) * τ + y := by
          rw [← add_assoc, ← add_mul, ← mul_assoc]
          exact add_le_add_left (mul_le_mul_left (by norm_cast; unfold noteCost; nlinarith) _) _
        refine (Inside.hand M (by decide) (by decide) fits ?_).trans (cost _)
        rintro _ _ R ⟨tight, rfl, rfl⟩ ⟨near, -, -, after⟩
        have next := set_cut (τ := σ) _ ▸ tight.next ⟨rfl, rfl⟩ fun i => by
          rw [set_cut, St.put_apply]; split <;> simp; omega
        have cheap : noteCost v ≤ 64 * B + 200 := by
          have := tight.low 0
          simp [noteCost] at this ⊢
          omega
        let rest := (ofUnary 5 ⫶ snd ⫶ enc v.prefixCode ⫶ enc (pile w σ)) ⫶ R
        have before : Steps (P + 4) _ _ (enc v.prefixCode) (noteC ⫶ rest) :=
          (((pile_cut wide _ σ ▸ hh (pile w _, ()) (size _ tight.low)).andThen (.pair (comp fst noteC) snd) R).trans
            (.tag (Eval.fst.andThen noteC rest))).mono (by omega)
        have there := near.steps before (n := noteCost v + 46) (by omega)
        have back : Steps 3 nil rest (nil ⫶ enc (pile w σ)) R := .tag (.tag (.tag .refl))
        refine (W.steps before near (by omega) ..).trans ?_
        grw [W.note n v rest .nil ν.2 (mod_cast (there.mono le_self_add).1)
          (there.mono le_self_add).2.1, W.marking.le v _ (fun μ => D.T n nil l σ (ν.1, μ)) ((3 + e : ℕ) * W.τ)
            (fun μ => (W.steps back (there.new (New.mem (nil_mem_subs _)).ret (n := 42) (by omega)) le_rfl ..).trans
              ((add_le_add_right (after ⟨next, rfl, rfl⟩ rfl (new next.low)) _).trans_eq
                (by rw [Nat.cast_add, add_mul, ← add_assoc]; rfl))) ν.2]
        exact le_of_eq (by push_cast; simp only [Payoff.add_apply, add_mul, add_assoc]; rfl) }
  have run := le_lodged H short lodged events (hE.price (L * W.τ)) V rfl le_rfl le_top (a := τ) (n := n) (μ := μ)
    (g := fun a => W.T n (enc a) k .nil) (fun q n l σ p o fits => ?_)
    (Inside.room_start (cap := cap) (by omega))
    fun a o p => (Inside.stop M (Nat.add_le_add (le_add_left (small a o)) (by omega))
      (by rintro _ _ ⟨-, rfl, rfl⟩; exact le_rfl)).trans (add_le_add_left (more (by omega)) _)
  · have few n := hB ▸ remaining_le H short lodged events n
    refine (Inside.start (B := D) (μ := (s, μ)) ⟨fun n => ⟨fun _ => by simpa using few n, by push_cast; grw [few n]⟩,
      rfl, rfl⟩).trans ((add_le_add_right run _).trans ?_)
    simp only [← add_assoc]
    refine add_le_add (le_of_eq ?_) (wp_mono_fn_apply (hE.price _) zero_le (fun _ _ _ _ => add_le_add_left ?_ _) μ)
    · simp only [V, τ]; push_cast; ring
    · exact mul_le_mul_left (Nat.cast_le.2 (le_add_right
        (le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))))) _
  · refine (Inside.hand M (by decide) (by decide) fits.fits ?_).trans (cost le_add_self _)
    rintro _ _ R ⟨tight, rfl, rfl⟩ ⟨near, -, -, after⟩
    obtain ⟨sim, brief⟩ := served _ _ tight.small tight.served
    refine (SimY.run sim hE hH hκ n R .nil p.2 (near.mono (by omega))).trans (add_le_add_right ((wp_le_add_apply
      (hE.price _) ?_ _).trans (add_le_add_right (lodged.serves _ (hE.price _) q o (fun v => D.T n v l σ) p) _)) _)
    rintro (_ | r) out ν
    · exact le_top.trans le_add_self
    · exact after ⟨tight.next ⟨_, out, rfl⟩ (fun _ => le_self_add) (grow _ _ _ out r rfl), rfl, rfl⟩ rfl
        fun _ => ((New.size ..).mono (brief _ out)).mono (by omega)

end

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] [∀ i, InterfaceCode (S' i)]
  {β σ : Γ.ι → Type} [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {ans : ∀ i, AllowedAnswers (S i)}
  {ans' : ∀ i, AllowedAnswers (S' i)} {t : ∀ i, Alg (S i) (β i)} {u : ∀ i, Alg (S' i) (β i)} {E m : Γ.ι → ℕ}
  {M : Γ.ι → ℕ∞} {s : ∀ i, σ i} {host : ∀ i, BinaryTree → σ i → Alg (S' i) (Option (BinaryTree × σ i))}
  {val : ∀ i {ω : Type}, FnT (S' i) ω → FnT (S i) (σ i × ω)}

/-- The time of an operation on a list of stacks of at most `R` bits and an argument of at most `z` bits. -/
private theorem exists_operation {γ δ : Type} [Enc γ] [Enc δ] {f : Pile × γ → δ} (h : Poly (.of _) f) :
    ∃ᵈ c, ∀ {R z : Γ.ι → ℕ}, PBd Γ R → PBd Γ z → Γ.Bdd fun i P =>
      ∀ p, leafCount p.1 ≤ R i → leafCount p.2 ≤ z i → Eval c (enc p) (enc (f p)) P :=
  have ⟨c, _, ht, e⟩ := h.1
  have ⟨_, ht, mono, le⟩ := ht.exists_mono
  ⟨c, fun hR hz => ⟨_, ht.via _ (hR.add hz), fun _ p h h' => (e p).mono ((le p).trans (mono (Nat.add_le_add h h')))⟩⟩

/-- A long computation that is short in every execution; its calls are answered from a memory. -/
theorem Big.lodged (h : Big Γ (fun _ => []) M ans t) (short : ∀ i, (t i).Asks (ans i) SigBig.Small) (hE : PBd Γ E)
    (events : ∀ i, (t i).events (.on (ans i)) ≤ E i)
    (lodged : ∀ i, Lodged (ans i) (ans' i) (t i) (host i) (val i) (s i) (u i)) (hs : Poly Γ s) (hm : PBd Γ m)
    (grow : ∀ i v s, (host i v s).Sure (ans' i) fun o => ∀ r ∈ o, leafCount r.2 ≤ leafCount s + m i)
    (served : ∀ z, PBd Γ z → Feas (Γ.raw (fun i => BinaryTree × σ i) fun i p => leafCount p.2 ≤ z i ∧
      ¬(host i p.1 p.2).Out (ans' i) none) (fun p => ans' p.1) fun p => host p.1 p.2.1.1 p.2.1.2)
    (outputs : ∀ i, (u i).Sure (ans' i) ((t i).Out (ans i)))
    (asks : Γ.Bdd fun i K => (u i).Asks (ans' i) fun q => (InterfaceCode.q q).size ≤ K)
    {n : Γ.ι → ℕ} (rounds : ∀ i, (u i).events (.on (ans' i)) ≤ n i) : Feas Γ ans' u := by
  obtain ⟨_, hP, pays⟩ := h.pays
  have small : Small Γ β fun i => (t i).Out (ans i) :=
    .of_le (hP.mul (hE.add (.const 1))) fun i _ => (pays i).size_le (events i)
  obtain ⟨w, A, -, run⟩ := (h.toShort small).use .refl (F := fun _ => ⟨[], 1, 2, fun _ => [], 0⟩)
    (.frame_mk .nil (.const 1) (.const 2)) fun _ => ⟨.nil, by simp, by simp, fun _ => le_rfl⟩
  obtain ⟨c, K, Z, hK, hZ, sim⟩ := (run.congr (fun _ => rfl) (fun _ => Frame.over_nil) fun _ _ _ => rfl).sim
  have hB := (hK.add (.const 1)).add ((hK.add (.const 1)).mul hE)
  have memory := hs.leafCount.add (hB.mul hm)
  obtain ⟨d, _, _, hL, hY, serves⟩ := (served _ memory).simZ
  obtain ⟨_, hA, brief⟩ := (served _ memory).small
  obtain ⟨L, hL, steps⟩ := hL.of_pull
  obtain ⟨Y, hY, cells⟩ := (hY.add hA).of_pull
  have symbol : Small Γ (fun _ => Sym) fun _ _ => True :=
    .of_le (.const 4) (by rintro _ (_ | _ | _) - <;> simp [leafCount])
  obtain ⟨R, hR, piles⟩ := (symbol.list hB).list (.const (2 + w))
  obtain ⟨f, hf⟩ := exists_operation (Γ := Γ) (f := Pile.push) (by poly [Pile.push])
  obtain ⟨g, hg⟩ := exists_operation (Γ := Γ) (f := Pile.pop) (by poly [Pile.pop])
  obtain ⟨r, hr⟩ := exists_operation (Γ := Γ) (f := Pile.record) (by poly [Pile.record, cut])
  obtain ⟨J, e, he, I⟩ : ∃ᵈ J, ∃ e, _ ∧ Piles d f g r J e := exists_interprets
  obtain ⟨_, _, hb, load⟩ := Computes.inp.cons (hs.1.cons (.const (enc (pile (2 + w) fun _ => []))))
  obtain ⟨P₁, h₁, pushes⟩ := hf hR (.const (2 * leafCount (2 + w) + 4))
  obtain ⟨P₂, h₂, pops⟩ := hg hR (.const (2 * leafCount (2 + w)))
  obtain ⟨P₃, h₃, records⟩ := hr hR (.const 1)
  obtain ⟨z, hz, outs⟩ := id small
  obtain ⟨a, ha, asks⟩ := asks
  have hP := (h₁.add h₂).add h₃
  have twice := (PBd.const 2).mul (he Γ)
  have time := (((hK.add (.const 1)).mul (hE.add (.const 1))).mul (((twice.add hP).add hL).add (.const 300))).add
    (.const 40)
  have space := ((((((((((PBd.const 2).mul hZ).add ((PBd.const 2).mul hY)).add hR).add hP).add memory).add
    ((PBd.const 4).mul hB)).add (.const c.size)).add (.const J.size)).add hz).add twice |>.add (.const 80)
  refine .of_events ((hb.add (.const 7)).add time) time ((hb.add (.const 7)).add space) (fun i => Tape.SimA.via (load i)
    (I.simZ (sim i) (short i) (lodged i) (events i) (outs i) rfl (grow i) (fun v s' few go => ?_)
    (fun τ low => piles i _ ⟨by simp [pile], ?_⟩)
    (fun p h lt => (pushes i p h ?_).mono (by omega))
    (fun p h lt => (pops i p h (leafCount_nat_mono lt.le)).mono (by omega))
    fun p h => (records i p h le_rfl).mono (by omega))) (small.mono outputs) ha asks rounds
  · exact ⟨(serves ⟨i, (v, s'), few, go⟩).mono (steps _) (le_self_add.trans (cells _)),
      fun o out => (brief ⟨i, (v, s'), few, go⟩ o out).trans (le_add_self.trans (cells _))⟩
  · exact List.forall_mem_map.2 fun j _ => ⟨low j, fun _ _ => trivial⟩
  · exact Nat.add_le_add (leafCount_nat_mono lt.le) (by rcases p with ⟨_, _, _ | _ | _⟩ <;> simp)

/-! ## Calls that are passed on -/

private theorem code_of_ne_none {β : Type} {e : β → BinaryTree} {v : BinaryTree} {Q : β → Bool}
    (h : (partialInv e v).filter Q ≠ none) :
    ∃ b, (partialInv e v).filter Q = some b ∧ v = e b ∧ Q b := by
  obtain ⟨b, found⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨inv, hb⟩ := Option.filter_eq_some_iff.1 found
  refine ⟨b, found, ?_, hb⟩
  unfold partialInv at inv
  split at inv
  exacts [Eq.symm (Option.some.inj inv ▸ Classical.choose_spec ‹_›), nomatch inv]

section
variable {S : Interface} [InterfaceCode S] {α : Type} {ans : AllowedAnswers S} {t : Alg S α}

open Classical in
variable (ans t) in
/-- The calls that `t` makes are passed on. -/
private noncomputable def passOn (v : BinaryTree) (_ : Unit) : Alg S (Option (BinaryTree × Unit)) :=
  ((partialInv InterfaceCode.q v).filter (t.Asked ans)).elim (.pure none) fun q =>
    (ask q).bind fun a => .pure (some (enc a, ()))

private theorem lodged_passOn [InterfaceCode.Inj S] :
    Lodged ans ans t (passOn ans t) (fun E q f μ => E q (fun a m => f a ((), m)) μ.2) () t where
  good hE := .of_apply fun q _ _ c le μ => hE.le_apply q _ _ c (fun a ha m => le a ha _) μ.2
  serves y _ q o f μ := by simp [passOn, partialInv_left InterfaceCode.Inj.inj, Option.filter_some, o]
  cheap hE f μ := by
    conv_lhs => rw [← t.subst_ask]
    refine wp_subst_marked (R := fun ν' ν => ν'.2 = ν) ?_ hE le_rfl ?_ ?_ rfl
    · rintro v x' x le ⟨_, ν⟩ _ rfl
      exact Marking.mono_apply v (fun ξ => le ((), ξ) ξ rfl) ν
    · rintro q - f' f le ⟨_, ν⟩ _ rfl
      exact hE.mono_apply q (fun a ha ξ => le a ha ((), ξ) ξ rfl) ν
    · rintro a - _ _ rfl
      exact le_rfl

end

omit [∀ i, SigBig (S i)] [∀ i, Enc (β i)] in
private theorem feas_passOn {P : Γ.ι → BinaryTree × Unit → Prop}
    (asks : Γ.Bdd fun i K => (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ K)
    (answers : Small (Γ.query S fun i => (t i).Asked (ans i)) (fun p => (S p.1).Answer p.2.1) fun p => ans p.1 p.2.1) :
    Feas (Γ.raw (fun _ => BinaryTree × Unit) fun i p => P i p ∧ ¬(passOn (ans i) (t i) p.1 p.2).Out (ans i) none)
      (fun p => ans p.1) fun p => passOn (ans p.1) (t p.1) p.2.1.1 p.2.1.2 := by
  classical
  let Δ := Γ.raw (fun _ => BinaryTree × Unit) fun i p => P i p ∧ ¬(passOn (ans i) (t i) p.1 p.2).Out (ans i) none
  obtain ⟨m, hm, asks⟩ := asks
  choose q found code asked using fun p : Δ.ι => code_of_ne_none (e := InterfaceCode.q) (v := p.2.1.1)
    (Q := ((t p.1).Asked (ans p.1) ·)) fun e => p.2.2.2 (by rw [passOn, e]; rfl)
  have query : Poly Δ q :=
    ⟨Computes.inp.tl.hd.congr code, (hm.le Ctx.Le.refl.raw).of_le fun p => asks _ _ (of_decide_eq_true (asked p))⟩
  refine ((Feas.ask query (answers.le (Ctx.Le.refl.raw.cut query fun p => of_decide_eq_true (asked p)))).bind
    (k := fun _ a => .pure (some (enc a, ()))) (.pure (.some (.mk (.enc .var) .unit)))).congr fun p => ?_
  rw [passOn, found p]
  rfl

omit [∀ i, SigBig (S i)] [∀ i, Enc (β i)] in
private theorem grow_passOn (i v s) :
    (passOn (ans i) (t i) v s).Sure (ans i) fun o => ∀ r ∈ o, leafCount r.2 ≤ leafCount s + 0 := fun _ _ _ _ => le_rfl

/-- A long computation that is short in every execution. -/
theorem Big.toFeas [∀ i, InterfaceCode.Inj (S i)] (h : Big Γ (fun _ => []) M ans t)
    (short : ∀ i, (t i).Asks (ans i) SigBig.Small)
    (answers : Small (Γ.query S fun i => (t i).Asked (ans i)) (fun p => (S p.1).Answer p.2.1) fun p => ans p.1 p.2.1)
    (hE : PBd Γ E) (events : ∀ i, (t i).events (.on (ans i)) ≤ E i) : Feas Γ ans t := by
  obtain ⟨K, hK, asks⟩ := h.asks
  have queries : Γ.Bdd fun i K => (t i).Asks (ans i) fun q => (InterfaceCode.q q).size ≤ K :=
    ⟨K, hK, fun i => (asks i).mono fun _ e => e.1⟩
  exact h.lodged short hE events (fun _ => lodged_passOn) .unit (.const 0) grow_passOn
    (fun _ _ => feas_passOn queries answers) (fun _ _ => id) queries events

end QL
