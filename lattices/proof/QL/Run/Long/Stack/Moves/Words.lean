/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Stack.Errand
import QL.Data.Basic.Prefix

/-! # Moves: elementary work on the stacks with local numbers -/

public section

namespace QL

open QL.BinaryTree Tape

/-- An errand that uses no long variable, without a bound for the memory. -/
abbrev Move (Γ : Ctx) (L L' : Γ.ι → St) (N : Γ.ι → ℕ) {β : Γ.ι → Type} [∀ i, Enc (β i)] (b : ∀ i, β i) : Prop :=
  Errand Γ (fun _ => []) (fun _ => ⊤) L L' N b

namespace Errand

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {L L' : Γ.ι → St} {N : Γ.ι → ℕ} {b : ∀ i, β i}
  {l : Γ.ι → List Bool} {v : Γ.ι → BinaryTree} {r : Γ.ι → List Sym}

/-! ## One symbol -/

theorem push (j : ℕ) {x : Γ.ι → Sym} (hx : Poly Γ x) (lt : j < 9 := by decide) :
    Move Γ L (fun i => (L i).put j [x i]) N fun _ => () := by
  have pushed := Stk.push (Γ := Γ.frame fun _ => []) (S := fun _ => noInterface) (ans := fun _ => ⊤) (space := .bounded)
    (σ := fun p => p.2.1.over (L p.1)) (H := fun p => p.2.1.h + ⊤) (Poly.var.frame_addr (.const j)) hx.weaken
    (fun p => p.2.2.addr_lt lt) fun _ => by simp
  exact of_pure ⟨9, _, .top, pushed.congr (fun _ => rfl) (fun _ => rfl) fun p _ _ => p.2.2.over_put.symm⟩

theorem mark (j : ℕ) (lt : j < 9 := by decide) : Move Γ L (fun i => (L i).put j [none]) N fun _ => () :=
  push j (.const none) lt

theorem pop (j : ℕ) (x : Γ.ι → Sym) (r : Γ.ι → List Sym) (e : ∀ i, L i j = x i :: r i) (lt : j < 9 := by decide) :
    Move Γ L (fun i => (L i).set j (r i)) N x := by
  have split (p : (Γ.frame fun _ => []).ι) :
      p.2.1.over (L p.1) = (p.2.1.over ((L p.1).set j (r p.1))).put (p.2.1.addr j) [x p.1] := by
    rw [← p.2.2.over_put, St.put_set (x := [x p.1]) (e p.1)]
  refine of_pure ⟨9, fun _ => ⊤, .top, (Stk.pop (Γ := Γ.frame _) (Poly.var.frame_addr (.const j))
    fun p => p.2.2.addr_lt lt).congr (fun p => ?_) (fun _ => rfl) fun p _ _ => ?_⟩
  · rw [split, St.top_put]
  · rw [split, St.pop_put, St.put_nil]

/-- A bit is taken off a stack and decides how to go on. -/
theorem test (j : ℕ) (c : Γ.ι → Bool) (r : Γ.ι → List Sym) (e : ∀ i, L i j = some (c i) :: r i)
    (yes : Move (Γ.sub fun i => c i = true) (fun p => (L p.1).set j (r p.1)) (fun p => L' p.1) (fun p => N p.1)
      fun p => b p.1)
    (no : Move (Γ.sub fun i => c i = false) (fun p => (L p.1).set j (r p.1)) (fun p => L' p.1) (fun p => N p.1)
      fun p => b p.1) (lt : j < 9 := by decide) : Move Γ L L' N b := by
  refine (pop j (fun i => some (c i)) r e lt).bind (cases (Poly.var.eq (.const (some true)))
    (yes.le (Ctx.Le.refl.ext.sub.toSub ?_)) (no.le (Ctx.Le.refl.ext.sub.toSub ?_)))
  · rintro ⟨⟨i, _, rfl⟩, h⟩
    exact Option.some.inj h
  · rintro ⟨⟨i, _, rfl⟩, h⟩
    simpa using h

/-! ## Words above a mark -/

/-- The top symbol is popped: the mark, or the first of the bits `l i`. -/
theorem popSplit (j : ℕ) (l : Γ.ι → List Bool) (lt : j < 9)
    (atMark : Move (Γ.sub fun i => l i = []) (fun p => L p.1) (fun p => L' p.1) (fun p => N p.1) fun p => b p.1)
    (atBit : Move (Γ.ext (fun _ => Bool) fun i c => l i = c :: (l i).tail)
      (fun p => (L p.1).put j ((l p.1).tail.map some ++ [none])) (fun p => L' p.1) (fun p => N p.1) fun p => b p.1) :
    Move Γ (fun i => (L i).put j ((l i).map some ++ [none])) L' N b := by
  have top i : (L i).put j ((l i).map some ++ [none]) j =
      (l i).head? :: ((l i).map some ++ [none] ++ L i j).tail := by cases l i <;> simp
  have hd_head (u : List Bool) : u ≠ [] ∧ (enc u.head?).hd ≠ nil ∨ u = [] ∧ (enc u.head?).hd = nil := by
    cases u <;> simp
  have tl_head {u : List Bool} (ne : u ≠ []) : (enc u.head?).tl = enc (u.headD false) := by
    cases u <;> simp_all
  let Δ := Γ.ext (fun _ => Sym) fun i x => x = (l i).head?
  have bit : Poly (Δ.sub fun p => l p.1 ≠ []) fun p => (l p.1.1).headD false :=
    (PolyT.tl (Poly.weakenSub .var)).congr fun ⟨⟨i, _, rfl⟩, ne⟩ => tl_head ne
  refine (pop j _ _ top lt).bind (cond (Γ := Δ) (R := fun p => l p.1 ≠ []) (R' := fun p => l p.1 = [])
    Poly.var.1.hd ?_ (starts (atBit.le (Ctx.Le.refl.ext.sub.cut bit ?_)) ?_)
    (starts (atMark.le (Ctx.Le.refl.ext.sub.toSub fun p => p.2)) ?_))
  · rintro ⟨i, _, rfl⟩
    exact hd_head (l i)
  · rintro ⟨⟨i, _⟩, ne⟩
    cases e : l i <;> simp_all
  all_goals
    rintro ⟨⟨i, _⟩, h⟩
    ext k : 1
    dsimp only at *
    cases e : l i <;> by_cases kj : k = j <;> simp_all

/-- The bits `l` above the mark are popped one by one; after `u` the state is `x i u` and the stacks hold `ρ i u`. -/
theorem drain (j : ℕ) {x : ∀ i, List Bool → α i} {ρ : Γ.ι → List Bool → St} (lt : j < 9)
    (hN : Fit Γ (fun i => N i) fun i => (l i).length) (hx : Poly Γ fun i => x i [])
    (small : Small Γ α fun i y => ∃ u, u <+: l i ∧ y = x i u)
    (act : Move (Γ.ext (fun i => Hid (List Bool × List Sym) × α i × Bool)
        fun i y => y.1.val.1 ++ [y.2.2] <+: l i ∧ y.2.1 = x i y.1.val.1)
      (fun p => (ρ p.1 p.2.1.1.val.1).put j p.2.1.1.val.2)
      (fun p => (ρ p.1 (p.2.1.1.val.1 ++ [p.2.1.2.2])).put j p.2.1.1.val.2) (fun _ => 0)
      fun p => x p.1 (p.2.1.1.val.1 ++ [p.2.1.2.2])) :
    Move Γ (fun i => (ρ i []).put j ((l i).map some ++ [none])) (fun i => ρ i (l i)) N fun i => x i (l i) := by
  let I i (y : Hid (List Bool × List Bool) × α i) := l i = y.1.val.1 ++ y.1.val.2 ∧ y.2 = x i y.1.val.1
  have state : Poly (Γ.ext _ I) fun p => p.2.1.2 := .snd .var
  let Δ := (Γ.ext _ I).ext (fun _ => Bool) fun p c => p.2.1.1.val.2 = c :: p.2.1.1.val.2.tail
  let done (p : Δ.ι) : List Bool := p.1.2.1.1.val.1
  let below (p : Δ.ι) : List Sym := p.1.2.1.1.val.2.tail.map some ++ [none]
  have acts : Move Δ (fun p => (ρ p.1.1 (done p)).put j (below p))
      (fun p => (ρ p.1.1 (done p ++ [p.2.1])).put j (below p)) (fun _ => 0) fun p => x p.1.1 (done p ++ [p.2.1]) := by
    have given := (Poly.hid (a := fun p : Δ.ι => ⟨(done p, below p)⟩)).mk (state.weaken.mk .var)
    refine act.le (Ctx.Le.refl.ext.ext.cut given ?_)
    rintro ⟨⟨i, ⟨⟨u, _ | ⟨c, r⟩⟩, y⟩, h, h'⟩, _, ⟨⟩⟩
    exact ⟨⟨r, by simp [done, h]⟩, h'⟩
  have short : Small Γ _ I :=
    ((Small.hid (P := fun _ _ => True)).prod small).mono fun _ _ h => ⟨trivial, _, ⟨_, h.1.symm⟩, h.2⟩
  let lay i (u w : List Bool) := (ρ i u).put j (w.map some ++ [none])
  refine fit (loop (x₀ := fun i => (Hid.mk ([], l i), x i [])) I (fun i y => lay i y.1.val.1 y.1.val.2)
    (fun i y => y.1.val.2.casesOn (ρ i y.1.val.1) fun c w => lay i (y.1.val.1 ++ [c]) w)
    (fun i y => y.1.val.2.casesOn (.inr y.2) fun c w => .inl (⟨y.1.val.1 ++ [c], w⟩, x i (y.1.val.1 ++ [c])))
    (fun _ _ => 0) (fun _ y => y.1.val.2.length) (Poly.hid.mk hx) (fun _ => ⟨⟨rfl, rfl⟩, rfl, le_rfl⟩) short
    ?_ ?_ ?_) hN
  · refine popSplit (Γ := Γ.ext _ I) (L := fun p => ρ p.1 p.2.1.1.val.1) j (·.2.1.1.val.2) lt ?_ (acts.bind ?_)
    · refine finish ((PolyT.const (enc true)).cons state.weakenSub) ?_ ?_
      all_goals
        rintro ⟨⟨i, ⟨⟨u, _ | ⟨c, r⟩⟩, y⟩, h⟩, ⟨⟩⟩
        rfl
    · refine finish ((PolyT.const nil).cons ((PolyT.const nil).cons Poly.var)) ?_ ?_
      all_goals
        rintro ⟨⟨⟨i, ⟨⟨u, _ | ⟨c, r⟩⟩, y⟩, h⟩, _, ⟨⟩⟩, _, rfl⟩
        rfl
  · rintro i ⟨⟨u, _ | ⟨c, r⟩⟩, y⟩ _ ⟨h, h'⟩ ⟨⟩
    simpa [I] using h
  · rintro i ⟨⟨u, _ | ⟨c, r⟩⟩, y⟩ _ ⟨h, h'⟩ ⟨⟩
    obtain rfl : u = l i := by simpa using h.symm
    exact ⟨h', rfl, le_rfl⟩

/-- The symbols `x` lie on top of the stack `j`. -/
theorem taken {j : ℕ} {x : Γ.ι → List Sym} (e : ∀ i, L i j = x i ++ r i)
    (h : Move Γ (fun i => ((L i).set j (r i)).put j (x i)) L' N b) : Move Γ L L' N b :=
  h.starts fun i => St.put_set (e i)

/-- A short list of symbols is pushed, its head first. -/
theorem pushAll (j : ℕ) {x : Γ.ι → List Sym} (hx : Poly Γ x) (lt : j < 9 := by decide) :
    Move Γ L (fun i => (L i).put j (x i).reverse) N fun _ => () := by
  let I i (y : Hid (List Sym) × List Sym) := x i = y.1.val ++ y.2
  have rest : Poly (Γ.ext _ I) fun p => p.2.1.2 := .snd .var
  refine fit (loop (x₀ := fun i => (⟨[]⟩, x i)) I (fun i y => (L i).put j y.1.val.reverse)
    (fun i y => (L i).put j (y.1.val ++ y.2.take 1).reverse)
    (fun _ y => if y.2 = [] then .inr () else .inl (⟨y.1.val ++ y.2.take 1⟩, y.2.tail)) (fun _ _ => 0)
    (fun _ y => y.2.length) (Poly.hid.mk hx) (fun _ => ⟨rfl, St.put_nil, le_rfl⟩)
    ⟨_, (PBd.const 1).add hx.leafCount, fun i y h => ?_⟩ (cases rest.list_eq_nil ?_ ?_) ?_ ?_)
    (.of_bd (hx.leafCount.of_le fun _ => (length_lt_leafCount _).le))
  · exact Nat.add_le_add_left (leafCount_le_of_sublist (h ▸ List.sublist_append_right ..)) 1
  · exact finish (.const (enc true ⫶ nil)) (fun p => by rw [ite_eq_left p.2]; rfl) fun p => by simp [p.2]
  · refine (push j (rest.weakenSub.list_headD .none) lt).seq (finish ((PolyT.const nil).cons
      ((PolyT.const nil).cons rest.weakenSub.list_tail)) (fun p => by rw [ite_eq_right p.2]; rfl) ?_)
    rintro ⟨⟨i, ⟨⟨u⟩, _ | ⟨c, r⟩⟩, h⟩, ne⟩
    exacts [(ne rfl).elim, by simp]
  · rintro i ⟨⟨u⟩, _ | ⟨c, r⟩⟩ _ h ⟨⟩
    simpa [I] using h
  · rintro i ⟨⟨u⟩, _ | ⟨c, r⟩⟩ _ h ⟨⟩
    exact ⟨rfl, by simp [show x i = u ++ [] from h], le_rfl⟩

/-- A short tree is written. -/
theorem write (j : ℕ) (hv : Poly Γ v) (lt : j < 9 := by decide) :
    Move Γ L (fun i => (L i).put j (laid (v i).prefixCode)) N fun _ => () :=
  (pushAll j (hv.val_prefixCode.list_map (f := fun _ => some) (.some .var)) lt).ends fun _ => by simp [laid]

/-- Everything down to the mark is removed, and the mark. -/
theorem drop (j : ℕ) (l : Γ.ι → List Bool) (e : ∀ i, L i j = (l i).map some ++ [none] ++ r i)
    (hN : Fit Γ (fun i => N i) fun i => (l i).length) (lt : j < 9 := by decide) :
    Move Γ L (fun i => (L i).set j (r i)) N fun _ => () :=
  taken e (drain j (x := fun _ _ => ()) (ρ := fun i _ => (L i).set j (r i)) lt hN .unit .unit (give .unit))

/-- For each bit `c` down to the mark, which is removed, the word `f c` is pushed on the stack `d`. -/
theorem spread (j d : ℕ) (f : Bool → List Bool) (l : Γ.ι → List Bool) (e : ∀ i, L i j = (l i).map some ++ [none] ++ r i)
    (hN : Fit Γ (fun i => N i) fun i => (l i).length) (apart : Distinct [j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j (r i)).put d (laid ((l i).flatMap f))) N fun _ => () := by
  have ne : j ≠ d := by simpa using apart.1
  have word {Δ : Ctx} {c : Δ.ι → Bool} (hc : Poly Δ c) : Poly Δ fun p => (f (c p)).map some :=
    (hc.cond_bool (.const ((f true).map some)) (.const ((f false).map some))).congr fun p => by cases c p <;> rfl
  let ρ i (u : List Bool) := ((L i).set j (r i)).put d (laid (u.flatMap f))
  refine taken e (starts (drain j (x := fun _ _ => ()) (ρ := ρ) (apart.2 j (by simp)) hN .unit .unit ?_)
    fun _ => by simp [ρ])
  refine ends (pushAll d (word Poly.var.snd.snd) (apart.2 d (by simp))) fun p => ?_
  simp [ρ, St.put_comm ne.symm, laid]

/-- Everything down to the mark goes to the stack `d`, in reverse order; the mark is removed. -/
theorem pour (j d : ℕ) (l : Γ.ι → List Bool) (e : ∀ i, L i j = (l i).map some ++ [none] ++ r i)
    (hN : Fit Γ (fun i => N i) fun i => (l i).length) (apart : Distinct [j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j (r i)).put d (laid (l i))) N fun _ => () :=
  (spread j d ([·]) l e hN apart).ends fun _ => by simp

/-- The same above a new mark. -/
theorem turn (j d : ℕ) (l : Γ.ι → List Bool) (e : ∀ i, L i j = (l i).map some ++ [none] ++ r i)
    (hN : Fit Γ (fun i => N i) fun i => (l i).length) (apart : Distinct [j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j (r i)).put d (laid (l i) ++ [none])) N fun _ => () := by
  have ne : j ≠ d := by simpa using apart.1
  refine seq (mark d (apart.2 d (by simp))) <|
    ends (pour j d l (r := r) (fun i => by simp [ne, e]) hN apart) fun i => ?_
  ext k : 1
  by_cases kj : k = j <;> by_cases kd : k = d <;> simp_all

/-- What lies above the mark on the stack `j` is copied to the stack `d`, in reverse order; `s` is a scratch stack. -/
theorem copy (j d s : ℕ) (l : Γ.ι → List Bool) (e : ∀ i, L i j = (l i).map some ++ [none] ++ r i)
    (hN : Fit Γ (fun i => N i) fun i => (l i).length) (apart : Distinct [j, d, s] := by decide) :
    Move Γ L (fun i => (L i).put d (laid (l i))) N fun _ => () := by
  obtain ⟨⟨jd, js⟩, ds⟩ : (j ≠ d ∧ j ≠ s) ∧ d ≠ s := by simpa using apart.1
  obtain ⟨hj, hd, hs⟩ : j < 9 ∧ d < 9 ∧ s < 9 := by simpa using apart.2
  let ρ i (u : List Bool) := (((L i).set j (r i)).put d (laid u)).put s (laid u ++ [none])
  have both : Move Γ (fun i => (ρ i []).put j ((l i).map some ++ [none])) (fun i => ρ i (l i)) N fun _ => () := by
    refine drain j (x := fun _ _ => ()) hj hN .unit .unit <|
      seq (push d Poly.var.snd.snd.some hd) <| ends (push s Poly.var.snd.snd.some hs) fun p => ?_
    ext k : 1
    simp only [ρ, St.put_apply]
    split_ifs <;> simp_all [laid]
  have back : Distinct [s, j] := by simp [Distinct, hs, hj, js.symm]
  have saved i : ρ i (l i) s = (l i).reverse.map some ++ [none] ++ L i s := by simp [ρ, laid, ds.symm, js.symm]
  refine seq (mark s hs) <| seq (both.starts fun i => ?_) <|
    ends (turn s j (fun i => (l i).reverse) saved (by simpa using hN) back) fun i => ?_
  all_goals
    ext k : 1
    by_cases kj : k = j <;> by_cases kd : k = d <;> by_cases ks : k = s <;> simp_all [ρ, laid]

/-- A short word is taken off a stack, with the mark below it. -/
theorem loadBits (j : ℕ) (l : Γ.ι → List Bool) (e : ∀ i, L i j = (l i).map some ++ [none] ++ r i)
    (hl : PBd Γ fun i => (l i).length) (lt : j < 9 := by decide) : Move Γ L (fun i => (L i).set j (r i)) N l := by
  have short : Small Γ (fun _ => List Bool) fun i y => ∃ u, u <+: l i ∧ y = u := by
    refine .of_le ((hl.mul (.const 2)).add (.const 1)) ?_
    rintro i _ ⟨u, hu, rfl⟩
    have := hu.length_le
    exact (leafCount_bits_le _).trans (by omega)
  refine taken e (drain j (x := fun _ u => u) (ρ := fun i _ => (L i).set j (r i)) lt (.of_bd hl) .nil short ?_)
  exact give (.list_append (Poly.var.snd.fst.congr fun p => p.2.2.2) (Poly.var.snd.snd.cons .nil))

/-- A short tree is taken off a stack. -/
theorem load (j : ℕ) (v : Γ.ι → BinaryTree) (e : ∀ i, L i j = seg (v i) ++ r i) (hv : PBd Γ fun i => (v i).size)
    (lt : j < 9 := by decide) : Move Γ L (fun i => (L i).set j (r i)) N v := by
  refine (loadBits j (fun i => (v i).prefixCode.reverse) e (((PBd.const 2).mul hv).of_le fun i => ?_) lt).bind
    (give (Poly.var.list_reverse.val_parse.congr fun p => ?_))
  · simpa using length_prefixCode_le (v i)
  · rw [p.2.2, List.reverse_reverse, ← List.append_nil (prefixCode _), parse_prefixCode_append]

/-- The same for a tree whose first symbol is on top. -/
theorem loadCur (j : ℕ) (v : Γ.ι → BinaryTree) (e : ∀ i, L i j = cur (v i) ++ r i) (hv : PBd Γ fun i => (v i).size)
    (lt : j < 9 := by decide) : Move Γ L (fun i => (L i).set j (r i)) N v := by
  refine (loadBits j (fun i => (v i).prefixCode) e (((PBd.const 2).mul hv).of_le fun i =>
    length_prefixCode_le _) lt).bind
    (give (Poly.var.val_parse.congr fun p => ?_))
  rw [p.2.2, ← List.append_nil (prefixCode _), parse_prefixCode_append]

/-! ## A tree that fills a stack -/

section
variable (j : ℕ) (v : Γ.ι → BinaryTree)

theorem dropCur (e : ∀ i, L i j = cur (v i)) (hN : Fit Γ (fun i => N i) fun i => (v i).size) (lt : j < 9 := by decide) :
    Move Γ L (fun i => (L i).set j []) N fun _ => () :=
  drop j (fun i => (v i).prefixCode) (fun i => by simp [e, cur]) hN.prefixCode lt

theorem dropSeg (e : ∀ i, L i j = seg (v i)) (hN : Fit Γ (fun i => N i) fun i => (v i).size) (lt : j < 9 := by decide) :
    Move Γ L (fun i => (L i).set j []) N fun _ => () :=
  drop j (fun i => (v i).prefixCode.reverse) (fun i => by simp [e, seg, laid]) (by simpa using hN.prefixCode) lt

/-- The tree is written on the stack `d`. -/
theorem pourCur (d : ℕ) (e : ∀ i, L i j = cur (v i)) (hN : Fit Γ (fun i => N i) fun i => (v i).size)
    (apart : Distinct [j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j []).put d (laid (v i).prefixCode)) N fun _ => () :=
  pour j d (fun i => (v i).prefixCode) (fun i => by simp [e, cur]) hN.prefixCode apart

/-- The tree goes to the stack `d`, its first symbol on top. -/
theorem turnSeg (d : ℕ) (e : ∀ i, L i j = seg (v i)) (hN : Fit Γ (fun i => N i) fun i => (v i).size)
    (apart : Distinct [j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j []).put d (cur (v i))) N fun _ => () :=
  (turn j d (fun i => (v i).prefixCode.reverse) (r := fun _ => []) (fun i => by simp [e, seg, laid])
    (by simpa using hN.prefixCode) apart).ends fun _ => by simp [cur, laid]

end

/-! ## The long variables -/

/-- The newest long variable is copied to the stack `2`, its first symbol on top. -/
theorem fetch {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} (hN : Fit Γ (fun i => N i) fun i => (v i).size)
    (hM : Fit Γ M fun i => (v i).size) :
    Errand Γ (fun i => v i :: V i) M (fun _ => tab []) (fun i => tab [[], [], cur (v i)]) N fun _ => () := by
  have twice : Fit Γ M fun i => 2 * (v i).size := (hM.mul (.const 2)).of_le fun _ => by omega
  have copied : Errand Γ (fun _ => []) M (fun i => tab [seg (v i)]) (fun i => tab [seg (v i), [], cur (v i)])
      (fun i => 2 * (v i).size) fun _ => () := by
    refine within ?_ (.tab twice fun i => by simp [length_seg]) twice
    refine seq (mark 2) <| ends (copy 0 2 3 (fun i => (v i).prefixCode.reverse) (r := fun _ => []) (fun i => ?_)
      (.of_nat_le fun i => ?_)) fun i => ?_
    · simp [Tape.tab, seg, laid]
    · have := length_prefixCode_le (v i)
      simp; omega
    · stacks [cur, laid]
  let F (p : (Γ.frame fun i => v i :: V i).ι) : Frame :=
    ⟨[], p.2.1.vars.headD 0, p.2.1.top, p.2.1.st.cut (p.2.1.vars.headD 0) (seg (v p.1)).length, p.2.1.h⟩
  obtain ⟨w, A, hA, run⟩ := InFrame.use (copied.fit (hN.mul (.const 2))) Ctx.Le.refl.ext (F := F)
    (.frame_mk .nil ((Frame.poly_vars Poly.var).list_headD (.const 0)) (Frame.poly_top Poly.var)) fun p => p.2.2.atHead
  refine ⟨w, A, hA, run.congr (fun _ => rfl) (fun p => ?_) fun p _ _ => ?_⟩
  · exact Frame.over_result.trans ((St.put_cut p.2.2.head.2).trans Frame.over_nil.symm)
  · have split (x y : List Sym) : tab [x, [], y] = (tab [x]).put 2 y := by stacks []
    beta_reduce
    rw [split, split, p.2.2.atHead.over_put, p.2.2.over_put, Frame.over_result, Frame.over_result,
      St.put_cut p.2.2.head.2, St.put_nil]
    rfl

end Errand

end QL
