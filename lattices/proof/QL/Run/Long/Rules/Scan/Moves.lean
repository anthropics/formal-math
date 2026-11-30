/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Rules.Scan.Text

/-! # The loop over two lists: the moves between the rounds -/

public section

namespace QL

open QL.BinaryTree Alg Tape

namespace Tape

variable {α β γ σ ρ : Type} [Enc α] [Enc β] [Enc γ] [Enc σ] [Enc ρ]

/-- The word of a list without its last symbol. -/
@[expose] def opened (o : List γ) : List Bool := o.flatMap fun a => true :: (enc a).prefixCode

theorem prefixCode_list (o : List γ) : (enc o).prefixCode = opened o ++ [false] := by
  induction o <;> simp [opened, prefixCode, *]

theorem length_opened (o : List γ) : (opened o).length + 2 = 2 * leafCount o := by
  have := (enc o).length_prefixCode
  rw [prefixCode_list] at this
  simpa using this

/-- The stacks between two rounds: the rests of the lists, their first members, the state, the output so far. The
stacks `0` and `1` serve to take the result of a round apart. -/
@[expose] def passLay (p : ScanSt α β σ γ) : St :=
  tab [[], [], cur (enc p.1.tail), cur (enc p.2.1.tail), seg (enc p.1.head?), seg (enc p.2.1.head?), seg (enc p.2.2.1),
    laid (opened p.2.2.2) ++ [none]]

/-- The stacks after a round. -/
@[expose] def passEnd : Hid (ScanSt α β σ γ) ⊕ Hid (List γ × ρ) → St :=
  Sum.elim (fun p => passLay p.val) fun b => tab [laid (enc b.val).prefixCode]

theorem length_passLay (p : ScanSt α β σ γ) (c) : (passLay p c).length ≤ 2 * leafCount p := by
  obtain ⟨l, l', s, o⟩ := p
  have heads := And.intro (leafCount_head?_le l) (leafCount_head?_le l')
  have tails := And.intro (leafCount_tail_le l) (leafCount_tail_le l')
  have output := length_opened o
  have pos := (enc s).size_pos
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | c <;> simp [passLay, Tape.tab, length_seg, leafCount] at * <;> omega

end Tape

variable {Γ : Ctx} {L : Γ.ι → St} {N : Γ.ι → ℕ} {α β γ σ ρ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  [∀ i, Enc (γ i)] [∀ i, Enc (σ i)] [∀ i, Enc (ρ i)]

namespace Errand

/-- A numbered stack is looked up, by computation. -/
local macro "look" : tactic => `(tactic| dsimp only [passLay, St.set, St.put, Function.update, dreduceDIte,
  Nat.reduceEqDiff, Nat.reduceAdd, St.ndrec_self, Tape.tab, List.getD, List.getElem?_cons_succ,
  List.getElem?_cons_zero, List.getElem?_nil, Option.getD])

/-- The contents of a stack are as stated. -/
local macro "shape" : term => `(fun _ => by
  first | exact rfl | exact ⟨rfl, rfl⟩ | look; simp [cur, seg, laid, prefixCode, prefixCode_list, opened])

/-- The first member of the list on the stack `c` goes to the stack `h`. -/
private theorem adv {l : ∀ i, List (α i)} (c h : ℕ) (e : ∀ i, L i c = cur (enc (l i)) ∧ L i h = [])
    (hN : ∀ i, leafCount (l i).head? ≤ N i) (apart : Distinct [8, c, h] := by decide) :
    Move Γ L (fun i => ((L i).set c (cur (enc (l i).tail))).set h (seg (enc (l i).head?))) N fun _ => () := by
  obtain ⟨-, ne⟩ : (8 ≠ c ∧ 8 ≠ h) ∧ c ≠ h := by simpa using apart.1
  obtain ⟨hc, hh⟩ : c < 9 ∧ h < 9 := by simpa using apart.2
  refine test c (fun i => !(l i).isEmpty) (fun i => (cur (enc (l i))).tail) (fun i => ?_)
    (seq (pushAll h (.const [none, some true, some true, some false, some false]) hh) <|
      ends (tree c h (fun p : Subtype _ => (enc (l p.1)).hd) (fun p : Subtype _ => cur (enc (l p.1)).tl) ?_
        (.of_le .refl ?_) apart) ?_)
    (seq (push c (.const (some false)) hc) <|
      ends (pushAll h (.const [none, some true, some false, some false]) hh) ?_) hc
  · rw [(e i).1]; cases l i <;> rfl
  · rintro ⟨i, hx⟩
    dsimp only at hx ⊢
    cases hl : l i <;> simp [hl] at hx
    simp [ne, cur, prefixCode]
  · rintro ⟨i, hx⟩
    have := hN i
    dsimp only at hx ⊢
    cases hl : l i <;> simp [hl, leafCount] at hx this ⊢
    omega
  all_goals
    rintro ⟨i, hx⟩
    dsimp only at hx ⊢
    ext k : 1
    cases hl : l i <;> simp [hl] at hx
    by_cases kc : k = c <;> by_cases kh : k = h <;> simp_all [cur, seg, prefixCode, laid]

/-- The same after the old first member is dropped, if `b` says so. -/
private theorem mayAdv {l : ∀ i, List (α i)} {b : Γ.ι → Bool} (hb : Poly Γ b) (c h : ℕ)
    (e : ∀ i, L i c = cur (enc (l i).tail) ∧ L i h = seg (enc (l i).head?)) (hN : ∀ i, advCost (b i) (l i) ≤ N i)
    (apart : Distinct [8, c, h] := by decide) :
    Move Γ L (fun i => ((L i).set c (cur (enc (bif b i then (l i).tail else l i).tail))).set h
      (seg (enc (bif b i then (l i).tail else l i).head?))) N fun _ => () := by
  obtain ⟨-, ne⟩ : (8 ≠ c ∧ 8 ≠ h) ∧ c ≠ h := by simpa using apart.1
  have cost {i} (hi : b i = true) : leafCount (l i).head? + leafCount (l i).tail.head? ≤ N i := by
    simpa [advCost, hi] using hN i
  refine cases hb.eq_true (seq (dropSeg h (fun p => enc (l p.1).head?) (fun p => (e p.1).2)
      (.of_le .refl fun p => le_self_add.trans (cost p.2)) (apart.2 h (by simp)))
    (ends (adv (l := fun p : Subtype _ => (l p.1).tail) c h (fun p => by simp [ne, e])
      (fun p => le_add_self.trans (cost p.2)) apart) ?_)) (ends (give .unit) ?_)
  all_goals
    rintro ⟨i, hi⟩
    ext k : 1
    by_cases kc : k = c <;> by_cases kh : k = h <;> simp_all

/-- The word `o` above the mark on the stack `7` is thrown away, if `b` says so. -/
private theorem mayClear {o : ∀ i, List (γ i)} {b : Γ.ι → Bool} (hb : Poly Γ b)
    (e : ∀ i, L i 7 = laid (opened (o i)) ++ [none]) (hN : ∀ i, (bif b i then leafCount (o i) else 0) ≤ N i) :
    Move Γ L (fun i => (L i).set 7 (laid (opened (bif b i then [] else o i)) ++ [none])) N fun _ => () := by
  refine cases hb.eq_true (seq (drop 7 (fun p => (opened (o p.1)).reverse) (r := fun _ => [])
    (fun p => by simp [e, laid]) (.of_nat (.const 2) ?_)) (ends (mark 7) ?_)) (ends (give .unit) ?_)
  · rintro ⟨i, hi⟩
    have : leafCount (o i) ≤ N i := by simpa [show b i = true from hi] using hN i
    have := length_opened (o i)
    simp; omega
  all_goals
    rintro ⟨i, hi⟩
    ext k : 1
    by_cases k7 : k = 7 <;> simp_all [opened]

variable {l : ∀ i, List (α i)} {l' : ∀ i, List (β i)} {s s' : ∀ i, σ i} {o o' : ∀ i, List (γ i)} {φ : Γ.ι → Orders}

/-- The new state takes the place of the old one, the new members go to the stack `0`, the orders are read. -/
private theorem unpack (hN : ∀ i, leafCount (s' i) + leafCount (o' i) + leafCount (s i) ≤ N i) :
    Move Γ (fun i => (passLay (l i, l' i, s i, o i)).set 1 (cur (enc (s' i, o' i, φ i))))
      (fun i => (passLay (l i, l' i, s' i, o i)).set 0 (seg (enc (o' i)))) N φ := by
  have short : ∀ ψ : Orders, leafCount ψ ≤ 6 := by decide
  have old : Fit Γ (fun i => N i) fun i => leafCount (s i) := .of_le .refl fun i => le_add_self.trans (hN i)
  have new : Fit Γ (fun i => N i) fun i => leafCount (s' i) := .of_le .refl fun i => by have := hN i; omega
  have members : Fit Γ (fun i => N i) fun i => leafCount (o' i) := .of_le .refl fun i => by have := hN i; omega
  exact seq (dropSeg 6 (fun i => enc (s i)) shape old) <| seq (mark 6) <|
    seq (pop 1 (fun _ => some true) (fun i => (enc (s' i)).prefixCode.map some ++ cur (enc (o' i, φ i))) shape) <|
    seq (tree 1 6 (fun i => enc (s' i)) (fun i => cur (enc (o' i, φ i))) shape new) <|
    seq (pop 1 (fun _ => some true) (fun i => (enc (o' i)).prefixCode.map some ++ cur (enc (φ i))) shape) <|
    seq (mark 0) <| seq (tree 1 0 (fun i => enc (o' i)) (fun i => cur (enc (φ i))) shape members) <|
    ends (of_enc (loadCur 1 (fun i => enc (φ i)) (r := fun _ => []) shape ((PBd.const 6).of_le fun _ => short _))
      fun _ => rfl) fun _ => by stacks [passLay, seg]

/-- The members on the stack `0` are appended to the output. -/
private theorem append (hN : Fit Γ (fun i => N i) fun i => leafCount (o' i)) :
    Move Γ (fun i => (passLay (l i, l' i, s i, o i)).set 0 (seg (enc (o' i))))
      (fun i => passLay (l i, l' i, s i, o i ++ o' i)) N fun _ => () :=
  seq (turnSeg 0 (fun i => enc (o' i)) 1 shape hN) <| seq (pourCur 1 (fun i => enc (o' i)) 7 shape hN) <|
    seq (pop 7 (fun _ => some false) (fun i => laid (opened (o i ++ o' i)) ++ [none]) shape) <|
    ends (give .unit) fun _ => by stacks [passLay]

/-- The round goes on. -/
private theorem more (hN : ∀ i, passWork (l i, l' i, s i, o i) (.inl (s' i, o' i, φ i) : _ ⊕ ρ i) ≤ N i) :
    Move Γ (fun i => (passLay (l i, l' i, s i, o i)).set 1 (cur (enc (s' i, o' i, φ i))))
      (fun i => passEnd ((passNext (l i, l' i, s i, o i) (.inl (s' i, o' i, φ i) : _ ⊕ ρ i)).map .mk .mk)) N
      fun _ => () := by
  have cost i : leafCount (s' i) + leafCount (o' i) + leafCount (s i) + (advCost (φ i).left (l i) +
      advCost (φ i).right (l' i) + bif (φ i).clear then leafCount (o i) else 0) ≤ N i :=
    le_trans (by simp [passWork, leafCount]; omega) (hN i)
  let Δ := Γ.ext (fun _ => Orders) fun i ψ => ψ = φ i
  have told : Poly Δ fun q => φ q.1 := Poly.var.congr fun q => q.2.2
  let kept (q : Δ.ι) := bif (φ q.1).clear then [] else o q.1
  refine bind (unpack fun i => le_self_add.trans (cost i)) <|
    seq (mayClear (Γ := Δ) (o := fun q => o q.1) told.fst shape fun q => ?_) <|
    seq (starts (append (Γ := Δ) (l := fun q => l q.1) (l' := fun q => l' q.1) (s := fun q => s' q.1) (o := kept)
      (o' := fun q => o' q.1) (.of_le .refl fun q => ?_)) fun _ => by stacks [passLay, kept]) <|
    seq (mayAdv (l := fun q : Δ.ι => l q.1) told.snd.fst 2 4 shape fun q => ?_) <|
    ends (mayAdv (l := fun q : Δ.ι => l' q.1) told.snd.snd 3 5 shape fun q => ?_) fun _ => by
      stacks [passLay, passEnd, passNext, kept]
  all_goals
    have := cost q.1
    dsimp only [Orders.clear, Orders.left, Orders.right] at this ⊢
    omega

/-- The output is written, all else is removed. -/
private theorem stop {y : ∀ i, ρ i}
    (hN : ∀ i, passWork (l i, l' i, s i, o i) (.inr (y i) : (σ i × List (γ i) × Orders) ⊕ _) ≤ N i) :
    Move Γ (fun i => (passLay (l i, l' i, s i, o i)).set 1 (cur (enc (y i))))
      (fun i => tab [laid (enc (o i, y i)).prefixCode]) N fun _ => () := by
  have cost i : leafCount (y i) + 2 + leafCount (s i) + (leafCount (l i) + leafCount (l' i) + leafCount (o i)) ≤ N i :=
    le_trans (by simp [passWork, leafCount]; omega) (hN i)
  refine seq (dropCur 2 (fun i => enc (l i).tail) shape (.of_le .refl fun i => ?_)) <|
    seq (dropCur 3 (fun i => enc (l' i).tail) shape (.of_le .refl fun i => ?_)) <|
    seq (dropSeg 4 (fun i => enc (l i).head?) shape (.of_le .refl fun i => ?_)) <|
    seq (dropSeg 5 (fun i => enc (l' i).head?) shape (.of_le .refl fun i => ?_)) <|
    seq (dropSeg 6 (fun i => enc (s i)) shape (.of_le .refl fun i => ?_)) <|
    seq (push 0 (.const (some true))) <| seq (push 7 (.const (some false))) <|
    seq (turnSeg 7 (fun i => enc (o i)) 2 shape (.of_le .refl fun i => ?_)) <|
    seq (pourCur 2 (fun i => enc (o i)) 0 shape (.of_le .refl fun i => ?_)) <|
    ends (pourCur 1 (fun i => enc (y i)) 0 shape (.of_le .refl fun i => ?_)) fun _ => by
      stacks [passLay, prefixCode, laid]
  all_goals
    have total := cost i
    have heads := And.intro (leafCount_head?_le (l i)) (leafCount_head?_le (l' i))
    have tails := And.intro (leafCount_tail_le (l i)) (leafCount_tail_le (l' i))
    unfold leafCount at *
    omega

/-- The result of a round is taken apart. -/
theorem passRound {p : ∀ i, ScanSt (α i) (β i) (σ i) (γ i)} {r : ∀ i, (σ i × List (γ i) × Orders) ⊕ ρ i} :
    Move Γ (fun i => (passLay (p i)).put 0 (seg (enc (r i))))
      (fun i => passEnd ((passNext (p i) (r i)).map .mk .mk)) (fun i => passWork (p i) (r i))
      fun i => (passNext (p i) (r i)).map Hid.mk Hid.mk := by
  let Last := Γ.sub fun i => (r i).isRight = true
  let Going := Γ.sub fun i => (r i).isRight = false
  have left {i} (h : (r i).isRight = false) : (r i).isLeft := by simpa using h
  have ended := stop (Γ := Last) (y := fun q => (r q.1).getRight q.2)
    (N := fun q => passWork (p q.1) (r q.1)) fun q => le_of_eq (congrArg _ (Sum.inr_getRight ..))
  let x (q : Going.ι) := (r q.1).getLeft (left q.2)
  have goesOn := more (Γ := Going) (s' := fun q => (x q).1) (o' := fun q => (x q).2.1) (φ := fun q => (x q).2.2)
    (N := fun q => passWork (p q.1) (r q.1)) fun q => le_of_eq (congrArg _ (Sum.inl_getLeft ..))
  refine seq (turnSeg 0 (fun i => enc (r i)) 1 shape (.of_le .refl fun _ => le_add_right le_self_add)) <|
    seq (pop 1 (fun _ => some true) (fun i => (cur (enc (r i))).tail) fun i => ?_) <|
    test 1 (fun i => (r i).isRight) (fun i => (cur (enc (r i))).tail.tail) (fun i => ?_)
      (seq (pop 1 (fun _ => some false) (fun q : Last.ι => some false :: cur (enc (r q.1)).tl) ?_) <|
        seq (pop 1 (fun _ => some false) (fun q : Last.ι => cur (enc (r q.1)).tl) fun _ => by simp) <|
        seq (ended.starts ?_) (finish (.const (enc true ⫶ nil)) ?_ ?_))
      (seq (goesOn.starts ?_) (finish (.const (nil ⫶ nil)) ?_ ?_))
  iterate 2 look; cases r i <;> simp [cur, prefixCode]
  iterate 4
    rintro ⟨i, hi⟩
    obtain ⟨y, e⟩ := Sum.isRight_iff.1 hi
    first | (rw [e]; rfl) | (simp only [e, Sum.getRight_inr]; stacks [passLay, cur, prefixCode])
  all_goals
    rintro ⟨i, hi⟩
    obtain ⟨⟨s', o', φ⟩, e⟩ := Sum.isLeft_iff.1 (left hi)
    -- `<;>`, because `simp only` already closes one of these goals
    first | (rw [e]; rfl) | (simp only [x, e, Sum.getLeft_inl] <;> stacks [passLay, cur, prefixCode])

/-- The lists are turned round and their first members are taken off. -/
theorem passStart :
    Move Γ (fun i => (((tab []).put 4 (seg (enc (l i)))).put 5 (seg (enc (l' i)))).put 6 (seg (enc (s i))))
      (fun i => passLay (l i, l' i, s i, ([] : List (γ i)))) (fun i => leafCount (l i) + leafCount (l' i) + 1)
      fun _ => () := by
  refine seq (mark 7) <|
    seq (turnSeg 4 (fun i => enc (l i)) 2 shape (.of_le .refl fun i => ?_)) <|
    seq (adv (l := l) 2 4 shape fun i => ?_) <|
    seq (turnSeg 5 (fun i => enc (l' i)) 3 shape (.of_le .refl fun i => ?_)) <|
    ends (adv (l := l') 3 5 shape fun i => ?_) fun _ => by stacks [passLay, opened]
  all_goals
    have heads := And.intro (leafCount_head?_le (l i)) (leafCount_head?_le (l' i))
    unfold leafCount at *
    omega

end Errand

end QL
