/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Rules.Basic
public import QL.Run.Long.Stack.Moves.Trees

/-! # Long data: trees, reversed lists -/

public section

namespace QL.Lng

open QL.BinaryTree Tape

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {α β : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (β i)] {a v : Γ.ι → BinaryTree} {b : ∀ i, β i}

theorem small (h : Poly Γ b) : Lng Γ V T M b := by
  have written : Move Γ (fun _ => tab []) (fun i => tab [laid (enc (b i)).prefixCode]) (fun _ => 0) fun _ => () :=
    .ends (.write 0 (v := fun i => enc (b i)) h) fun _ => by stacks []
  refine Big.of_errand ?_ (.of_bd h.leafCount) (.of_bd h.leafCount)
  exact (written.within .nil (.const 0)).fit (.const 0)

/-- The newest long object is rewritten by moves that find it on the stack `2`, its first symbol on top. -/
theorem of_cur (hT : Fit Γ (fun i => T i) fun i => (v i).size) (hM : Fit Γ M fun i => (v i).size) {c : ℕ}
    (le : ∀ i, leafCount (b i) ≤ c * (v i).size)
    (h : Move Γ (fun i => tab [[], [], cur (v i)]) (fun i => tab [laid (enc (b i)).prefixCode]) (fun i => (v i).size)
      fun _ => ()) : Lng Γ (fun i => v i :: V i) T M b := by
  have low : Shallow Γ M fun i => tab [[], [], cur (v i)] := .tab (hM.mul (.const 2)) fun _ => by simp
  refine Big.of_errand ?_ ((hT.mul (.const c)).of_le le) ((hM.mul (.const c)).of_le le)
  exact (Errand.fetch hT hM).seq ((h.within low hM).fit hT)

private theorem fit_word {n : Γ.ι → ℕ} {l : Γ.ι → List Bool} (h : ∀ i, (l i).length ≤ 2 * n i) :
    Fit Γ (fun i => n i) fun i => (l i).length := (Fit.refl.mul (.const 2)).of_le h

/-- The newest long object. -/
theorem head (hT : Fit Γ (fun i => T i) fun i => (v i).size) (hM : Fit Γ M fun i => (v i).size) :
    Lng Γ (fun i => v i :: V i) T M v :=
  of_cur hT hM (c := 1) (fun _ => (one_mul _).ge)
    (.ends (.pourCur 2 v 0 (fun _ => rfl) .refl) fun _ => by stacks [enc_val])

theorem val_cons {b : Γ.ι → BinaryTree} (ha : Lng Γ V T M a) (hb : Lng Γ V T M b) : Lng Γ V T M fun i => a i ⫶ b i := by
  have low₁ : Shallow Γ M fun _ => (tab []).put 0 [some true] := .put .nil 0 (.const 1)
  have node : Errand Γ V M (fun _ => tab []) (fun _ => (tab []).put 0 [some true]) T fun _ => () :=
    .fit (.within (N := fun _ => 0) (.push 0 (.const (some true))) .nil (.const 0)) (.const 0)
  have left := ha.write 0 low₁
  have right := hb.write 0 (low₁.putLaid 0 ha.sizeM)
  refine Big.of_errand ?_ (ha.size.add hb.size) (ha.sizeM.add hb.sizeM)
  exact node.seq (left.seq (right.ends fun _ => by stacks [prefixCode, laid_cons, enc_val]))

/-- The object `a` is computed once and rewritten as in `of_cur`. -/
theorem rewrite (ha : Lng Γ V T M a) {c : ℕ} (le : ∀ i, leafCount (b i) ≤ c * (a i).size)
    (h : Move Γ (fun i => tab [[], [], cur (a i)]) (fun i => tab [laid (enc (b i)).prefixCode]) (fun i => (a i).size)
      fun _ => ()) : Lng Γ V T M b := by
  have turned : Move Γ (fun i => (tab []).put 3 (seg (a i))) (fun i => tab [[], [], cur (a i)]) (fun i => (a i).size)
      fun _ => () :=
    .ends (.turnSeg 3 a 2 (fun _ => by simp [Tape.tab]) .refl) fun _ => by stacks []
  have low : Shallow Γ M fun i => (tab []).put 3 (seg (a i)) := .putSeg .nil 3 ha.sizeM
  refine Big.of_errand ?_ ((ha.size.mul (.const c)).of_le le) ((ha.sizeM.mul (.const c)).of_le le)
  exact (ha.onto 3 .nil).seq (((turned.seq h).within low ha.sizeM).fit ha.size)

/-- The first symbol of the word of `a i` is taken off; a leaf gives `c`. -/
private theorem opened (ha : Lng Γ V T M a) (le : ∀ i, leafCount (b i) ≤ 2 * (a i).size) (c : BinaryTree)
    (leaf : ∀ i, a i = nil → enc (b i) = c)
    (node : Move (Γ.sub fun i => a i ≠ nil) (fun p => tab [[], [], (a p.1).hd.prefixCode.map some ++ cur (a p.1).tl])
      (fun p => tab [laid (enc (b p.1)).prefixCode]) (fun p => (a p.1).size) fun _ => ()) : Lng Γ V T M b := by
  have isNode {i} (h : (a i).prefixCode.headD false = true) : a i ≠ nil := fun e => by simp [e, prefixCode] at h
  have isLeaf {i} (h : (a i).prefixCode.headD false = false) : a i = nil := by cases e : a i <;> simp_all [prefixCode]
  refine ha.rewrite le (.test 2 (fun i => (a i).prefixCode.headD false) (fun i => (cur (a i)).tail) (fun i => ?_) ?_ ?_)
  · cases a i <;> rfl
  · refine .starts (node.le (Ctx.Le.refl.sub.toSub fun p => isNode p.2)) fun p => ?_
    have ne : a p.1 ≠ nil := isNode p.2
    dsimp only
    cases e : a p.1
    exacts [(ne e).elim, by stacks [cur, prefixCode]]
  · refine .seq (.drop 2 (fun _ => []) (r := fun _ => []) (fun p => ?_) (.const 0))
      (.ends (.write 0 (.const c)) fun p => ?_)
    · simp [isLeaf p.2, cur, prefixCode]
    · rw [leaf _ (isLeaf p.2)]
      stacks []

section
variable (ha : Lng Γ V T M a)
include ha

theorem val_hd : Lng Γ V T M fun i => (a i).hd := by
  refine ha.opened (fun i => (size_hd _).trans (by omega)) nil (fun _ e => by rw [e]; rfl) ?_
  refine .seq (.tree 2 0 _ _ (fun _ => rfl) (.of_le .refl fun _ => size_hd _)) ?_
  refine .ends (.dropCur 2 (fun p : Subtype _ => (a p.1).tl) (fun _ => by simp) ?_) fun _ => ?_
  · exact .of_le .refl fun _ => size_tl _
  · stacks [enc_val]

theorem val_tl : Lng Γ V T M fun i => (a i).tl := by
  refine ha.opened (fun i => (size_tl _).trans (by omega)) nil (fun _ e => by rw [e]; rfl) ?_
  refine .seq (.skip 2 _ _ (fun _ => rfl) (.of_le .refl fun _ => size_hd _)) ?_
  refine .ends (.pourCur 2 (fun p : Subtype _ => (a p.1).tl) 0 (fun _ => by simp) ?_) fun _ => ?_
  · exact .of_le .refl fun _ => size_tl _
  · stacks [enc_val]

theorem val_eq_nil : Lng Γ V T M fun i => a i = nil := by
  have parts {x : BinaryTree} (ne : x ≠ nil) : (x.hd.prefixCode ++ x.tl.prefixCode).length ≤ 2 * x.size := by
    cases x with
    | nil => exact (ne rfl).elim
    | cons y z => simpa [mul_add] using add_le_add (length_prefixCode_le y) (length_prefixCode_le z)
  refine ha.opened (fun i => ?_) (nil ⫶ nil) (fun _ e => by simp [enc_prop, e]) ?_
  · have := (a i).size_pos
    rw [leafCount, enc_prop]
    cases decide (a i = nil) <;> simp <;> omega
  · refine .seq (.drop 2 (fun p => (a p.1).hd.prefixCode ++ (a p.1).tl.prefixCode) (r := fun _ => [])
      (fun _ => by simp [Tape.tab, cur]) (fit_word fun p => parts p.2)) ?_
    exact .ends (.write 0 (.const nil)) fun p => by stacks [enc_prop, p.2]

end

/-! ## A list in reverse order -/

/-- The members of the first list, the last one first, in front of the second list. -/
private def rev : BinaryTree → BinaryTree → BinaryTree
  | nil, u => u
  | a ⫶ b, u => rev b (a ⫶ u)

private theorem rev_enc {α : Type} [Enc α] (l m : List α) : rev (enc l) (enc m) = enc (l.reverse ++ m) := by
  induction l generalizing m with
  | nil => rfl
  | cons a l ih => simpa [rev] using ih (a :: m)

/-- The tree `x` goes from the top of the stack `2` to the front of the list `u` on the stack `3`. -/
private theorem prepend {u x y : Γ.ι → BinaryTree} :
    Move Γ (fun i => tab [[], [], (x i).prefixCode.map some ++ cur (y i), cur (u i)])
      (fun i => tab [[], [], cur (y i), cur (x i ⫶ u i)]) (fun i => (x i).size) fun _ => () := by
  have word : Fit Γ (fun i => (x i).size) fun i => (x i).prefixCode.reverse.length :=
    fit_word fun _ => List.length_reverse.trans_le (length_prefixCode_le _)
  refine .seq (.mark 4) ?_
  refine .seq (.tree 2 4 x (fun i => cur (y i)) (fun _ => by simp [Tape.tab]) .refl) ?_
  refine .seq (.pour 4 3 _ (r := fun _ => []) (fun _ => by simp [Tape.tab, laid]) word) ?_
  exact .ends (.push 3 (.const (some true))) fun _ => by stacks [cur, laid, prefixCode]

/-- One member of the list `y` goes to the front of the list `u`; the result says whether `y` was empty. -/
private theorem prependOne {u y : Γ.ι → BinaryTree} : Move Γ (fun i => tab [[], [], cur (y i), cur (u i)])
    (fun i => (y i).casesOn (tab [[], [], [none], cur (u i)]) fun a z => tab [[], [], cur z, cur (a ⫶ u i)])
    (fun i => (y i).hd.size)
    fun i => ((y i).casesOn (.inr ()) fun a z => .inl ⟨a ⫶ u i, z⟩ : Hid (BinaryTree × BinaryTree) ⊕ Unit) := by
  have shape {i} {c : Bool} (h : (y i).prefixCode.headD false = c) :
      y i = bif c then (y i).hd ⫶ (y i).tl else nil := by
    subst h
    cases y i <;> rfl
  refine .test 2 (fun i => (y i).prefixCode.headD false) (fun i => (cur (y i)).tail)
    (fun i => by cases y i <;> rfl) ?_ ?_
  · refine .seq (.starts (prepend (Γ := Γ.sub _) (u := fun p => u p.1) (x := fun p => (y p.1).hd)
      (y := fun p => (y p.1).tl)) fun p => ?_) (.finish (.const (nil ⫶ nil)) (fun p => ?_) fun p => ?_)
    all_goals rw [shape p.2]
    exacts [by stacks [cur, prefixCode], rfl, rfl]
  · refine .finish (.const (enc true ⫶ nil)) (fun p => ?_) fun p => ?_
    all_goals rw [shape p.2]
    exacts [rfl, by stacks [cur, prefixCode]]

/-- The members of the list on the stack `2` are put one by one in front of the list on the stack `3`. -/
private theorem prependAll : Move Γ (fun i => tab [[], [], cur (v i), cur nil])
    (fun i => tab [[], [], [none], cur (rev (v i) nil)]) (fun i => 2 * (v i).size) fun _ => () := by
  let I i (x : Hid (BinaryTree × BinaryTree)) := rev x.val.2 x.val.1 = rev (v i) nil
  refine .loop (x₀ := fun i => ⟨nil, v i⟩) I (fun _ x => tab [[], [], cur x.val.2, cur x.val.1])
    (fun _ x => x.val.2.casesOn (tab [[], [], [none], cur x.val.1]) fun a z => tab [[], [], cur z, cur (a ⫶ x.val.1)])
    (fun _ x => x.val.2.casesOn (.inr ()) fun a z => .inl ⟨a ⫶ x.val.1, z⟩) (fun _ x => x.val.2.hd.size)
    (fun _ x => 2 * x.val.2.size) .hid (fun _ => ⟨rfl, rfl, le_rfl⟩) .hid
    (prependOne (Γ := Γ.ext _ I) (u := fun p => p.2.1.val.1) (y := fun p => p.2.1.val.2)) ?_ ?_
  · rintro p ⟨u, _ | ⟨y, z⟩⟩ _ h ⟨⟩
    have := y.size_pos
    exact ⟨h, rfl, by simp; omega⟩
  · rintro p ⟨u, _ | ⟨y, z⟩⟩ _ h ⟨⟩
    exact ⟨rfl, by rw [← show u = _ from h], by simp⟩

/-- The newest long object is a list, which is reversed. -/
theorem reverse_var {l : ∀ i, List (α i)} (hT : Fit Γ (fun i => T i) fun i => leafCount (l i))
    (hM : Fit Γ M fun i => leafCount (l i)) : Lng Γ (fun i => enc (l i) :: V i) T M fun i => (l i).reverse := by
  have same i : leafCount (l i).reverse = leafCount (l i) := leafCount_perm (List.reverse_perm _)
  have result i : rev (enc (l i)) nil = enc (l i).reverse := by simpa using rev_enc (l i) []
  refine of_cur hT hM (c := 1) (fun i => (same i).trans_le (one_mul _).ge) ?_
  refine .seq (.pushAll 3 (.const [none, some false])) ?_
  refine .seq (.starts (.fit prependAll (Fit.refl.mul (.const 2))) fun _ => by stacks [cur, prefixCode]) ?_
  refine .seq (.drop 2 (fun _ => []) (r := fun _ => []) (fun _ => rfl) (.const 0)) ?_
  refine .ends (.pourCur 3 (fun i => enc (l i).reverse) 0 (fun _ => ?_) ?_) fun _ => ?_
  · simp [Tape.tab, result]
  · exact .of_le .refl fun i => (same i).le
  · stacks []

end QL.Lng
