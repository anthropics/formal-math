/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Stack.Moves.Bits

/-! # Moves: trees without a mark -/

public section

namespace QL.Errand

open QL.BinaryTree Tape

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {L L' : Γ.ι → St} {N : Γ.ι → ℕ} {b : ∀ i, β i}
  {l : Γ.ι → List Bool} {v : Γ.ι → BinaryTree} {r : Γ.ι → List Sym}

/-- The first symbol of the trees `ts`. -/
private def bit : List BinaryTree → Bool
  | (_ ⫶ _) :: _ => true
  | _ => false

/-- The trees that are left when the first symbol has been read. -/
private def rest : List BinaryTree → List BinaryTree
  | (a ⫶ b) :: r => a :: b :: r
  | r => r.tail

/-- The number `n` on a stack. -/
private def cnt : ℕ → List Sym
  | 0 => []
  | n + 1 => (if n = 0 then none else some true) :: cnt n

private theorem flat_eq {ts : List BinaryTree} (h : ts ≠ []) :
    ts.flatMap prefixCode = bit ts :: (rest ts).flatMap prefixCode := by
  rcases ts with _ | ⟨_ | _, _⟩ <;> simp_all [bit, rest, prefixCode]

private theorem cnt_true {ts : List BinaryTree} (h : bit ts = true) :
    rest ts ≠ [] ∧ cnt (rest ts).length = some true :: cnt ts.length := by
  rcases ts with _ | ⟨_ | _, _⟩ <;> simp_all [bit, rest, cnt]

private theorem cnt_false {ts : List BinaryTree} (h : ts ≠ []) (h' : ¬bit ts = true) :
    cnt ts.length = (if rest ts = [] then none else some true) :: cnt (rest ts).length := by
  rcases ts with _ | ⟨_ | _, _ | _⟩ <;> simp_all [bit, rest, cnt]

/-- The counter on the stack `8` follows the number of trees; the result says whether none is left. -/
private theorem recount {ts : Γ.ι → List BinaryTree} (ne : ∀ i, ts i ≠ []) (seen : Poly Γ fun i => bit (ts i)) :
    Move Γ (fun i => (L i).put 8 (cnt (ts i).length)) (fun i => (L i).put 8 (cnt (rest (ts i)).length)) N
      fun i => rest (ts i) = [] := by
  refine cases seen.eq_true (seq (push 8 (.const (some true))) (finish (.const nil) (fun p => ?_) fun p => ?_)) ?_
  · simp [enc_prop, (cnt_true p.2).1]
  · simp [(cnt_true p.2).2]
  · let Δ := Γ.sub fun i => ¬bit (ts i) = true
    refine bind (pop 8 (fun p : Δ.ι => if rest (ts p.1) = [] then none else some true)
      (fun p => cnt (rest (ts p.1)).length ++ L p.1 8) fun p => by simp [cnt_false (ne _) p.2])
      (ends (give ((Poly.var.eq (.const none)).congr fun p => by simp [p.2.2])) fun p => ?_)
    ext k : 1
    by_cases k8 : k = 8 <;> simp [k8]

/-- One tree is read; `g i u` are the stacks when `emit` has treated the symbols `u`. The stack `8` counts. -/
private theorem walk (j : ℕ) (g : Γ.ι → List Bool → St) (lt : j < 8) (hN : Fit Γ (fun i => N i) fun i => (v i).size)
    (emit : Move (Γ.ext (fun _ => Hid (List Bool × List Sym × List Sym) × Bool) fun _ _ => True)
      (fun p => ((g p.1 p.2.1.1.val.1).put j p.2.1.1.val.2.1).put 8 p.2.1.1.val.2.2)
      (fun p => ((g p.1 (p.2.1.1.val.1 ++ [p.2.1.2])).put j p.2.1.1.val.2.1).put 8 p.2.1.1.val.2.2) (fun _ => 0)
      fun _ => ()) :
    Move Γ (fun i => (g i []).put j ((v i).prefixCode.map some)) (fun i => g i (v i).prefixCode) N fun _ => () := by
  let lay i (u : List Bool) (ts : List BinaryTree) (n : ℕ) : St :=
    ((g i u).put j ((ts.flatMap prefixCode).map some)).put 8 (cnt n)
  let I i (x : Hid (List BinaryTree × List Bool)) : Prop :=
    x.val.1 ≠ [] ∧ x.val.2 ++ x.val.1.flatMap prefixCode = (v i).prefixCode
  let next (x : Hid (List BinaryTree × List Bool)) : Hid (List BinaryTree × List Bool) :=
    ⟨(rest x.val.1, x.val.2 ++ [bit x.val.1])⟩
  let La i (x : Hid (List BinaryTree × List Bool)) := lay i x.val.2 x.val.1 x.val.1.length
  refine fit (N := fun i => 2 * (v i).size) ((mark 8).seq (loop (x₀ := fun i => ⟨([v i], [])⟩) I La
    (fun i x => La i (next x)) (fun i x => if rest x.val.1 = [] then .inr () else .inl (next x)) (fun _ _ => 0)
    (fun i x => (x.val.1.flatMap prefixCode).length) .hid (fun i => ?_) .hid ?_ ?_ ?_)) (hN.mul (.const 2))
  · exact ⟨⟨by simp, by simp⟩, by simp [La, lay, cnt], by simpa using length_prefixCode_le (v i)⟩
  · have read : Move (Γ.ext _ I) (fun p => La p.1 p.2.1)
        (fun p => lay p.1 p.2.1.val.2 (rest p.2.1.val.1) p.2.1.val.1.length) (fun _ => 0)
        fun p => (some (bit p.2.1.val.1) : Sym) := by
      refine (pop (Γ := Γ.ext _ I) j _ (fun p => (La p.1 p.2.1 j).tail) (fun p => ?_) (by omega)).ends fun p => ?_
      · simp [La, lay, lt.ne, flat_eq p.2.2.1]
      · ext k : 1
        by_cases kj : k = j <;> simp [La, lay, St.put_apply, lt.ne, flat_eq p.2.2.1, kj]
    let Δ := (Γ.ext _ I).ext (fun _ => Sym) fun p x => x = some (bit p.2.1.val.1)
    let trees (p : Δ.ι) : List BinaryTree := p.1.2.1.val.1
    have seen : Poly Δ fun p => bit (trees p) := (PolyT.tl Poly.var).congr fun p => congrArg (enc · |>.tl) p.2.2
    have given := (Poly.hid (a := fun p : Δ.ι =>
      ⟨(p.1.2.1.val.2, ((rest (trees p)).flatMap prefixCode).map some, cnt (trees p).length)⟩)).mk seen
    refine read.bind <| seq (emit.le (Ctx.Le.refl.ext.ext.cut given fun _ => trivial)) <|
      bind (recount (fun p => p.1.2.2.1) seen) (finish (PolyT.cons Poly.var (.const nil)) (fun p => ?_) fun _ => rfl)
    have told : enc p.2.1 = enc (rest (trees p.1) = []) := congrArg enc p.2.2
    rw [told, enc_prop]
    split <;> simp [trees, *] <;> rfl
  · intro i x y hx e
    split at e <;> cases e
    refine ⟨⟨‹_›, ?_⟩, rfl, ?_⟩
    · rw [← hx.2, flat_eq hx.1]
      simp [next]
    · rw [flat_eq hx.1]
      simp [next]
  · intro i x r hx e
    split at e <;> cases e
    have word := hx.2
    rw [flat_eq hx.1] at word
    exact ⟨rfl, by simp [La, lay, next, cnt, ← word, ‹rest _ = []›], Nat.zero_le _⟩

/-- One tree is taken off the stack `j`, where its first symbol is on top, and written on the stack `d`. -/
theorem tree (j d : ℕ) (v : Γ.ι → BinaryTree) (r : Γ.ι → List Sym) (e : ∀ i, L i j = (v i).prefixCode.map some ++ r i)
    (hN : Fit Γ (fun i => N i) fun i => (v i).size) (apart : Distinct [8, j, d] := by decide) :
    Move Γ L (fun i => ((L i).set j (r i)).put d (laid (v i).prefixCode)) N fun _ => () := by
  obtain ⟨⟨j8, d8⟩, jd⟩ : (8 ≠ j ∧ 8 ≠ d) ∧ j ≠ d := by simpa using apart.1
  obtain ⟨hj, hd⟩ : j < 9 ∧ d < 9 := by simpa using apart.2
  refine taken e (starts (walk j (fun i u => ((L i).set j (r i)).put d (laid u)) (by omega) hN ?_) fun i => by simp)
  refine ends (push d Poly.var.snd.some hd) fun p => ?_
  rw [St.put_comm d8, St.put_comm jd, St.put_put, laid_append]
  rfl

/-- The same, without writing the tree. -/
theorem skip (j : ℕ) (v : Γ.ι → BinaryTree) (r : Γ.ι → List Sym) (e : ∀ i, L i j = (v i).prefixCode.map some ++ r i)
    (hN : Fit Γ (fun i => N i) fun i => (v i).size) (lt : j < 8 := by decide) :
    Move Γ L (fun i => (L i).set j (r i)) N fun _ => () :=
  taken e (walk j (fun i _ => (L i).set j (r i)) lt hN (give .unit))

end QL.Errand
