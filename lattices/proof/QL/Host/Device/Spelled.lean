/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Device.Basic
public import QL.Machine.Table.Linked

/-! # The text of the program that runs the tree machine is computed from the rows of the tree -/

public section

namespace QL.Machine

open Crypto Crypto.Lang Crypto.Asm.Code ProgramTable

deriving instance DecidableEq for Ins

/-- The instructions that write one row. -/
@[expose] def rowText (r : ℕ × ℕ) : List Ins := seek r.1 (.save :: seek r.2 [.join])

/-- The instructions that occur in the text of the rows and in `l`. -/
@[expose] def occurring (rows : List (ℕ × ℕ)) (l : List Ins) : List Ins :=
  [.zero, .even, .odd, .save, .join].filter fun i => rows.any (i ∈ rowText ·) || i ∈ l

private theorem seek_eq (i : ℕ) (l : List Ins) :
    seek i l = .zero :: (i.bits.reverse.map (bif · then .odd else .even) ++ l) := by
  fun_induction seek i l with
  | case1 l => rfl
  | case2 i l h ih =>
    rw [dite_eq_ite] at ih
    have odd (zero : i.div2 = 0) : i.bodd = true := by
      rw [show i = 1 by rw [Nat.div2_val] at zero; omega]
      rfl
    have digits : i.bits = i.bodd :: (i / 2).bits := by
      conv_lhs => rw [← Nat.bit_bodd_div2 i, Nat.bits_append_bit _ _ odd, Nat.div2_val]
    rw [ih, digits, Nat.mod_two_of_bodd]
    cases i.bodd <;> simp

private theorem text_eq (rows : List (ℕ × ℕ)) (l : List Ins) : text rows l = rows.reverse.flatMap rowText ++ l := by
  induction rows generalizing l with
  | nil => rfl
  | cons r rows ih => exact (ih _).trans (by simp [rowText, seek_eq])

private theorem mem_occurring {rows l} (i : Ins) : i ∈ occurring rows l ↔ i ∈ text rows l := by
  cases i <;> simp [occurring, text_eq]

/-- The text, each instruction being replaced by a constant. -/
private theorem poly_text {α : Type} [Enc α] (rows l) (B : Ins → α) (Γ : Ctx) :
    Poly Γ fun _ => (text rows l).map B := by
  have general {R : Γ.ι → List (ℕ × ℕ)} {z e o s j : Γ.ι → α} (hR : Poly Γ R) (hz : Poly Γ z) (he : Poly Γ e)
      (ho : Poly Γ o) (hs : Poly Γ s) (hj : Poly Γ j) : Poly Γ fun i => (R i).reverse.flatMap fun r =>
        z i :: (r.1.bits.reverse.map (bif · then o i else e i) ++
          s i :: z i :: (r.2.bits.reverse.map (bif · then o i else e i) ++ [j i])) := by poly
  refine ((general (.const rows) (.const (B .zero)) (.const (B .even)) (.const (B .odd)) (.const (B .save))
    (.const (B .join))).list_append (.const (l.map B))).congr fun _ => ?_
  simp [text_eq, rowText, seek_eq, List.map_flatMap, Function.comp_def, apply_ite B]

variable {Ω Ω' Ξ : Type} {Θ : QSig Ω Ξ} {φ : Prog Ω Ξ → Prog Ω' Ξ} {num : Ω' ⊕ Ξ → Option ℕ}

/-- The text of the rows, with a short code for each instruction. -/
theorem spelled_text {f} (hφ : Respells φ f) {c : Ins → Asm.Code Ω Ξ} (flat : ∀ i, (c i).text.flat) {rows l k}
    (count : (text rows l).length ≤ k) : Spelled φ num ((text rows l).foldr (c · ;; ·) .skip) :=
  .chain hφ flat (occurring rows l) mem_occurring count (poly_text rows l _)

private theorem spelled_run {f} (hφ : Respells φ f) (num : Ω' ⊕ Ξ → Option ℕ) (M : ℕ) (rows : List (ℕ × ℕ)) (E : Env)
    (flat : ∀ i : Ins, ((i.proc (Θ := Θ) M).code E).text.flat) {k : ℕ} (count : (text rows []).length ≤ k) :
    Spelled φ num ((run (Θ := Θ) M (text rows [])).code E) := by
  have code (l : List Ins) :
      (run (Θ := Θ) M l).code E = l.foldr (fun i c => (i.proc (Θ := Θ) M).code E ;; c) .skip := by
    induction l with
    | nil => rfl
    | cons i l ih => exact congrArg (Asm.Code.seq _) ih
  exact (code _).symm ▸ spelled_text hφ flat count

variable {R W R' W' : Lang.Ctx} {Q Q' : List Shape} {E : Env} {pre post : Asm.Code Ω Ξ}

private theorem letR {κ} {x : Exp R W κ} {S : Stmt Θ (κ :: R) W Q}
    (h : Framed φ num (pre ;; x.declare E false) (S.code (x.envR E)) post) :
    Framed φ num pre ((Stmt.letR x S).code E) post := h.right

private theorem letW {κ} {x : Exp R W κ} {S : Stmt Θ R (κ :: W) Q}
    (h : Framed φ num (pre ;; x.declare E true) (S.code (x.envW E)) post) :
    Framed φ num pre ((Stmt.letW x S).code E) post := h.right

private theorem invoke {σ : Actuals R W Q R' W' Q'} {a} {S : Stmt Θ R' W' Q'}
    (h : Framed φ num (pre ;; ((σ.slots E).block E Slot.setup).code) (S.code ((σ.slots E).env E)) post) :
    Framed φ num pre ((Stmt.invoke σ a S).code E) post := h.andThen

private theorem first {S U : Stmt Θ R W Q} (h : Framed φ num pre (S.code E) (U.code E ;; post)) :
    Framed φ num pre ((S.seq U).code E) post := h.left

private theorem second {S U : Stmt Θ R W Q} (h : Framed φ num (pre ;; U.code E) (S.code E) post) :
    Framed φ num pre ((U.seq S).code E) post := h.right

/-- The literals and the instructions of the program that runs `c`. -/
theorem Device.spelled (D : Device Ω) (c : BinaryTree) {φ : Prog Ω Empty → Prog Ω' Empty} {f} (hφ : Respells φ f)
    (num : Ω' ⊕ Empty → Option ℕ) : Spelled φ num (D.program c).code := by
  refine Framed.spelled ?_
  dsimp only [program, mainOf, Main.code, Layout.wrap]
  refine .andThen (.left ?_)
  unfold whole
  refine letR (invoke ?_)
  unfold body
  refine letR ?_
  iterate 8 refine letW ?_
  refine first (invoke ?_)
  unfold setup
  refine letR ?_
  iterate 8 refine letW ?_
  refine second (first (invoke ?_))
  unfold load loadOf
  refine letW (invoke (.intro hφ num _ _ (spelled_run hφ num _ _ _ (fun i => ?_) (le_refl (textSize c)))))
  cases i <;> kernel_rfl

end QL.Machine
