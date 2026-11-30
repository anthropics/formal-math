/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Library.Lists.Short
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared

/-! # Long lists: positions, tables, words -/

public section

namespace QL.Lng

open Tape

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T n : Γ.ι → ℕ} {α γ : Γ.ι → Type} [∀ i, Enc (α i)]
  [∀ i, Enc (γ i)] {a : ∀ i, α i}
  {l : ∀ i, List (α i)}

private theorem small_range (hn : Poly Γ n) : Small Γ (fun _ => ℕ) fun i x => x ∈ List.range (n i) :=
  (Small.nat_le hn).mono fun _ _ h => (List.mem_range.1 h).le

theorem range (hn : Poly Γ n) (hT : Fit Γ (fun i => T i) n) (hM : Fit Γ M n) :
    Lng Γ V T M fun i => List.range (n i) := by
  let number (j : ℕ) : Alg noInterface ℕ := .pure j
  have room : FitAll Γ M (fun _ => List ℕ) fun i o => o.length ≤ n i ∧ ∀ y ∈ o, ∃ j < n i, (number j).Out ⊤ y :=
    .of_hid (.list (Small.nat_le hn).weaken hM.weaken fun p =>
      ⟨p.2.2.1, fun y hy => (p.2.2.2 y hy).elim fun _ h => (Eq.trans_lt h.2 h.1).le⟩)
  have rounds :=
    Paced.collect (V := V) (D := fun _ => 0) (f := fun _ => number) hn (.pure .var) (hT.of_le (by simp)) room
  refine rounds.toLng_plain (fun _ => ?result) fun _ _ => by dsimp only; split_ifs <;> simp [number]
  exact (Alg.Sure.collect (P := fun j y => y = j) fun _ _ => .pure rfl).mono fun _ h =>
    List.ext_getElem (by simp [h.1]) fun j _ _ => by simp [h.2 j]

theorem enc_finRange (k : ℕ) : enc (List.finRange k) = enc (List.range k) := by
  rw [← List.map_coe_finRange_eq_range]
  induction List.finRange k <;> simp [*]
  rfl

theorem finRange (hn : Poly Γ n) (hT : Fit Γ (fun i => T i) n) (hM : Fit Γ M n) :
    Lng Γ V T M fun i => List.finRange (n i) := (range hn hT hM).of_enc fun _ => (enc_finRange _).symm

theorem un (hn : Poly Γ n) (hT : Fit Γ (fun i => T i) n) (hM : Fit Γ M n) : Lng Γ V T M fun i => UnaryNumber.mk (n i) :=
  ((range hn hT hM).map_small (f := fun _ _ => ()) (small_range hn) .unit).of_enc fun _ => by
    rw [List.map_const', List.length_range, enc_replicate_unit]
    rfl

theorem zipIdx (hl : Lng Γ V T M l) (lg : PBd Γ fun i => (l i).length.log2) (hn : Poly Γ n) :
    Lng Γ V T M fun i => (l i).zipIdx (n i) := by
  refine hl.once fun hl => (hl.length lg).given (lg.leafCount_of_log2 fun _ => le_rfl) fun len => ?_
  simp only [List.zipIdx_eq_zip_range', List.range'_eq_map_range]
  exact hl.weaken.zip ((range len hl.fit_length.weaken hl.fitM_length.weaken).map_small (small_range len)
    (hn.weaken.weaken.nat_add .var))

/-- `[G 0, …, G (n - 1)]` -/
theorem tabulate {G : ∀ i, ℕ → γ i} (c : Γ.ι → ℕ → ℕ) (hn : Poly Γ n)
    (hG : Lng (Γ.ext (fun _ => ℕ) fun i x => x < n i) (fun p => V p.1) (fun p => c p.1 p.2.1) (fun p => M p.1) fun p =>
      G p.1 p.2.1) (hT : Fit Γ (fun i => T i) fun i => ((List.range (n i)).map fun x => c i x + 1).sum)
    (hM : Fit Γ M fun i => leafCount ((List.range (n i)).map (G i))) :
    Lng Γ V T M fun i => (List.range (n i)).map (G i) :=
  have positions := range (V := V) hn (hT.of_le fun i => by simp [List.sum_map_add])
    (hM.of_le fun i => List.length_range.ge.trans ((List.length_map _).ge.trans (length_lt_leafCount _).le))
  positions.map c (unhide (small_range hn) (hG.le (Ctx.Le.refl.ext.cut .var fun p => List.mem_range.1 p.2.2)))
    (hT.of_le fun i => by simp [List.sum_map_add]) hM

theorem replicate (hn : Poly Γ n) (ha : Lng Γ V T M a) (hT : Fit Γ (fun i => T i) fun i => n i * leafCount (a i))
    (hM : Fit Γ M fun i => n i * leafCount (a i)) : Lng Γ V T M fun i => List.replicate (n i) (a i) := by
  have copies := tabulate (V := fun i => enc (a i) :: V i) (G := fun i _ => a i) (fun i _ => leafCount (a i)) hn
    (var .refl ha.sizeM.weaken) ((hT.add hT).of_le fun i => ?_) (hM.succ.of_le fun i => by simp [leafCount_list])
  · have size i : leafCount (List.replicate (n i) (a i)) ≤ n i * leafCount (a i) + 1 := by simp [leafCount_list]
    exact (ha.share (copies.congr (by simp))).refit (hT.succ.of_le size) (hM.succ.of_le size)
  · simpa [mul_add] using Nat.le_mul_of_pos_right _ (enc (a i)).size_pos

theorem replicate_small (hn : Poly Γ n) (ha : Poly Γ a) (hT : Fit Γ (fun i => T i) n) (hM : Fit Γ M n) :
    Lng Γ V T M fun i => List.replicate (n i) (a i) :=
  replicate hn (small ha) (hT.mul_right ha.leafCount) (hM.mul_right ha.leafCount)

/-! ## Words -/

/-- The word of a long object. -/
protected theorem prefixCode (h : Lng Γ V T M a) : Lng Γ V T M fun i => (enc (a i)).prefixCode := by
  let code (x : Bool) := bif x then [true, true, false, false] else [true, false]
  have word (w : List Bool) : (enc w).prefixCode = w.flatMap code ++ [false] := by
    induction w with
    | nil => rfl
    | cons x w ih => cases x <;> simp [code, BinaryTree.prefixCode, ih]
  refine h.toVal.rewrite (c := 4) (fun i => (leafCount_bits_le _).trans ?_) (.seq (.spread 2 0 code _ (r := fun _ => [])
    (fun _ => (List.append_nil _).symm) Fit.refl.prefixCode)
    (.ends (.push 0 (.const (.some false))) fun _ => by stacks [word, laid]))
  have := (enc (a i)).length_prefixCode
  omega

/-- The object with a given word. -/
theorem of_prefixCode {w : Γ.ι → List Bool} (h : Lng Γ V T M w) (e : ∀ i, w i = (enc (a i)).prefixCode) :
    Lng Γ V T M a := by
  refine h.toVal.rewrite (c := 1) (fun i => ?_) (.ends (.unpackBits 2 0 w (fun _ => rfl) .refl) fun _ => by stacks [e])
  have := length_lt_leafCount (w i)
  have := (enc (a i)).length_prefixCode
  rw [← e] at this
  unfold leafCount at *
  omega

end QL.Lng
