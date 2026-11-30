/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Fin
import QL.Comb.List.Basic

/-! # Polynomial time: lists with counts and positions in binary -/

public section

namespace QL.Poly

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {a : ∀ i, α i}
  {l : ∀ i, List (α i)} {m n : Γ.ι → ℕ}

/-! ## Positions -/

@[poly] theorem list_length (hl : Poly Γ l) : Poly Γ fun i => (l i).length := PolyU.toPoly hl.un_length

@[poly] theorem list_take (hn : Poly Γ n) (hl : Poly Γ l) : Poly Γ fun i => (l i).take (n i) := by
  exact (list_take_un (hn.un_min_right hl.un_length) hl).congr fun _ => List.take_eq_take_min.symm

@[poly] theorem list_drop (hn : Poly Γ n) (hl : Poly Γ l) : Poly Γ fun i => (l i).drop (n i) := by
  exact (list_drop_un (hn.un_min_right hl.un_length) hl).congr fun _ => List.drop_eq_drop_min.symm

@[poly] theorem list_getElem? (hl : Poly Γ l) (hn : Poly Γ n) : Poly Γ fun i => (l i)[n i]? :=
  (hn.list_drop hl).list_head?.congr (by simp)

@[poly] theorem list_getD (hl : Poly Γ l) (hn : Poly Γ n) (ha : Poly Γ a) : Poly Γ fun i => (l i).getD (n i) (a i) :=
  (hl.list_getElem? hn).option_getD ha

@[poly] theorem list_getElem {h : ∀ i, n i < (l i).length} (hl : Poly Γ l) (hn : Poly Γ n) :
    Poly Γ fun i => (l i)[n i]'(h i) :=
  ((hl.list_getElem? hn).option_get (h := by simpa using h)).congr (by simp)

@[poly] theorem list_get_apply {j : ∀ i, Fin (l i).length} (hl : Poly Γ l) (hj : Poly Γ j) :
    Poly Γ fun i => (l i).get (j i) := hl.list_getElem (h := fun i => (j i).2) hj

@[poly]
theorem list_getElem_fin {j : ∀ i, Fin (n i)} {h : ∀ i, (j i).1 < (l i).length} (hl : Poly Γ l) (hj : Poly Γ j) :
    Poly Γ fun i => (l i)[j i]'(h i) := hl.list_getElem (h := h) hj

@[poly] theorem list_set (hl : Poly Γ l) (hn : Poly Γ n) (ha : Poly Γ a) : Poly Γ fun i => (l i).set (n i) (a i) := by
  poly [List.set_eq_take_append_cons_drop, hn.nat_succ]

/-- The first `n i` members of a list that is continued by `a i`. -/
theorem list_pad (hn : PolyU Γ n) (hl : Poly Γ l) (ha : Poly Γ a) :
    Poly Γ fun i => List.ofFn fun k : Fin (n i) => (l i).getD k (a i) :=
  (list_takeD hn hl ha).congr fun _ => List.map_getD_range.symm.trans (List.map_range_eq_ofFn ..)

/-! ## Ranges -/

private theorem count_up (hn : PolyU Γ n) : Poly Γ fun i => List.range (n i) :=
  (list_seq (fun _ j => j) (fun _ _ => Nat.succ) hn (const 0) (fun _ _ _ => rfl)
    (var.snd.resize_small (Small.nat_le_of_bd hn.bd).weaken fun p => (p.2.2.2.trans_lt p.2.2.1).le).nat_succ
    ((Small.nat_le_of_bd hn.bd).mono fun _ _ ⟨_, le, e⟩ => e ▸ le)).congr (by simp)

@[poly, extract_inline, extract_light]
theorem list_range (hn : PolyU Γ n) : Poly Γ fun i => List.range (n i) :=
  (count_up hn).resize_small ((Small.nat_le_of_bd hn.bd).list hn.bd) fun i => by simpa using fun _ h => h.le

@[poly] theorem list_range' (hm : Poly Γ m) (hn : PolyU Γ n) : Poly Γ fun i => List.range' (m i) (n i) := by
  have member : Small Γ (fun _ => ℕ) fun i j => j ∈ List.range (n i) :=
    (Small.nat_le_of_bd hn.bd).mono fun _ _ h => (List.mem_range.1 h).le
  exact (list_map_small (f := fun i j => m i + j) (list_range hn) (hn.bd.of_le (by simp)) member (by poly)).congr
    fun _ => List.range'_eq_map_range.symm

@[poly] theorem list_finRange (hn : PolyU Γ n) : Poly Γ fun i => List.finRange (n i) :=
  (list_range hn).of_enc fun _ => by rw [← List.map_coe_finRange_eq_range, enc_map_finVal]

@[poly] theorem list_ofFn {f : ∀ i, Fin (n i) → α i} (hn : PolyU Γ n)
    (hf : Poly (Γ.ext (fun i => Fin (n i)) fun _ _ => True) fun p => f p.1 p.2.1) :
    Poly Γ fun i => List.ofFn (f i) := by
  exact ((list_finRange hn).list_map_small (hn.bd.of_le (by simp)) ((Small.fin hn.bd).mono fun _ _ _ => trivial)
    (by poly)).congr fun _ => List.ofFn_eq_map.symm

@[poly] theorem list_zipIdx (hl : Poly Γ l) (hn : Poly Γ n) : Poly Γ fun i => (l i).zipIdx (n i) := by
  exact (hl.list_zip (hn.list_range' hl.un_length)).congr fun _ => List.zipIdx_eq_zip_range'.symm

@[poly] theorem list_mapIdx {f : ∀ i, ℕ → α i → β i} (hl : Poly Γ l)
    (hf : Poly (Γ.ext (fun i => ℕ × α i) fun i p => (l i)[p.1]? = .some p.2) fun p => f p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => (l i).mapIdx (f i) :=
  (list_map (f := fun i p => f i p.2 p.1) (hl.list_zipIdx (const 0))
    (hf.extSwap fun _ _ => List.mem_zipIdx_iff_getElem?.1)).congr fun _ => List.mapIdx_eq_zipIdx_map.symm

@[poly] theorem nat_forall_lt {T : Γ.ι → ℕ → Prop} (hn : PolyU Γ n)
    (hT : Poly (Γ.ext (fun _ => ℕ) fun i j => j < n i) fun p => T p.1 p.2.1) : Poly Γ fun i => ∀ j < n i, T i j :=
  (list_forall (P := T) (list_range hn) (hT.extMono (by simp))).congr (by simp)

@[poly] theorem nat_exists_lt {T : Γ.ι → ℕ → Prop} (hn : PolyU Γ n)
    (hT : Poly (Γ.ext (fun _ => ℕ) fun i j => j < n i) fun p => T p.1 p.2.1) : Poly Γ fun i => ∃ j < n i, T i j :=
  (list_exists (P := T) (list_range hn) (hT.extMono (by simp))).congr (by simp)

/-! ## Counting and searching -/

section
variable {q : ∀ i, α i → Bool} (hl : Poly Γ l) (hq : Poly (Γ.ext α fun i x => x ∈ l i) fun p => q p.1 p.2.1)
include hl hq

@[poly] theorem list_countP : Poly Γ fun i => (l i).countP (q i) := PolyU.toPoly (hl.un_countP hq)

@[poly] theorem list_findIdx : Poly Γ fun i => (l i).findIdx (q i) := PolyU.toPoly (hl.un_findIdx hq)

end

section
variable [∀ i, Enc.Injective (α i)] [∀ i, BEq (α i)] [∀ i, LawfulBEq (α i)]

@[poly] theorem list_count (ha : Poly Γ a) (hl : Poly Γ l) : Poly Γ fun i => (l i).count (a i) :=
  PolyU.toPoly (ha.un_count hl)

@[poly] theorem list_idxOf (ha : Poly Γ a) (hl : Poly Γ l) : Poly Γ fun i => (l i).idxOf (a i) :=
  PolyU.toPoly (ha.un_idxOf hl)

end

end QL.Poly
