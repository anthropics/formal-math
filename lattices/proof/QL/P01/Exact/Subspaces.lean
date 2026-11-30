/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Subspaces
public import QL.Data.Matrix.F2
import QL.Data.ZModule.Hermite

/-! # The subspaces of `𝔽₂^δ`, one at a time

Construction 24.6, part 1, enumerates the subspaces `0 ≠ S ⊊ 𝔽₂^δ` in the lexicographic order of their bases in reduced
row echelon form. A basis is written as a square matrix, with zero rows at the bottom, and read row by row. -/

public section

namespace QL.Echelon

open Matrix

variable {δ : ℕ}

/-- The bases of the subspaces `0 ≠ S ⊊ 𝔽₂^δ`, in the lexicographic order. -/
@[expose] noncomputable def proper (δ : ℕ) : List (Mat δ) := after 0

/-- The matrix that agrees with `A` before the position `p`, has the entry `1` there, and zeros after it. -/
@[expose] def cut (A : Mat δ) (p : Fin δ × Fin δ) : Mat δ := fun i j =>
  if toLex (i, j) < toLex p then A i j else if (i, j) = p then 1 else 0

open Classical in
/-- The next matrix in reduced row echelon form: the last entry `0` that can be raised is raised. -/
@[expose] noncomputable def next (A : Mat δ) : Option (Mat δ) :=
  ((List.finRange δ ×ˢ List.finRange δ).reverse.find? fun p =>
    A p.1 p.2 = 0 ∧ (cut A p).IsReducedRowEchelon).map (cut A)

/-- The next such matrix other than the unit matrix, which stands for the whole space. -/
@[expose]
noncomputable def nextProper (A : Mat δ) : Option (Mat δ) := (next A).bind fun B => if B = 1 then next B else some B

theorem mem_after {A B : Mat δ} : B ∈ after A ↔ B.IsReducedRowEchelon ∧ B ≠ 1 ∧ key A < key B := by
  simp [after]

theorem mem_proper {A : Mat δ} : A ∈ proper δ ↔ A.IsReducedRowEchelon ∧ A ≠ 0 ∧ A ≠ 1 := by
  have : key 0 ≤ key A := Pi.toLex_monotone fun p => by simp
  rw [proper, mem_after, show key 0 < key A ↔ A ≠ 0 from this.lt_iff_ne'.trans key_injective.ne_iff,
    and_comm (a := A ≠ 1)]

theorem pairwise_after (A : Mat δ) : (after A).Pairwise fun B C => key B < key C :=
  letI := LinearOrder.lift' key (key_injective (δ := δ))
  (Finset.sortedLT_sort _).pairwise

theorem nodup_after (A : Mat δ) : (after A).Nodup :=
  (pairwise_after A).imp fun h e => h.ne (congrArg key e)

theorem isReducedRowEchelon_zero : (0 : Mat δ).IsReducedRowEchelon :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ h => (h.2 rfl).elim, fun _ _ _ _ _ => rfl⟩

theorem isReducedRowEchelon_one : (1 : Mat δ).IsReducedRowEchelon := by
  have lead {i c : Fin δ} (h : (1 : Mat δ).IsLeadingEntry i c) : i = c := by_contra fun e => h.2 (one_apply_ne e)
  refine ⟨fun i k l j hj => one_apply_ne ?_, fun i c h => lead h ▸ one_apply_eq i,
    fun i k c l h => one_apply_ne (lead h ▸ l.ne)⟩
  rintro rfl
  simpa using hj i l

private theorem key_lt_iff {A B : Mat δ} : key A < key B ↔ ∃ p : Fin δ × Fin δ,
    (∀ i j, toLex (i, j) < toLex p → A i j = B i j) ∧ A p.1 p.2 = 0 ∧ B p.1 p.2 = 1 := by
  have (a b : ZMod 2) : a.val < b.val ↔ a = 0 ∧ b = 1 := by revert a b; decide
  exact ⟨fun ⟨p, h, l⟩ => ⟨ofLex p, fun i j hp => ZMod.val_injective 2 (h _ hp), (this ..).1 l⟩,
    fun ⟨p, h, l⟩ => ⟨toLex p, fun q hq => congrArg ZMod.val (h _ _ hq), (this ..).2 l⟩⟩

private theorem cut_of_lt {A : Mat δ} {p : Fin δ × Fin δ} {i j : Fin δ} (h : toLex (i, j) < toLex p) :
    cut A p i j = A i j := ite_eq_left h

private theorem cut_self (A : Mat δ) (p : Fin δ × Fin δ) : cut A p p.1 p.2 = 1 := by simp [cut]

/-- A matrix stays in reduced row echelon form when the entries after an entry `1` are set to zero. -/
private theorem isReducedRowEchelon_cut {C : Mat δ} (hC : C.IsReducedRowEchelon) {p : Fin δ × Fin δ}
    (h : C p.1 p.2 = 1) : (cut C p).IsReducedRowEchelon := by
  have eq (i j) : cut C p i j = if toLex (i, j) ≤ toLex p then C i j else 0 := by
    rcases lt_trichotomy (toLex (i, j)) (toLex p) with l | l | l
    · rw [cut_of_lt l, ite_eq_left l.le]
    · obtain rfl : (i, j) = p := l
      simpa [cut] using h.symm
    · rw [cut, ite_eq_right l.not_gt, ite_eq_right (show (i, j) ≠ p from l.ne'), ite_eq_right l.not_ge]
  have lead {i c} (h : (cut C p).IsLeadingEntry i c) : C.IsLeadingEntry i c ∧ toLex (i, c) ≤ toLex p := by
    have hc : toLex (i, c) ≤ toLex p := by_contra fun e => h.2 (by rw [eq, ite_eq_right e])
    refine ⟨⟨fun j hj => ?_, by simpa [eq, hc] using h.2⟩, hc⟩
    simpa [eq, (show toLex (i, j) < toLex (i, c) from .right i hj).le.trans hc] using h.1 j hj
  refine ⟨fun i k l j hj => ?_, fun i c h => ?_, fun i k c l h => ?_⟩
  · rw [eq]
    refine ite_eq_right_iff.2 fun hk => hC.isRowEchelon l fun a ha => ?_
    simpa [eq, (show toLex (i, a) < toLex (k, j) from .left a j l).le.trans hk] using hj a ha
  · rw [eq, ite_eq_left (lead h).2, hC.eq_one (lead h).1]
  · rw [eq, hC.eq_zero l (lead h).1, ite_self]

private theorem exists_cut_le {A C : Mat δ} (hC : C.IsReducedRowEchelon) (h : key A < key C) :
    ∃ p, (A p.1 p.2 = 0 ∧ (cut A p).IsReducedRowEchelon) ∧ key (cut A p) ≤ key C := by
  obtain ⟨p, h, h0, h1⟩ := key_lt_iff.1 h
  have : cut A p = cut C p := Matrix.ext fun i j => if_ctx_congr Iff.rfl (h i j) fun _ => rfl
  refine ⟨p, ⟨h0, this ▸ isReducedRowEchelon_cut hC h1⟩, this ▸ Pi.toLex_monotone fun q => ?_⟩
  simp only [cut]
  split_ifs with _ e
  · rfl
  · rw [← h1, ← e]
  · simp

private theorem next_eq_none {A C : Mat δ} (h : next A = none) (hC : C.IsReducedRowEchelon) : ¬key A < key C :=
  fun l => by
    obtain ⟨p, hp, -⟩ := exists_cut_le hC l
    simpa [hp] using List.find?_eq_none.1 (Option.map_eq_none_iff.1 h) p (by cases p; simp)

private theorem next_eq_some {A B : Mat δ} (h : next A = some B) : B.IsReducedRowEchelon ∧ key A < key B ∧
    ∀ C : Mat δ, C.IsReducedRowEchelon → key A < key C → key B ≤ key C := by
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hq, l₁, l₂, e, h₁⟩ := List.find?_eq_some_iff_append.1 hq
  simp only [decide_eq_true_eq] at hq
  refine ⟨hq.2, key_lt_iff.2 ⟨q, fun _ _ h => (cut_of_lt h).symm, hq.1, cut_self ..⟩, fun C hC l => ?_⟩
  obtain ⟨p, hp, le⟩ := exists_cut_le hC l
  have sorted : (List.finRange δ ×ˢ List.finRange δ).reverse.Pairwise fun p q => toLex q < toLex p :=
    List.pairwise_reverse.2 <| List.pairwise_flatMap.2
      ⟨fun a _ => List.pairwise_map.2 ((List.pairwise_lt_finRange δ).imp (Prod.Lex.right a)),
        (List.pairwise_lt_finRange δ).imp fun l => by simp [Prod.Lex.toLex_lt_toLex, l]⟩
  have mem : p ∈ l₁ ++ q :: l₂ := e ▸ by cases p; simp
  rcases List.mem_append.1 mem with m | m
  · simpa [hp] using h₁ p m
  rcases List.mem_cons.1 m with rfl | m
  · exact le
  have lt := (List.pairwise_cons.1 (List.pairwise_append.1 (e ▸ sorted)).2.1).1 p m
  exact le_trans (key_lt_iff.2 ⟨p, fun i j h => by rw [cut_of_lt h, cut_of_lt (h.trans lt)],
    (cut_of_lt lt).trans hp.1, cut_self ..⟩).le le

private theorem mem_after_of_next {A B C : Mat δ} (h : next A = some B) :
    C ∈ after A ↔ C = B ∧ B ≠ 1 ∨ C ∈ after B := by
  obtain ⟨hB, l, min⟩ := next_eq_some h
  simp only [mem_after]
  refine ⟨fun ⟨hC, h1, lC⟩ => (min C hC lC).eq_or_lt.imp (fun e => ?_) fun l => ⟨hC, h1, l⟩, ?_⟩
  · obtain rfl := key_injective e
    exact ⟨rfl, h1⟩
  · rintro (⟨rfl, h1⟩ | ⟨hC, h1, lC⟩)
    exacts [⟨hB, h1, l⟩, ⟨hC, h1, l.trans lC⟩]

private theorem after_eq_next (A : Mat δ) :
    after A = (next A).elim [] fun B => if B = 1 then after B else B :: after B := by
  have : Std.Irrefl fun B C : Mat δ => key B < key C := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun B C : Mat δ => key B < key C := ⟨fun _ _ h h' => (h.asymm h').elim⟩
  rcases h : next A with _ | B
  · exact List.eq_nil_iff_forall_not_mem.2 fun C hC => next_eq_none h (mem_after.1 hC).1 (mem_after.1 hC).2.2
  refine (pairwise_after A).eq_of_mem_iff ?_ fun C => (mem_after_of_next h).trans ?_ <;>
    rw [Option.elim_some] <;> split_ifs with h1
  · exact pairwise_after B
  · exact List.pairwise_cons.2 ⟨fun C hC => (mem_after.1 hC).2.2, pairwise_after B⟩
  all_goals simp [h1]

/-- The enumeration goes one at a time: `nextProper` gives the first matrix after `A`. -/
theorem after_eq (A : Mat δ) : after A = (nextProper A).elim [] fun B => B :: after B := by
  rw [after_eq_next, nextProper]
  rcases next A with _ | B
  · rfl
  rcases eq_or_ne B 1 with rfl | h1
  · rw [Option.elim_some, Option.bind_some, ite_eq_left rfl, ite_eq_left rfl, after_eq_next]
    rcases h : next (1 : Mat δ) with _ | C
    · rfl
    · exact ite_eq_right fun e => (next_eq_some h).2.1.ne' (congrArg key e)
  · simp [h1]

theorem head?_after (A : Mat δ) : (after A).head? = nextProper A := by
  rw [after_eq]
  cases nextProper A <;> rfl

theorem after_of_head? {A B : Mat δ} (h : (after A).head? = some B) : after A = B :: after B := by
  rw [after_eq, ← head?_after, h, Option.elim_some]

/-- For `δ ≥ 2` there is such a subspace. -/
theorem proper_ne_nil (h : 2 ≤ δ) : proper δ ≠ [] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  refine List.ne_nil_of_mem (a := cut 1 (0, 0)) (mem_proper.2
    ⟨isReducedRowEchelon_cut isReducedRowEchelon_one (one_apply_eq _), fun e => ?_, fun e => ?_⟩)
  · simpa [cut] using congrFun₂ e 0 0
  · simpa [cut, Prod.Lex.toLex_lt_toLex] using congrFun₂ e 1 1

end QL.Echelon

/-! ## Polynomial time -/

namespace QL.Poly

open Matrix Echelon

variable {Γ : Ctx} {D : Γ.ι → ℕ} {A : ∀ i, Mat (D i)}

private theorem isReducedRowEchelon_iff {δ} (A : Mat δ) : A.IsReducedRowEchelon ↔
    A.IsRowEchelon ∧ ∀ i c, A.IsLeadingEntry i c → A i c = 1 ∧ ∀ k < i, A k c = 0 := by
  refine ⟨fun h => ⟨h.1, fun _ _ leading => ⟨h.2 leading, fun _ lt => h.3 lt leading⟩⟩, fun ⟨echelon, h⟩ => ?_⟩
  exact ⟨echelon, fun _ _ leading => (h _ _ leading).1, fun _ _ _ lt leading => (h _ _ leading).2 _ lt⟩

private theorem leafCount_mat {δ} (A B : Mat δ) : QL.leafCount B ≤ QL.leafCount A * 3 :=
  leafCount_fun_le_mul (f := A.row) (g := B.row) fun _ => leafCount_vec ..

@[poly] theorem isReducedRowEchelon (hA : Poly Γ A) : Poly Γ fun i => (A i).IsReducedRowEchelon := by
  simp only [isReducedRowEchelon_iff, IsRowEchelon, IsLeadingEntry]
  poly

@[poly] theorem echelon_cut {p : ∀ i, Fin (D i) × Fin (D i)} (hA : Poly Γ A) (hp : Poly Γ p) :
    Poly Γ fun i => Echelon.cut (A i) (p i) := by
  refine resize ?_ ((hA.leafCount.mul (.const 3)).of_le fun i => leafCount_mat ..)
  refine matrix_ext hA.enum_of_matrix hA.enum_of_matrix ?_
  simp only [Echelon.cut, Prod.Lex.toLex_lt_toLex, Prod.ext_iff, Fin.ext_iff]
  poly

@[poly] theorem echelon_next (hA : Poly Γ A) : Poly Γ fun i => next (A i) := by
  have indices : Poly Γ fun i => List.finRange (D i) := hA.enum_of_matrix
  have bound : PBd Γ fun i => QL.leafCount (A i) * 3 + 2 := by poly
  refine resize (by poly [next]) (bound.of_le fun i => ?_)
  cases next (A i) with
  | none => exact Nat.le_add_left ..
  | some B => exact (Nat.add_comm ..).trans_le (Nat.add_le_add_right (leafCount_mat _ B) 2)

@[poly] theorem nextProper (hA : Poly Γ A) : Poly Γ fun i => nextProper (A i) := by
  poly [Echelon.nextProper]

end QL.Poly
