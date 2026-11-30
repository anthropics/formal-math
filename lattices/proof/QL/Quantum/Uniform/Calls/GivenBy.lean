/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Staged.QForms
public import QL.Quantum.Stages.Trial
public import QL.Quantum.Uniform.Staged.QStg
public import QL.Quantum.Stages.Rules.Forms

/-! # Values that a classical circuit computes, step by step, and that are uncomputed by its inverse -/

public section

namespace QL

namespace Staged

variable {A B K : Type}

private theorem mat_seq_congr {D D' : Staged A K} {E E' : Staged K B} (h : D.mat = D'.mat) (h' : E.mat = E'.mat) :
    (D ⨾ E).mat = (D' ⨾ E').mat := by rw [mat, mat, h, h']

/-- The circuit writes `v` into fresh qubits. -/
@[expose] def Yields (D : Staged Unit K) (v : K) : Prop := D.mat = (map fun _ => v).mat

namespace Yields

variable {D : Staged Unit K} {v : K}

theorem apply [DecidableEq K] (h : D.Yields v) (k : K) : D.mat k () = if k = v then 1 else 0 := by
  rw [h, mat_map, Crypto.funMatrix_apply]

theorem of_apply [DecidableEq K] (h : ∀ k, D.mat k () = if k = v then 1 else 0) : D.Yields v := by
  ext k u
  rw [h, mat_map, Crypto.funMatrix_apply]

theorem mat_seq (h : D.Yields v) (E : Staged K A) (a : A) : (D ⨾ E).mat a () = E.mat a v := by
  classical
  refine (finsum_eq_single _ v fun k ne => ?_).trans ?_ <;> simp [h.apply, *]

theorem value [Enc K] (v : K) : (writes (fun _ => v) id).Yields v := mat_seq_holds ..

theorem given [Enc A] {a : A} {C : A → Staged Unit K} (h : (C a).Yields v) : (given a C).Yields v :=
  (mat_given ..).trans h

theorem appending {D : ℕ → List K → Staged Unit K} {v : ℕ → K} (h : ∀ k, (D k ((List.range k).map v)).Yields (v k)) :
    ∀ n, (appending D n).Yields ((List.range n).map v)
  | 0 => rfl
  | k + 1 => by
    classical
    refine of_apply fun l => ?_
    rw [Staged.appending, (appending h k).mat_seq, mat_map_seq, List.range_succ, List.map_append]
    refine (finsum_eq_single _ ((List.range k).map v, v k) fun ⟨earlier, entry⟩ ne => ?_).trans ?_
    · by_cases same : earlier = (List.range k).map v
      · simp_all [Ket.ctl, (h k).apply]
      · simp [Ket.ctl, same]
    · simp [Ket.ctl, (h k).apply, Crypto.funMatrix_apply]

theorem mat_givenBy (h : D.Yields v) (C : K → Staged A B) : (givenBy D C).mat = (C v).mat := by
  classical
  have first {X : Type} : (onFst fun _ : X => D).mat = (map fun x => (v, x.2)).mat := by
    ext ⟨k, x⟩ ⟨_, y⟩
    simp [Ket.ctl, h.apply, Crypto.funMatrix_apply, ← ite_and, and_comm]
  have last : ((onFst fun _ : B => D).adj ⨾ (map ((), ·)).adj).mat = (map (v, ·)).adj.mat := by
    rw [mat_seq_adj_map, mat_adj, first]
    ext
    simp [Crypto.funMatrix_apply]
  rw [givenBy, mat_map_seq, mat_seq_congr first rfl, mat_map_seq, mat_seq_congr rfl last, mat_seq_adj_map, mat_onSnd]
  ext
  simp [Ket.ctl]

theorem givenBy (h : D.Yields v) {C : K → Staged Unit A} {a : A} (h' : (C v).Yields a) : (givenBy D C).Yields a :=
  (h.mat_givenBy C).trans h'

theorem hasLaw (h : D.Yields v) : (Trial.born D id).HasLaw (.pure v) := .of_tsum fun f => by
  classical
  change _ = ∑' k : K, .ofReal (‖D.mat k ()‖ ^ 2) * f k
  rw [tsum_eq_single v fun _ ne => by simp [ne], tsum_eq_single v fun _ ne => by simp [h.apply, ne]]
  simp [h.apply]

end Yields

end Staged

namespace QStg

variable {Q : QCtx} {rev : Prop} {A B K : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc (K j)]
  {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} [Phase] [Extra]

private theorem constant [∀ j, Enc.Injective (K j)] (hQ : Q.Ok) {v : ∀ j, K j} (hv : Poly Q.all v) :
    QStg Q rev ⊤ (fun j k => k = v j) fun j => .map fun _ : Unit => v j :=
  map hQ .unit (.of_small hv.small) (fun _ _ => ()) hv.weaken (.const ()) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    fun _ _ _ e => ⟨(), trivial, fun _ => by simp [e]⟩

omit [Phase] [Extra] in
/-- The reverse of a list with an appended entry is not empty. -/
private theorem reverse_ne_nil {α : Type} {l l' : List α} {a : α} (h : l ++ [a] = l') : l'.reverse ≠ [] := by
  simp [← h]

omit [Phase] [Extra] in
/-- The head of the reverse of a list is its last entry. -/
private theorem head_reverse_eq {α : Type} {l : List α} (h : l.reverse ≠ []) (d : α) :
    l.reverse.head h = l.getLastD d := by
  cases l using List.reverseRecOn <;> simp at h ⊢

omit [Phase] [Extra] in
/-- A list with an appended entry lists `v 0, …, v k` iff the list is `v 0, …, v (k - 1)` and the entry is `v k`. -/
private theorem append_eq_range_succ {α : Type} (v : ℕ → α) (k : ℕ) (x : List α × α) :
    x.1 ++ [x.2] = (List.range (k + 1)).map v ↔ x = ((List.range k).map v, v k) := by
  simp [List.range_succ, Prod.ext_iff]

/-- A value is written into fresh qubits. -/
theorem value [∀ j, Enc.Injective (K j)] (hQ : Q.Ok) {v : ∀ j, K j} (hv : Poly Q.all v) :
    QStg Q rev ⊤ (fun j k => k = v j) fun j => .writes (fun _ : Unit => v j) id :=
  (constant hQ hv).writes [] fun _ _ _ => rfl

/-- P01 Convention A.9, Classical computations: the circuit `D` computes `v`, step by step. -/
theorem givenBy {v : ∀ j, K j} {D : ∀ j, Staged Unit (K j)} {C : ∀ j, K j → Staged (A j) (B j)}
    (hD : QStg Q True ⊤ (fun j k => k = v j) D)
    (h : Poly (Q.ext K fun j k => k = v j).all (fun p => v p.1) →
      QStg (Q.ext K fun j k => k = v j) rev (fun p => P p.1) (fun p => P' p.1) fun p => C p.1 (v p.1)) :
    QStg Q rev P P' fun j => .givenBy (D j) (C j) :=
  have inner : QStg (Q.ext K fun j k => k = v j) rev (fun p => P p.1) (fun p => P' p.1) fun p => C p.1 p.2.1 :=
    (h (Poly.var.congr fun p => p.2.2)).congr fun p => by rw [p.2.2]
  have occ {X : Q.all.ι → Type} [∀ j, Enc (X j)] {R : ∀ j, X j → Prop}
      (o : (Q.ext K fun j k => k = v j).Occ (fun p => X p.1) fun p => R p.1) : Q.Occ X R :=
    ⟨(hD.tgt.small.bind o.small).mono fun j _ mem => ⟨v j, rfl, mem⟩, fun j => o.inj ⟨j, v j, rfl⟩⟩
  have hA := occ inner.src
  have hB := occ inner.tgt
  have blank {X : Q.all.ι → Type} [∀ j, Enc (X j)] {R : ∀ j, X j → Prop} (hX : Q.Occ X R) :
      QStg Q True R (fun j x => (⊤ : Unit → Prop) x.1 ∧ R j x.2) fun _ => .map ((), ·) :=
    map hD.ok hX (QCtx.Occ.unit.prod hX) (fun _ => Prod.snd) (Poly.unit.mk .var) Poly.var.snd (fun _ _ _ => rfl)
      (fun _ _ o => ⟨trivial, o⟩) fun _ _ x o => ⟨x.2, o.2, fun _ => by simp [Prod.ext_iff]⟩
  (blank hA).oneWay.seq ((hD.first hA).oneWay.seq ((onSnd (P := fun j _ => P j) (P' := fun j _ => P' j) hD.ok hD.tgt
    inner).seq ((hD.first hB).adj.seq (blank hB).adj)))

/-- Polynomially many rounds; the round `k` writes `v j k`. -/
theorem appending [∀ j, Enc.Injective (K j)] {n : Q.par.ι → ℕ} {v : ∀ j, ℕ → K j}
    {D : ∀ j, ℕ → List (K j) → Staged Unit (K j)} (hQ : Q.Ok) (hn : PolyU Q.par n)
    (small : Small Q.all K fun j o => ∃ k < n (Q.π j), o = v j k)
    (h : Small (Q.round n).all _ (fun p e => e = (List.range p.2.1.n).map (v p.1)) →
      QStg ((Q.round n).ext _ fun p e => e = (List.range p.2.1.n).map (v p.1)) rev ⊤
        (fun p o => o = v p.1.1 p.1.2.1.n) fun p => D p.1.1 p.1.2.1.n p.2.1) :
    QStg Q rev ⊤ (fun j e => e = (List.range (n (Q.π j))).map (v j)) fun j => .appending (D j) (n (Q.π j)) := by
  have ok := hQ.round n
  have entries (c : ℕ) (le : c ≤ 1) : (Q.round n).Occ (fun p => List (K p.1)) fun p e =>
      e = (List.range (p.2.1.n + c)).map (v p.1) := by
    refine .of_small ((small.list (hQ.pbd hn.bd)).weaken.mono ?_)
    rintro p _ rfl
    have : p.2.1.n < n (Q.π p.1) := p.2.2
    exact ⟨by simp; omega, List.forall_mem_map.2 fun k hk => ⟨k, by have := List.mem_range.1 hk; omega, rfl⟩⟩
  have before := entries 0 zero_le_one
  have writing := onSnd (Q := Q.round n) (P := fun _ _ => ⊤) (P' := fun p _ o => o = v p.1 p.2.1.n)
    (E := fun p => D p.1 p.2.1.n) ok before (h before.small)
  have fresh := map (rev := rev) (f := fun _ e => (e, ())) ok before writing.src (fun _ => Prod.fst) (Poly.var.mk .unit)
    Poly.var.fst (fun _ _ _ => rfl) (fun _ _ o => ⟨o, trivial⟩)
    fun _ _ x o => ⟨x.1, o.1, fun _ => by simp [Prod.ext_iff]⟩
  refine chain (R := fun j k e => e = (List.range k).map (v j))
    (V := fun j k => .seq (.map (·, ())) (.seq (.onSnd (D j k)) (.map fun p => p.1 ++ [p.2]))) hn (fun _ _ => rfl)
    (constant hQ .nil) (fresh.seq (writing.seq (map ok writing.tgt (entries 1 le_rfl)
      (fun p e => (e.dropLast, e.getLastD (v p.1 p.2.1.n))) (Poly.var.fst.list_append (Poly.var.snd.cons .nil)) ?_
      (by simp) ?_ ?_)))
  · refine (Poly.var.list_dropLast.mk (Poly.var.list_reverse.list_head (h := ?_))).congr ?_
    · intro p
      obtain ⟨_, -, appended⟩ := p.2.2
      exact reverse_ne_nil appended
    · exact fun _ => congrArg (_, ·) (head_reverse_eq ..)
  · rintro _ _ ⟨earlier, last⟩
    exact (append_eq_range_succ ..).2 (Prod.ext earlier last)
  · rintro - p _ rfl
    exact ⟨(_, _), ⟨rfl, rfl⟩, fun _ => append_eq_range_succ ..⟩

end QStg

end QL
