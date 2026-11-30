/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Uniform.Rules

/-! # A long circuit under the control of a short register; steps on the first two cells -/

public section

namespace QL.LStgX

open Crypto Matrix Staged

variable {Q : QCtx} {rev : Prop} {Z : Q.par.ι → Reach} {H N e g : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞}
  {A B K : Q.all.ι → Type}
  {α : ∀ j, Lay (A j)} {β : ∀ j, Lay (B j)} [Extra]

theorem top [Sockets] {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} {C : ∀ j, Staged (A j) (B j)}
    (h : LStgX Q rev Z H N S e α P β P' C) (src : ∀ j a, P j a) (tgt : ∀ j b, P' j b) :
    LStgX Q rev Z H N S e α ⊤ β ⊤ C := by
  obtain rfl : P = ⊤ := funext₂ fun j a => eq_true (src j a)
  obtain rfl : P' = ⊤ := funext₂ fun j b => eq_true (tgt j b)
  exact h

/-- The controlling register lies in the first cell. -/
theorem onSnd [Sockets] [∀ j, Enc (K j)] [∀ j, Enc.Injective (K j)] [∀ j, Nonempty (K j)]
    {C : ∀ j, K j → Staged (A j) (B j)} (hQ : Q.Fine) (hK : Q.Reg K)
    (h : LStgX (Q.reg K) rev Z H N S e (fun p => α p.1) ⊤ (fun p => β p.1) ⊤ fun p => C p.1 p.2.1) :
    LStgX Q rev Z H N S (fun i => e i + 1) (fun j => Lay.cell.prod (α j)) ⊤ (fun j => Lay.cell.prod (β j)) ⊤
      fun j => .onSnd (C j) := by
  let some j : (Q.reg K).all.ι := ⟨j, Classical.arbitrary _, trivial⟩
  have main := (ctl (A := fun j _ => A j) (B := fun j _ => B j) (α := fun j _ => α j) (β := fun j _ => β j)
    (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) hQ (.of_small hK) (fun j => ⟨(some j).2.1, trivial⟩) h
    (fun _ _ _ => ⟨le_rfl, rfl⟩) (fun _ _ _ => ⟨le_rfl, rfl⟩)
    fun j => ⟨h.src_le (some j), h.tgt_le (some j)⟩).top (fun _ _ => ⟨trivial, trivial⟩) fun _ _ => ⟨trivial, trivial⟩
  have cells {A : Type} {α : Lay A} (inj : α.InjOn ⊤) (j) : ((Lay.cell (A := K j)).prod α).InjOn ⊤ :=
    ((Lay.inj_cell.injOn ⊤).prod inj).mono fun _ _ => ⟨trivial, trivial⟩
  have work {A : Type} (α : Lay A) j (c : K j) a k i :
      (decide (k < (Lay.cell.prod α : Lay (K j × A)).w) && (Lay.cell.prod α).work (c, a) k i) =
        (decide (k < α.w + 1) && (Lay.sigma α.w α.g fun _ => α).work ⟨c, a⟩ k i) := by
    rcases k with _ | k
    · simp [Lay.prod, Lay.sigma, Lay.cell]
    · by_cases h : k < α.w <;> simp [Lay.prod, Lay.sigma, Lay.cell, h, Nat.add_comm 1]
  have enter : LStgX Q rev Z (fun _ => 0) N S _ (fun j => Lay.cell.prod (α j)) ⊤ _ ⊤
      fun j => .map fun p : K j × A j => (⟨p.1, p.2⟩ : Σ _ : K j, A j) :=
    recast hQ main.win (fun j => Lay.Agree.on ⟨Nat.zero_add _, fun _ => work _ j _ _, fun _ _ _ => rfl⟩ _)
      (fun j => ⟨(Nat.add_comm ..).trans_le (main.src_le j), cells (h.src_inj (some j)) j⟩)
      (fun j => ⟨main.src_le j, main.src_inj j⟩) (fun _ _ _ => trivial)
      fun _ _ b _ => ⟨(b.1, b.2), trivial, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩
  have leave : LStgX Q rev Z (fun _ => 0) N S _ _ ⊤ (fun j => Lay.cell.prod (β j)) ⊤
      fun j => .map fun p : Σ _ : K j, B j => (p.1, p.2) :=
    recast hQ main.win
      (fun j => Lay.Agree.on ⟨(Nat.zero_add _).symm, fun _ _ _ => (work _ j ..).symm, fun _ _ _ => rfl⟩ _)
      (fun j => ⟨main.tgt_le j, main.tgt_inj j⟩)
      (fun j => ⟨(Nat.add_comm ..).trans_le (main.tgt_le j), cells (h.tgt_inj (some j)) j⟩) (fun _ _ _ => trivial)
      fun _ _ b _ => ⟨⟨b.1, b.2⟩, trivial, fun _ => ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩⟩
  exact (enter.seq (main.seq leave)).mono (fun _ => (Nat.zero_add _).le) (fun _ => le_rfl) fun _ => le_rfl

variable {R X Y : Q.all.ι → Type} [∀ j, Enc (R j)] [∀ j, Enc (X j)] [∀ j, Enc.Injective (R j)]
  [∀ j, Enc.Injective (X j)] [∀ j, Fintype (R j)] [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (R j)]
  [∀ j, DecidableEq (X j)] [∀ j, DecidableEq (Y j)] {γ : ∀ j, Lay (Y j)} (hQ : Q.Fine) (hR : Q.Reg R) (hX : Q.Reg X)
  (he : Poly Q.par e) (two : ∀ i, 2 ≤ e i) (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).Inj)
include hQ he two hγ

omit [∀ j, Enc.Injective (R j)] [∀ j, Fintype (R j)] [∀ j, Fintype (X j)] [∀ j, Fintype (Y j)] [∀ j, DecidableEq (R j)]
  [∀ j, DecidableEq (X j)] [∀ j, DecidableEq (Y j)] in
/-- A short circuit on the first cell. -/
theorem front {C : ∀ j, Staged (R j) (R j)} (h : QStg Q rev ⊤ ⊤ C) :
    LStg Q rev N S e (fun j => Lay.cell.prod ((Lay.cell (A := X j)).prod (γ j))) ⊤
      (fun j => Lay.cell.prod (Lay.cell.prod (γ j))) ⊤ fun j => onFst fun _ => C j :=
  (((small hQ h).aside (R := ⊤) (g := g) (fun j => (Lay.inj_cell.prod (hγ j).2.2).injOn _) he
    (fun j => ⟨(Nat.zero_add _).trans (hγ j).2.1, by simpa [Lay.prod, Lay.cell, hγ] using two _⟩)
    (fun _ => ⟨rfl, rfl⟩) fun _ => ⟨rfl, rfl⟩).top (fun _ _ => ⟨trivial, trivial⟩) fun _ _ => ⟨trivial, trivial⟩).fit
    (p := 0) (fun _ => le_rfl) (fun _ => zero_le) he fun _ => le_rfl

include hR hX

/-- The first two cells are joined. -/
private theorem join : LOp Q N S e (fun j => (Lay.cell (A := R j)).prod ((Lay.cell (A := X j)).prod (γ j)))
    (fun j => ((Lay.cell (A := R j × X j)).prod (γ j)).comap (Equiv.prodAssoc ..).symm) fun _ => 1 :=
  have : ∀ j, (γ j).Faithful := fun j => ⟨(hγ j).2.2⟩
  ((((LOpX.join hQ hR hX).beside (fun _ => ⟨rfl, le_rfl⟩) (fun _ => ⟨rfl, one_le_two⟩) fun j => (hγ j).1).fit (p := 0)
    (fun _ => le_rfl) (fun _ => zero_le) he fun _ => two _).reindex (fun _ => (Equiv.prodAssoc ..).symm)
    (fun _ => (Equiv.prodAssoc ..).symm) (fun _ => .comap ..) (fun j => by have := (hγ j).1; lay_agree)
    (fun j => by have := two (Q.π j); simp [Lay.comap, Lay.prod, Lay.cell, hγ]; omega)
    fun j => by simpa [Lay.prod, Lay.cell, hγ] using two _).congr fun _ => by simp

/-- A classical step on the first two cells. -/
theorem update {u : ∀ j, R j → X j → R j} (h : QOp Q fun j => funMatrix fun p : R j × X j => (u j p.1 p.2, p.2)) :
    LStg Q False N (fun _ => ⊤) e (fun j => Lay.cell.prod (Lay.cell.prod (γ j))) ⊤
      (fun j => Lay.cell.prod (Lay.cell.prod (γ j))) ⊤ fun j => .map fun p => (u j p.1 p.2.1, p.2) := by
  have there := join (N := N) (S := fun _ => ⊤) hQ hR hX he two hγ
  have le j := there.tgt_le j
  have : ∀ j, (γ j).Faithful := fun j => ⟨(hγ j).2.2⟩
  have short := (((LOpX.small hQ h).beside (fun _ => ⟨rfl, le_rfl⟩) (fun _ => ⟨rfl, le_rfl⟩) fun j => (hγ j).1).fit
    (Z := fun _ => 0) (H := fun _ => 0) (N := N) (S := fun _ => ⊤) (p := 0) (fun _ => le_rfl) (fun _ => zero_le) he
    fun _ => one_le_two.trans (two _)).reindex (fun _ => (Equiv.prodAssoc ..).symm) (fun _ => (Equiv.prodAssoc ..).symm)
    (fun _ => .comap ..) (fun _ => .comap ..) le le
  refine ((there.adj (by simp)).mul (short.mul there)).congr fun j => ?_
  ext b a
  simp [funMatrix_apply, one_apply, Prod.ext_iff, ← ite_and, and_comm (a := b.2.2 = _), and_assoc]

/-- Fresh qubits. -/
theorem fresh {r : ∀ j, R j} {x : ∀ j, X j} {y : ∀ j, Y j} (h : Poly Q.all fun j => (r j, x j))
    (hy : LState Q N (fun _ => ⊤) e γ fun j => Ket.ket (y j)) :
    LStg Q False N (fun _ => ⊤) e (fun _ => .unit) ⊤ (fun j => Lay.cell.prod (Lay.cell.prod (γ j))) ⊤
      fun j => .map fun _ => (r j, x j, y j) := by
  have there := join (N := N) (S := fun _ => ⊤) hQ hR hX he two hγ
  have : ∀ j, (γ j).Faithful := fun j => ⟨(hγ j).2.2⟩
  have write : LOp Q N (fun _ => ⊤) e _ _ _ := ((LOpX.small hQ (QState.ket hQ.ok (hR.prod hX) h)).under
    fun j => (hγ j).1).fit (p := 0) (fun _ => le_rfl) (fun _ => zero_le) he fun _ => one_le_two.trans (two _)
  have alloc := hy.tgt_map (γ := fun j => (γ j).prod (.cell (A := Unit))) (f := fun _ x => (x, ()))
    (fun j => by have := (hγ j).1; lay_agree) write.src_le
  have start := (write.mul alloc).reindex (fun _ => (Equiv.prodAssoc ..).symm.trans (.prodComm ..)) (fun _ x => x)
    (fun j => by have := (hγ j).1; lay_agree) (fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) there.tgt_le
    fun _ => Nat.zero_le _
  refine ((there.adj (by simp)).mul start).congr fun j => ?_
  rw [conjTranspose_one, Matrix.one_mul]
  ext b a
  simp [mul_apply, funMatrix_apply, Pi.single_apply, one_apply, Fintype.sum_prod_type, Prod.ext_iff, ite_and,
    apply_ite Finset.card, apply_ite Nat.cast]

omit hR hX in
/-- The second cell is put on the trash. -/
private theorem dropSecond : LOp Q N S e (fun j => (Lay.cell (A := R j)).prod ((Lay.cell (A := X j)).prod (γ j)))
    (fun j => .mark (A := R j × X j × Y j) (·.1) ((Lay.cell.prod (γ j)).dropped.comap (·.2))) fun _ => 1 := by
  have : ∀ j, (γ j).Faithful := fun j => ⟨(hγ j).2.2⟩
  have dropped := (LOpX.drop (β := fun j => (Lay.cell (A := X j)).prod (γ j)) hQ (.const 1)
    fun j => congrArg (1 + ·) (hγ j).1).second (γ := fun j => (.cell : Lay (R j))) (.const 1) fun _ => rfl
  have fitted : LOp Q N S e _ _ _ :=
    (dropped.fit (p := 1) (fun _ => le_rfl) (fun _ => zero_le) he fun _ => two _).congr fun _ => one_kronecker_one
  exact fitted.restrict (fun _ x => x) (fun _ _ _ same => same) (fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩)
    (fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) fitted.src_le fitted.tgt_le

omit hX in
/-- A part `c` of the first register is measured; the output is read off it. The registers stay. -/
theorem measure {W : Q.par.ι → ℕ} {A O : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc.Injective (A j)] [∀ j, Enc (O j)]
    {C : ∀ j, Staged Unit (R j × X j × Y j)} {c : ∀ j, R j → A j} {out : ∀ j, A j → O j} {p : Q.par.ι → ℕ}
    (h : LStg Q False N S e (fun _ => .unit) ⊤ (fun j => Lay.cell.prod (Lay.cell.prod (γ j))) ⊤ C)
    (quiet : ∀ j, (C j).Quiet) (hA : Q.Reg A)
    (part : BitsOf Q.π ⊤ (fun j (t : R j × X j × Y j) => (enc (c j t.1)).bitAt) fun _ t => (enc t.1).bitAt)
    (hc : Poly (Q.on R) fun p => c p.1 p.2.1) (ho : Poly (Q.on A) fun p => out p.1 p.2.1) (hW : Poly Q.par W)
    (hp : PBd Q.par p) (le : ∀ i, N i + 1 ≤ p i * (W i + 1) ∧ e i ≤ p i * (W i + 1)) :
    CTrial Q N W fun j => ((Trial.born (C j) fun t => out j (c j t.1)).leaving fun t : R j × X j × Y j =>
      Trial.both (enc t.1).bitAt ((Lay.cell.prod (γ j)).dropped.spelt t.2)).keeping := by
  let δ j : Lay (R j × X j × Y j) := (Lay.cell.prod (γ j)).dropped.comap (·.2)
  have : ∀ j, (γ j).Faithful := fun j => ⟨(hγ j).2.2⟩
  have copy := LOpX.remark (N := N) (S := S) (δ := fun j => ((Lay.cell (A := X j)).prod (γ j)).dropped)
    (d := fun j (t : R j × X j × Y j) => t.2) (c := fun _ t => t.1) (f := c) hQ hR hc (fun _ => rfl) he
    (fun _ => two _) fun _ => Prod.swap_injective
  have inj j : ((δ j).shed (·.1)).Inj := ((Lay.inj_cell.prod (hγ j).2.2).dropped.prod Lay.inj_junk).comap
    (f := fun t : R j × X j × Y j => (t.2, t.1)) fun _ _ e => by grind
  have last := h.after (move ((dropSecond hQ he two hγ).relay copy))
  have job := (last.close (fun _ => rfl) quiet).cjob hW hp (fun i => Nat.cast_le.2 (le i).1) fun i => (le i).2
  refine CTrial.born (γ := fun j => (δ j).shed (·.1)) (c := fun j t => c j t.1) job (fun _ => rfl)
    (fun j => (inj j).injOn _) (hA.mono fun _ _ _ => trivial) (ho.extMono fun _ _ _ => trivial)
    (part.mono fun _ _ _ => trivial).left (.shed (g := fun i => g i + 1) (Lay.tidy_spelt δ).right (.left .refl) ?_)
  exact fun j _ _ => ⟨rfl, by simp [δ, Lay.comap, Lay.dropped, Lay.prod, Lay.cell, hγ]⟩

end QL.LStgX
