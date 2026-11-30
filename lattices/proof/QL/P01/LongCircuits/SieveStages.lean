/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.PolyGamma
public import QL.Quantum.Staged.Long.Total
import QL.Quantum.Staged.Long.Registers
public import QL.P01.Sieve.Stages
import QL.Data.Matrix.Basic
import QL.Quantum.Uniform.Staged.QAll
import QL.Quantum.Staged.Long.Held
import QL.P01.Stab.Conversion.Staged
import QL.Quantum.Staged.Long.Nested

/-! # The circuits of Section 4, stage by stage, and their sizes -/

public section

namespace QL

open Crypto Matrix

open Sieve F2 Gamma

/-! ## The cells of the circuits of Section 4 -/

namespace Sieve

open F2

/-- The cells of a node: `y`, a blank cell, and for each `j` the cell of `η_j` and the register `j`. -/
@[expose] def nodeLay (r : ℕ) {Y : Type} (τ : Lay Y) : Lay (Node r Y) :=
  Lay.cell.prod ((Lay.cell.prod ((Lay.cell.prod τ).pi (r * r + 1))).comap fun x => ((), x))

/-- The cells of the register of `U_(k-n)`. -/
@[expose] def treeLay (r : ℕ) (Λ : Type) [Enc Λ] : ∀ n, Lay (Tree r Λ n)
  | 0 => Lay.cell (A := Λ)
  | n + 1 => nodeLay r (treeLay r Λ n)

/-- Their number. -/
@[expose] def cells (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + (1 + (r * r + 1) * (cells r n + 1))

theorem treeLay_w (r : ℕ) (Λ : Type) [Enc Λ] (n) : (treeLay r Λ n).w = cells r n ∧ (treeLay r Λ n).g = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    dsimp only [treeLay, nodeLay, cells, Lay.comap, Lay.prod, Lay.pi, Lay.cell]
    simp [ih, add_comm]

theorem cells_le (r n : ℕ) : cells r n ≤ (3 * n + 1) * (r * r + 1) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : r * r + 1 ≤ (r * r + 1) ^ (n + 1) := Nat.le_self_pow n.succ_ne_zero _
    have := Nat.mul_le_mul_left (r * r + 1) ih
    rw [cells, pow_succ'] at *; nlinarith

theorem inj_nodeLay {r : ℕ} {Y : Type} {τ : Lay Y} (inj : τ.Inj) : (nodeLay r τ).Inj :=
  Lay.inj_cell.prod ((Lay.inj_cell.prod ((Lay.inj_cell.prod inj).pi _)).comap fun _ _ e => congrArg Prod.snd e)

theorem inj_treeLay (r : ℕ) (Λ : Type) [Enc Λ] [Enc.Injective Λ] : ∀ n, (treeLay r Λ n).Inj
  | 0 => Lay.inj_cell
  | n + 1 => inj_nodeLay (inj_treeLay r Λ n)

/-- The cells hold the parts of the tree. -/
theorem tidy_treeLay {I L : Type} {r : I → ℕ} (n : ℕ) {J : Type} {π : J → I} {Λ A : J → Type} [∀ j, Enc (Λ j)]
    {P : ∀ j, A j → Prop} {x : ∀ j, A j → Tree (r (π j)) (Λ j) n} {v : ∀ j, A j → L → Bool}
    (h : BitsOf π P (fun j a => (enc (x j a)).bitAt) v) :
    Lay.Tidy π (fun j => (treeLay _ (Λ j) n).comap (x j)) P v := by
  induction n generalizing J with
  | zero => exact .cell h
  | succ n ih =>
    have one {X : Type} [Enc X] : (Lay.cell (A := X)).w = 1 ∧ (Lay.cell (A := X)).g = 0 := ⟨rfl, rfl⟩
    have children := Lay.Tidy.pi (π := π) (P := P) (v := v) (n := fun i => r i * r i + 1)
      (w := fun i => 1 + cells (r i) n) (g := 0)
      (β := fun j => (Lay.cell (A := V (r (π j) * r (π j)))).prod (treeLay _ (Λ j) n)) (b := fun j a => (x j a).2)
      (fun _ => ⟨congrArg (1 + ·) (treeLay_w ..).1, (Nat.zero_add _).trans (treeLay_w ..).2⟩) fun m =>
        have child := BitsOf.apply (n := fun i => r i * r i + 1) (x := fun j a => (x j a).2) (BitsOf.snd h) m
        .prod (w := 1) (g := 0) (.cell child.fst) (ih child.snd) fun _ _ _ => one
    have blank : BitsOf π P (fun _ _ => (enc ()).bitAt) v := .of_fixed (fun _ => .nil) fun _ _ _ => rfl
    exact .prod (w := 1) (g := 0) (.cell (BitsOf.fst h))
      (.prod (w := 1) (g := 0) (.cell blank) children fun _ _ _ => one) fun _ _ _ => one

/-- A bound for the stages of a tree, each node counting twice its cells. It serves `U_i` and the action; as `n ≤ k ≤
Q`, one factor `n + 1` is part of `poly(Q)` in the bound of 4.6 for the action. -/
@[expose] def total (r n : ℕ) : ℕ := 8 * (n + 1) ^ 2 * (r * r + 1) ^ n

/-- Proof of 4.6, the induction: a node adds twice its cells to `w` times the bound for a child. -/
theorem total_succ (r n : ℕ) : 2 * cells r (n + 1) + 1 + (r * r + 1) * (total r n + 1) ≤ total r (n + 1) + 1 := by
  have := cells_le r (n + 1)
  have : r * r + 1 ≤ (r * r + 1) ^ (n + 1) := Nat.le_self_pow n.succ_ne_zero _
  rw [total, total, mul_add, mul_left_comm, ← pow_succ']
  generalize (r * r + 1) ^ (n + 1) = x at *
  nlinarith [Nat.zero_le (n * x)]

theorem pow_le_cells (r n : ℕ) : (r * r + 1) ^ n ≤ cells r n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have := Nat.mul_le_mul_left (r * r + 1) ih
    rw [cells, pow_succ', mul_add]
    omega

theorem own_le (r n : ℕ) : (r * r + 1) * (cells r n + 3) + 2 ≤ 2 * cells r (n + 1) := by
  have := (Nat.one_le_pow n _ (r * r).succ_pos).trans (pow_le_cells r n)
  rw [cells]; nlinarith

theorem total_le (r n : ℕ) : total r n ≤ 8 * (n + 1) ^ 2 * ((r * r + 1) ^ n + 1) :=
  Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem pbd_total {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) : PBd Γ fun i => 8 * (n i + 1) ^ 2 :=
  (PBd.const 8).mul ((hn.bd.add (.const 1)).pow 2)

end Sieve

theorem Poly.sieveCells {Γ : Ctx} {r n : Γ.ι → ℕ} (hr : PolyU Γ r) (hn : PolyU Γ n) :
    Poly Γ fun i => cells (r i) (n i) :=
  have hw := (hr.un_mul hr).un_succ.toPoly
  .seq (fun i => Sieve.cells (r i)) (fun i _ z => 1 + (1 + (r i * r i + 1) * (z + 1))) hn (.const 1) (fun _ _ _ => rfl)
    ((Poly.const 1).nat_add ((Poly.const 1).nat_add (hw.weaken.nat_mul (Poly.var.snd.nat_add (.const 1)))))
    ((Small.nat_le ((((Poly.const 3).nat_mul hn.toPoly).nat_add (.const 1)).nat_mul (hw.nat_pow hn))).mono
      fun _ _ ⟨_, h, e⟩ => e ▸ (cells_le ..).trans (by gcongr))

section

variable {Q : QCtx} {r k N e : Q.par.ι → ℕ} (hQ : Q.Fine) (hr : PolyU Q.par r) (hk : PolyU Q.par k)

/-- The `η_j` are kept beside `y`. -/
private def heads {r : ℕ} {Y : Type} :
    Node r Y ≃ (V (r * r + 1) × (Fin (r * r + 1) → V (r * r))) × (Fin (r * r + 1) → Unit × Y) where
  toFun x := ((x.1, fun k => (x.2 k).1), fun k => ((), (x.2 k).2))
  invFun x := (x.1.1, fun k => (x.1.2 k, (x.2 k).2))
  left_inv _ := rfl
  right_inv _ := rfl

private theorem agree_heads {r : ℕ} {Y : Type} (γ : Lay (Fin (r * r + 1) → Unit × Y)) :
    (Lay.cell.prod ((Lay.cell.prod γ).comap fun x => (fun k => (x k).1, fun k => ((), (x k).2)))).Agree
      ((Lay.cell.prod Lay.cell).prod γ) (heads (r := r)) :=
  ⟨rfl.trans (add_assoc ..).symm, fun _ k _ => by
    dsimp only [Lay.prod, Lay.cell, Lay.comap, heads, Equiv.coe_fn_mk]
    rcases k with _ | _ | k <;> simp [← add_assoc]
    rfl,
    fun _ _ _ => by dsimp only [Lay.prod, Lay.cell, Lay.comap, heads]; simp⟩

include hQ hr in
/-- Operation 2 of Construction 4.3 on long registers: the `η_j` are brought beside `y` and back. -/
theorem LOp.relation [Extra] {Y : Q.all.ι → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {τ : ∀ j, Lay (Y j)}
    [∀ j, (τ j).Faithful] (he : Poly Q.par e) (hτ : ∀ j, (τ j).w = e (Q.π j) ∧ (τ j).g = 0) :
    LOp Q (fun i => N i + e i) (fun _ => 0) (fun i => 1 + (1 + (r i * r i + 1) * (e i + 1)))
      (fun j => nodeLay _ (τ j)) (fun j => nodeLay _ (τ j))
      fun j => funMatrix fun x : Node (r (Q.π j)) (Y j) => (x.1 + leastRel fun l => (x.2 l).1, x.2) := by
  have hw := (hr.un_mul hr).un_succ
  have hη : Q.Reg fun j => V (r (Q.π j) * r (Q.π j)) := .bits (hQ.ok.pbd (hr.un_mul hr).bd)
  have hy : Q.Reg fun j => V (r (Q.π j) * r (Q.π j) + 1) := .bits (hQ.ok.pbd hw.bd)
  have hηs : Q.Reg fun j => Fin (r (Q.π j) * r (Q.π j) + 1) → V (r (Q.π j) * r (Q.π j)) :=
    (Small.finPi (hQ.ok.pbd hw.bd) hη).mono fun _ _ _ _ => trivial
  have hp := ((PBd.const 2).mul hw.bd).add (.const 2)
  have hE := (Poly.const 1).nat_add ((Poly.const 1).nat_add (hw.toPoly.nat_mul (he.nat_add (.const 1))))
  have step {P : ∀ j, V (r (Q.π j) * r (Q.π j) + 1) ×
    (Fin (r (Q.π j) * r (Q.π j) + 1) → V (r (Q.π j) * r (Q.π j))) → Prop} :
      Poly (Q.all.ext _ P) fun p => (p.2.1.1 + leastRel p.2.1.2, p.2.1.2) :=
    .mk (.pi_add (.resize_small (.fst .var) hy.weaken fun _ => trivial) (.leastRel (hQ.ok.poly hw).weaken
      (hQ.ok.poly (hr.un_mul hr)).weaken (.resize_small (.snd .var) hηs.weaken fun _ => trivial))
      (.zmod_add (.fst .var) (.snd .var))) (.snd .var)
  have mid := ((LOpX.split hQ hy hηs).mul (((LOpX.small hQ (.funMatrix hQ.ok (hy.prod hηs) (hy.prod hηs)
    (f := fun _ x => (x.1 + leastRel x.2, x.2)) (fun _ x => (x.1 + leastRel x.2, x.2)) step step fun j x => by simp
      [add_assoc, ZModModule.add_self])).widen
    (.const 2) fun _ => one_le_two).mul (.join hQ hy hηs))).first
    (γ := fun j => ((Lay.cell (A := Unit)).prod (τ j)).pi (r (Q.π j) * r (Q.π j) + 1)) (fun _ => rfl) (fun _ => rfl)
    (fun j => by dsimp only [Lay.pi, Lay.prod, Lay.cell]; simp [hτ]) hE fun j => by
      dsimp only [Lay.pi, Lay.prod, Lay.cell]
      simp only [hτ, add_comm 1 (e _)]; omega
  have le j : (Lay.cell.prod ((Lay.cell.prod (((Lay.cell (A := Unit)).prod (τ j)).pi (r (Q.π j) * r (Q.π j) + 1))).comap
      fun x : Fin (r (Q.π j) * r (Q.π j) + 1) → V (r (Q.π j) * r (Q.π j)) × Y j =>
        (fun k => (x k).1, fun k => ((), (x k).2))) : Lay (Node _ _)).w ≤
      1 + (1 + (r (Q.π j) * r (Q.π j) + 1) * (e (Q.π j) + 1)) := by
    dsimp only [Lay.pi, Lay.prod, Lay.cell, Lay.comap]
    simp only [hτ, add_comm 1 (e _)]; omega
  have mid := (mid.reindex (fun _ => heads) (fun _ => heads) (fun _ => agree_heads _)
    (fun _ => agree_heads _) le le).absorb
    (N' := fun i => N i + e i) hp fun _ => Nat.zero_le _
  have side {α β} (h : LOp Q (fun i => r i * r i + 1) (fun _ => 0) (fun i => (r i * r i + 1) * (e i + 1) + 1) α β
      fun j => (1 : Matrix (Fin (r (Q.π j) * r (Q.π j) + 1) → V (r (Q.π j) * r (Q.π j)) × Y j)
        (Fin (r (Q.π j) * r (Q.π j) + 1) → V (r (Q.π j) * r (Q.π j)) × Y j) ℂ)) :=
    ((h.second (γ := fun j => (Lay.cell : Lay (V (r (Q.π j) * r (Q.π j) + 1)))) (.const 1) fun _ => rfl).widen hE
      fun _ => by omega).absorb (N' := fun i => N i + e i) hp fun i => by nlinarith
  have h₁ := side (.spread hQ hw hη he fun j => (hτ j).1)
  have h₂ := side (.collect hQ hw hη he fun j => (hτ j).1)
  refine ((h₁.mul mid).mul h₂).congr fun j => ?_
  rw [one_kronecker_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply, funMatrix_apply, one_apply, ite_zero_mul_ite_zero, mul_one]
  refine if_congr (heads.injective.eq_iff.symm.trans ?_).symm rfl rfl
  exact Prod.ext_iff

include hr hk in
theorem Poly.copies : Poly Q.par fun i => copies (r i) (k i + 1) := .copies_of hr hk.un_succ

end

/-! ## The stages -/

open Stab hiding copies prepCount
open scoped Staged

/-- Proof of 4.11, Step 1: the bounds for the sizes add up to the number of applications of `Prep`, but for `r + 1` in
each round. -/
private theorem count (r k j : ℕ) : outcomes r (k + 1) * (r * r + 1) ^ (k - (0 + 1)) + ∑ l ∈ Finset.range j,
    (r * (outcomes r (k + 1) * (r * r + 1) ^ (k - (l + 2)) + 1) + 1) = prepCount r k j + j * (r + 1) := by
  induction j with
  | zero => simp [prepCount]
  | succ j ih => rw [Finset.sum_range_succ, ← add_assoc, ih, prepCount]; ring

variable [Extra] [Sockets] {Q : QCtx} {r k n N e : Q.par.ι → ℕ}
  {G : ∀ j, Matrix (Fin (r (Q.π j))) (Fin (r (Q.π j))) ℤ} (hQ : Q.Fine) (hr : PolyU Q.par r) (hk : PolyU Q.par k)
include hQ hr hk

section
variable {Z : Q.par.ι → Reach} {H : Q.par.ι → ℕ} {Y : Q.all.ι → Type} {τ : ∀ j, Lay (Y j)}
  {T : ∀ j, Action (Gamma (G j) (k (Q.π j))) (Y j)}
  (hτ : ∀ j, (τ j).Inj ∧ (τ j).w = e (Q.π j) ∧ (τ j).g = 0)
include hτ

omit [Extra] [Sockets] hQ hr hk in
private theorem block (j) {A : Type} [Enc A] [Enc.Injective A] : ((Lay.cell (A := A)).prod (τ j)).Inj ∧
    ((Lay.cell (A := A)).prod (τ j)).w = e (Q.π j) + 1 ∧ ((Lay.cell (A := A)).prod (τ j)).g = 0 :=
  ⟨Lay.inj_cell.prod (hτ j).1, (congrArg (1 + ·) (hτ j).2.1).trans (add_comm ..), (zero_add _).trans (hτ j).2.2⟩

omit hr hk in
/-- The cells of a node hold `y`, the `η_j` and the registers. -/
private theorem LAll.swept {w : Q.par.ι → ℕ} (hw : Poly Q.par w)
    (le : ∀ j, (nodeLay (r (Q.π j)) (τ j)).w ≤ w (Q.π j)) :
    LAll Q False Z H N w (fun j => nodeLay (r (Q.π j)) (τ j)) (fun j => nodeLay (r (Q.π j)) (τ j)) fun _ => swept := by
  have one {X : Type} [Enc X] : (Lay.cell (A := X)).w = 1 ∧ (Lay.cell (A := X)).g = 0 := ⟨rfl, rfl⟩
  let registers j (x : Fin (r (Q.π j) * r (Q.π j) + 1) → Y j) (s : ℕ × Bool × ℕ × ℕ) :=
    if h : s.1 < _ then (τ j).bits (x ⟨s.1, h⟩) s.2 else false
  let v j (a : Node (r (Q.π j)) (Y j)) :=
    Sum.elim (enc (a.1, fun l => (a.2 l).1)).bitAt (registers j fun l => (a.2 l).2)
  have active : BitsOf Q.π ⊤ (fun _ a => (enc (a.1, fun l => (a.2 l).1)).bitAt) v :=
    .of_index (fun _ => .inl) fun _ _ _ _ => rfl
  have first := BitsOf.fst active
  have children := Lay.Tidy.pi (π := Q.π) (P := ⊤) (v := v) (n := fun i => r i * r i + 1)
    (β := fun j => Lay.cell.prod (τ j)) (b := fun _ a => a.2) (w := fun i => e i + 1) (g := 0)
    (fun j => (block hτ j).2) fun m =>
      .prod (w := 1) (g := 0) (.cell ((BitsOf.snd active).apply (n := fun i => r i * r i + 1) m))
        (.of_index (fun _ s => .inr (m, s)) fun j _ _ _ => .symm (dite_eq_left j.2)) fun _ _ _ => one
  exact LStgX.only hQ hw (fun j => ⟨le j, (inj_nodeLay (hτ j).1).injOn _⟩) (fun j _ _ => congrArg (registers j))
    (.prod (w := 1) (g := 0) (.cell first) (.prod (w := 1) (g := 0)
      (.cell (.of_fixed (fun _ => .nil) fun _ _ _ => rfl)) children fun _ _ _ => one) fun _ _ _ => one)

omit hk in
/-- A circuit on each of the `w` children of a node. -/
private theorem LAll.children {C : ∀ j, Fin (r (Q.π j) * r (Q.π j) + 1) →
      Staged (V (r (Q.π j) * r (Q.π j)) × Y j) (V (r (Q.π j) * r (Q.π j)) × Y j)}
    (h : LAll (Q.extPar (fun i => Fin (r i * r i + 1)) fun _ _ => True) False (fun p => Z p.1) (fun p => H p.1)
      (fun p => N p.1) (fun p => e p.1 + 1) (fun p => (Lay.cell (A := V (r (Q.π p.1) * r (Q.π p.1)))).prod (τ p.1))
      (fun p => Lay.cell.prod (τ p.1)) fun p => C p.1 p.2.1) (he : Poly Q.par fun i => e i + 1) :
    LAll Q False Z (fun i => (r i * r i + 1) * H i) (fun i => (r i * r i + 1) * (N i + 1))
      (fun i => 1 + (r i * r i + 1) * (e i + 1))
      (fun j => (Lay.cell.prod ((Lay.cell.prod (τ j)).pi _)).comap fun x => ((), x))
      (fun j => (Lay.cell.prod ((Lay.cell.prod (τ j)).pi _)).comap fun x => ((), x)) fun j => .each _ (C j) :=
  LStgX.offset (γ := fun _ => .cell) (LAll.each hQ (hr.un_mul hr).un_succ he h
    (fun j => ⟨(block hτ j).1, (block hτ j).2.2, .inl (block hτ j).2.1⟩) (block hτ ·)) (fun _ => ()) (.const 1)
    fun _ => ⟨rfl, rfl⟩

omit hk in
/-- The children of a node are prepared beside its fresh qubits, and `D` is applied. With `LAll.central` for `D` this is
`p_i ≤ w (p_(i+1) + a_(i+1) + poly)` in the proof of 4.6. -/
private theorem LAll.node {C : ∀ j, Staged Unit (Y j)}
    {D : ∀ j, Staged (Sieve.Node (r (Q.π j)) (Y j)) (Sieve.Node (r (Q.π j)) (Y j))}
    (child : LAll Q False Z H (fun _ => 0) e (fun _ => .unit) τ C)
    (last : LAll Q False Z (fun _ => 0) N (fun i => 1 + (1 + (r i * r i + 1) * (e i + 1))) (fun j => nodeLay _ (τ j))
      (fun j => nodeLay _ (τ j)) D) (le : ∀ i, (r i * r i + 1) * (e i + 3) + 2 ≤ N i) :
    LAll Q False Z (fun i => (r i * r i + 1) * H i) N (fun i => 1 + (1 + (r i * r i + 1) * (e i + 1))) (fun _ => .unit)
      (fun j => nodeLay _ (τ j)) fun j => .map (fun _ _ => ()) ⨾ .each _ (fun _ => C j) ⨾ .map (fresh _) ⨾ D j := by
  have hw := (hr.un_mul hr).un_succ
  have he := child.win.nat_add (.const 1)
  have bits {n} (hn : PolyU Q.par n) : Q.Reg fun j => V (n (Q.π j)) := .bits (hQ.ok.pbd hn.bd)
  have zero {n} (hn : PolyU Q.par n) : Poly Q.all fun j => (0 : V (n (Q.π j))) :=
    .pi_zero (.fin (hQ.ok.poly hn)) (.const _)
  have one := (child.behind (bits (hr.un_mul hr)) (zero (hr.un_mul hr)) fun _ => ⟨rfl, rfl⟩).widen he
    fun _ => (add_comm ..).le
  have row := LAll.each (N := fun _ => 0) (α := fun _ => .unit) (C := fun j _ => C j) hQ hw he one.weakenPar
    (fun _ => ⟨fun _ _ _ _ => rfl, rfl, .inr rfl⟩) fun j => ⟨LAll.tgt_inj one j, (block hτ j).2⟩
  have all : LAll Q False Z _ N _ _ _ _ :=
    ((row.behind (c := fun _ => ()) .unit .unit fun _ => ⟨rfl, rfl⟩).behind (bits hw) (zero hw)
      fun _ => ⟨rfl, rfl⟩).mono (fun _ => le_rfl) (fun i => le_trans (by nlinarith) (le i)) fun _ => le_rfl
  have start : LAll Q False Z (fun _ => 0) N _ (fun _ => .unit) (fun j => Lay.unit.pi (r (Q.π j) * r (Q.π j) + 1))
      fun _ => .map fun _ _ => () :=
    .embed hQ all.win (fun _ => ⟨rfl, fun _ _ _ => by simp [Lay.pi, Lay.unit], nofun⟩)
      (fun _ => ⟨Nat.zero_le _, fun _ _ _ _ => rfl⟩) fun j => ⟨all.src_le j, all.src_inj j⟩
  have beside : LAll Q False Z (fun _ => 0) N _ _ (fun j => nodeLay _ (τ j)) fun _ => .map (fresh _) :=
    .embed hQ all.win (fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) (fun j => ⟨all.tgt_le j, all.tgt_inj j⟩)
      fun j => ⟨last.src_le j, last.src_inj j⟩
  exact (LStgX.seq start (LStgX.seq all (LStgX.seq beside last))).mono (fun _ => (Nat.zero_add _).le) (fun _ => le_rfl)
    fun _ => le_rfl

variable (act : LAll (Q.reg fun j => Gamma (G j) (k (Q.π j))) False Z H N e (fun p => τ p.1) (fun p => τ p.1)
  fun p => T p.1 p.2.1)
include act

omit hτ hr hk in
/-- The group element is computed, controls the action, and is uncomputed. -/
private theorem LAll.acting {g : ∀ j, Gamma (G j) (k (Q.π j))} (hg : Poly Q.all g) :
    LAll Q False Z H N e τ τ fun j => .given (g j) (T j) :=
  have computed : Small Q.all _ fun j x => x = g j := .of_le hg.leafCount fun _ _ e => e ▸ le_rfl
  .given hQ hg (act.via (hQ.ext computed) (φ := fun p => ⟨p.1, p.2.1, trivial⟩)
    ⟨fun _ => rfl, .refl, Ctx.Le.refl.all⟩ :)

/-- Construction 4.3, the representation on long registers. Proof of 4.6: the element that acts on a register is
computed, replaced by the neutral element where `y_j = 0`, and uncomputed. In stages of polynomial size,
`a_i ≤ w (a_(i+1) + e + 3) + 1`, where `e` counts the cells of a child. -/
private theorem LAll.onNode {g : ∀ j, Gamma (G j) (k (Q.π j))} (hg : Poly Q.all g) :
    LAll Q False Z (fun i => (r i * r i + 1) * H i) (fun i => (r i * r i + 1) * (N i + 1 + (e i + 1) + 1) + 1)
      (fun i => 1 + (1 + (r i * r i + 1) * (e i + 1))) (fun j => nodeLay _ (τ j)) (fun j => nodeLay _ (τ j))
      fun j => Action.onNode 1 (r (Q.π j) * r (Q.π j)) (fun _ => T j) (g j) := by
  have hw := (hr.un_mul hr).un_succ
  have hG : Q.Reg fun j => Gamma (G j) (k (Q.π j)) := Small.gamma (hQ.ok.pbd hr.bd) (hQ.ok.pbd hk.bd)
  have hy : Q.Reg fun j => V (r (Q.π j) * r (Q.π j) + 1) := .bits (hQ.ok.pbd hw.bd)
  have he := act.win.nat_add (.const 1)
  have after := (act.second (γ := fun p : (Q.reg _).all.ι => Lay.cell (A := V (r (Q.π p.1) * r (Q.π p.1))))
    (fun _ => Lay.inj_cell)
    (.const 1) fun _ => ⟨rfl, rfl⟩).widen he fun _ => (add_comm ..).le
  have fine := (hQ.ext hy).extPar (fun i => Fin (r i * r i + 1)) fun _ _ => True
  have bit : Poly ((Q.on fun j => V (r (Q.π j) * r (Q.π j) + 1)).all fun p => Fin (r (Q.π p.1) * r (Q.π p.1) + 1))
      fun p => p.1.2.1 p.2.1 := .app (δ := fun _ _ => ZMod 2) Poly.var.weaken .var
  have child := LAll.acting (Q := (Q.reg _).extPar _ _) fine (r := fun p => r p.1) (G := fun p => G p.1.1)
    (k := fun p => k p.1)
    (Z := fun p => Z p.1) (H := fun p => H p.1) (N := fun p => N p.1) (e := fun p => e p.1 + 1)
    (τ := fun p => Lay.cell.prod (τ p.1.1)) (T := fun p => (T p.1.1).after (V (r (Q.π p.1.1) * r (Q.π p.1.1))))
    (g := fun p => if p.1.2.1 p.2.1 = 1 then g p.1.1 else 1)
    (after.via (fine.ext hG.ext.extPar) (φ₀ := fun p => p.1) (φ := fun p => ⟨p.1.1.1, p.2.1, trivial⟩)
      ⟨fun _ => rfl, Ctx.Le.refl.ext, Ctx.Le.refl.ext.ext.ext.cut .var fun _ => trivial⟩)
    (.ite' (bit.eq (.const _)) hg.weaken⁺ (.gamma_one (hQ.ok.poly hr).weaken⁺ (hQ.ok.poly hk).weaken⁺))
  have children := LAll.children (Q := Q.reg _) (N := N) (Z := Z) (H := H) (hQ.ext hy) hr
    (fun p => hτ p.1) (C := fun p l => .given (if p.2.1 l = 1 then g p.1 else 1) ((T p.1).after _)) child he
  let row j := (Lay.cell.prod (((Lay.cell (A := V (r (Q.π j) * r (Q.π j)))).prod (τ j)).pi
    (r (Q.π j) * r (Q.π j) + 1))).comap fun x => ((), x)
  have all := (LStgX.onSnd (α := row) (β := row)
    (C := fun j y => .each _ fun l => .given (if y l = 1 then g j else 1) ((T j).after _)) hQ hy children).widen
      ((Poly.const 1).nat_add ((Poly.const 1).nat_add (hw.toPoly.nat_mul he)))
      fun _ => (add_comm ..).le
  have erased := LAll.swept (Z := Z) (H := fun _ => 0) (N := fun i => (r i * r i + 1) * (N i + 1)) hQ hτ all.win
    (LJob.src_le all)
  exact (LStgX.seq erased (LStgX.seq all erased)).mono (fun _ => (Nat.zero_add _).le) (fun _ => by nlinarith)
    fun _ => le_rfl

end

section
variable {Y : Q.all.ι → Type} [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] {τ : ∀ j, Lay (Y j)}
  {T : ∀ j, Action (Gamma (G j) (k (Q.π j))) (Y j)} (hτ : ∀ j, (τ j).Inj ∧ (τ j).w = e (Q.π j) ∧ (τ j).g = 0)
  (hG : Q.Reg fun j => Gamma (G j) (k (Q.π j)))
  (act : LAll (Q.reg fun j => Gamma (G j) (k (Q.π j))) False (fun _ => 0) (fun _ => 0) N e (fun p => τ p.1)
    (fun p => τ p.1) fun p => T p.1 p.2.1)
include hτ hG act

omit hr hk [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)] in
/-- Definition 4.7: the three operations on a long register, from the controlled action. -/
theorem LAll.estimate (hn : PolyU Q.par n) {F : ∀ j, V (n (Q.π j)) → Gamma (G j) (k (Q.π j))}
    (hF : Poly (Q.on fun j => V (n (Q.π j))) fun p => F p.1 p.2.1) :
    LAll Q False (fun _ => 0) (fun _ => 0) N (fun i => e i + 1) (fun j => Lay.cell.prod (τ j))
      (fun j => Lay.cell.prod (τ j)) fun j => Stab.estimate (T j) (F j) := by
  have hV : Q.Reg fun j => V (n (Q.π j)) := .bits (hQ.ok.pbd hn.bd)
  have front {C : ∀ j, Staged (V (n (Q.π j))) (V (n (Q.π j)))} (h : QStg Q False ⊤ ⊤ C) :=
    (LAll.first (LStgX.small hQ h) (fun j => (hτ j).1) (act.win.nat_add (.const 1))
      fun j => ⟨(hτ j).2.2, by rw [(hτ j).2.1]; omega, rfl, rfl⟩).mono (H' := fun _ => 0) (N' := N)
      (fun _ => le_rfl) (fun _ => Nat.zero_le _) fun _ => le_rfl
  have hW := QStg.step (Q := Q) (QOp.walsh hQ.ok hn)
  exact LStgX.seq (front hW.cleaned) (LStgX.seq (LStgX.onSnd (C := fun j v => .given (F j v) (T j)) hQ hV
    (LAll.acting (Q := Q.reg fun j => V (n (Q.π j))) (hQ.ext hV) (G := fun p => G p.1) (T := fun p => T p.1)
      (act.via ((hQ.ext hV).ext hG.ext) (φ := fun p => ⟨p.1.1, p.2.1, trivial⟩)
      ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext.ext.cut .var fun _ => trivial⟩) hF)) (front hW.fromClean))

/-- Construction 4.3, the operations 1 and 2 on long registers. -/
theorem LAll.central (hn : PolyU Q.par n) :
    LAll Q False (fun _ => 0) (fun _ => 0) (fun i => N i + e i) (fun i => 1 + (1 + (r i * r i + 1) * (e i + 1)))
      (fun j => nodeLay _ (τ j)) (fun j => nodeLay _ (τ j))
      fun j => Stab.central (digit (G j) _ (n (Q.π j))) fun _ => T j := by
  have hw := (hr.un_mul hr).un_succ
  have he := act.win
  have hp := ((PBd.const 2).mul hw.bd).add (.const 2)
  have inj j : (nodeLay (r (Q.π j)) (τ j)).Inj := inj_nodeLay (hτ j).1
  have sample := LAll.children hQ hr hτ (Z := fun _ => 0) (H := fun _ => 0) (N := N)
    (C := fun j _ => Stab.estimate (T j) (digit _ _ (n (Q.π j))))
    (LAll.estimate hQ hτ hG act (hr.un_mul hr) (F := fun j => digit _ _ (n (Q.π j)))
      (.digit (hQ.ok.poly hr).weaken (hQ.ok.poly hk).weaken (hQ.ok.poly hn).weaken .var)).weakenPar
    (he.nat_add (.const 1))
  have first := (sample.second (γ := fun j => (Lay.cell : Lay (V (r (Q.π j) * r (Q.π j) + 1)))) (fun _ => Lay.inj_cell)
    (.const 1) fun _ => ⟨rfl, rfl⟩).absorb (N' := fun i => N i + e i) hp fun i => by nlinarith
  have : ∀ j, (τ j).Faithful := fun j => ⟨(hτ j).1⟩
  have second := LAll.ofMap (LOp.relation hQ hr (N := N) he fun j => (hτ j).2)
  have erased := LAll.swept (Z := fun _ => 0) (H := fun _ => 0) (N := fun i => N i + e i) hQ hτ second.win second.src_le
  exact LStgX.seq first (LStgX.seq erased (LStgX.seq (LStgX.seq second (.holds (H := fun _ => 0) hQ second.win
    (fun _ => 0) 0 (fun j => ⟨Nat.lt_add_right _ one_pos, second.src_le j, (inj j).injOn _⟩)
      fun _ _ _ => ⟨_, .refl, rfl⟩)) erased))

end

variable {Λ : Q.all.ι → Type} [∀ j, Enc (Λ j)] [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)] [∀ j, Enc.Injective (Λ j)]
  {T : ∀ j, Action (Gamma (G j) (k (Q.π j))) (Λ j)} {prep : ∀ j, Staged Unit (Λ j)}
  (act : QStg (Q.reg fun j => Gamma (G j) (k (Q.π j))) False ⊤ ⊤ fun p => T p.1 p.2.1)
include act

omit [Extra] [Sockets] hQ hr hk act [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)] in
private theorem tree (j n) : (treeLay (r (Q.π j)) (Λ j) n).Inj ∧ (treeLay (r (Q.π j)) (Λ j) n).w = cells (r (Q.π j)) n ∧
    (treeLay (r (Q.π j)) (Λ j) n).g = 0 := ⟨inj_treeLay _ _ _, treeLay_w ..⟩

omit [∀ j, Fintype (Λ j)] [∀ j, DecidableEq (Λ j)] in
/-- Corollary 4.6: the controlled action on the register of `U_i`, `i = k - n`, has size `w^n poly`. Here and below the
polynomial size of the circuits `T` for the action and `prep` for `Prep` takes the place of `Q`. The induction over the
levels gives `total`; its factor `(n + 1)²` is part of the polynomial, as `n ≤ k` is at most polynomial (Step 1 of the
proof of 4.11). So the printed factors `n + 1` and `(n + 1)²` are not needed for the gates. -/
theorem Sieve.cor_sources.action (hn : PolyU Q.par n) :
    LAll (Q.reg fun j => Gamma (G j) (k (Q.π j))) False (fun _ => 0) (fun _ => 0) (fun i => (r i * r i + 1) ^ n i)
      (fun i => cells (r i) (n i)) (fun p => treeLay _ (Λ p.1) (n (Q.π p.1))) (fun p => treeLay _ (Λ p.1) (n (Q.π p.1)))
      fun p => Sieve.treeAction (r := r (Q.π p.1)) (T p.1) (n (Q.π p.1)) p.2.1 := by
  have hΓ : Q.Reg fun j => Gamma (G j) (k (Q.π j)) := Small.gamma (hQ.ok.pbd hr.bd) (hQ.ok.pbd hk.bd)
  have he : Poly (Q.par.ext (fun _ => UnaryNumber) fun i l => l.n ≤ n i) fun p => cells (r p.1) p.2.1.n :=
    .sieveCells hr.weaken Poly.var.un_n
  have fine := hQ.ext hΓ
  let t (p : (Q.reg fun j => Gamma (G j) (k (Q.π j))).all.ι) (l : ℕ) : CellTask :=
    ⟨treeLay _ (Λ p.1) l, ⊤, treeLay _ (Λ p.1) l, ⊤, Sieve.treeAction (r := r (Q.π p.1)) (T p.1) l p.2.1⟩
  have leaf : LJob False (Q.reg fun j => Gamma (G j) (k (Q.π j))) (fun _ => 0) (fun _ => 0) (fun i => total (r i) 0)
      (fun _ => 0) (fun i => cells (r i) 0) (t · 0) :=
    (LStgX.small fine act).mono (fun _ => le_rfl) (fun _ => Nat.zero_le _) fun _ => le_rfl
  refine (LJob.natRec (Q := Q.reg fun j => Gamma (G j) (k (Q.π j))) (S := fun _ _ => 0) (e := fun i => cells (r i))
    (t := t) (w := fun i _ => r i * r i + 1) (N := fun i l => 2 * cells (r i) (l + 1)) (N' := fun i => total (r i))
    hn he leaf ?_ fun _ _ _ => total_succ ..).absorb (pbd_total hn) fun _ => total_le ..
  let Q' := QCtx.succ False (Q.reg fun j => Gamma (G j) (k (Q.π j))) n (fun _ _ => 0) (fun i => cells (r i)) t
  have fine' : Q'.Fine := (fine.round n).code ..
  have down : Q'.Hom ((Q.reg fun j => Gamma (G j) (k (Q.π j))).round n) _ _ := .weakenCode ..
  have hΓ' : Q'.Reg fun p => Gamma (G p.1.1.1.1) (k (Q.π p.1.1.1.1)) := hΓ.ext.extPar.le down.all
  have element : Poly Q'.all fun p => p.1.1.1.2.1 := Poly.var.weaken.le down.all
  have child := LJob.pred (t := t) he (fine'.ext hΓ') (.weaken ..) (ψ := fun p => ⟨p.1.1.1.1.1, p.2.1, trivial⟩)
    ((down.all.trans Ctx.Le.refl.ext.ext).ext.cut .var fun _ => trivial) (fun _ => rfl) fine
  have node := LAll.onNode (Q := Q') fine' (hr.weaken.le down.par) (hk.weaken.le down.par) (N := fun _ => 0)
    (H := fun p => p.1.2.2.2) (e := fun p => cells (r p.1.1.1) p.1.1.2.1.n) (G := fun p => G p.1.1.1.1)
    (τ := fun p => treeLay _ (Λ p.1.1.1.1) p.1.1.2.1.n) (T := fun p => Sieve.treeAction (T p.1.1.1.1) p.1.1.2.1.n)
    (fun p => tree ..) child element
  exact node.mono (N' := fun p : Q'.par.ι => 2 * cells (r p.1.1.1) (p.1.1.2.1.n + 1)) (fun _ => le_rfl)
    (fun p => by have := own_le (r p.1.1.1) p.1.1.2.1.n; nlinarith) fun _ => le_rfl

/-- Corollary 4.6: `U_(k-n)` has size `w^n poly`. -/
theorem Sieve.cor_sources.size (hn : PolyU Q.par n)
    (hψ : LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) ⊤ (fun _ => .cell) ⊤ prep) :
    LAll Q False (fun _ => 0) (fun _ => 0) (fun i => (r i * r i + 1) ^ n i) (fun i => cells (r i) (n i))
      (fun _ => .unit) (fun j => treeLay _ (Λ j) (n (Q.π j))) fun j => Sieve.sourceCircuit (T j) (prep j)
        (n (Q.π j)) := by
  have hΓ : Q.Reg fun j => Gamma (G j) (k (Q.π j)) := Small.gamma (hQ.ok.pbd hr.bd) (hQ.ok.pbd hk.bd)
  have hl : PolyU (Q.round n).par fun p => p.2.1.n := Poly.var.un_n
  have he : Poly (Q.par.ext (fun _ => UnaryNumber) fun i l => l.n ≤ n i) fun p => cells (r p.1) p.2.1.n :=
    .sieveCells hr.weaken Poly.var.un_n
  have acting := action (Q := Q.round n) (hQ.round n) hr.weaken hk.weaken (G := fun p => G p.1) (T := fun p => T p.1)
    (by staged) hl
  have conversion := LAll.central (Q := Q.round n) (hQ.round n) hr.weaken hk.weaken (G := fun p => G p.1)
    (e := fun p => cells (r p.1) p.2.1.n) (τ := fun p => treeLay _ (Λ p.1) p.2.1.n)
    (T := fun p => Sieve.treeAction (T p.1) p.2.1.n) (fun p => tree ..) hΓ.extPar acting (hk.weaken.un_sub hl.un_succ)
  let t (j : Q.all.ι) (l : ℕ) : CellTask := ⟨.unit, ⊤, treeLay _ (Λ j) l, ⊤, Sieve.sourceCircuit (T j) (prep j) l⟩
  have leaf : LAll Q False (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .unit) (fun _ => .cell) prep :=
    LStgX.before hψ (LAll.embed hQ (.const 1)
      (fun _ => ⟨rfl, fun _ k i => by cases k <;> cases i <;> rfl, nofun⟩) (fun _ => ⟨zero_le_one, fun _ _ _ _ => rfl⟩)
      fun _ => ⟨le_rfl, Lay.inj_cell⟩)
  refine (LJob.natRec (S := fun _ _ => 0) (e := fun i => cells (r i)) (t := t) (w := fun i _ => r i * r i + 1)
    (N := fun i l => 2 * cells (r i) (l + 1)) (N' := fun i => total (r i)) hn he
    ((leaf.named 0).mono (fun _ => le_rfl) (fun _ => Nat.zero_le _) fun _ => le_rfl)
    ?_ fun _ _ _ => total_succ ..).absorb (pbd_total hn) fun _ => total_le ..
  let Q' := QCtx.succ False Q n (fun _ _ => 0) (fun i => cells (r i)) t
  have fine : Q'.Fine := (hQ.round n).code ..
  have down : Q'.Hom (Q.round n) _ _ := .weakenCode ..
  have child := LJob.pred (t := t) he fine ⟨fun _ => rfl, .refl, .refl⟩ (ψ := fun p => p.1.1.1)
    (down.all.trans Ctx.Le.refl.ext) (fun _ => rfl) hQ
  have own (ρ l : ℕ) : (ρ * ρ + 1) ^ l + cells ρ l ≤ 2 * cells ρ (l + 1) := by
    have := pow_le_cells ρ l
    rw [cells, add_mul, one_mul]; omega
  have last := ((conversion.via fine down).slack (Q := Q') (Z := fun p => p.1.2.2.1) (H := fun _ => 0)).mono
    (fun _ => le_rfl) (fun p => own (r p.1.1.1) p.1.1.2.1.n) fun _ => le_rfl
  exact LAll.node (Q := Q') fine (hr.weaken.le down.par) (H := fun p => p.1.2.2.2)
    (e := fun p => cells (r p.1.1.1) p.1.1.2.1.n) (τ := fun p => treeLay _ (Λ p.1.1.1) p.1.1.2.1.n) (fun _ => tree ..)
    child last fun _ => own_le ..

variable (hψ : LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) ⊤ (fun _ => .cell) ⊤ prep)
include hψ

/-- `μ` executions of `U_i` and Fourier sampling, for `i = n + 1`: each contains `w^(k-i)` copies of `Prep`. -/
private theorem CTrial.samplings (hn : PolyU Q.par n) {D : Q.par.ι → ℕ} (hD : PolyU Q.par D)
    {F : ∀ j, V (D (Q.π j)) → Gamma (G j) (k (Q.π j))} (hF : Poly (Q.on fun j => V (D (Q.π j))) fun p => F p.1 p.2.1) :
    CTrial Q (fun i => outcomes (r i) (k i + 1) * (r i * r i + 1) ^ (k i - (n i + 1))) (fun i => copies (r i) (k i + 1))
      fun j => samplings (T j) (prep j) (n (Q.π j) + 1) (F j) := by
  have hi := hk.un_sub hn.un_succ
  have hV : Q.Reg fun j => V (D (Q.π j)) := .bits (hQ.ok.pbd hD.bd)
  have hΓ : Q.Reg fun j => Gamma (G j) (k (Q.π j)) := Small.gamma (hQ.ok.pbd hr.bd) (hQ.ok.pbd hk.bd)
  have he := Poly.sieveCells hr hi
  have hμ : PolyU Q.par _ := .un_outcomes hr hk.un_succ
  have pos i : 0 < outcomes (r i) (k i + 1) := Nat.add_pos_right _ (Nat.clog_pos one_lt_two (by nlinarith))
  have le i : cells (r i) (k i - (n i + 1)) ≤ (3 * k i + 1) * (r i * r i + 1) ^ (k i - (n i + 1)) :=
    (cells_le ..).trans (Nat.mul_le_mul_right _ (by omega))
  have le' i : (r i * r i + 1) ^ (k i - (n i + 1)) ≤ copies (r i) (k i + 1) :=
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos two_pos (pos i)))
  have source := ((cor_sources.size hQ hr hk act hi hψ).behind (c := fun _ => 0) hV
    (.pi_zero (.fin (hQ.ok.poly hD)) (.const _)) fun _ => ⟨rfl, rfl⟩).widen (he.nat_add (.const 1))
      fun _ => (add_comm ..).le
  have sample := (LAll.estimate hQ (τ := fun j => treeLay _ (Λ j) (k (Q.π j) - (n (Q.π j) + 1)))
    (T := fun j => treeAction (T j) (k (Q.π j) - (n (Q.π j) + 1))) (fun _ => tree ..) hΓ
      (cor_sources.action hQ hr hk act hi) hD hF)
  have state := LStgX.seq source (LStgX.seq (LAll.embed (H := fun _ => 0) (f := fun _ y => (0, y)) hQ source.win
    (fun _ => ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) (fun j => ⟨LJob.tgt_le source j, LAll.tgt_inj source j⟩)
    fun j => ⟨LJob.src_le sample j, LAll.src_inj sample j⟩) sample)
  have hp := (((PBd.const 3).mul hk.bd).add (.const 1)).add (.const 2)
  have tidy := BitsOf.at_stage (π := Q.π) (A := fun j l => V (D (Q.π j)) × Tree (r (Q.π j)) (Λ j) l) (P := ⊤)
    (n := fun i => k i - (n i + 1)) (v := fun _ _ x => (enc x).bitAt) fun l =>
      tidy_treeLay (r := r) (Λ := Λ) (x := fun _ => Prod.snd) l (BitsOf.snd .refl)
  have one := (LAll.born state hV he (fun _ => ⟨(treeLay_w ..).1, inj_treeLay _ _ _⟩) (Poly.copies hr hk) hp
    (fun i => by nlinarith [le i, le' i]) (BitsOf.fst .refl) tidy).absorb
      (N' := fun i => (r i * r i + 1) ^ (k i - (n i + 1))) hp fun i => by nlinarith [le i]
  exact ((CTrial.each (N := fun i => (r i * r i + 1) ^ (k i - (n i + 1)))
    (R := fun j _ => sampling (T j) (prep j) (n (Q.π j) + 1) (F j)) hQ (Poly.copies hr hk) hμ
    one.measured.weakenPar).keeping.shown).absorb (.const 2) fun i => by
      nlinarith [Nat.one_le_pow (k i - (n i + 1)) _ (r i * r i).succ_pos]

variable (hG : Poly Q.all fun j => formMod (G j) (k (Q.π j)))
include hG

/-- The outcomes in Step 2 of Algorithm 4.10, for one `i = n + 2`. -/
private theorem CTrial.nextSamplings (hn : PolyU Q.par n) {L : ∀ j, Fin (r (Q.π j)) → Gamma (G j) (k (Q.π j))}
    (hL : Poly Q.all L) :
    CTrial Q (fun i => r i * (outcomes (r i) (k i + 1) * (r i * r i + 1) ^ (k i - (n i + 2)) + 1))
      (fun i => copies (r i) (k i + 1)) fun j => nextSamplings (T j) (prep j) (n (Q.π j)) (L j) := by
  have hΓ : Q.Reg fun j => Gamma (G j) (k (Q.π j)) := Small.gamma (hQ.ok.pbd hr.bd) (hQ.ok.pbd hk.bd)
  have fine := hQ.round r
  have hr' := fine.ok.poly hr.weaken
  have hk' := fine.ok.poly hk.weaken
  have hi' := fine.ok.poly hn.un_succ.weaken
  let g (j : Q.all.ι) (l : ℕ) : Gamma (G j) (k (Q.π j)) := if h : l < r (Q.π j) then L j ⟨l, h⟩ else 1
  have hg : Poly (Q.round r).all fun p => g p.1 p.2.1.n :=
    have entry : Poly (Q.round r).all fun p => L p.1 ⟨p.2.1.n, p.2.2⟩ := hL.weaken.app Poly.var.un_n.toPoly.fin_mk
    (entry.resize_small hΓ.weaken fun _ => trivial).congr fun p => by simp [g, show p.2.1.n < _ from p.2.2]
  have one := samplings (Q := Q.round r) fine hr.weaken hk.weaken (G := fun p => G p.1) (T := fun p => T p.1)
    (by staged) hψ.weakenPar hn.un_succ.weaken
    (hr.un_mul hr).un_succ.weaken (F := fun p => liftMap (g p.1 p.2.1.n) (n (Q.π p.1) + 1))
    (.liftMap hr'.weaken hk'.weaken hG.weaken⁺ hg.weaken hi'.weaken .var)
  refine (CTrial.each (R := fun j l => Sieve.samplings (T j) (prep j) (n (Q.π j) + 2)
    (liftMap (g j l) (n (Q.π j) + 1))) hQ (Poly.copies hr hk) hr (by exact one)).congr fun j => ?_
  simp only [Sieve.nextSamplings, g, Fin.is_lt, dite_true, Fin.eta]

/-- Algorithm 4.10, Step 2. -/
private theorem CTrial.secondStep {L : ∀ j, Fin (r (Q.π j)) → Gamma (G j) (k (Q.π j))} (hL : Poly Q.all L) :
    CTrial Q (fun i => ∑ l ∈ Finset.range (k i - 1),
      (r i * (outcomes (r i) (k i + 1) * (r i * r i + 1) ^ (k i - (l + 2)) + 1) + 1)) (fun i => copies (r i) (k i + 1))
      fun j => .rounds (Sieve.nextSamplings (T j) (prep j)) (fun _ o l => solution (o l))
        (fun i L z l => nextEntry (L l) (i + 1) (z l)) (k (Q.π j) - 1) 0 (L j) := by
  have hΓ : Q.Reg fun j => Gamma (G j) (k (Q.π j)) := Small.gamma (hQ.ok.pbd hr.bd) (hQ.ok.pbd hk.bd)
  have lists : Q.Reg fun j => Fin (r (Q.π j)) → Gamma (G j) (k (Q.π j)) :=
    (Small.finPi (hQ.ok.pbd hr.bd) hΓ).mono fun _ _ _ _ => trivial
  have fine := (hQ.ext lists).round fun i => k i - 1
  have hr' := fine.ok.poly hr.weaken
  have level := fine.ok.poly Poly.var.un_n.un_succ
  have outcomes := nextSamplings (Q := (Q.reg _).round fun i => k i - 1) fine hr.weaken hk.weaken
    (G := fun p => G p.1.1) (T := fun p => T p.1.1) (prep := fun p => prep p.1.1)
    (act.via (fine.ext hΓ.ext.extPar).ok (φ₀ := fun p => p.1) (φ := fun p => ⟨p.1.1.1, p.2.1, trivial⟩)
      ⟨fun _ => rfl, Ctx.Le.refl.ext, Ctx.Le.refl.ext.ext.ext.cut .var fun _ => trivial⟩)
    (hψ.weaken lists).weakenPar hG.weaken⁺ Poly.var.un_n Poly.var.weaken
  refine .rounds (M := fun j => Sieve.nextSamplings (T j) (prep j))
    (N := fun i l => r i * (Sieve.outcomes (r i) (k i + 1) * (r i * r i + 1) ^ (k i - (l + 2)) + 1)) hQ
    (hk.un_sub (.const (UnaryNumber.mk 1))) (Poly.copies hr hk) lists hL (fun _ => trivial)
      (fun _ _ _ _ _ _ _ => trivial)
    outcomes ?_ ?_
  · exact .solutions hr'.weaken .var
  · refine .nextEntries hr'.weaken ?_ ?_ ?_ level.weaken .var
    exacts [(fine.ok.poly hk.weaken).weaken, hG.weaken⁺, Poly.var.weaken.weaken]

open CTrial in
/-- Theorem 4.11: a uniform circuit of size `N poly`, `N = copies r κ`, `κ = k + 1`, carries out Algorithm 4.10, with
the bases that elimination gives. As in Step 1 of the proof, it is the number of applications of `Prep` that counts. -/
theorem Sieve.thm_sieve.size :
    CTrial Q (fun i => copies (r i) (k i + 1)) (fun i => copies (r i) (k i + 1))
      fun j => lifting (T j) (prep j) fun o => Echelon.orthList _ (List.ofFn o) := by
  have hr' : PolyU Q.all fun j => r (Q.π j) := hQ.ok.poly hr
  have hk' : PolyU Q.all fun j => k (Q.π j) := hQ.ok.poly hk
  have hΓ : Q.Reg fun j => Gamma (G j) (k (Q.π j)) := Small.gamma (hQ.ok.pbd hr.bd) (hQ.ok.pbd hk.bd)
  have hp := (hk.bd.mul (hr.bd.add (.const 1))).add (.const 1)
  have total i : _ ≤ (k i * (r i + 1) + 1) * (copies (r i) (k i + 1) + 1) := (count _ _ (k i - 1)).trans_le <| by
    nlinarith [prepCount_le (r := r i) (k := k i), Nat.sub_le (k i) 1,
      Nat.zero_le (k i * (r i + 1) * copies (r i) (k i + 1))]
  have first := CTrial.samplings hQ hr hk act hψ (.const (UnaryNumber.mk 0)) (hr.un_mul hr) (F := fun _ => digit _ _ 0)
    (.digit hr'.weaken hk'.weaken (.const _) .var)
  have fine := hQ.ext first.small
  refine (first.absorb hp fun i => (Nat.le_add_right ..).trans (total i)).bind (knowing_share fine
    (.orthList (hr'.un_mul hr').weaken (.ofFn_fun .var)) fun small basis => ?_)
  replace fine := fine.ext small
  exact (secondStep (Q := (Q.ext _ _).ext _ _) fine hr hk (G := fun p => G p.1.1) (T := fun p => T p.1.1)
    (prep := fun p => prep p.1.1) (by staged) ((hψ.weaken first.small).weaken small) hG.weaken.weaken
    (.firstList hr'.weaken.weaken hk'.weaken.weaken basis)).absorb hp fun i => (Nat.le_add_left ..).trans (total i)

end QL
