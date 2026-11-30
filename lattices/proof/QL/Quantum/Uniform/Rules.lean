/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Op
public import QL.Algebra.AddChar.Signs
import QL.Algebra.AddChar.Basic
import QL.Quantum.Stages.Rules.Forms
import QL.Num.ZMod.Basic

/-! # Uniform circuits: products of registers, classical steps, Hadamard gates -/

public section

namespace QL

open Crypto Matrix Ket QL.BinaryTree
open scoped Kronecker

theorem Ket.isUnitary_had : IsUnitary had := by
  ext x y
  obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
    norm_num [mul_apply, ZMod.sum_univ_two, had, Crypto.inv_sqrt_two_mul_self]

theorem Sieve.walsh_eq_piKron (n : ℕ) : F2.walsh n = Crypto.piKron fun _ => Ket.had := by
  ext x y; simp [Crypto.piKron, Ket.had, F2.walsh, Finset.prod_mul_distrib, dotProduct, AddChar.map_sum]

/-- The second register of a pair. -/
theorem Small.snd {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
    (h : Small Γ (fun i => α i × β i) fun _ _ => True) (a : ∀ i, α i) : Small Γ β fun _ _ => True :=
  have ⟨_, hm, le⟩ := h; .of_le hm fun i b _ => (Nat.le_add_left ..).trans (le i (a i, b) trivial)

/-- A qubit has a constant size. -/
theorem Poly.bit_small {Γ : Ctx} {x : Γ.ι → ZMod 2} (h : Poly Γ x) : Poly Γ x :=
  h.resize_small (.zmod (.const 2)) fun _ => trivial

/-- A function from its values in the order of the indices. -/
theorem Poly.of_values {Γ : Ctx} {J α : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc (α i)]
    {f : ∀ i, J i → α i} (hJ : PolyEnum Γ J) (hf : Poly Γ fun i => (Enumeration.list : List (J i)).map (f i)) :
    Poly Γ f :=
  Poly.pairs.1 ((hJ.list_zip hf).congr fun _ => List.map_prod_left_eq_zip.symm)

theorem Ket.had_bit (u v : Bool) :
    had (finTwoEquiv.symm u) (finTwoEquiv.symm v) = (√2 : ℂ)⁻¹ * if u && v then -1 else 1 := by
  cases u <;> cases v
  exacts [show had 0 0 = _ by simp [had], show had 0 1 = _ by simp [had], show had 1 0 = _ by simp [had],
    show had 1 1 = _ by simp [had]]

private theorem QOp.had_eq (x y : ZMod 2) :
    Ket.had x y = (√2 : ℂ)⁻¹ * if finTwoEquiv x && finTwoEquiv y then -1 else 1 :=
  (congrArg₂ Ket.had (finTwoEquiv.symm_apply_apply x) (finTwoEquiv.symm_apply_apply y)).symm.trans (Ket.had_bit ..)

section Rules

variable {Q : QCtx} {A B C D : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc (C j)] [∀ j, Enc (D j)]

variable [Extra]

namespace QOp

variable {U : ∀ j, Matrix (B j) (A j) ℂ}

private theorem gatesOp_map_h {J : Type} [Fintype J] [DecidableEq J] {l : List J} (h : l.Nodup) :
    gatesOp (l.map .h) = Crypto.piKron fun k => if k ∈ l then .of fun u v => (√2 : ℂ)⁻¹ * if u && v then -1 else 1
      else 1 := by
  induction l with
  | nil => exact piKron_one.symm
  | cons k l ih =>
    rw [List.nodup_cons] at h
    have : (Gate.h k).op = (Lens.coord k).lift (.of fun u v => (√2 : ℂ)⁻¹ * if u && v then -1 else 1) := by
      ext x y; simp [Gate.op, Lens.lift_apply, Lens.coord, Function.eq_update_iff]
    rw [List.map_cons, gatesOp_cons, ih h.2, this, lift_coord, ← piKron_mul]
    congr 1; funext j
    obtain rfl | e := eq_or_ne j k <;> simp [*]

section AnyPhase
variable [Phase]

theorem weaken (h : QOp Q U) {P : ∀ j, C j → Prop} (hC : Small Q.all C P) : QOp (Q.ext C P) fun p => U p.1 :=
  h.via (h.ok.ext hC) (.weaken Q C P)

/-! ## Classical steps (P01 Fact A.10 (a)) -/

section
variable [∀ j, Enc.Injective (A j)] [∀ j, Enc.Injective (B j)] [∀ j, DecidableEq (B j)] (hQ : Q.Ok) (hA : Q.Reg A)
  (hB : Q.Reg B)
include hQ hA hB

/-- `|a⟩ ↦ |f a⟩`, where `f` and a left inverse `g` are computed in polynomial time. -/
theorem funMatrix {f : ∀ j, A j → B j} (g : ∀ j, B j → A j) (hf : Poly (Q.on A) fun p => f p.1 p.2.1)
    (hg : Poly (Q.all.ext B fun j b => b ∈ Set.range (f j)) fun p => g p.1 p.2.1) (gf : ∀ j a, g j (f j a) = a) :
    QOp Q fun j => funMatrix (f j) :=
  (QStg.map hQ (.of_small hA) (.of_small hB) g hf (hg.extMono fun _ _ ⟨a, _, e⟩ => ⟨a, e⟩)
    (fun j a _ => gf j a) (fun _ _ _ => trivial) nofun).fused fun _ => Staged.mat_map _

theorem equiv {e : ∀ j, A j ≃ B j} (hf : Poly (Q.on A) fun p => e p.1 p.2.1)
    (hg : Poly (Q.on B) fun p => (e p.1).symm p.2.1) : QOp Q fun j => Crypto.funMatrix (e j) :=
  funMatrix hQ hA hB (fun j => (e j).symm) hf (hg.extMono fun _ _ _ => trivial)
    fun j => (e j).symm_apply_apply

/-- `|a⟩ ↦ |a⟩|f a⟩` -/
theorem compute [∀ j, DecidableEq (A j)] {f : ∀ j, A j → B j}
    (hf : Poly (Q.on A) fun p => f p.1 p.2.1) :
    QOp Q fun j => Crypto.funMatrix fun a => (a, f j a) :=
  funMatrix hQ hA (hA.prod hB) (fun _ => Prod.fst) (Poly.var.mk hf) Poly.var.fst fun _ _ => rfl

end

theorem one [∀ j, Enc.Injective (B j)] [∀ j, DecidableEq (B j)] (hQ : Q.Ok) (hB : Q.Reg B) :
    QOp Q fun j => (1 : Matrix (B j) (B j) ℂ) :=
  funMatrix hQ hB hB (f := fun _ b => b) (fun _ b => b) .var .var fun _ _ => rfl

/-- A classical step after `U` need be computed, and invertible, only on a set `S` of basis states that contains those
in the image of `U`. -/
theorem funMatrix_mul [∀ j, Fintype (B j)] [∀ j, Enc.Injective (C j)] [∀ j, DecidableEq (C j)] (h : QOp Q U)
    (hC : Q.Reg C) (S : ∀ j, B j → Prop) (supp : ∀ j b a, U j b a ≠ 0 → S j b) {f : ∀ j, B j → C j} (g : ∀ j, C j → B j)
    (hf : Poly (Q.all.ext B S) fun p => f p.1 p.2.1)
    (hg : Poly (Q.all.ext C fun j c => ∃ b, S j b ∧ f j b = c) fun p => g p.1 p.2.1)
    (gf : ∀ j b, S j b → g j (f j b) = b) : QOp Q fun j => Crypto.funMatrix (f j) * U j :=
  have reached := QStg.settled h
  have within j b : (⊤ ∧ ∃ a, ⊤ ∧ U j b a ≠ 0) → S j b := fun ⟨_, a, _, ne⟩ => supp j b a ne
  (reached.seq (.map h.ok reached.tgt (.of_small hC) g (hf.extMono within)
    (hg.extMono fun j _ ⟨b, o, e⟩ => ⟨b, within j b o, e⟩) (fun j b o => gf j b (within j b o))
    (fun _ _ _ => trivial) nofun)).fused fun _ => by simp

/-! ## Several registers -/

theorem ctl [∀ j, Enc.Injective (C j)] [∀ j, DecidableEq (C j)] {U : ∀ j, C j → Matrix (B j) (A j) ℂ} (hQ : Q.Ok)
    (hC : Q.Reg C) (h : QOp (Q.reg C) fun p => U p.1 p.2.1) : QOp Q fun j => ctl (U j) :=
  ((QStg.onSnd (E := fun j c => .step (U j c)) (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) hQ (.of_small hC) h).iff
    (by simp) (by simp)).fused fun _ => Staged.mat_onSnd _

theorem one_kronecker [∀ j, Enc.Injective (C j)] [∀ j, DecidableEq (C j)] (hC : Q.Reg C) (h : QOp Q U) :
    QOp Q fun j => (1 : Matrix (C j) (C j) ℂ) ⊗ₖ U j :=
  (ctl (U := fun j _ => U j) h.ok hC (h.weaken hC)).congr fun _ => Ket.ctl_const _

theorem kronecker_one [∀ j, Enc.Injective (C j)] [∀ j, DecidableEq (C j)] (h : QOp Q U) (hC : Q.Reg C) :
    QOp Q fun j => U j ⊗ₖ (1 : Matrix (C j) (C j) ℂ) :=
  ((QStg.onFst (E := fun j _ => .step (U j)) (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) h.ok (.of_small hC)
    (h.weaken hC)).iff (by simp) (by simp)).fused fun _ => (Staged.mat_onFst _).trans (Ket.ctl_const_swap _)

theorem kronecker {V : ∀ j, Matrix (D j) (C j) ℂ} (h : QOp Q U) (h' : QOp Q V) : QOp Q fun j => U j ⊗ₖ V j :=
  ((QStg.tensor h h').iff (by simp) (by simp)).fused fun _ => Staged.mat_tensor ..

/-- `U` on a register whose basis states are named through the bijection `e`. -/
theorem conj [∀ j, Enc.Injective (C j)] {U : ∀ j, Matrix (B j) (B j) ℂ}
    (h : QOp Q U) (hC : Q.Reg C) {e : ∀ j, C j ≃ B j} (hf : Poly (Q.on C) fun p => e p.1 p.2.1)
    (hg : Poly (Q.on B) fun p => (e p.1).symm p.2.1) : QOp Q fun j => (U j).submatrix (e j) (e j) :=
  have there := QStg.equiv (rev := True) (P := ⊤) h.ok (.of_small hC) (fun j => (e j).symm) (QStg.src h) hf hg
    (fun j => (e j).symm_apply_apply) fun j => (e j).apply_symm_apply
  (there.undoing h).fused fun _ => by rw [Staged.mat_map_seq, Staged.mat_seq_adj_map]; rfl

/-! ## Gates -/

theorem had (hQ : Q.Ok) : QOp Q fun _ => had :=
  ((h hQ).conj (C := fun _ => ZMod 2) (.zmod (.const 2)) (e := fun _ => finTwoEquiv) Poly.var.bitEquiv
    Poly.var.bitEquiv_symm).congr fun _ => Matrix.ext fun x y => (had_eq x y).symm

/-- Hadamard gates on `n` qubits. -/
theorem walsh (hQ : Q.Ok) {n : Q.par.ι → ℕ} (hn : PolyU Q.par n) : QOp Q fun j => F2.walsh (n (Q.π j)) :=
  ((gates hQ hn (D := fun i => (List.finRange (n i)).map .h)
    ((hn.list_ofFn Poly.var.gate_h).congr fun _ => List.ofFn_eq_map) fun _ => List.forall_mem_map.2 fun _ _ =>
      trivial).conj
    (.bits (hQ.pbd hn.bd)) (e := fun _ => .piCongrRight fun _ => finTwoEquiv)
    (Poly.var.fun_map (φ := fun _ (x : ZMod 2) => finTwoEquiv x) Poly.var.bitEquiv)
    (Poly.var.fun_map (β := fun _ => ZMod 2) (φ := fun _ => finTwoEquiv.symm) Poly.var.bitEquiv_symm)).congr fun _ => by
      ext x y
      simp [gatesOp_map_h (List.nodup_finRange _), Sieve.walsh_eq_piKron, had_eq, Crypto.piKron]
      rfl

/-- Hadamard gates on the qubits `J`. -/
theorem kron_had {J : Q.par.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] (hJ : PolyEnum Q.par J) (hQ : Q.Ok) :
    QOp Q fun j => Crypto.piKron fun _ : J (Q.π j) => Ket.had := by
  have e {J : Type} [Enumeration J] (x : J → ZMod 2) :
      (Enumeration.list : List J).map x = (Enumeration.list : List (Fin (Enumeration.card J))).map
        (x ∘ Enumeration.equiv J) := by
    rw [← List.map_map]; exact congrArg _ (List.map_get_finRange _).symm
  refine ((walsh hQ hJ.enumCard).conj (.pi (hQ.poly hJ) (.zmod (.const 2)))
    (e := fun _ => .arrowCongr (Enumeration.equiv _).symm (.refl _))
    (.of_values (hQ.poly (PolyEnum.fin hJ.enumCard)).weaken (Poly.var.values.congr fun _ => e _))
    (.of_values (hQ.poly hJ).weaken (Poly.var.values.congr fun _ => ?_))).congr fun j => ?_
  · exact ((e _).trans (List.map_congr_left fun _ _ => by simp)).symm
  · ext x y
    simpa [Sieve.walsh_eq_piKron, Crypto.piKron] using (Enumeration.equiv _).prod_comp fun k => Ket.had (x k) (y k)

/-- A diagonal gate is applied to the value `g`, which is computed and erased. -/
theorem diagonal_comp [∀ j, Fintype (B j)] [∀ j, Enc.Injective (B j)] [∀ j, DecidableEq (B j)] {K : Type} [Enc K]
    [Enc.Injective K] [Fintype K] [DecidableEq K] {z : K → ℂ} (hz : QOp Q fun _ => diagonal z) (hB : Q.Reg B)
    {g : ∀ j, B j → K} (hg : Poly (Q.on B) fun p => g p.1 p.2.1) : QOp Q fun j => diagonal fun b => z (g j b) := by
  refine (((hz.one_kronecker hB).mul (compute hz.ok hB hz.src hg)).funMatrix_mul hB (fun j x => x.2 = g j x.1)
    (fun j x b h => ?_) (f := fun _ => Prod.fst) (fun j b => (b, g j b)) Poly.var.fst
    (Poly.var.mk (hg.extMono fun _ _ _ => trivial)) fun _ _ e => e ▸ rfl).congr fun j => ?_
  · by_contra e
    simp [mul_funMatrix_apply, one_apply, diagonal_apply] at h
    grind
  · ext x y
    simp [mul_apply, funMatrix_apply, Fintype.sum_prod_type, one_apply, diagonal_apply]
    grind

end AnyPhase

/-- A phase that is an eighth root of unity: the `k`-th of seven T gates is applied if `k < f mod 8`. -/
theorem diagonal_pow [∀ j, Fintype (B j)] [∀ j, Enc.Injective (B j)] [∀ j, DecidableEq (B j)] (hQ : Q.Ok) (hB : Q.Reg B)
    {f : ∀ j, B j → ℕ} (hf : Poly (Q.on B) fun p => f p.1 p.2.1) :
    QOp Q fun j => diagonal fun b => Lang.ω₈ ^ f j b := by
  have residue : Poly (Q.on B) fun p => f p.1 p.2.1 % 8 := hf.let_ (f := fun _ x => x % 8)
    (((Poly.var.nat_bodd.nat_bit (Poly.var.nat_div2.nat_bodd.nat_bit (Poly.var.nat_div2.nat_div2.nat_bodd.nat_bit
      (.const 0)))).congr fun p => by
        simp only [Nat.bit_val, ← Nat.mod_two_of_bodd, Nat.div2_val]; omega).resize_small (.nat_le (.const 8))
      fun _ => (Nat.mod_lt _ (by decide)).le)
  have T (k : ℕ) :=
    diagonal_comp (t hQ) hB (g := fun j b => decide (k < f j b % 8)) ((Poly.const k).nat_lt residue).decide
  refine (((((((T 0).mul (T 1)).mul (T 2)).mul (T 3)).mul (T 4)).mul (T 5)).mul (T 6)).congr fun j => ?_
  simp only [diagonal_mul_diagonal]
  congr! with b
  rw [pow_eq_pow_mod _ (show Lang.ω₈ ^ 8 = 1 by rw [show 8 = 4 * 2 from rfl, pow_mul]; simp)]
  have := Nat.mod_lt (f j b) (show 0 < 8 by norm_num)
  generalize f j b % 8 = r at *
  interval_cases r <;> simp [pow_succ]

omit [Extra] in
/-- The controlled Hadamard gate is `S H T X T⁻¹ H S⁻¹`, where `X` is a controlled NOT gate; here for a control `R` that
is computed (for the gate itself: `GateSet.exists_machine_words`). -/
private theorem had_ite_eq (R : Prop) [Decidable R] : (if R then Ket.had else 1) =
    (diagonal fun b => Lang.ω₈ ^ (2 * b.val)) * Ket.had * (diagonal fun b => Lang.ω₈ ^ (1 * b.val)) *
      Crypto.funMatrix (· + if R then 1 else 0) * (diagonal fun b => Lang.ω₈ ^ (7 * b.val)) * Ket.had *
      diagonal fun b : ZMod 2 => Lang.ω₈ ^ (6 * b.val) := by
  have := Lang.ω₈_pow_four
  ext x y
  split <;> obtain rfl | rfl := ZMod.two_cases x <;> obtain rfl | rfl := ZMod.two_cases y <;>
    simp [mul_apply, ZMod.sum_univ_two, Ket.had, funMatrix_apply, ZMod.val_one, CharTwo.add_self_eq_zero,
      inv_sqrt_two_eq, -Lang.ω₈_sq] <;>
    grind

/-- The controlled Hadamard gate. -/
theorem had_ite (hQ : Q.Ok) {R : Q.all.ι → Prop} [∀ j, Decidable (R j)] (hR : Poly Q.all R) :
    QOp Q fun j => if R j then Ket.had else 1 := by
  have T (k : ℕ) := diagonal_pow hQ (B := fun _ => ZMod 2) (.zmod (.const 2)) (f := fun _ b => k * b.val)
    ((Poly.const k).nat_mul Poly.var.bit_small.zmod_val)
  have r : Poly Q.all fun j => if R j then (1 : ZMod 2) else 0 := .ite' hR (.const 1) (.const 0)
  have X := equiv hQ (A := fun _ => ZMod 2) (.zmod (.const 2)) (.zmod (.const 2))
    (e := fun j => .addRight (if R j then 1 else 0)) (Poly.var.bit_small.zmod_add r.weaken)
    (Poly.var.bit_small.zmod_add r.weaken.zmod_neg)
  exact (((((((T 2).mul (had hQ)).mul (T 1)).mul X).mul (T 7)).mul (had hQ)).mul (T 6)).congr fun j =>
    (had_ite_eq _).symm

end QOp

namespace QState

variable [Phase] {φ : ∀ j, A j → ℂ}

theorem ket [∀ j, Enc.Injective (A j)] [∀ j, DecidableEq (A j)] (hQ : Q.Ok) (hA : Q.Reg A) {a : ∀ j, A j}
    (ha : Poly Q.all a) : QState Q fun j => ket (a j) :=
  (QOp.funMatrix hQ .unit hA (f := fun j _ => a j) (fun _ _ => ()) ha.weaken .unit fun _ _ => rfl).congr fun j => by
    ext; simp [funMatrix_apply, Pi.single_apply]

theorem mulVec [∀ j, Fintype (A j)] {U : ∀ j, Matrix (B j) (A j) ℂ} (hU : QOp Q U) (h : QState Q φ) :
    QState Q fun j => U j *ᵥ φ j :=
  (hU.mul h).congr fun _ => (replicateCol_mulVec ..).symm

/-- A uniform circuit is unitary. -/
theorem nsq_eq [∀ j, Fintype (A j)] [∀ j, Enc.Injective (A j)] (h : QState Q φ) (j) : Quantum.nsq (φ j) = 1 := by
  classical
  obtain ⟨n, D, m, -, -, wf, -, fit, e⟩ := h.flat
  rw [← Quantum.nsq_mulVec_of_isometry _ (funMatrix_isometry (prefixCode_injective_of_fit (fit j))), ← e,
    Quantum.nsq_mulVec_of_isometry _ (wf _).isUnitary, nsq_ket]

end QState

end Rules

/-! ## The controlled Hadamard gate: one further gate, or a product of gates of the machine -/

/-- The controlled Hadamard gate is applied. This is true of all further gates (`ofMachine`); a proof names the circuit
that `extract` reads. -/
class Extra.Had [Extra] : Prop where
  gate {Q : QCtx} (hQ : Q.Ok) : QOp Q fun _ => Ket.ctl fun c : Bool => if c then Ket.had else 1

/-- Whatever the further gates are, the gate is a product of gates of the machine. -/
theorem Extra.Had.ofMachine [Extra] : Extra.Had where
  gate {Q} hQ :=
    have control : Q.Reg fun _ => Bool := .bool
    have block := QOp.had_ite (hQ.ext control) (R := fun p => p.2.1 = true) Poly.var.eq_true
    ((QStg.onSnd (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) (E := fun _ c => .step (if c = true then Ket.had else 1))
      hQ (.of_small control) (QStg.step block)).iff (by simp) (by simp)).fused fun _ => Staged.mat_onSnd _

/-- The machine lacks the gate. -/
instance Extra.Had.product : Extra.Had := .ofMachine

end QL
