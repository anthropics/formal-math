/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Prepare.Regev.Uniform
public import QL.Quantum.Texts.Gates.Templates
import QL.Quantum.Staged.Written.Applied
import QL.Quantum.Stages.Rules.Forms

/-! # P01 Construction B.1 as a template with one call of `𝒞°` and one call of its inverse -/

public section

namespace QL.Regev

open Crypto Matrix Staged Ket
open scoped Kronecker

/-- The distance of the state at the end of Construction B.1 from `∑ μ(y)^(1/2) |y⟩ ⊗ |0⟩`, in the words of the trusted
statements. -/
theorem Step.stateNear (s : Step) {W : Type} [Fintype W] [DecidableEq W] [Zero W] {V : _ → Staged W W} {out}
    {μ : PMF (Fin s.m → ℤ)} {δ : ℝ} (h : gap s.final Words.val ((regev s V 0 out).mat · ()) (squareRootState μ) ≤ δ) :
    StateNear (fun p => (p.1.2.val, p.1.1, p.2)) ((s.circuit V out).mat · 0) (besideZero fun y => √(μ.real y)) δ := by
  have column : ((s.circuit V out).mat · 0) = ((regev s V 0 out).mat · ()) :=
    funext fun p => congrFun₂ (Staged.mat_map_seq (fun _ : Unit => 0) (s.circuit V out)).symm p ()
  refine column ▸ .of_gap h (fun _ _ e => ?_) (fun _ _ e => congrArg (·.1.2) e) (fun _ => rfl)
    (fun p zero => ⟨p.1.2, ?_⟩) (hasSum_norm_root_sq _).summable
  · simpa [Prod.ext_iff, Words.val_injective.eq_iff, and_assoc, and_comm, and_left_comm] using e
  · exact Prod.ext (Prod.ext (congrArg Prod.fst zero).symm rfl) (congrArg Prod.snd zero).symm

section
variable (s : Step) {O H : Type} (V : Words s.m s.log → Staged (O × H) (O × H))
  (out : Words s.m s.log → O → Option (Words s.m s.errWidth))

/-- The circuit of Construction B.1; the qubits `O` of `𝒞`, among them its output register, are counted among the
registers of the construction. -/
@[expose] noncomputable def Step.calling : Staged ((s.Regs × O) × H) ((s.Regs × O) × H) :=
  aside s.prepare ⨾ (guided fun r => V r.1.second) ⨾ aside (clean enc) ⨾
  writes (fun p => ((Size.subtract out p.1.1 p.1.2, p.1.2), p.2)) (·.1.1.1.first) ⨾ aside (clean enc) ⨾
  (guided fun r => V r.1.second).adj ⨾ aside s.finish

theorem Step.along_calling : (s.calling V out).Along (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (s.circuit V fun t w => out t w.1) := by
  have around {A₀ A M : Type} (e : A₀ ≃ A) {f₀ : A₀ → M} {f : A → M} {g₀ : M → A₀} {g : M → A} (E : Staged M M)
      (first : ∀ a, f (e a) = f₀ a) (last : ∀ m, g m = e (g₀ m)) :
      (Staged.map f₀ ⨾ E ⨾ .map g₀).Along e e (.map f ⨾ E ⨾ .map g) :=
    (Along.map e.injective Function.injective_id first fun a _ => e.surjective a).seq
      ((Along.refl E).seq (.map Function.injective_id e.injective last fun m _ => ⟨m, rfl⟩))
  have beside (E : Staged s.Regs s.Regs) : (aside E).Along (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
      (onFst fun _ : O × H => E) := around _ _ (fun _ => rfl) fun _ => rfl
  have call : (guided fun r : s.Regs => V r.1.second).Along (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
      (onSnd fun r => V r.1.second) := around _ _ (fun _ => rfl) fun _ => rfl
  refine (beside _).seq (call.seq ((beside _).seq (.seq (.seq (e' := Equiv.prodAssoc ..) ?_ ?_)
    ((beside _).seq (call.adj.seq (beside _))))))
  · exact .map (Equiv.injective _) (Equiv.injective _) (fun _ => rfl) fun p _ => Equiv.surjective _ p
  · exact .holds (Equiv.injective _) fun _ => rfl

variable {s V out} in
/-- If `𝒞°` adds `k` to a counter among its qubits, the whole circuit leaves the counter as it is. -/
theorem Step.calling_counter [Fintype O] [DecidableEq O] [Fintype H] [DecidableEq H] {M : Type} [AddCommGroup M]
    {count : H → M} {k : M} (adds : ∀ t p q, (V t).mat p q ≠ 0 → count p.2 = count q.2 + k) {p q}
    (ne : (s.calling V out).mat p q ≠ 0) : count p.2 = count q.2 := by
  rw [← (s.along_calling V out).mat.eq, s.mat_circuit, Step.op, around, erase] at ne
  obtain ⟨prepared, ne, first⟩ := exists_of_mul_ne_zero ne
  obtain ⟨erased, last, ne⟩ := exists_of_mul_ne_zero ne
  obtain ⟨called, ne, forth⟩ := exists_of_mul_ne_zero ne
  obtain ⟨subtracted, back, middle⟩ := exists_of_mul_ne_zero ne
  have kept {X Y : Type} {U : Matrix X Y ℂ} {x y} (ne : (U ⊗ₖ (1 : Matrix (O × H) _ ℂ)) x y ≠ 0) : x.2 = y.2 :=
    by_contra fun differ => ne (by simp [kroneckerMap_apply, one_apply_ne differ])
  have call {x y : s.Regs × O × H} (ne : Ket.ctl (fun r : s.Regs => (V r.1.second).mat) x y ≠ 0) :
      count x.2.2 = count y.2.2 + k := adds x.1.1.second _ _ fun zero => ne (by simp [Ket.ctl, zero])
  have unchanged : subtracted.2 = called.2 :=
    by_contra fun differ => middle (by simp [funMatrix_apply, Prod.ext_iff, differ])
  refine add_right_cancel (b := k) ?_
  calc count p.2 + k = count erased.2.2 + k := congrArg (count ·.2 + k) (kept last)
    _ = count called.2.2 := unchanged ▸ (call (star_ne_zero.1 back)).symm
    _ = count prepared.2.2 + k := call forth
    _ = count q.2 + k := congrArg (count ·.2 + k) (kept first)

end

variable [HMode] [Among] [Extra] [Extra.Had] [Extra.Hosted]
  {Q : QCtx} {F : Family Q} (h : F.Polys) (hQ : Q.Ok) (valid : ∀ j, (F.step j).Valid)
  {a o : Q.par.ι → ℕ} {n : ℕ} {O : Q.all.ι → Type} [∀ j, Enc (O j)] [∀ j, Enc.Injective (O j)] [∀ j, Fintype (O j)]
  [∀ j, DecidableEq (O j)] (answer : Q.Reg O)
  {V : ∀ (𝓑 : Plug) j, Words (F.step j).m (F.step j).log → Staged (O j × 𝓑.Regs 1) (O j × 𝓑.Regs 1)}
  {out : ∀ j, Words (F.step j).m (F.step j).log → O j → Option (Words (F.step j).m (F.step j).errWidth)}
  (unitary : HStg (Q.reg fun j => Words (F.step j).m (F.step j).log) True a o (fun _ => n) (fun _ => 1) (fun _ => 1)
    (.when ⊤) (.when ⊤) (fun 𝓑 p => V 𝓑 p.1 p.2.1) (.only false))
  (output : Poly ((Q.reg fun j => Words (F.step j).m (F.step j).log).on fun p => O p.1)
    fun p => out p.1.1 p.1.2.1 p.2.1)
include h hQ valid answer unitary output

/-- After Construction B.1: the circuit consists of `𝒞°`, the inverse of `𝒞°` and polynomially many further operations.
Here `𝒞°` calls the given circuit once. -/
theorem Family.Polys.hStg_calling : HStg Q False a o (fun _ => 2 * n + 17) (fun _ => 2) (fun _ => 1) (.when ⊤) (.when ⊤)
    (fun 𝓑 j => (F.step j).calling (V 𝓑 j) (out j)) (.only false) := by
  have regs : Q.Occ (fun j => (F.step j).Regs) ⊤ := .of_small (h.regs hQ)
  have coset := unitary.via (hQ.ext regs.small) (φ := fun p => ⟨p.1, p.2.1.1.second, trivial⟩)
    ⟨fun _ => rfl, .refl, Ctx.Le.refl.ext.cut Poly.var.fst.fst.snd fun _ => trivial⟩
  have call : HStg Q True a o (fun _ => n + 2) (fun _ => 1) (fun _ => 1) (.when ⊤) (.when ⊤)
      (fun 𝓑 j => guided fun r : (F.step j).Regs => V 𝓑 j r.1.second) (.only false) :=
    (HStg.guided (r := fun _ => 1) (A := O) (B := O) (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) hQ regs
      (C := fun 𝓑 j r => V 𝓑 j r.1.second) coset).codes
      (fun _ _ _ => by simp [Codes.when]) fun _ _ _ => by simp [Codes.when]
  let J (n c : ℕ) (C : ∀ k : Plug × Q.all.ι, Staged (((F.step k.2).Regs × O k.2) × k.1.Regs 1)
      (((F.step k.2).Regs × O k.2) × k.1.Regs 1)) : Prop :=
    let held := Codes.when (A := fun j => (F.step j).Regs × O j) ⊤
    HStg Q False a o (fun _ => n) (fun _ => c) (fun _ => 1) held held (fun 𝓑 j => C (𝓑, j)) (.only false)
  refine HStg.steps (h.whole hQ valid answer output (φ := (·.2)) (J := J) (l := 1) (s := 1) (n := n + 2)
    (fun first next => HStg.seq first next) (beside := fun _ E => aside E)
    (fun E => HStg.aside (r := fun _ => 1) E (.of_small answer))
    (S := fun k => writes (fun p => ((Size.subtract (out k.2) p.1.1 p.1.2, p.1.2), p.2)) (·.1.1.1.first))
    (V := fun k => guided fun r => V k.1 k.2 r.1.second) (fun subtract => ?_) call.oneWay call.adj)
    (.const 1) (fun _ => by omega) fun _ => rfl
  have moved := (HStg.small (rev := False) (a := a) (o := o) (r := fun _ => 1) (QStg.step subtract) (.const _)).fused
  have shown := HStg.holds (rev := False) (a := a) (o := o) (r := fun _ => 1) hQ moved.tgt (.const _)
    (v := fun _ _ p => enc p.1.1.1.first) 5 fun _ _ _ _ code =>
      (Codes.when_eq_some.1 code).2 ▸ BinaryTree.At.of_part? (path := .replicate 5 false) rfl
  exact ((moved.seq shown).free (tight := .only false)).congr
    fun _ _ => congrArg (· ⨾ _) (congrArg Staged.step (by
      classical
      ext ⟨p, g⟩ ⟨q, g'⟩
      by_cases same : g = g' <;> simp [funMatrix_apply, one_apply, same]))

end QL.Regev
