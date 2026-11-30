/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Staged.QForms
public import QL.Quantum.Uniform.Tactic.Basic
public import QL.Quantum.Uniform.Staged.QEach

/-! # Uniform staged circuits on all basis states of their registers; the rules of `staged` -/

public section

namespace QL

attribute [staged high] QCtx.Occ.of_small
attribute [staged] QCtx.Occ.prod QCtx.Occ.unit QCtx.Occ.sigma

namespace QStg

variable {Q : QCtx} {rev : Prop} {A B K K' : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc (K j)]
  [∀ j, Enc (K' j)] [Extra] [Phase]

attribute [staged] seq adj step unitary onZero tensor first second onFst onSnd through given rounds ite
 eachFin eachOf computing settled clean tidy
attribute [staged high] cleaned fromClean

section
variable [∀ j, Enc.Injective (K j)]

@[staged high] theorem onFst_all {E : ∀ j, K j → Staged (A j) (B j)} (hQ : Q.Ok) (hK : Q.Reg K)
    (h : QStg (Q.reg K) rev ⊤ ⊤ fun p => E p.1 p.2.1) : QStg Q rev ⊤ ⊤ fun j => .onFst (E j) :=
  (onFst (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) hQ (.of_small hK) h).iff (by simp) (by simp)

@[staged high] theorem onSnd_all {E : ∀ j, K j → Staged (A j) (B j)} (hQ : Q.Ok) (hK : Q.Reg K)
    (h : QStg (Q.reg K) rev ⊤ ⊤ fun p => E p.1 p.2.1) : QStg Q rev ⊤ ⊤ fun j => .onSnd (E j) :=
  (onSnd (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) hQ (.of_small hK) h).iff (by simp) (by simp)

variable {E : ∀ j, Staged (A j) (B j)}

@[staged high + 1] theorem before_all (h : QStg Q rev ⊤ ⊤ E) (hK : Q.Reg K) :
    QStg Q rev ⊤ ⊤ fun j => .onFst fun _ : K j => E j := (h.first (.of_small hK)).iff (by simp) (by simp)

@[staged high + 1] theorem after_all (h : QStg Q rev ⊤ ⊤ E) (hK : Q.Reg K) :
    QStg Q rev ⊤ ⊤ fun j => .onSnd fun _ : K j => E j := (h.second (.of_small hK)).iff (by simp) (by simp)

end

/-- A classical step that is its own inverse. -/
theorem involution [∀ j, Enc.Injective (B j)] (hQ : Q.Ok) (hB : Q.Reg B) {f : ∀ j, B j → B j}
    (hf : Poly (Q.on B) fun p => f p.1 p.2.1) (twice : ∀ j, (f j).Involutive) : QStg Q rev ⊤ ⊤ fun j => .map (f j) :=
  equiv hQ (.of_small hB) f (.of_small hB) hf hf twice twice

/-- A bijection with the inverse `g`. -/
theorem bijection [∀ j, Enc.Injective (A j)] [∀ j, Enc.Injective (B j)] {f : ∀ j, A j → B j} (g : ∀ j, B j → A j)
    (gf : ∀ j a, g j (f j a) = a := by exact fun _ _ => rfl) (fg : ∀ j b, f j (g j b) = b := by exact fun _ _ => rfl)
    (hf : Poly (Q.on A) fun p => f p.1 p.2.1 := by staged) (hg : Poly (Q.on B) fun p => g p.1 p.2.1 := by staged)
    (hQ : Q.Ok := by staged) (hA : Q.Reg A := by staged) (hB : Q.Reg B := by staged) :
    QStg Q rev ⊤ ⊤ fun j => .map (f j) :=
  equiv hQ (.of_small hA) g (.of_small hB) hf hg gf fg

/-- An injection with the left inverse `g`. -/
theorem injection [∀ j, Enc.Injective (A j)] [∀ j, Enc.Injective (B j)] {f : ∀ j, A j → B j} (g : ∀ j, B j → A j)
    (gf : ∀ j a, g j (f j a) = a := by exact fun _ _ => rfl) (hf : Poly (Q.on A) fun p => f p.1 p.2.1 := by staged)
    (hg : Poly (Q.on B) fun p => g p.1 p.2.1 := by staged) (hQ : Q.Ok := by staged) (hA : Q.Reg A := by staged)
    (hB : Q.Reg B := by staged) : QStg Q False ⊤ ⊤ fun j => .map (f j) :=
  map hQ (.of_small hA) (.of_small hB) g hf (hg.extMono fun _ _ _ => trivial) (fun j a _ => gf j a)
    (fun _ _ _ => trivial) nofun

/-- The entry `b` of a row of registers is moved to the register `K`, and blank qubits take its place. -/
@[staged] theorem entry {ι : Q.all.ι → Type} [∀ j, Enumeration (ι j)] [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)]
    [∀ j, DecidableEq (ι j)] [∀ j, Enc.Injective (A j)] [∀ j, Enc.Injective (K j)] [∀ j, Zero (A j)] {b : ∀ j, ι j}
    (hQ : Q.Ok) (hA : Q.Reg A) (all : Q.Reg fun j => ι j → A j) (hK : Q.Reg K) (hb : Poly Q.all b)
    (zero : Poly Q.all fun j => (0 : A j)) :
    QStg Q rev ⊤ (fun j (x : (ι j → A j) × A j × K j) => x.1 (b j) = 0 ∧ True) fun j =>
      .map fun x : (ι j → A j) × K j => (Function.update x.1 (b j) 0, x.1 (b j), x.2) := by
  have rest : Q.Occ (fun j => ι j → A j) fun j x => x (b j) = 0 := .of_small all.of_all
  let putBack j (x : (ι j → A j) × A j × K j) := (Function.update x.1 (b j) x.2.1, x.2.2)
  refine .map hQ (.of_small (all.prod hK)) (rest.prod (.of_small (hA.prod hK)))
    putBack ?forward ?inverse (fun _ _ _ => by simp [putBack]) (fun _ _ _ => by simp) ?range
  case forward => exact (Poly.var.fst.update hb.weaken zero.weaken).mk (by poly)
  case inverse => exact (Poly.var.fst.update hb.weaken Poly.var.snd.fst).mk Poly.var.snd.snd
  case range =>
    rintro - j x ⟨blank, -⟩
    refine ⟨putBack j x, trivial, fun y => ⟨?_, ?_⟩⟩
    · rintro rfl
      simp [putBack]
    · rintro rfl
      simp [putBack, ← blank]

@[staged high] theorem eachFin_all {n : Q.par.ι → ℕ} {E : ∀ j, Fin (n (Q.π j)) → Staged (A j) (B j)} (hQ : Q.Ok)
    (hn : PolyU Q.par n) (hA : Q.Occ A ⊤) (hB : Q.Occ B ⊤)
    (h : QStg (Q.extPar (fun i => Fin (n i)) fun _ _ => True) rev ⊤ ⊤ fun p => E p.1 p.2.1) :
    QStg Q rev ⊤ ⊤ fun j => .each _ (E j) := (eachFin hQ hn hA hB h).iff (by simp) (by simp)

@[staged high] theorem eachOf_all {J : Q.par.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
    [∀ i, Enc.Injective (J i)] {E : ∀ j, J (Q.π j) → Staged (A j) (B j)} (hQ : Q.Ok) (hJ : PolyEnum Q.par J)
    (hA : Q.Occ A ⊤) (hB : Q.Occ B ⊤) (h : QStg (Q.extPar J fun _ _ => True) rev ⊤ ⊤ fun p => E p.1 p.2.1) :
    QStg Q rev ⊤ ⊤ fun j => .eachOf (E j) := (eachOf hQ hJ hA hB h).iff (by simp) (by simp)

@[staged high] theorem tensor_all {E : ∀ j, Staged (A j) (B j)} {F : ∀ j, Staged (K j) (K' j)} (h : QStg Q rev ⊤ ⊤ E)
    (h' : QStg Q rev ⊤ ⊤ F) : QStg Q rev ⊤ ⊤ fun j => .tensor (E j) (F j) := (h.tensor h').iff (by simp) (by simp)

end QStg

end QL
