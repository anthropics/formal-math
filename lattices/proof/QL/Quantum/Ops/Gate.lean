/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc
import QL.Poly.Tactic.Enc.Derive
import QL.Comb.List.Basic
public import Crypto.Circuit.Operator
public import QL.Ket.Measure.Born
public import QL.Ket.Operator.Lens
public import QL.Poly.Core.Poly
public import Crypto.Util.Sqrt

/-! # The circuits of the library

A gate is a Hadamard gate, a T gate, a NOT gate with at most two controls, a foreign gate (`Extra`), or adds to some
wires the bits that a program of the tree machine computes from other wires (P01 Fact A.10 (a)). A job is a list of
gates on `w` wires; its answer is the outcome of measuring all wires. -/

public section

namespace QL

open Crypto Matrix QL.BinaryTree

theorem Ket.norm_ω₈ : ‖Lang.ω₈‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← norm_pow, Lang.ω₈_sq]
  simp

theorem Ket.star_ω₈ : star Lang.ω₈ = Lang.ω₈ ^ 7 := by
  rw [show 7 = 4 + 2 + 1 from rfl, pow_succ, pow_add, Lang.ω₈_pow_four, Lang.ω₈_sq]
  simp [Lang.ω₈, Complex.ext_iff]

theorem Ket.inv_sqrt_two_eq : (√2 : ℂ)⁻¹ = (Lang.ω₈ - Lang.ω₈ ^ 3) / 2 := by
  rw [pow_succ, Lang.ω₈_sq, ← Complex.ofReal_inv, ← Real.sqrt_div_self]
  apply Complex.ext <;> simp [Lang.ω₈]

/-- A gate that the machine does not have and that is known by its name only; it has `a` controls and `o` other
qubits. -/
structure Foreign : Type where
  name : BinaryTree
  (a o : ℕ)
  deriving @[expose] DecidableEq, Enc

/-- What the foreign gates do: a unitary operator for each content of the controls. -/
structure HEnv : Type where
  V : (f : Foreign) → (Fin f.a → Bool) → Matrix (Fin f.o → Bool) (Fin f.o → Bool) ℂ
  unitary : ∀ f x, Ket.IsUnitary (V f x)

attribute [class] HEnv

namespace HEnv

/-- All foreign gates are the identity. -/
@[expose] noncomputable def trivial : HEnv := ⟨fun _ _ => 1, fun _ _ => .one⟩

/-- The foreign gate or its inverse. -/
@[expose] def dir (E : HEnv) (f : Foreign) (inv : Bool) (x : Fin f.a → Bool) :
    Matrix (Fin f.o → Bool) (Fin f.o → Bool) ℂ := bif inv then (E.V f x)ᴴ else E.V f x

theorem dir_not (E : HEnv) (f b x) : E.dir f (!b) x = (E.dir f b x)ᴴ := by cases b <;> simp [dir]

theorem isUnitary_dir (E : HEnv) (f b x) : Ket.IsUnitary (E.dir f b x) := by
  cases b
  exacts [E.unitary f x, (E.unitary f x).adj]

theorem dir_trivial (f b x) : trivial.dir f b x = 1 := by cases b <;> simp [dir, trivial]

end HEnv

/-- Gates on the wires `ι`. -/
inductive Gate (ι : Type) : Type
  | h (i : ι)
  | t (i : ι)
  /-- `outs := outs ⊕ c ins` -/
  | xor (c : BinaryTree) (fuel : ℕ) (ins outs : List ι)
  /-- a foreign gate (`inv = false`) or its inverse -/
  | ext (f : Foreign) (inv : Bool) (ins outs : List ι)
  /-- NOT, controlled NOT, Toffoli: `i` is flipped if all of `cs` (at most two) are one -/
  | ccx (cs : List ι) (i : ι)

/-- The program that returns the conjunction of at most two bits. -/
@[expose] def allCode : BinaryTree :=
  let next (c : BinaryTree) : BinaryTree :=
    .comp (.pair .id .id) (.cond (.quote (.bits [true])) (.cond (.quote (.bits [false])) c))
  next (next (.quote (.bits [true])))

@[simp] theorem size_allCode : allCode.size = 93 := by decide +kernel

theorem answer_allCode {x : List Bool} (h : x.length ≤ 2) : answer allCode 20 x = [x.all id] := by
  rcases x with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · decide +kernel
  · cases a <;> decide +kernel
  · cases a <;> cases b <;> decide +kernel
  · simp at h

/-- The foreign gates and the inverses of foreign gates that may be applied. -/
class Allowed : Type where
  ok : Foreign → (inv : Bool) → Prop

/-- The gates in `S` and their inverses. -/
@[expose, reducible] def Allowed.both (S : Foreign → Prop) : Allowed := ⟨fun f _ => S f⟩

/-- What the foreign gates do, and which of them circuits may contain, with their inverses. -/
class Extra : Type where
  env : HEnv
  allows : Foreign → Prop

/-- No foreign gate; what is named as one does nothing. -/
noncomputable instance (priority := low) Extra.none : Extra := ⟨.trivial, fun _ => False⟩

instance (priority := low) Extra.allowed [Extra] : Allowed := .both Extra.allows

attribute [instance] Extra.env

/-- Whether the gate `t` may be used; without it a circuit has Hadamard gates and classical gates only. -/
class Phase : Type where
  allow : Prop

/-- All gates of the machine. -/
instance (priority := low) Phase.all : Phase := ⟨True⟩

/-- No gate `t`. -/
@[expose, reducible] def Phase.none : Phase := ⟨False⟩

@[simp] theorem Phase.allow_all : Phase.all.allow := trivial

namespace Gate

variable {ι κ : Type}

/-- The gate on other wires. -/
@[expose] def map (f : ι → κ) : Gate ι → Gate κ
  | h i => h (f i)
  | t i => t (f i)
  | xor c fuel ins outs => xor c fuel (ins.map f) (outs.map f)
  | ext g b ins outs => ext g b (ins.map f) (outs.map f)
  | ccx cs i => ccx (cs.map f) (f i)

@[simp] theorem map_ccx (f : ι → κ) (cs i) : (ccx cs i).map f = ccx (cs.map f) (f i) := rfl

/-- The steps of the program and the numbers of wires read and written are at most `B`. -/
@[expose] def Fits (B : ℕ) : Gate ι → Prop
  | xor _ fuel ins outs => fuel ≤ B ∧ ins.length ≤ B ∧ outs.length ≤ B
  | ccx .. => 20 ≤ B
  | _ => True

theorem Fits.mono {B B' : ℕ} {g : Gate ι} (hg : g.Fits B) (h : B ≤ B') : g.Fits B' := by
  cases g with
  | xor =>
    obtain ⟨fuel, ins, outs⟩ := hg
    exact ⟨fuel.trans h, ins.trans h, outs.trans h⟩
  | ccx => exact le_trans hg h
  | _ => trivial

/-- The gate as a tree, the wires in unary; `ccx` carries the program that computes it, laid out as for `xor`. -/
@[expose] def raw {w : ℕ} : Gate (Fin w) → BinaryTree
  | h i => ofUnary 0 ⫶ ofUnary i
  | t i => ofUnary 1 ⫶ ofUnary i
  | xor c fuel ins outs =>
    ofUnary 2 ⫶ c ⫶ ofUnary fuel ⫶ list (ins.map fun i : Fin w => ofUnary i)
      ⫶ list (outs.map fun i : Fin w => ofUnary i)
  | ext f b ins outs =>
    ofUnary 3 ⫶ enc f ⫶ enc b ⫶ list (ins.map fun i : Fin w => ofUnary i) ⫶ list (outs.map fun i : Fin w => ofUnary i)
  | ccx cs j => ofUnary 4 ⫶ allCode ⫶ ofUnary 20 ⫶ list (cs.map fun i : Fin w => ofUnary i) ⫶
      list ([j].map fun i : Fin w => ofUnary i)

theorem raw_injective {w : ℕ} : (raw (w := w)).Injective := by
  have wires : Function.Injective fun l : List (Fin w) => list (l.map fun i : Fin w => ofUnary i) :=
    list_injective.comp (List.map_injective_iff.2 (ofUnary_injective.comp Fin.val_injective))
  rintro (i | i | ⟨c, f, a, b⟩ | ⟨c, f, a, b⟩ | _) (j | j | ⟨c', f', a', b'⟩ | ⟨c', f', a', b'⟩ | _) e <;>
    simp only [raw, cons.injEq, ofUnary_injective.eq_iff, Fin.val_inj, wires.eq_iff] at e <;> try simp_all
  exact ⟨Enc.Injective.inj e.1, Enc.Injective.inj e.2.1⟩

theorem fits_size {w : ℕ} (g : Gate (Fin w)) : g.Fits g.raw.size := by
  cases g with
  | xor c fuel ins outs =>
    have ins_lt : _ < _ := length_lt_size (ins.map fun i : Fin w => ofUnary i)
    have outs_lt : _ < _ := length_lt_size (outs.map fun i : Fin w => ofUnary i)
    simp only [Fits, raw, size_cons, size_ofUnary, List.length_map] at *
    omega
  | ccx => simp only [Fits, raw, size_cons, size_ofUnary]; omega
  | _ => trivial

/-- The bits on the first `n` wires of a list. -/
@[expose] def read (n : ℕ) (l : List ι) (y : ι → Bool) : Fin n → Bool := fun k => (l.map y).getD k false

/-- The bits `u` are put on the wires of a list. -/
@[expose] def put [DecidableEq ι] {n : ℕ} (l : List ι) (u : Fin n → Bool) (y : ι → Bool) : ι → Bool :=
  fun j => if j ∈ l then (List.ofFn u).getD (l.idxOf j) false else y j

section
variable [DecidableEq ι] {l l' : List ι} {n : ℕ} {y : ι → Bool}

theorem read_put (hl : l.length = n) (hn : l.Nodup) (u : Fin n → Bool) : read n l (put l u y) = u := by
  subst hl
  funext k
  simp [read, put, hn.idxOf_getElem]

theorem put_read (hl : l.length = n) : put l (read n l y) y = y := by
  subst hl
  funext j
  by_cases hj : j ∈ l <;> simp [read, put, hj, List.idxOf_lt_length_of_mem]

theorem eq_put_read {z : ι → Bool} (hl : l.length = n) : y = put l (read n l y) z ↔ ∀ i ∉ l, y i = z i :=
  ⟨fun e i hi => (congrFun e i).trans (ite_eq_right hi), fun h => funext fun i => by
    by_cases hi : i ∈ l
    exacts [(congrFun (put_read hl) i).symm.trans ((ite_eq_left hi).trans (ite_eq_left hi).symm),
      (h i hi).trans (ite_eq_right hi).symm]⟩

theorem put_put (u v : Fin n → Bool) : put l u (put l v y) = put l u y := funext fun j => by
  by_cases mem : j ∈ l <;> simp [put, mem]

/-- The wires `l` as a part of all wires. -/
@[expose] def part (hl : l.length = n) (hn : l.Nodup) : Lens (ι → Bool) (Fin n → Bool) where
  get := read n l
  put y u := put l u y
  get_put _ := read_put hl hn
  put_get _ := put_read hl
  put_put _ _ _ := put_put ..

theorem read_put_of_disjoint {m} (h : l'.Disjoint l) (u : Fin m → Bool) :
    read n l' (put l u y) = read n l' y := by
  funext k
  rw [read, read, List.map_congr_left (f := put l u y) fun j hj => ite_eq_right (List.disjoint_left.1 h hj)]

end

/-- `a` wires that are read and `o` wires that are written, all distinct. -/
@[simp] abbrev Ports (a o : ℕ) (ins outs : List ι) : Prop :=
  ins.length = a ∧ outs.length = o ∧ ins.Nodup ∧ outs.Nodup ∧ ins.Disjoint outs

/-- The wires written are distinct and are not read; the gate is allowed. -/
@[expose] def WF [al : Allowed] [ph : Phase] : Gate ι → Prop
  | xor _ _ ins outs => outs.Nodup ∧ ins.Disjoint outs
  | t _ => ph.allow
  | h _ => True
  | ext f b ins outs => al.ok f b ∧ Ports f.a f.o ins outs
  | ccx cs i => cs.length ≤ 2 ∧ cs.Nodup ∧ i ∉ cs

variable {al al' : Allowed} {ph ph' : Phase}

@[simp] theorem wf_ccx {cs : List ι} {i : ι} :
    (ccx cs i).WF (al := al) (ph := ph) ↔ cs.length ≤ 2 ∧ cs.Nodup ∧ i ∉ cs := .rfl

theorem WF.le {g : Gate ι} (hg : g.WF (al := al) (ph := ph)) (le : ph.allow → ph'.allow)
    (le' : ∀ f b, al.ok f b → al'.ok f b) : g.WF (al := al') (ph := ph') := by
  cases g
  exacts [hg, le hg, hg, hg.imp_left (le' _ _), hg]

theorem WF.mono {g : Gate ι} (hg : g.WF (al := al) (ph := ph)) (le : ph.allow → ph'.allow) :
    g.WF (al := al) (ph := ph') := hg.le le fun _ _ => id

/-- The machine has no foreign gate. -/
@[simp] theorem not_wf_ext {f b} {ins outs : List ι} : ¬(ext f b ins outs).WF (al := Extra.none.allowed) (ph := ph) :=
  And.left

variable [DecidableEq ι]

/-- What `xor c fuel ins outs` does to the basis state `x`. -/
@[expose] def flip (c : BinaryTree) (fuel : ℕ) (ins outs : List ι) (x : ι → Bool) : ι → Bool :=
  fun j => x j ^^ (decide (j ∈ outs) && (answer c fuel (ins.map x)).getD (outs.idxOf j) false)

theorem flip_flip [Phase] {c fuel} {ins outs : List ι} (h : (xor c fuel ins outs).WF (al := al)) (x : ι → Bool) :
    flip c fuel ins outs (flip c fuel ins outs x) = x := by
  have ins_kept : ins.map (flip c fuel ins outs x) = ins.map x :=
    List.map_congr_left fun j hj => by simp [flip, List.disjoint_left.1 h.2 hj]
  funext j
  rw [flip, ins_kept, flip, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

theorem all_update {cs : List ι} {t : ι} (h : t ∉ cs) (y : ι → Bool) (b) : cs.all (Function.update y t b) = cs.all y :=
  List.all_congr_mem fun _ hc => Function.update_of_ne (ne_of_mem_of_not_mem hc h) ..

theorem toggle_toggle {cs : List ι} {t : ι} (h : t ∉ cs) :
    Function.Involutive fun y : ι → Bool => Function.update y t (y t ^^ cs.all y) := fun y => by
  simp [all_update h]

/-- The program of `ccx` computes it. -/
theorem flip_allCode {cs : List ι} (h : cs.length ≤ 2) (t : ι) :
    flip allCode 20 cs [t] = fun y => Function.update y t (y t ^^ cs.all y) := funext₂ fun y j => by
  rw [flip, answer_allCode (by simpa)]
  by_cases e : j = t <;> simp [e]

variable [ex : HEnv]

/-- The operator of a gate. -/
@[expose] noncomputable def op [Fintype ι] : Gate ι → Matrix (ι → Bool) (ι → Bool) ℂ
  | h i => .of fun y x => if ∀ j ≠ i, y j = x j then (√2 : ℂ)⁻¹ * if y i && x i then -1 else 1 else 0
  | t i => diagonal fun x => bif x i then Lang.ω₈ else 1
  | xor c fuel ins outs => funMatrix (flip c fuel ins outs)
  | ext f b ins outs => .of fun y x => if ∀ j ∉ outs, y j = x j then
      ex.dir f b (read f.a ins y) (read f.o outs y) (read f.o outs x) else 0
  | ccx cs i => funMatrix fun x => Function.update x i (x i ^^ cs.all x)

theorem op_ext [Fintype ι] {f b} {ins outs : List ι} (len : outs.length = f.o) (nodup : outs.Nodup) :
    (ext f b ins outs).op = (part len nodup).steering fun y => ex.dir f b (read f.a ins y) :=
  Matrix.ext fun _ _ => if_congr (eq_put_read len).symm rfl rfl

theorem op_h_mulVec [Fintype ι] (i : ι) (ψ : (ι → Bool) → ℂ) (y : ι → Bool) : ((h i).op *ᵥ ψ) y =
    (√2 : ℂ)⁻¹ * (ψ (Function.update y i false) + (bif y i then -1 else 1) * ψ (Function.update y i true)) := by
  have ne : Function.update y i false ≠ Function.update y i true := fun e => by simpa using congrFun e i
  rw [mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ {_, _}), Finset.sum_pair ne]
  · cases hy : y i <;> simp +contextual [op, hy, mul_add]
  · intro x _ hx
    have differs : ¬∀ j ≠ i, y j = x j := fun agree => hx <| by
      cases hi : x i <;> simpa [Function.eq_update_iff, hi] using fun j hj => (agree j hj).symm
    simp [op, differs]

theorem op_h_conjTranspose [Fintype ι] (i : ι) : (h i).opᴴ = (h i).op := by
  ext y x
  simp [op, apply_ite star, @eq_comm _ (x _) (y _), and_comm]

theorem WF.isUnitary [Fintype ι] {g : Gate ι} (hg : g.WF (al := al) (ph := ph)) : Ket.IsUnitary g.op := by
  cases g with
  | h i =>
    have half := Crypto.inv_sqrt_two_mul_self
    refine ext_iff_mulVec.2 fun ψ => funext fun y => ?_
    rw [op_h_conjTranspose, ← mulVec_mulVec, one_mulVec, ← Function.update_eq_self i y]
    cases y i <;> simp [op_h_mulVec] <;> grind
  | t i => exact Ket.isUnitary_diagonal fun x => by cases x i <;> simp [Ket.norm_ω₈]
  | xor => exact funMatrix_isometry (Function.LeftInverse.injective (flip_flip hg))
  | ccx => exact funMatrix_isometry (toggle_toggle hg.2.2).injective
  | ext f b ins outs =>
    obtain ⟨-, -, len, -, nodup, apart⟩ := hg
    exact op_ext len nodup ▸ Lens.isUnitary_steering _ (U := fun y => ex.dir f b (read f.a ins y))
      (fun _ _ => congrArg (ex.dir f b) (read_put_of_disjoint apart _)) fun _ => HEnv.isUnitary_dir ..

end Gate

/-- The operator of a list of gates, the first gate first. -/
noncomputable abbrev gatesOp [HEnv] {ι : Type} [Fintype ι] [DecidableEq ι] :
    List (Gate ι) → Matrix (ι → Bool) (ι → Bool) ℂ := wordProd Gate.op

@[simp] theorem gatesOp_nil [HEnv] {ι : Type} [Fintype ι] [DecidableEq ι] : gatesOp ([] : List (Gate ι)) = 1 := rfl

theorem gatesOp_cons [HEnv] {ι : Type} [Fintype ι] [DecidableEq ι] (g : Gate ι) (l : List (Gate ι)) :
    gatesOp (g :: l) = gatesOp l * g.op := by simp [gatesOp, wordProd]

/-- The distribution of the outcome when the gates are applied to `|0⟩` and all wires are measured. -/
@[expose] noncomputable def gatesLaw {ι : Type} [Fintype ι] [DecidableEq ι] (l : List (Gate ι)) : PMF (ι → Bool) :=
  Ket.born (gatesOp l *ᵥ Ket.ket fun _ => false)

/-- A circuit for the machine. -/
structure Job : Type where
  w : ℕ
  gates : List (Gate (Fin w))

namespace Job

/-- The job as a tree. -/
@[expose] def raw (J : Job) : BinaryTree := ofUnary J.w ⫶ list (J.gates.map Gate.raw)

theorem raw_injective : raw.Injective := by
  rintro ⟨w, l⟩ ⟨w', l'⟩ e
  obtain ⟨wires, gates⟩ := cons.inj e
  obtain rfl := ofUnary_injective wires
  exact congrArg _ (List.map_injective_iff.2 Gate.raw_injective (list_injective gates))

/-- Wires, gates and the times of the programs are at most `B`. -/
@[expose] def Fits (B : ℕ) (J : Job) : Prop := J.w ≤ B ∧ J.gates.length ≤ B ∧ ∀ g ∈ J.gates, g.WF ∧ g.Fits B

theorem Fits.mono {B B' : ℕ} {J : Job} (hJ : J.Fits B) (h : B ≤ B') : J.Fits B' :=
  ⟨hJ.1.trans h, hJ.2.1.trans h, fun g hg => (hJ.2.2 g hg).imp_right (·.mono h)⟩

/-- A well-formed job fits the size of its tree. -/
theorem fits_size {J : Job} (h : ∀ g ∈ J.gates, g.WF) : J.Fits J.raw.size := by
  have gates_le : (list (J.gates.map Gate.raw)).size ≤ J.raw.size := by simp [raw]
  have wires_le : J.w ≤ J.raw.size := by
    rw [raw, size_cons, size_ofUnary]
    omega
  have length_lt : J.gates.length < (list (J.gates.map Gate.raw)).size := by
    simpa using length_lt_size (J.gates.map Gate.raw)
  refine ⟨wires_le, length_lt.le.trans gates_le, fun g hg => ⟨h g hg, g.fits_size.mono ?_⟩⟩
  exact (size_le_list (List.mem_map_of_mem hg)).trans gates_le

/-- The distribution of the answer. -/
@[expose] noncomputable def law (J : Job) : PMF (List Bool) := (gatesLaw J.gates).map List.ofFn

end Job

end QL
