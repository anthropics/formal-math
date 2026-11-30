/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.GateSets.Words.Compile
public import QL.Quantum.GateSets.Templates.Letters
import QL.Quantum.Texts.Gates.Up
import QL.Close.Party.Code
public import QL.Quantum.Texts.Gates.Down
public import QLStatement.Base.Model.Crypto
public import QL.Quantum.Listing.Trusted.Trim

/-! # What a program knows of a standard set of gates, and the compilers that it gives -/

public section

namespace QL

open Crypto Matrix VMW12 Gates Cryptography
open scoped Matrix.Norms.L2Operator

/-- An operator on no qubit is a phase. -/
private theorem nearUpToPhase_one {k : ℕ} (hk : k = 0) {U : Matrix (BitVec k) (BitVec k) ℂ} (hU : Uᴴ * U = 1) {ε : ℝ}
    (hε : 0 ≤ ε) : NearUpToPhase ε U 1 := by
  subst hk
  have scalar : U = U 0 0 • (1 : Matrix _ _ ℂ) := by
    ext x y
    simp [Subsingleton.elim x 0, Subsingleton.elim y 0]
  refine ⟨U 0 0, ?_, by rwa [← scalar, sub_self, norm_zero]⟩
  rw [← norm_det_of_mem (mem_unitaryGroup_iff'.2 hU), det_eq_elem_of_subsingleton _ 0]

namespace GateSet

/-! ## The inverses of S and T are powers -/

/-- The number of times that the gate of the machine is applied. -/
@[expose] def repetitions : Fin 8 → ℕ := ![1, 1, 1, 1, 1, 1, 3, 7]

/-- A gate of `machine` as gates of the machine. -/
@[expose] def native {k : ℕ} (p : Placed k machine.Gate) : List (Placed k) :=
  List.replicate (repetitions p.gate) ⟨machineGate p.gate, p.qubit, p.distinct⟩

private theorem mat_machine (g : Fin 8) : machine.mat g = (machineGate g).mat ^ repetitions g := by
  have phase (c : ℂ) (n : ℕ) (h : c ^ n = star c) :
      (of fun u v : BitVec 1 => if u ≠ v then 0 else if u = 1#1 then c else 1)ᴴ =
        (of fun u v : BitVec 1 => if u ≠ v then 0 else if u = 1#1 then c else 1) ^ n := by
    have diag : (of fun u v : BitVec 1 => if u ≠ v then 0 else if u = 1#1 then c else 1) =
        diagonal fun u => if u = 1#1 then c else 1 := by
      ext u v
      simp [diagonal_apply]
    rw [diag, diagonal_conjTranspose, diagonal_pow]
    congr 1
    funext u
    simp [apply_ite star, h]
  fin_cases g
  iterate 6 exact (pow_one _).symm
  exacts [phase Complex.I 3 (by simp), phase _ 7 Ket.star_ω₈.symm]

theorem circuitOp_native {k : ℕ} (C : List (Placed k machine.Gate)) :
    circuitOperator (C.flatMap native) = circuitOperator C := by
  have power (p : Placed k) (n : ℕ) :
      circuitOperator (List.replicate n p) = onQubits (p.gate.mat ^ n) p.qubit := by
    induction n with
    | zero => exact (onQubits_one _).symm
    | succ n ih => rw [List.replicate_succ, circuitOperator, ih, pow_succ, onQubits_mul p.distinct]; rfl
  induction C with
  | nil => rfl
  | cons p C ih =>
    rw [List.flatMap_cons, circuitOp_append, ih, circuitOperator, native, power]
    exact congrArg (fun U => _ * onQubits U _) (mat_machine p.gate).symm

theorem poly_native {Γ : Ctx} {k : Γ.ι → ℕ} {p : ∀ i, Placed (k i) machine.Gate} (hp : Poly Γ p) :
    Poly Γ fun i => native (p i) := by
  have number : Poly (β := fun _ => Fin 8) Γ fun i => (p i).gate := hp.placed_gate
  have times : PolyU Γ fun i => repetitions (p i).gate :=
    (Poly.const fun g => UnaryNumber.mk (repetitions g)).app number
  exact .list_replicate times (((Poly.const machineGate).app number).mk hp.placed_qubits)

/-! ## The table of a set of gates -/

variable (𝒢 : GateSet)

instance : Enumeration 𝒢.Gate := inferInstanceAs (Enumeration (Fin 𝒢.card))
instance : Finite 𝒢.Gate := inferInstanceAs (Finite (Fin 𝒢.card))

/-- The finitely many facts that a program knows of a set of gates: the numbers of the Hadamard, NOT, controlled-NOT and
Toffoli gates, the controls and the inverses. -/
structure Table : Type where
  (h x cnot ccx : 𝒢.Gate)
  mask : 𝒢.Gate → List Bool
  inv : 𝒢.Gate → 𝒢.Gate

/-- Circuits for the T gate over the set, on `s` further qubits, and for the gates of the set over the machine's. -/
structure Words : Type where
  s : ℕ
  down : List (Placed (s + 1) 𝒢.Gate)
  up : ∀ g : 𝒢.Gate, List (Placed (Gates.arity g))

/-- Nets over the set, on `s + 1` qubits, and over the gates of the machine with their inverses. -/
structure Nets : Type where
  invMachine : machine.Gate → machine.Gate
  s : ℕ
  down : Net (s + 1) 𝒢.Gate
  up : ∀ g : 𝒢.Gate, Net (Gates.arity g) machine.Gate

variable {𝒢}

@[fields] noncomputable instance : Enc 𝒢.Table := ⟨fun T => enc (T.h, T.x, T.cnot, T.ccx, T.mask, T.inv)⟩
@[fields] noncomputable instance : Enc 𝒢.Words := ⟨fun W => enc (UnaryNumber.mk W.s, W.down, W.up)⟩
@[fields] noncomputable instance : Enc 𝒢.Nets := ⟨fun N => enc (N.invMachine, UnaryNumber.mk N.s, N.down, N.up)⟩

/-- The gate `g` is the gate `c` of the machine. -/
@[expose] def Is (g : 𝒢.Gate) (c : Crypto.Gate) : Prop :=
  ∃ e : 𝒢.arity g = c.numQubits, ∀ x y, 𝒢.mat g x y = c.mat (x.cast e) (y.cast e)

/-- The table is right. -/
structure Table.Valid (T : 𝒢.Table) : Prop where
  h : Is T.h .h
  x : Is T.x .x
  cnot : Is T.cnot .cnot
  ccx : Is T.ccx .ccx
  mask : ∀ g, T.mask g = .ofFn (Gates.control g)
  arity : ∀ g, 𝒢.arity (T.inv g) = 𝒢.arity g
  adjoint : ∀ g x y, 𝒢.mat (T.inv g) x y = (𝒢.mat g)ᴴ (x.cast (arity g)) (y.cast (arity g))

/-- The circuits are exact. -/
structure Words.Valid (W : 𝒢.Words) : Prop where
  down : circuitOperator W.down = onQubits Crypto.Gate.t.mat fun _ => 0
  up : ∀ g, circuitOperator (W.up g) = 𝒢.mat g

/-- The nets are dense, the first one on at least two qubits, and `f` and `f₀` give the digits of the gates of the set
and of the machine. -/
structure Nets.Valid (N : 𝒢.Nets) (inv : 𝒢.Gate → 𝒢.Gate) (f : Entry 𝒢.Gate → ℚ × ℚ)
    (f₀ : Entry machine.Gate → ℚ × ℚ) : Prop where
  describes : Describes f inv
  describes₀ : Describes f₀ N.invMachine
  two : N.s ≠ 0
  down : N.down.Valid describes
  up : ∀ g, Gates.arity g ≠ 0 → (N.up g).Valid describes₀

theorem Words.Valid.compiled {W : 𝒢.Words} (h : W.Valid) (known : Poly.Constant W) :
    Compiled 𝒢.Gate := by
  have exact {k t : ℕ} {U V : Matrix (BitVec k) (BitVec k) ℂ} (e : V = U) : NearUpToPhase (2⁻¹ ^ t) U V :=
    e ▸ .refl (by positivity)
  exact ⟨W.s, fun _ => W.down, fun _ => W.up, fun _ => exact h.down, fun _ g => exact (h.up g), Words.polyU_s known,
    fun _ => Words.poly_down known, fun _ hg => (Words.poly_up known).app hg⟩

theorem Nets.Valid.compiled {N : 𝒢.Nets} {inv f f₀} (h : N.Valid inv f f₀) (known : Poly.Constant N)
    (fast : Effective f inv) (fast₀ : Effective f₀ N.invMachine) : Compiled 𝒢.Gate := by
  let tee : Placed (N.s + 1) machine.Gate :=
    ⟨(3 : Fin 8), fun _ => 0, Function.injective_of_subsingleton (α := Fin 1) _⟩
  let whole (g : 𝒢.Gate) : Placed (Gates.arity g) 𝒢.Gate := ⟨g, id, Function.injective_id⟩
  refine ⟨N.s, fun t => N.down.compile h.describes f₀ t tee, fun t g =>
    if Gates.arity g = 0 then [] else ((N.up g).compile h.describes₀ f t (whole g)).flatMap native,
    fun t => h.down.near_compile h.describes₀ t tee, fun t g => ?_, Nets.polyU_s known, fun ht => ?_,
    fun {Γ t g} ht hg => ?_⟩
  · split
    next none => exact nearUpToPhase_one none (Lawful.unitary g).1 (by positivity)
    next some =>
      rw [circuitOp_native, ← onQubits_id (Matrices.mat g)]
      exact (h.up g some).near_compile h.describes t (whole g)
  · exact Net.poly_compile fast h.describes₀ fast₀ (fun _ => h.down) (Nets.poly_down known) ht
      ((Poly.const (3, [0])).of_enc fun _ => rfl)
  · have net : Poly Γ fun i => N.up (g i) := (Nets.poly_up known).app hg
    have wires : PolyU Γ fun i => Gates.arity (g i) := PolyT.hd net
    have all : Poly Γ fun i => whole (g i) := (hg.mk (PolyEnum.fin wires)).of_enc fun i =>
      congrArg (fun l => enc (g i, l)) (List.ofFn_id _).symm
    exact (wires.toPoly.eq (.const 0)).ite .nil ((Net.poly_compile (Γ := Γ.sub _) fast₀ h.describes fast
      (fun p => h.up _ p.2) net.weakenSub ht.weakenSub all.weakenSub).list_flatMap (poly_native .var))

/-! ## The gates of the set in templates -/

/-- The controls of a gate of the set are the qubits whose content it keeps. -/
theorem is_of_keeps {g : 𝒢.Gate} {k : ℕ} {c : Fin k → Bool} {U : Matrix (BitVec k) (BitVec k) ℂ}
    (h : ∃ e : 𝒢.arity g = k, ∀ x y, 𝒢.mat g x y = U (x.cast e) (y.cast e))
    (keeps : ∀ j, c j = true ↔ ∀ x y, U x y ≠ 0 → x[j] = y[j]) : Gates.Is g c U := by
  obtain ⟨rfl, same⟩ := h
  obtain rfl : 𝒢.mat g = U := Matrix.ext same
  exact ⟨rfl, fun j => Bool.eq_iff_iff.2 ((@decide_eq_true_iff _ (_)).trans (keeps j).symm), same⟩

/-- The gate has the controls and the matrix of the gate of the machine. -/
theorem Is.letter {g : 𝒢.Gate} {γ : Crypto.Gate} (h : Is g γ) : Gates.Is g (Gates.control γ) γ.mat :=
  is_of_keeps h (control_iff_keeps γ)

/-- The inverse of a gate has the same controls. -/
theorem is_inverse {g g' : 𝒢.Gate}
    (h : ∃ e : 𝒢.arity g' = 𝒢.arity g, ∀ x y, 𝒢.mat g' x y = (𝒢.mat g)ᴴ (x.cast e) (y.cast e)) :
    Gates.Is g' (Gates.control g) (Matrices.mat g)ᴴ := by
  refine is_of_keeps h fun j => (@decide_eq_true_iff _ (_)).trans ⟨?_, ?_⟩
  · exact fun keeps x y ne => (keeps y x (star_ne_zero.1 ne)).symm
  · exact fun keeps x y ne => (keeps y x (star_ne_zero.2 ne)).symm

/-- The gate of the set that is a given gate of the machine. -/
@[expose] def Table.letter (T : 𝒢.Table) : Crypto.Gate → Option 𝒢.Gate
  | .h => some T.h
  | .x => some T.x
  | .cnot => some T.cnot
  | .ccx => some T.ccx
  | _ => none

/-- All gates of the set are foreign gates of templates. -/
@[expose, reducible] noncomputable def Table.Valid.letters {T : 𝒢.Table} (h : T.Valid) : Letters 𝒢.Gate where
  own _ := none
  letter := T.letter
  inv := T.inv
  read v := (Enumeration.list : List 𝒢.Gate).find? (enc · = v)
  is_own := nofun
  is_letter {γ g} e := by
    cases γ <;> cases e
    exacts [h.x.letter, h.h.letter, h.cnot.letter, h.ccx.letter]
  basic := by simp [Table.letter]
  is_inv _ := is_inverse ⟨h.arity _, h.adjoint _⟩
  read_eq {v g} := by
    refine ⟨fun found => by simpa [eq_comm] using List.find?_some found, ?_⟩
    rintro rfl
    obtain ⟨g', found⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome (p := (enc · = enc g)).2 ⟨g, Enumeration.complete g, by simp⟩)
    exact found.trans (congrArg some (Enc.Injective.inj (by simpa using List.find?_some found)))

theorem Table.Valid.fast {T : 𝒢.Table} (h : T.Valid) (known : Poly.Constant T) :
    @Letters.Fast 𝒢.Gate _ _ _ h.letters := by
  let _ := h.letters
  refine ⟨fun _ => .none, fun {Γ γ} hγ => ?_, fun hg => (Table.poly_inv known).app hg,
    fun hv => (Table.poly_inv known).enum_of_fun.list_find? (Poly.var.enc.eq hv.weaken).decide,
    fun hg => ((Table.poly_mask known).app hg).congr fun _ => h.mask _⟩
  have named (c : Crypto.Gate) : Poly Γ fun i => γ i = c := hγ.eq (.const c)
  have last := (named .cnot).ite' (Table.poly_cnot known).some ((named .ccx).ite' (Table.poly_ccx known).some .none)
  refine ((named .h).ite' (Table.poly_h known).some ((named .x).ite' (Table.poly_x known).some last)).congr fun i => ?_
  change _ = T.letter _
  cases γ i <;> rfl

private theorem Standard.exists_describes (h : 𝒢.Standard) : ∃ f inv, Describes (G := 𝒢.Gate) f inv ∧
    FP (fun i : Entry 𝒢.Gate => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, UnaryNumber.mk i.2)) f := by
  obtain ⟨f, fast, near⟩ := h.computed
  choose inv arity adjoint using h.inverse
  exact ⟨f, inv, ⟨near, arity, adjoint⟩, fast⟩

end GateSet

/-! ## Kits -/

/-- What a program is told of a set of gates: its table with exact circuits, or its table with nets and programs that
compute the entries of the gates of the set and of the machine. -/
structure Kit : Type 1 where
  table : BinaryTree
  digits : Option (Code × Code)

/-- The tree lists exact circuits, or nets for which the programs compute the digits. -/
@[expose] def GateSet.Table.Compiler {𝒢 : GateSet} (T : 𝒢.Table) (v : BinaryTree) : Option (Code × Code) → Prop
  | none => ∃ W : 𝒢.Words, W.Valid ∧ enc W = v
  | some (P, P₀) => ∃ (N : 𝒢.Nets) (f : _) (f₀ : _), N.Valid T.inv f f₀ ∧ enc N = v ∧
      P.Computes (fun i : Entry 𝒢.Gate => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, UnaryNumber.mk i.2)) f ∧
      P₀.Computes (fun i : Entry GateSet.machine.Gate => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, UnaryNumber.mk i.2)) f₀

/-- The kit describes the set of gates. -/
@[expose] def Kit.Fits (kit : Kit) (𝒢 : GateSet) : Prop :=
  ∃ T : 𝒢.Table, T.Valid ∧ enc T = kit.table.hd ∧ T.Compiler kit.table.tl kit.digits

theorem GateSet.Table.Compiler.compiled {𝒢 : GateSet} {T : 𝒢.Table} {v : BinaryTree} {digits} (h : T.Compiler v digits)
    (known : Poly.Constant T) : Compiled 𝒢.Gate := by
  rcases digits with _ | ⟨P, P₀⟩
  · obtain ⟨W, valid, written⟩ := h
    exact valid.compiled ((Poly.const v).of_enc fun _ => written.symm)
  · obtain ⟨N, f, f₀, valid, written, fast, fast₀⟩ := h
    have nets : Poly.Constant N := (Poly.const v).of_enc fun _ => written.symm
    exact valid.compiled nets ⟨fast.poly, (Table.poly_inv known).app .given⟩
      ⟨fast₀.poly, (Nets.poly_invMachine nets).app .given⟩

/-- Every standard set of gates has a kit. -/
theorem GateSet.Standard.exists_kit {𝒢 : GateSet} (h : 𝒢.Standard) : ∃ kit : Kit, kit.Fits 𝒢 := by
  obtain ⟨f, inv, describes, V, c, fast⟩ := h.exists_describes
  obtain ⟨f₀, inv₀, describes₀, V₀, c₀, fast₀⟩ := standard_machine.exists_describes
  obtain ⟨_ | s, two_le, universal⟩ := h.universal.exists_upToPhase
  · omega
  obtain ⟨down, valid⟩ := Net.exists_valid describes s.succ_ne_zero universal
  have net (g : 𝒢.Gate) : ∃ N : Net (Gates.arity g) machine.Gate, Gates.arity g ≠ 0 → N.Valid describes₀ := by
    by_cases none : Gates.arity g = 0
    · exact ⟨⟨(Frame.walsh _).comap (bitsEquiv _), [], [], 0, 0⟩, absurd none⟩
    · exact (Net.exists_valid describes₀ none
        (universalUpToPhase_placed fun p => (machine_has p.gate).exists_placed p.distinct)).imp fun _ valid _ => valid
  choose up valid₀ using net
  obtain ⟨gh, hh⟩ := h.basic .h (by simp)
  obtain ⟨gx, hx⟩ := h.basic .x (by simp)
  obtain ⟨gc, hc⟩ := h.basic .cnot (by simp)
  obtain ⟨gt, ht⟩ := h.basic .ccx (by simp)
  let T : 𝒢.Table := ⟨gh, gx, gc, gt, fun g => .ofFn (control g), inv⟩
  let N : 𝒢.Nets := ⟨inv₀, s, down, up⟩
  exact ⟨⟨enc T ⫶ enc N, some (⟨V, c, 0⟩, ⟨V₀, c₀, 0⟩)⟩, T,
    ⟨hh, hx, hc, ht, fun _ => rfl, describes.arity, describes.adjoint⟩, rfl, N, f, f₀,
    ⟨describes, describes₀, fun none : s = 0 => by omega, valid, valid₀⟩, rfl, fast, fast₀⟩

/-- The kit of the gates of the machine and their inverses: nothing is approximated. -/
@[expose] def machineKit : Kit where
  table := enc (((1 : Fin 8), (0 : Fin 8), (4 : Fin 8), (5 : Fin 8),
      (![[false], [false], [true], [true], [true, false], [true, true, false], [true], [true]] : Fin 8 → List Bool),
      (![0, 1, 6, 7, 4, 5, 2, 3] : Fin 8 → Fin 8)),
    UnaryNumber.mk 0, [((3 : Fin 8), [0])], fun g : Fin 8 => List.replicate (GateSet.repetitions g)
      (GateSet.machineGate g, List.range (GateSet.machineGate g).numQubits))
  digits := none

open GateSet in
theorem machineKit_fits : machineKit.Fits machine := by
  let T : machine.Table := ⟨(1 : Fin 8), (0 : Fin 8), (4 : Fin 8), (5 : Fin 8),
    ![[false], [false], [true], [true], [true, false], [true, true, false], [true], [true]], machineInv⟩
  let W : machine.Words := ⟨0, [⟨(3 : Fin 8), fun _ => 0, Function.injective_of_subsingleton (α := Fin 1) _⟩],
    fun g => native ⟨g, id, Function.injective_id⟩⟩
  have controls (g : Fin 8) j : control (G := machine.Gate) g j = control (machineGate g) j := by
    have own (i : Fin 8) (e : machine.mat i = (machineGate i).mat) j :
        control (G := machine.Gate) i j = control (machineGate i) j :=
      (Is.letter (𝒢 := machine) ⟨rfl, congrFun₂ e⟩).elim fun _ h => h.1 j
    have inverse (i : Fin 8) j : control (G := machine.Gate) (T.inv i) j =
        control (G := machine.Gate) i (j.cast (machine_adjoint i).1) :=
      (is_inverse (machine_adjoint i)).elim fun _ h => h.1 j
    fin_cases g
    iterate 6 exact own _ rfl j
    exacts [(inverse 2 j).trans (own 2 rfl _), (inverse 3 j).trans (own 3 rfl _)]
  have mask (g : Fin 8) : T.mask g = .ofFn (control (G := machine.Gate) g) := by
    rw [funext (controls g)]
    fin_cases g <;> rfl
  have up (g : machine.Gate) : circuitOperator (native ⟨g, id, Function.injective_id⟩) = Matrices.mat g := by
    simpa [circuitOperator, Placed.operator, onQubits_id] using circuitOp_native [⟨g, id, Function.injective_id⟩]
  exact ⟨T, ⟨⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ _ => rfl⟩, mask,
    fun g => (machine_adjoint g).1, fun g => (machine_adjoint g).2⟩, rfl, W, ⟨Matrix.one_mul _, up⟩, by decide⟩

/-- The mode with the gates of `G` as foreign gates. -/
@[expose, reducible] def HMode.gates (mode : HMode) (G : Type) [Gates G] [Enc G] : HMode :=
  mode.over (· ∈ Set.range (foreign (G := G)))

/-- All that the judgments need to know of a finite set of gates that are foreign gates of templates. -/
class Gates.Equipped (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Letters G] : Prop where
  fast : Letters.Fast G
  compiled : Compiled G
  own : ∀ g : G, Letters.own g = none
  exists_list : ∃ l : List G, (∀ g, g ∈ l) ∧ Poly.Constant l

attribute [instance] Equipped.fast Equipped.compiled

section
variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Letters G] [Equipped G]

instance Gates.Equipped.hosts (mode : HMode) : Hosts G (mode := mode.gates G) (ph := .none) :=
  Letters.hosts (mode := mode.gates G) (ph := .none) (fun g _ => ⟨g, rfl⟩)
    (fun g _ e => nomatch (own g).symm.trans e) nofun

instance Gates.Equipped.tWords [Lawful G] (mode : HMode) :
    TWords (mode := mode.gates G) (ph := .none) (Letters.env G) :=
  letI := mode.gates G
  letI := Phase.none
  .of_compiled G

instance Gates.Equipped.listed (mode : HMode) [Phase] [HSlot.Listed (mode := .plain)]
    [base : HSlot.Listed (mode := mode)] : HSlot.Listed (mode := mode.gates G) := by
  obtain ⟨l, all, hl⟩ := exists_list (G := G)
  have wires (g : G) : (foreign g).a + (foreign g).o = (mask g).length :=
    (List.length_eq_length_filter_add (control g)).symm.trans (by simp [mask])
  refine .foreign (mode := mode.gates G) (fs := l.map foreign) (fun _ => by simp [all, HMode.ext])
    (hl.list_map (Letters.poly_foreign .var)) (fun {_} => ?_) base.single
  exact (hl.list_flatMap (f := fun _ => mask) (Letters.Fast.mask .var)).un_length.bd.of_le fun _ => by
    simp [Function.comp_def, wires]

/-- The list of the gates with their controls bounds the number of qubits and the length of the name of each. -/
instance Gates.Equipped.bounded : Bounded G := by
  obtain ⟨l, all, hl⟩ := exists_list (G := G)
  refine ⟨leafCount (l.map fun g => (g, mask g)), (hl.list_map (Poly.var.mk (Letters.Fast.mask .var))).leafCount,
    fun g => ?_⟩
  have whole : leafCount g + leafCount (mask g) ≤ _ :=
    leafCount_le_of_mem (List.mem_map_of_mem (f := fun g => (g, mask g)) (all g))
  have wires : arity g < leafCount (mask g) := List.length_ofFn.ge.trans_lt (length_lt_leafCount (mask g))
  exact ⟨wires.le.trans ((Nat.le_add_left ..).trans whole), (Nat.le_add_right ..).trans whole⟩

end

/-- The set has letters and is equipped. -/
class Gates.Kitted (G : Type) [Gates G] [Gates.Matrices G] [Enc G] : Prop where
  exists_letters : ∃ _ : Letters G, Equipped G

instance Gates.Kitted.inj {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Kitted G] : Enc.Injective G :=
  have ⟨_, _⟩ := exists_letters (G := G)
  inferInstance

instance Gates.Kitted.bounded {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Kitted G] : Bounded G :=
  have ⟨_, _⟩ := exists_letters (G := G)
  inferInstance

theorem Kit.Fits.equipped {kit : Kit} {𝒢 : GateSet} (h : kit.Fits 𝒢) : ∃ _ : Letters 𝒢.Gate, Equipped 𝒢.Gate := by
  obtain ⟨T, valid, written, compiler⟩ := h
  have known : Poly.Constant T := (Poly.const kit.table.hd).of_enc fun _ => written.symm
  let _ := valid.letters
  exact ⟨_, valid.fast known, compiler.compiled known, fun _ => rfl, _, Enumeration.complete,
    (GateSet.Table.poly_inv known).enum_of_fun⟩

theorem Kit.Fits.kitted {kit : Kit} {𝒢 : GateSet} (h : kit.Fits 𝒢) : Kitted 𝒢.Gate := ⟨h.equipped⟩

theorem GateSet.Standard.kitted {𝒢 : GateSet} (h : 𝒢.Standard) : Kitted 𝒢.Gate := h.exists_kit.elim fun _ => (·.kitted)

end QL
