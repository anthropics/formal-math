/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Part1.Written.PrepState
public import QL.P01.Part1.Written.Trimmed
public import QL.P01.Part1.Written.BoxCount
import QL.Quantum.Built.Output
import QL.P01.Written.Permuting
import QL.Quantum.Built.Applied
import QL.Data.Sizes.Rules
import Batteries.Data.BitVec.Lemmas
import QL.P01.LongCircuits.Bridge
import QL.Num.Bits.Basic
import QL.Poly.Tactic.Reuse.Unpack
import QL.Close.Long.Hosted
import QL.Quantum.Listing.Trusted.Given
public import QL.P01.Part1.Written.OnStrings
import Mathlib.Data.Int.Star
import QL.P01.LongCircuits.Summands
import QL.Quantum.Built.Prepare.Regev.Step

/-! # Consistency: the situation of Corollary 4.6 occurs, and the circuits of Proposition 3.8 give it for the class
state -/

public section

namespace QL.Sieve

open F2 Matrix Gamma

/-- For `J = ℤ` and `κ = 2` we have `H = Γ`, which the state of an empty register hides. -/
theorem exists_liftData {𝔤 : Type} [Gates 𝔤] [Gates.Matrices 𝔤] :
    ∃ (Q : ℕ) (D : Circuits _ 𝔤), LiftPar 1 1 Q D ∧ Nonempty (LiftData 1 1 D) := by
  let D : Circuits (1 * 1 * 1) 𝔤 := ⟨0, 0, 0, [], []⟩
  have wf : D.WF := ⟨⟨nofun, .nil⟩, nofun, .nil⟩
  have form : Matrix.PosDef (1 : Matrix (Fin 1) (Fin 1) ℤ) := .one
  have all : Subgroup.closure (signs (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) = ⊤ := by
    have idempotent (g : Gamma (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) :
        g.lift * g.lift = g.lift ∧ g = ofInt 1 1 (-g.lift) := by
      have bit : ∀ a : ZMod (2 ^ 1), (a.val : ℤ) * a.val = a.val ∧ a = (-(a.val : ℤ) : ℤ) := by decide
      refine ⟨?_, Gamma.ext ?_⟩ <;> ext a b
      · simpa [mul_apply, lift, Subsingleton.elim a 0, Subsingleton.elim b 0] using (bit (g.mat 0 0)).1
      · exact (bit _).2
    refine (Subgroup.eq_top_iff' _).2 fun g => Subgroup.subset_closure ⟨-g.lift, ?_, (idempotent g).2⟩
    rw [Matrix.mul_one, neg_neg]
    exact ⟨(idempotent g).1, by ext a b; simp [Subsingleton.elim a b],
      (mem_nn form).2 ⟨_, (mul_one _).symm⟩⟩
  let Δ : Representation (Gamma (1 : Matrix (Fin 1) (Fin 1) ℤ) 1) (Fin 0 → Bool) :=
    ⟨fun _ => 1, rfl, fun _ _ => (one_mul _).symm, fun _ => by simp [Ket.IsUnitary]⟩
  refine ⟨9, D, ⟨by omega, by omega, wf, by simp [Common.QuantumCircuit.size, D]⟩,
    ⟨1, nofun, form, Δ, 0, fun g y z y' => ?_, fun _ => 1,
    all ▸ ⟨fun _ _ => by simp [Δ, Ket.braket, dotProduct], fun _ off => (off trivial).elim⟩, ?_⟩⟩
  · simp [Circuits.action, Common.QuantumCircuit.mat_staged, Common.QuantumCircuit.block, Common.QuantumCircuit.gates,
      D, Δ, circuitOperator, one_apply, Subsingleton.elim y y', Subsingleton.elim z fun _ => false]
  · have one : Subsingleton D.prepCircuit.Work := inferInstanceAs (Subsingleton ((Fin 0 → Bool) × (Fin 0 → Bool)))
    simp [Circuits.prepare, Common.QuantumCircuit.mat_staged, Common.QuantumCircuit.block, Common.QuantumCircuit.gates,
      D, circuitOperator, mul_apply, Crypto.funMatrix_apply, Fintype.sum_subsingleton _ D.prepCircuit.clear,
      eq_iff_true_of_subsingleton, stateDistance, stateNorm]

/-- The hypotheses of `SourceBoxed` and `LiftBoxed` can be met. -/
theorem exists_boxedData (𝒢 : GateSet) : ∃ (Q : ℕ) (D : Circuits _ 𝒢.Gate) (V : _),
    LiftPar 1 1 Q (D.boxed V) ∧ Nonempty (LiftData 1 1 (D.boxed V)) :=
  have ⟨_, D, ok, ⟨x⟩⟩ := exists_liftData (𝔤 := 𝒢.Gate)
  have ⟨V, _, ok, ⟨y, _⟩, _⟩ := exists_boxed ok x
  ⟨_, D, V, ok, ⟨y⟩⟩

/-- The hypothesis on the numbers of gates can be met: `Multiplies` leaves the form of the input open, so that already a
circuit that copies its input satisfies it. -/
theorem exists_gatesLe {𝒢 : GateSet} (h𝒢 : 𝒢.Elementary) {r k Q : ℕ} {D : Circuits (r * r * k) 𝒢.Gate}
    (h : LiftPar r k Q D) : ∃ Q', GatesLe r k Q' D := by
  obtain ⟨⟨_⟩, -⟩ := Consistency.cnot_of_has (h𝒢.basic .cnot (by simp))
  let C := Consistency.copied (G := 𝒢.Gate) (a := r * r * k) (m := r * r * k) (w := 0) [] (Fin.cast rfl)
  have products : Multiplies 1 k C := ⟨le_rfl, fun p => .ofFn (p.1 * p.2).bits, fun _ => Consistency.copied_ket _⟩
  exact ⟨D.prepGates.length + D.actGates.length + C.gates.length, h.rank.1, h.level.1, h.wf, by omega, by omega,
    1, C, products, by omega⟩

/-! ## The circuit of Proposition 3.8 is a circuit `Prep` of Corollary 4.6 -/

open Crypto Crypto.Quantum IntLat Pair

section
variable {𝔤 : Type} [Gates 𝔤] {n m w : ℕ} (C : Common.QuantumCircuit 𝔤)
  (le : C.inputQubits + C.outputQubits + C.otherQubits ≤ C.inputQubits + m + 0)
  (act : List (Placed (C.inputQubits + n + m + w) 𝔤))

/-- The gates of `C` prepare the state; all qubits outside the input register, and further ones, form the register. -/
private abbrev over : Circuits n 𝔤 := ⟨C.inputQubits, m, w, C.gates.map (·.move (Fin.castLE_injective le)), act⟩

variable {C}

private theorem wf_over (wf : C.WellFormed) : (over C le act).prepCircuit.WellFormed := by
  refine .of_gates (List.forall_mem_map.2 ?_)
  rintro g gate _ ⟨j, free, rfl⟩
  exact wf.input g (Common.QuantumCircuit.mem_gates.1 gate) _ ⟨j, free, rfl⟩

/-- `Prep |0⟩` is the state that `C` prepares, on the strings. -/
private theorem mat_over [Gates.Matrices 𝔤] {X : Type} [Enc X] {B : X → Type} [∀ x, Enc (B x)]
    {U : ∀ x, Staged Unit (B x)} (h : C.AppliesOn bitsOf U (fun _ => bitsOf) fun _ => bitsOf) (x : X) {T : Type}
    [Fintype T] {e : T → B x} {V : Matrix T Unit ℂ} (part : Restricts id e V (U x).mat) :
    (((over C le act).prepare (spell C.inputQubits (enc x))).mat · ()) =
      funMatrix (fun t => spell m (enc (e t))) *ᵥ (V · ()) := by
  classical
  let D := (over C le act).prepCircuit
  let word (u : List Bool) := D.join (.ofFn (spell C.inputQubits (enc x))) u 0
  have widened {u : List Bool} (short : u.length ≤ C.outputQubits) : (C.join (bitsOf x) u 0).setWidth _ = word u := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [word, D, Common.QuantumCircuit.join, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofFnLE]
    grind [spell, bitsOf]
  have spelt (v : BinaryTree) : word v.prefixCode = word (.ofFn (spell m v)) := by
    refine BitVec.eq_of_getLsbD_eq fun i hi => ?_
    simp only [word, D, Common.QuantumCircuit.join, BitVec.getLsbD_ofFnLE]
    grind [spell]
  have apart {y y' : Fin m → Bool} : word (.ofFn y) = word (.ofFn y') ↔ y = y' := by
    refine ⟨fun same => funext fun i => ?_, fun same => same ▸ rfl⟩
    simpa [word, D, Common.QuantumCircuit.join, BitVec.getLsbD_ofFnLE] using
      congrArg (·.getLsbD (C.inputQubits + i)) same
  obtain ⟨F, supp, run⟩ := Consistency.applies_mulVec h x ()
  have gates : D.gates = C.gates.map (·.move (Fin.castLE_injective le)) := by
    simp [D, Common.QuantumCircuit.gates, List.filterMap_map, Function.comp_def]
  funext y
  let amplitude (b : B x) : ℂ := if y = spell m (enc b) then (U x).mat b () else 0
  have within {s : Finset (B x)} (hs : ∀ b, (U x).mat b () ≠ 0 → b ∈ s) : ∑ᶠ b, amplitude b = ∑ b ∈ s, amplitude b :=
    finsum_eq_sum_of_support_subset _ fun b ne => hs b fun zero => ne (by simp [amplitude, zero])
  calc _ = circuitOperator D.gates (word (.ofFn y)) (word (bitsOf ())) := by
        have blank : List.ofFn (spell m (enc ())) = .replicate m false := List.ext_getElem (by simp) fun i _ _ => by
          cases i <;> simp [spell, enc, BinaryTree.prefixCode]
        rw [bitsOf, spelt, blank]
        simp [Circuits.prepare, Common.QuantumCircuit.mat_staged, Common.QuantumCircuit.block, mul_apply,
          funMatrix_apply, Fintype.sum_prod_type, Common.QuantumCircuit.clear]
        congr 2
    _ = (funMatrix (BitVec.setWidth _) *ᵥ circuitOperator C.gates *ᵥ Pi.single (C.join (bitsOf x) (bitsOf ()) 0) 1)
          (word (.ofFn y)) := by
        rw [← (embeds_castLE le _).mulVec_ket, widened (h.2.2.2.1 x ()), gates, circuitOp_move,
          mulVec_single_one]
        rfl
    _ = ∑ b ∈ F, amplitude b := by
        rw [run, mulVec_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases zero : (U x).mat b () = 0
        · simp [amplitude, zero]
        · rw [mulVec_smul, funMatrix_mulVec_single, widened (supp b zero).2, bitsOf, spelt]
          simp [amplitude, Pi.single_apply, apart]
    _ = ∑ b ∈ Finset.univ.image e, amplitude b :=
        (within fun b ne => (supp b ne).1).symm.trans (within fun b ne => by
          simpa using by_contra fun off => ne (part.out b () off))
    _ = _ := by
        rw [Finset.sum_image part.tgt.injOn]
        simp [amplitude, mulVec, dotProduct, funMatrix_apply, ← part.eq]

end

/-- The parameters of Proposition 3.8, with `κ = k + 1`, and a circuit as there. -/
private structure Prepared (𝒢 : GateSet) : Type where
  (r β d k : ℕ)
  (R ε : ℚ)
  C : Common.QuantumCircuit 𝒢.Gate
  le : r ≤ β
  bits : leafCount (R, ε) ≤ β
  input : ∀ x : UnitsData r β R, PrepInput β R d ε x.G x.W
  fits : ∀ x : UnitsData r β R, (bitsOf x).length ≤ C.inputQubits

variable {𝒢 : GateSet}

/-- The input of `Prep`, and the element of `Γ`. -/
private def Prepared.code (i : Prepared 𝒢) (x : Σ x : UnitsData i.r i.β i.R, Gamma x.G i.k) :
    Fin (i.C.inputQubits + i.r * i.r * i.k) → Bool := Fin.append (spell _ (enc x.1)) x.2.bits

private theorem Prepared.parse_spell (i : Prepared 𝒢) (x : UnitsData i.r i.β i.R) :
    BinaryTree.parse (List.ofFn (spell i.C.inputQubits (enc x))) = enc x := by
  have fits := i.fits x
  have length := (enc x).length_prefixCode
  exact Sieve.parse_spell (by unfold bitsOf at *; omega)

private theorem Prepared.parse_code (i : Prepared 𝒢) (x) :
    BinaryTree.parse (List.ofFn fun t => i.code x (t.castAdd _)) = enc x.1 := by
  simpa [code] using i.parse_spell x.1

private theorem Prepared.spell_injective (i : Prepared 𝒢) :
    (fun x : UnitsData i.r i.β i.R => spell i.C.inputQubits (enc x)).Injective := by
  rintro ⟨G, W, _⟩ ⟨G', W', _⟩ same
  have parsed := congrArg (fun u => BinaryTree.parse (List.ofFn u)) same
  cases Enc.Injective.inj (a₁ := (G, W)) (a₂ := (G', W'))
    ((i.parse_spell _).symm.trans (parsed.trans (i.parse_spell _)))
  rfl

private theorem Prepared.code_injective (i : Prepared 𝒢) : i.code.Injective := by
  rintro ⟨x, g⟩ ⟨x', g'⟩ same
  obtain rfl : x = x' := i.spell_injective (funext fun t => by simpa [code] using congrFun same (t.castAdd _))
  exact congrArg _ (bits_injective (funext fun t => by simpa [code] using congrFun same (t.natAdd _)))

/-- A register that holds the strings, and a circuit of polynomial size for the action on all its strings. -/
private theorem exists_action (h𝒢 : 𝒢.Elementary) : ∃ c : ℕ, ∀ i : Prepared 𝒢, ∃ (m w room : ℕ)
    (gates : List (Placed (i.C.inputQubits + i.r * i.r * i.k + m + w) 𝒢.Gate)),
    let A : Common.QuantumCircuit 𝒢.Gate := ⟨_, m, w, gates.map .inl⟩
    i.C.outputQubits + i.C.otherQubits ≤ m ∧ A.size + (i.β + i.k + i.C.size) ≤ (i.β + i.d + i.k + i.C.size + 2) ^ c ∧
      A.WellFormed ∧ ∀ x : UnitsData i.r i.β i.R, Roomy i.k m room x.G ∧
      (∀ t : PrepReg (i.input x).form x.W i.R i.d (i.k + 1) (columnWidth i.r i.β i.d i.ε) (ColumnAnc i.r i.β i.d i.ε),
        leafCount t ≤ room) ∧
      ∀ g y z y', A.block (i.code ⟨x, g⟩) (y, z) (y', fun _ => false) =
        if z = fun _ => false then funMatrix (onBits room g) y y' else 0 := by
  obtain ⟨table, words⟩ := h𝒢.exists_worded
  let told (i : Prepared 𝒢) :=
    (UnaryNumber.mk i.r, UnaryNumber.mk i.β, i.R, UnaryNumber.mk i.d, UnaryNumber.mk i.k, i.ε,
      UnaryNumber.mk i.C.inputQubits, UnaryNumber.mk (i.C.outputQubits + i.C.otherQubits), UnaryNumber.mk i.C.size)
  let size (i : Prepared 𝒢) := i.β + i.d + i.k + i.C.size
  have short {Γ : Prepared 𝒢 → BinaryTree} : PBd ⟨Prepared 𝒢, Γ, size⟩ fun i => leafCount (told i) := by
    refine (((PBd.const 3).mul .sz).add (.const 7)).of_le fun i => ?_
    change leafCount (told i) ≤ 3 * size i + 7
    have rank := i.le
    have bits := i.bits
    simp [leafCount, told, size, Common.QuantumCircuit.size] at bits ⊢
    omega
  let Γ := Tape.shown told size
  have all : Poly Γ told := ⟨.inp, short⟩
  unpack all with hr hβ hR hd hk hε ha ho hC
  have start : (QCtx.of Γ).Fine := .of (((hβ.un_add hd).un_add hk).un_add hC) short
  let Q := (QCtx.of Γ).reg fun i => UnitsData i.r i.β i.R
  have ok : Q.Ok := (start.ext (.of_le hβ.bd fun _ x _ => x.bits)).ok
  have input : Poly Q.all fun j => (j.2.1.G, j.2.1.W) := Poly.var.of_enc fun _ => rfl
  obtain ⟨_, contents, content_le⟩ :=
    (QStg.prep ok hr hβ hd hR hε input.fst input.snd (fun j => j.1.input j.2.1) hk).tgt.small
  obtain ⟨room, hroom, le_room⟩ := ok.exists_le contents
  obtain ⟨_, entries, entry_le⟩ := Small.finPi (ok.pbd hr.bd) (.finPi (ok.pbd hr.bd)
    (.classRep input.fst (fun j => (j.1.input j.2.1).form) (ok.poly hk.un_succ)))
  obtain ⟨top, htop, le_top⟩ := ok.exists_le entries
  let m (i : Prepared 𝒢) := i.C.outputQubits + i.C.otherQubits + 2 * (top i + room i + 2)
  have hm : PolyU Γ m := ho.un_add ((Poly.un_const 2).un_mul ((htop.un_add hroom).un_add (.un_const 2)))
  have wide (i : Prepared 𝒢) (x : UnitsData i.r i.β i.R) : Roomy i.k (m i) (room i) x.G := fun a => by
    have small := (entry_le ⟨i, x, trivial⟩ _ fun s t => ⟨a s, t, rfl⟩).trans (le_top _)
    change leafCount (fun s => (a s).rep) ≤ top i at small
    simp only [m]
    omega
  have hn := ha.un_add ((hr.un_mul hr).un_mul hk)
  have read {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x : ∀ j, Σ x : UnitsData (φ j).r (φ j).β (φ j).R, Gamma x.G (φ j).k}
      (le : Δ.Le Γ φ) (code : Poly Δ fun j => (φ j).code (x j)) :
      (Poly Δ fun j => (x j).1.G) ∧ Poly Δ fun j => (x j).2 := by
    have first : Poly Δ fun j (t : Fin (φ j).C.inputQubits) => (φ j).code (x j) (t.castAdd _) :=
      .lam (.fin (ha.le le)) (code.weaken.app Poly.var.fin_castAdd)
    have second : Poly Δ fun j (t : Fin ((φ j).r * (φ j).r * (φ j).k)) => (φ j).code (x j) (t.natAdd _) :=
      .lam (.fin (((hr.un_mul hr).un_mul hk).le le))
        (code.weaken.app ((PolyU.toPoly (ha.le le)).weaken.fin_natAdd .var))
    have pair : Poly Δ fun j => ((x j).1.G, (x j).1.W) :=
      first.ofFn_fun.val_parse.of_enc fun j => (φ j).parse_code (x j)
    exact ⟨pair.fst, .of_bits (hr.le le) (hk.le le) (second.congr fun j => funext (Fin.append_right _ _))⟩
  obtain ⟨w, gates, few, acts⟩ := exists_permuting start.ok ⟨.inp, short⟩ hn hm Prepared.code_injective words
    (π := fun i x => @MulAction.toPerm _ _ _ (bitAction (i.input x.1).form (wide i x.1)) x.2)
    (fun le code hy => .onBits (hr.le le) (hk.le le) (hm.le le) (hroom.le le) (read le code).1
      (fun _ => (Prepared.input ..).form) (read le code).2 hy)
    fun le code hy => .onBits (hr.le le) (hk.le le) (hm.le le) (hroom.le le) (read le code).1
      (fun _ => (Prepared.input ..).form)
      (.gamma_inv (hk.le le) (.formMod (hk.le le) (read le code).1) (read le code).2) hy
  obtain ⟨c, bound⟩ := (((hn.bd.add hm.bd).add few).add ((hβ.bd.add hk.bd).add hC.bd)).exists_le
  refine ⟨c, fun i => ⟨m i, w i, room i, gates i, Nat.le_add_right .., le_of_eq_of_le ?_ (bound i), (acts i).1, fun x =>
    ⟨wide i x, fun t => (content_le ⟨i, x, trivial⟩ t trivial).trans (le_room _), fun g => (acts i).2 ⟨x, g⟩⟩⟩⟩
  simp [Common.QuantumCircuit.size, add_assoc]

/-- The situation `y` is that of the class state for the input `x` of Proposition 3.8: the input register holds `x`; on
the words for the contents `S` of the register of `Prep`, the given circuit carries out the action on classes; and
`Prep |0⟩` is within `ε₁` of `Θ ⊗ |0⟩`, which hides `H`. -/
@[expose] def LiftData.OfClassState {r β k : ℕ} {R : ℚ} {D : Circuits (r * r * k) 𝒢.Gate} (y : LiftData r k D)
    (x : UnitsData r β R) (d : ℕ) (ε : ℚ) (ε₁ : ℝ) : Prop :=
  let Θ := besideZero (classVector x.G (k + 1) √(d * R) √(d * R * (r + 2 * d) / 3) (4 * r * d))
  let word (t : ClassReg r β d ε) := spell D.m (enc t)
  y.G = x.G ∧ y.x = spell D.a (enc x) ∧ ∃ (S : Set (ClassReg r β d ε)) (Δ : Representation (Gamma x.G k) _) (Ψ : _ → ℂ),
    S.InjOn word ∧ (∀ t ∉ S, Θ t = 0) ∧ (∀ t ∈ S, Ψ (word t) = Θ t) ∧ (∀ z ∉ word '' S, Ψ z = 0) ∧
    (∀ g, ∀ t ∈ S, (onStr x.G g t.1, t.2) ∈ S ∧ Δ.act g *ᵥ Ket.ket (word t) = Ket.ket (word (onStr x.G g t.1, t.2))) ∧
    D.Source y.x Gamma.bits Δ (.closure (signs x.G k)) ε₁ ∧
    Hides Δ (.closure (signs x.G k)) Ψ ∧ √(∑ z, ‖(D.prepare y.x).mat z () - Ψ z‖ ^ 2) ≤ ε₁

/-- Proposition 3.8 and Theorem 3.5 give the situation of Corollary 4.6 and Theorem 4.11: a circuit `C` as in 3.8 is a
circuit `Prep` for the class state, with the error of 3.8, and `Q` is polynomial in its size. -/
theorem exists_classSource (h𝒢 : 𝒢.Elementary) : ∃ c : ℕ, ∀ (r β : ℕ) (R : ℚ) (d k : ℕ) (ε : ℚ),
    1 ≤ r → r ≤ β → 2 ≤ R → 0 < ε → ε ≤ 1 / 2 → leafCount (R, ε) ≤ β → 9 + 4 * Real.log r ≤ d →
      2 * d * R ≤ 2 ^ (k + 1) → ∀ C : Common.QuantumCircuit 𝒢.Gate,
      C.AppliesOn bitsOf (fun x : UnitsData r β R => prepCircuit β R d (k + 1) ε x.G x.W) (fun _ => bitsOf)
        (fun _ => bitsOf) →
      let Q := (β + d + k + C.size + 2) ^ c
      ∃ (D : Circuits (r * r * k) 𝒢.Gate) (le : C.inputQubits + C.outputQubits + C.otherQubits ≤ D.a + D.m + 0),
        D.prepGates = C.gates.map (·.move (Fin.castLE_injective le)) ∧ LiftPar r k Q D ∧
        ∃ y : UnitsData r β R → LiftData r k D, (fun x => (y x).input).Injective ∧
          ∀ x, (y x).OfClassState x d ε (√(3 * (4 * r * d + r + r * (4 * r * d)) * Real.exp (-d)) + ε) := by
  obtain ⟨c, action⟩ := exists_action h𝒢
  refine ⟨c, fun r β R d k ε hr le hR pos half bits hd hκ C applies => ?_⟩
  have valid (x : UnitsData r β R) : PrepInput β R d ε x.G x.W :=
    ⟨hr, hR, pos, half, x.form, x.short, (Nat.le_add_right ..).trans bits,
      (Nat.le_add_right ..).trans x.bits, hd⟩
  let i : Prepared 𝒢 := ⟨r, β, d, k, R, ε, C, le, bits, valid, applies.2.2.1⟩
  obtain ⟨m, w, room, gates, holds, size, wf, acts⟩ := action i
  have inside : C.inputQubits + C.outputQubits + C.otherQubits ≤ C.inputQubits + m + 0 := by
    simp only [i] at holds
    omega
  have few : C.gates.length ≤ C.steps.length := List.length_filterMap_le ..
  have level := five_le_of_reading hR hd hκ
  simp only [Common.QuantumCircuit.size, List.length_map, i] at size
  refine ⟨over C inside gates, inside, rfl, ⟨⟨hr, ?_⟩, ⟨by omega, ?_⟩, ⟨wf_over inside gates applies.1, wf⟩, ?_, ?_⟩,
    ?_⟩
  iterate 4 simp only [Common.QuantumCircuit.size, List.length_map]; omega
  suffices each : ∀ x : UnitsData r β R, ∃ y : LiftData r k (over C inside gates), y.OfClassState x d ε _ by
    choose y class_state using each
    refine ⟨y, fun x x' same => ?_, class_state⟩
    have spelt := ((class_state x).2.1.symm.trans (congrArg Prod.snd same)).trans (class_state x').2.1
    exact i.spell_injective spelt
  intro x
  obtain ⟨wide, short, acts⟩ := acts x
  have h := valid x
  let := bitAction h.form wide
  let e (t : PrepReg h.form x.W R d (k + 1) (columnWidth r β d ε) (ColumnAnc r β d ε)) := spell m (enc t)
  have distinct : e.Injective := fun t t' same => by
    have read (t) : BinaryTree.parse (.ofFn (e t)) = enc t := parse_spell (wide.fits (short t))
    exact Enc.Injective.inj ((read t).symm.trans (same ▸ read t'))
  have isometry : (funMatrix e)ᴴ * funMatrix e = 1 := funMatrix_isometry distinct
  have hides := (hides_prepIdeal h.form hr hR h.short hd hκ (w := columnWidth r β d ε) (0 : ColumnAnc r β d ε)).map
    (Δ' := permRep (Gamma x.G k) (Fin m → Bool)) isometry fun g => by
      simp only [prepRep, Representation.beside, permRep, Ket.funMatrix_kronecker_one, funMatrix_mul]
      exact congrArg _ (funext fun t => onBits_spell h.form wide g t (short t))
  rw [← (hidden k h.form).closure_eq] at hides
  have coded (t) : spell m (enc (Prod.map Scheme.Ok.toStr id t)) = e t :=
    congrArg (spell m <| · ⫶ _) (Scheme.Ok.enc_toStr _ t.1)
  have near := h.knorm_sub_le hκ
  rw [← h.mat_circuit, ← knorm_mulVec_of_isometry _ isometry, mulVec_sub] at near
  have state := mat_over inside gates applies x h.along_prep.mat
  simp only [coded] at state
  rw [← state] at near
  have source :
      (over C inside gates).Source (spell C.inputQubits (enc x)) Gamma.bits (permRep (Gamma x.G k) (Fin m → Bool))
      (.closure (signs x.G k)) (√(3 * (4 * r * d + r + r * (4 * r * d)) * Real.exp (-d)) + ε) :=
    ⟨fun g y z y' => (congrFun₂ (Common.QuantumCircuit.mat_staged ..) ..).trans (acts g y z y'), _, hides, near⟩
  refine ⟨⟨x.G, _, x.form, _, _, source⟩, rfl, rfl, Set.range (Prod.map Scheme.Ok.toStr id), _, _, ?_,
    h.ideal_eq_zero _, ?_, fun z off => ?_, fun g => ?_, source, hides, near⟩
  · rintro _ ⟨t, rfl⟩ _ ⟨t', rfl⟩ same
    rw [distinct ((coded t).symm.trans (same.trans (coded t')))]
  · rintro _ ⟨t, rfl⟩
    exact (congrArg _ (coded t)).trans ((funMatrix_mulVec_apply distinct ..).trans (congrFun (h.ideal_eq ..) t).symm)
  · exact funMatrix_mulVec_of_ne (fun t same => off ⟨_, ⟨t, rfl⟩, (coded t).trans same.symm⟩) _
  · rintro _ ⟨t, rfl⟩
    have moved : (onStr x.G g (Scheme.Ok.toStr t.1), t.2) = Prod.map Scheme.Ok.toStr id (toAut x.G k g • t.1, t.2) :=
      Prod.ext (onStr_toStr h.form ..) rfl
    refine ⟨⟨_, moved.symm⟩, (funMatrix_mulVec_single ..).trans (congrArg (Pi.single · 1) ?_)⟩
    exact (congrArg _ (coded t)).trans ((onBits_spell h.form wide g t (short t)).trans (moved ▸ coded _).symm)

/-- Beginning of Section 4: generators of `H` are computed from copies of the class state, by the circuit that the
program of Theorem 4.11 lists. -/
theorem generators_of_classState [Elimination] (h𝒢 : 𝒢.Elementary) {P : Prog Empty Empty} {e : ℕ}
    (lift : LiftCircuit 𝒢 P e) : ∃ c : ℕ, ∀ (r β : ℕ) (R : ℚ) (d k : ℕ) (ε : ℚ),
    1 ≤ r → r ≤ β → 2 ≤ R → 0 < ε → ε ≤ 1 / 2 → leafCount (R, ε) ≤ β → 9 + 4 * Real.log r ≤ d →
      2 * d * R ≤ 2 ^ (k + 1) → ∀ C : Common.QuantumCircuit 𝒢.Gate,
      C.AppliesOn bitsOf (fun x : UnitsData r β R => prepCircuit β R d (k + 1) ε x.G x.W) (fun _ => bitsOf)
        (fun _ => bitsOf) →
      let Q := (β + d + k + C.size + 2) ^ c
      let N := copies r (k + 1)
      let ε₁ := √(3 * (4 * r * d + r + r * (4 * r * d)) * Real.exp (-d)) + ε
      ∃ (D : Circuits (r * r * k) 𝒢.Gate) (le : C.inputQubits + C.outputQubits + C.otherQubits ≤ D.a + D.m + 0),
        D.prepGates = C.gates.map (·.move (Fin.castLE_injective le)) ∧ LiftPar r k Q D ∧
        ∃ y : UnitsData r β R → LiftData r k D,
          Uniform 𝒢 P e r Q (UnaryNumber.mk k, D) (N * (Q + 2) ^ e)
            (fun z : Set.range y => z.1.trial.map fun L l => (L l).mat) ∧
          ∀ x, (y x).OfClassState x d ε ε₁ ∧ (y x).trial.circuit.count 0 ≤ N ∧ ∃ μ, (y x).trial.HasLaw μ ∧
            1 - 1 / 16 - N * ε₁ ≤ μ.prob {L | ↑(Subgroup.closure (Set.range L)) = signs (y x).G k} := by
  obtain ⟨c, classSource⟩ := exists_classSource h𝒢
  refine ⟨c, fun r β R d k ε hr le hR pos half bits hd hκ C applies => ?_⟩
  obtain ⟨D, inside, gates, par, y, apart, sources⟩ := classSource r β R d k ε hr le hR pos half bits hd hκ C applies
  obtain ⟨listed, -, laws⟩ := lift r k _ D par
  refine ⟨D, inside, gates, par, y, listed _ ?_, fun x => ⟨sources x, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ same
    rw [apart same]
  · obtain ⟨few, μ, law, generates⟩ := laws (y x)
    obtain ⟨form, -, _, Δ, _, -, -, -, -, -, source, -⟩ := sources x
    generalize y x = z at *
    obtain ⟨G, input, _, _⟩ := z
    obtain rfl : G = x.G := form
    exact ⟨few, μ, law, generates Δ _ source⟩

end QL.Sieve
