/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.PrepCircuit
import QL.Data.Read.Decode
import QL.Data.Index.Strings
import QL.Num.Bits.Basic
import QL.Data.ZModule.Hermite

/-! # After Definition 3.4: `Γ` acts on all bit strings of the register of the class state by permutations

The action is computed in polynomial time. -/

public section

namespace QL.Sieve

open Matrix QL.BinaryTree

variable {r k m room : ℕ} {G : Matrix (Fin r) (Fin r) ℤ}

/-- The code of `v`, followed by zeros, as the content of `m` qubits. -/
@[expose] def spell (m : ℕ) (v : BinaryTree) : Fin m → Bool := fun t => v.prefixCode.getD t false

theorem parse_spell {v : BinaryTree} (h : 2 * v.size ≤ m + 1) : parse (List.ofFn (spell m v)) = v := parse_ofFn h

/-- The code of a content of the register other than `⋆`: the first entry `a`, and the rest. -/
private def joined (a : Fin r → Fin r → ℤ) (p : BinaryTree × BinaryTree) : BinaryTree :=
  ((nil ⫶ nil) ⫶ enc a ⫶ p.1) ⫶ p.2

private def first (r : ℕ) (v : BinaryTree) : Fin r → Fin r → ℤ := dec v.hd.tl.hd

private def rest (v : BinaryTree) : BinaryTree × BinaryTree := (v.hd.tl.tl, v.tl)

variable (G k) in
/-- The first entry represents an element of `(J^♯ / 2^κ J)^r`. -/
private def Reduced (a : Fin r → Fin r → ℤ) : Prop := ∀ i, classRep G (k + 1) (a i) = a i

variable (G k room) in
/-- The codes on which `Γ` acts. -/
private def Moved (v : BinaryTree) : Prop := v = joined (first r v) (rest v) ∧ Reduced k G (first r v) ∧
  leafCount (rest v) ≤ room

private noncomputable def turn (x : Gamma G k) (a : Fin r → Fin r → ℤ) (i : Fin r) : Fin r → ℤ :=
  classRep G (k + 1) ((1 + 2 • (G * x.lift)) *ᵥ a i)

open Classical in
/-- `Δ(x)` on the bit strings of length `m`; at most `room` leaves stand beside the first entry of a string that is
moved. -/
noncomputable def onBits (room : ℕ) (x : Gamma G k) (y : Fin m → Bool) : Fin m → Bool :=
  let v := parse (List.ofFn y)
  if y = spell m v ∧ Moved k room G v then spell m (joined (turn x (first r v)) (rest v)) else y

variable (G k m room) in
/-- The register holds every first entry beside the rest. -/
@[expose] def Roomy : Prop := ∀ a : Fin r → Cls G (k + 1), 2 * (leafCount (fun i => (a i).rep) + room + 2) ≤ m + 1

theorem Roomy.fits (wide : Roomy k m room G) {α : Type} [Enc α] {t : α} (short : leafCount t ≤ room) :
    2 * (enc t).size ≤ m + 1 :=
  (Nat.mul_le_mul_left 2 (short.trans (by omega))).trans (wide 0)

variable (hG : Matrix.PosDef G)
include hG

private theorem reduced_iff {a : Fin r → Fin r → ℤ} :
    Reduced k G a ↔ ∃ c : Fin r → Cls G (k + 1), a = fun i => (c i).rep :=
  ⟨fun h => ⟨_, funext fun i => (h i).symm.trans (Cls.rep_mk hG _).symm⟩, fun ⟨_, e⟩ _ => e ▸ classRep_rep hG _⟩

variable (wide : Roomy k m room G)
include wide

/-- The first entry is moved as the classes that it represents. -/
private theorem onBits_frame (x : Gamma G k) (c : Fin r → Cls G (k + 1)) {p : BinaryTree × BinaryTree}
    (hp : leafCount p ≤ room) :
    onBits room x (spell m (joined (fun i => (c i).rep) p)) =
      spell m (joined (fun i => (toAut G k x (c i)).rep) p) := by
  have fits : 2 * (joined (fun i => (c i).rep) p).size ≤ m + 1 := by
    refine le_trans ?_ (wide c)
    change 2 * (1 + 1 + (leafCount (fun i => (c i).rep) + p.1.size) + p.2.size) ≤ _
    change p.1.size + p.2.size ≤ _ at hp
    omega
  have entry : first r (joined (fun i => (c i).rep) p) = fun i => (c i).rep := dec_enc _
  have moved : Moved k room G (joined (fun i => (c i).rep) p) :=
    ⟨by rw [entry]; rfl, (reduced_iff hG).2 ⟨c, entry⟩, hp⟩
  rw [onBits, parse_spell fits, ite_eq_left ⟨rfl, moved⟩, entry]
  unfold turn
  simp only [classRep_mulVec hG, Cls.mk_rep hG]
  rfl

omit wide in
/-- The other strings are fixed. -/
private theorem framed_or_fixed (y : Fin m → Bool) :
    (∃ (c : Fin r → Cls G (k + 1)) (p : BinaryTree × BinaryTree), leafCount p ≤ room ∧
      y = spell m (joined (fun i => (c i).rep) p)) ∨
      ∀ x : Gamma G k, onBits room x y = y := by
  refine or_iff_not_imp_left.2 fun other x => ite_eq_right fun ⟨spelt, framed, reduced, short⟩ => other ?_
  obtain ⟨c, entry⟩ := (reduced_iff hG).1 reduced
  exact ⟨c, _, short, spelt.trans (congrArg _ (entry ▸ framed))⟩

/-- The action on the bit strings. -/
@[expose, reducible] noncomputable def bitAction : MulAction (Gamma G k) (Fin m → Bool) where
  smul := onBits room
  one_smul y := by
    change onBits room 1 y = y
    obtain ⟨c, p, hp, rfl⟩ | fixed := framed_or_fixed hG (room := room) (k := k) y
    · simp [onBits_frame hG wide _ _ hp]
    · exact fixed 1
  mul_smul x x' y := by
    change onBits room (x * x') y = onBits room x (onBits room x' y)
    obtain ⟨c, p, hp, rfl⟩ | fixed := framed_or_fixed hG (room := room) (k := k) y
    · simp [onBits_frame hG wide _ _ hp]
    · rw [fixed, fixed, fixed]

/-- It continues the action on the register of `Prep`. -/
theorem onBits_spell {W R d w} {A : Type} [Enc A] (x : Gamma G k) (t : PrepReg hG W R d (k + 1) w A)
    (short : leafCount t ≤ room) : onBits room x (spell m (enc t)) = spell m (enc (toAut G k x • t.1, t.2)) := by
  obtain ⟨_ | l, s⟩ := t
  · refine ite_eq_right fun ⟨_, framed, _⟩ => ?_
    rw [parse_spell (wide.fits short)] at framed
    cases framed
  · refine onBits_frame hG wide x l.1.cls (p := (enc (l.1.gram, l.1.grams, l.1.hnf), enc s)) (le_trans ?_ short)
    exact Nat.add_le_add_right ((Nat.le_add_left ..).trans (Nat.le_add_left ..)) _

end QL.Sieve

namespace QL

open Matrix Sieve QL.BinaryTree

variable {Γ : Ctx} {r k m room : Γ.ι → ℕ} {G : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℤ}

theorem Poly.spell {v : Γ.ι → BinaryTree} (hm : PolyU Γ m) (hv : Poly Γ v) : Poly Γ fun i => spell (m i) (v i) :=
  .lam (.fin hm) (hv.val_prefixCode.weaken.list_getD Poly.var.fin_val (.const false))

/-- The action is computed in polynomial time. -/
theorem Poly.onBits {x : ∀ i, Gamma (G i) (k i)} {y : ∀ i, Fin (m i) → Bool} (hr : PolyU Γ r) (hk : PolyU Γ k)
    (hm : PolyU Γ m) (hroom : PolyU Γ room) (hG : Poly Γ G) (form : ∀ i, (G i).PosDef) (hx : Poly Γ x)
    (hy : Poly Γ y) : Poly Γ fun i => onBits (room i) (x i) (y i) := by
  have code := hy.ofFn_fun.val_parse
  refine code.share ?_
  keep code
  have modulus := Poly.modulus hr hG form hk.un_succ
  refine modulus.share ?_
  keep modulus
  have lift := hx.gamma_lift
  have matrix : Poly Γ fun i => 1 + 2 • (G i * (x i).lift) := by
    simp only [two_smul]
    poly
  refine matrix.share ?_
  keep matrix
  have rows := PolyEnum.fin hr
  have entry : Poly Γ fun i => first (r i) (parse (List.ofFn (y i))) :=
    (PolyDec.pi rows (.pi rows .int)).app code.val_hd.val_tl.val_hd
  have others : Poly Γ fun i => rest (parse (List.ofFn (y i))) := code.val_hd.val_tl.val_tl.mk code.val_tl
  have framed {a : ∀ i, Fin (r i) → Fin (r i) → ℤ} (ha : Poly Γ a) :
      Poly Γ fun i => joined (a i) (rest (parse (List.ofFn (y i)))) :=
    ((Poly.const _).val_cons (ha.enc.val_cons others.fst)).val_cons others.snd
  have reduce {a : ∀ i, Fin (r i) → Fin (r i) → ℤ} (ha : Poly Γ a) :
      Poly Γ fun i j => Sieve.classRep (G i) (k i + 1) (a i j) :=
    ha.fun_map (modulus.weaken.reduceByRows .var)
  have reduced : Poly Γ fun i => Reduced (k i) (G i) (first (r i) (parse (List.ofFn (y i)))) :=
    ((reduce entry).eq entry).congr_iff fun _ => funext_iff
  have short : Poly Γ fun i => leafCount (rest (parse (List.ofFn (y i)))) ≤ room i :=
    (others.enc.val_prefixCode.un_length.un_succ.toPoly.nat_le
      ((Poly.const 2).nat_mul hroom.toPoly)).congr_iff fun i => by
      rw [BinaryTree.length_prefixCode]
      exact Nat.mul_le_mul_left_iff two_pos
  have turned := reduce (entry.fun_map (φ := fun i a => (1 + 2 • (G i * (x i).lift)) *ᵥ a)
    ((Poly.const 1).mulVec matrix.weaken .var))
  have canonical := code.eq (framed entry)
  have moved : Poly Γ fun i => Moved (k i) (room i) (G i) (parse (List.ofFn (y i))) := by poly [Moved]
  classical
  exact ((hy.eq (.spell hm code)).and moved.weakenSub).ite' (.spell hm (framed turned)) hy

/-- An element of `Γ` is read off the string that represents it. -/
theorem Poly.of_bits {x : ∀ i, Gamma (G i) (k i)} (hr : PolyU Γ r) (hk : PolyU Γ k)
    (h : Poly Γ fun i => (x i).bits) : Poly Γ x := by
  have modulus := (Poly.const 2).nat_pow hk
  have entries : Poly Γ fun i => of fun a b => ((natOfBits (List.ofFn fun l =>
      (x i).bits (finProdFinEquiv (finProdFinEquiv (a, b), l))) : ℕ) : ZMod (2 ^ k i)) := by poly
  refine (entries.congr fun i => Matrix.ext fun a b => ?_).of_enc fun _ => rfl
  have parts {m n : ℕ} (p : Fin m × Fin n) : (finProdFinEquiv p).divNat = p.1 ∧ (finProdFinEquiv p).modNat = p.2 :=
    Prod.mk.inj (finProdFinEquiv.symm_apply_apply p)
  have binary (z : ℕ) : (List.ofFn fun l : Fin (k i) => z.testBit l) = lowBits (k i) z :=
    List.ext_getElem (by simp) (by simp [lowBits])
  simp only [of_apply, Gamma.bits, parts, binary, natOfBits_lowBits, ZMod.natCast_mod, ZMod.natCast_zmod_val]

end QL
