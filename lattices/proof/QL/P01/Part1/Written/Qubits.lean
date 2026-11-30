/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Regev
public import QL.Quantum.Texts.Gates.Templates
import QL.Data.Index.Strings
import QL.Num.Bits.Basic

/-! # The qubits of the registers of Construction B.1 in a written circuit -/

public section

namespace QL.Regev

open QL.BinaryTree

theorem poly_digits {Γ : Ctx} {m w : Γ.ι → ℕ} {t : ∀ i, Words (m i) (w i)} (hw : PolyU Γ w) (ht : Poly Γ t) :
    Poly Γ fun i => digits (t i) :=
  ht.ofFn_fun.list_flatMap (Poly.var.zmod_val.share fun value => .map_range hw.weaken⁺
    (value.weaken.nat_testBit Poly.var.un_n.toPoly))

section
variable {m w o : ℕ} {R R' : Type} [Enc R] [Enc R'] [Zero R] [Zero R']

private theorem length_digits (t : Words m w) : (digits t).length = m * w := by
  simp [digits, lowBits, Function.comp_def]

private theorem take_drop_flatMap {α : Type} {f : α → List Bool} (length : ∀ a, (f a).length = w) (l : List α)
    (more : List Bool) (i : Fin l.length) : ((l.flatMap f ++ more).drop (w * i)).take w = f l[i] := by
  induction l with
  | nil => exact i.elim0
  | cons a l ih =>
    rw [List.flatMap_cons, List.append_assoc]
    cases i using Fin.cases with
    | zero => simpa using List.take_left' (length a)
    | succ i =>
      refine .trans ?_ (ih i)
      rw [Fin.val_succ, Nat.mul_succ, add_comm, ← List.drop_drop, List.drop_left' (length a)]

/-- The contents of the registers; `zero` is the code of the zero content. -/
private def contents (m w o : ℕ) (zero : BinaryTree) (l : List Bool) : (Words m w × (Fin o → Bool)) × BinaryTree :=
  let rest := l.drop (m * w + o)
  ((fun i => (natOfBits ((l.drop (w * i)).take w) : ℕ), padTo o (l.drop (m * w))),
    if rest.headD false = true then parse rest else zero)

private theorem contents_qubits (y : Words m w) (out : Fin o → Bool) (rest : R × R') (n : ℕ) :
    contents m w o (enc (0 : R × R')) (qubits y out rest ++ .replicate n false) = ((y, out), enc rest) := by
  simp only [contents, qubits, List.append_assoc]
  refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) ?_
  · have entry := take_drop_flatMap (f := fun r : ZMod (2 ^ w) => lowBits w r.val) (w := w) (by simp [lowBits])
      (.ofFn y)
    simpa [digits, natOfBits_lowBits, Nat.mod_eq_of_lt (ZMod.val_lt _)] using
      congrArg (fun l => (natOfBits l : ZMod (2 ^ w))) (entry _ (i.cast List.length_ofFn.symm))
  · simp [List.drop_left' (length_digits y), padTo, List.getElem?_append_left]
  · rw [← List.drop_drop, List.drop_left' (length_digits y), List.drop_left' List.length_ofFn]
    dsimp only
    split_ifs with zero first first
    · cases n <;> simp [List.replicate_succ] at first
    · rw [zero]
    · exact parse_prefixCode_append ..
    · exact (first rfl).elim

end

/-- The qubits are written and read in polynomial time; `e` names the three parts of a content. -/
theorem spelt_qubits {Γ : Ctx} {m w o : Γ.ι → ℕ} (hm : PolyU Γ m) (hw : PolyU Γ w) (ho : PolyU Γ o)
    {R R' : Γ.ι → Type} [∀ i, Enc (R i)] [∀ i, Enc (R' i)] [∀ i, Enc.Injective (R i)] [∀ i, Enc.Injective (R' i)]
    [∀ i, Zero (R i)] [∀ i, Zero (R' i)] (zero : Poly Γ fun i => (0 : R i × R' i)) {X : Γ.ι → Type}
    {A : ∀ i, X i → Type} [∀ i x, Enc (A i x)]
    (e : ∀ i x, A i x → (Words (m i) (w i) × (Fin (o i) → Bool)) × R i × R' i) (inj : ∀ i x, (e i x).Injective)
    (part : ∀ i x u, leafCount (e i x u).2 ≤ leafCount u)
    (parts : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x : ∀ j, X (φ j)} {u : ∀ j, A _ (x j)},
      Poly Δ u → Poly Δ fun j => e _ _ (u j))
    (whole : ∀ {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x : ∀ j, X (φ j)} {u : ∀ j, A _ (x j)},
      (Poly Δ fun j => e _ _ (u j)) → Poly Δ u) :
    Spelt Γ (fun i x u => qubits (e i x u).1.1 (e i x u).1.2 (e i x u).2) fun i => m i * w i + o i where
  extra := (hm.un_mul hw).un_add ho
  short i x u := by
    have := part i x u
    have := length_bitsOf u
    have := length_bitsOf (e i x u).2
    simp only [qubits, List.length_append, length_digits, List.length_ofFn]
    split_ifs
    · simp
    · omega
  inj i x u u' n n' same := by
    have read := (contents_qubits ..).symm.trans ((congrArg _ same).trans (contents_qubits ..))
    exact inj i x (Prod.ext (Prod.mk.inj read).1 (Enc.Injective.inj (Prod.mk.inj read).2))
  write le _ _ hu := (parts hu).share fun split =>
    ((poly_digits (hw.le le).weaken split.fst.fst).list_append split.fst.snd.ofFn_fun).list_append
      (@Poly.ite' _ _ _ _ _ _ (fun _ => Classical.propDecidable _) (split.snd.eq (zero.le le).weaken) .nil
        split.snd.enc.val_prefixCode)
  read {Δ φ} le _ u n hl := by
    refine whole (.of_enc (a := fun j => contents (m (φ j)) (w (φ j)) (o (φ j)) (enc (0 : R (φ j) × R' (φ j)))
      (qubits (e _ _ (u j)).1.1 (e _ _ (u j)).1.2 (e _ _ (u j)).2 ++ .replicate (n j) false))
      (hl.share fun hl => ?_) fun j => by rw [contents_qubits]; rfl)
    have rank : PolyU Δ fun j => m (φ j) := hm.le le
    have width : PolyU Δ fun j => w (φ j) := hw.le le
    have output : PolyU Δ fun j => o (φ j) := ho.le le
    have first := (rank.un_mul width).toPoly
    have rest := Poly.list_drop (first.nat_add output.toPoly).weaken hl
    refine .mk (.mk (.lam (.fin rank.weaken) ?_) (.lam (.fin output.weaken) ?_)) (rest.share fun rest => ?_)
    · exact .zmod_natCast ((Poly.const 2).nat_pow width).weaken⁺ (poly_natOfBits (.list_take width.toPoly.weaken⁺
        (.list_drop (.nat_mul width.toPoly.weaken⁺ Poly.var.fin_val) hl.weaken)))
    · exact (Poly.list_drop first.weaken hl).weaken.list_getD Poly.var.fin_val (.const false)
    · exact (rest.list_headD (.const false)).eq_true.ite' rest.val_parse (zero.le le).enc.weaken⁺

end QL.Regev
