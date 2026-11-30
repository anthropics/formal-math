/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Ops.Calls.Oracle
public import QL.Quantum.Texts.Calls.Fast

/-! # Written queries to boxes, as texts -/

public section

namespace QL

open Alg Common

variable {a o : ℕ} {I : Type} {O : I → Type}

/-- An output is written: a one and the object, or zeros. -/
@[expose] def writeOut {γ : Type} [Enc γ] (n : ℕ) (y : Option γ) : Fin n → Bool :=
  padTo n (y.elim [] fun y => true :: (enc y).prefixCode)

theorem reading_writeOut {γ : Type} [Enc γ] [Enc.Injective γ] {n : ℕ} {y : Option γ}
    (h : ∀ z ∈ y, 2 * leafCount z ≤ n) : reading (.ofFn (writeOut n y)) = y := by
  cases y with
  | none =>
    rw [reading, dite_eq_right]
    rintro ⟨y, l, e⟩
    cases n <;> simp [writeOut, padTo] at e
  | some z =>
    have : 2 * (enc z).size ≤ n := h z rfl
    have := (enc z).length_prefixCode
    exact reading_eq_some.2 (by rw [bitsOf_eq, writeOut, ofFn_padTo (by simp; omega)]; exact List.prefix_append ..)

section
variable {γ : Type} [Enc I]

/-- The box is run on `x`, and `rd` reads the output; `none` if `x` does not fit. -/
@[expose] def runOn (a : ℕ) (rd : List Bool → Option γ) (x : I) : Alg runsSig (Option γ) :=
  (ask (S := runsSig) (.ofFn (padTo a (enc x).prefixCode))).bind fun l =>
    .pure (if (enc x).prefixCode.length ≤ a then rd l else none)

theorem dist_runOn (β : HBox a o) (rd : List Bool → Option γ) (x : I) :
    (runOn a rd x).Dist (runsLaws β)
      (if (bitsOf x).length ≤ a then (β.law (padTo a (bitsOf x))).map fun y => rd (.ofFn y) else .pure none) := by
  refine ((Law.ask (S := runsSig) (L := runsLaws β) rfl).map _).congr ?_
  rw [bitsOf_eq, show (fun k : Fin a => (List.ofFn (padTo a (enc x).prefixCode)).getD k false) = _ from padTo_ofFn _]
  split_ifs
  · simp only [PMF.map_comp, Function.comp_def]
  · exact PMF.map_const ..

theorem asks_runOn (rd : List Bool → Option γ) (x : I) {ans} : (runOn a rd x).Asks ans (·.length = a) :=
  .bind (.ask List.length_ofFn) fun _ _ => .pure

theorem total_runOn (rd : List Bool → Option γ) (x : I) {ans} : (runOn a rd x).total ans 1 ≤ 1 :=
  (total_bind_le (y := 0) (total_ask_le (ans := ans) (p := 1) _) fun _ _ => (total_pure _).le).trans_eq (by simp)

variable [∀ x, Enc (O x)] [∀ x, Dec (O x)]

/-- The query is answered by a run of the box. -/
@[expose]
def Hole.ask (a o : ℕ) (x : I) : Alg holeSig (Option (O x)) := (runOn a readOut x).subst (S := runsSig) (Hole.once o)

/-- Coins are measured Hadamard gates; a query is a run of the box, whose answer is read up to `bd`. -/
@[expose]
def Hole.query (a o : ℕ) (bd : I → ℕ) : ∀ q : (Ask I O).Query, Alg holeSig ((Ask I O).Answer q) :=
  serve bd (Hole.ask a o)

variable {bd : I → ℕ} (β : HBox a o)
  {t : Alg (Ask I O) γ}

theorem dist_runOn_orc (x : I) : (runOn a readOut x).Dist (runsLaws β) (β.orc I O x) :=
  (dist_runOn β readOut x).congr (by simp only [readOut_eq]; rfl)

theorem Hole.plugs_ask : Plugs bd t (Hole.ask a o) (holeLaws β) (β.orc I O).spec :=
  ⟨fair_hole β, fun x _ => .of_dist ((dist_runOn_orc β x).hole_once (asks_runOn _ x)) rfl⟩

theorem Alg.Law.hole_query {μ} (h : t.Dist (askLaws bd (β.orc I O).spec) μ) :
    (t.subst (Hole.query a o bd)).Dist (holeLaws β) μ :=
  h.via (fair_hole β) fun x _ => (dist_runOn_orc β x).hole_once (asks_runOn _ x)

end

variable {Γ : Ctx} {a o c a' : Γ.ι → ℕ} {I γ : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)]
  [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)] [∀ i, Enc (γ i)] {bd : ∀ i, I i → ℕ}

theorem Poly.ofFn_padTo {n : Γ.ι → ℕ} {l : Γ.ι → List Bool} (hn : PolyU Γ n) (hl : Poly Γ l) :
    Poly Γ fun i => List.ofFn (padTo (n i) (l i)) := Poly.list_pad hn hl (.const false)

theorem Poly.pad_bits {n : Γ.ι → ℕ} {l : Γ.ι → List Bool} (hn : PolyU Γ n) (hl : Poly Γ l) :
    Poly Γ fun i => padTo (n i) (l i) := .of_ofFn' hn (.ofFn_padTo hn hl)

theorem poly_writeOut {n : Γ.ι → ℕ} {y : ∀ i, Option (γ i)} (hn : PolyU Γ n) (hy : Poly Γ y) :
    Poly Γ fun i => writeOut (n i) (y i) := by poly [Poly.pad_bits, writeOut]

theorem brisk_runOn {x : ∀ i, I i} {rd : ∀ i, List Bool → Option (γ i)} (ha : PolyU Γ a) (ho : PolyU Γ o)
    (hx : Poly Γ x) (hr : Poly (Γ.ext (fun _ => List Bool) fun _ _ => True) fun p => rd p.1 p.2.1) :
    Brisk Γ (fun i => runsAns (o i)) fun i => runOn (a i) (rd i) (x i) := by
  have short : Small Γ (fun _ => List Bool) fun i l => l.length = o i :=
    .of_le (((PBd.const 2).mul ho.bd).add (.const 1)) fun i l h => (leafCount_bits_le l).trans_eq (by rw [h])
  refine .share (Poly.val_prefixCode hx.enc) fun bits => ?_
  exact .bind (.ask (S := fun _ => runsSig) (Poly.list_pad ha.weaken bits (.const false)) short.weaken)
    (.pure ((bits.un_length.un_le ha.weaken).weaken.ite'
      (hr.feed (f := rd) Ctx.Le.refl.ext.ext .var fun _ => trivial) .none))

/-- A classical algorithm with an oracle runs the box. -/
theorem Common.Fast.hole [HMode] [Phase] {t : ∀ i, Alg (Ask (I i) (O i)) (γ i)} (h : Fast Γ bd t) (ha : PolyU Γ a)
    (ho : PolyU Γ o) (calls : ∀ i, (t i).total (askAns (bd i)) (Sum.elim 0 1) ≤ c i) :
    HFast Γ a o (fun _ => 1) c fun i => (t i).subst (Hole.query (a i) (o i) (bd i)) :=
  have ask : HFast (Γ.ext I fun i x => (t i).Asked (askAns (bd i)) (.inr x)) (fun p => a p.1) (fun p => o p.1)
      (fun _ => 1) (fun _ => 1)
      fun p => Hole.ask (O := O p.1) (a p.1) (o p.1) p.2.1 :=
    .runs ho.weaken (brisk_runOn ha.weaken ho.weaken .var (poly_readOut h.readable.dec.weaken .var))
      (fun _ => asks_runOn _ _) fun _ => (total_runOn _ _).trans_eq Nat.cast_one.symm
  (HFast.via_price (p := fun _ _ => 1) h ask calls).mono (.const 2) (fun _ => le_rfl) fun _ => le_rfl

variable {P : ∀ i, I i → Prop}

/-- The input register holds an input. -/
@[expose] def HoldsInput (a' : Γ.ι → ℕ) (P : ∀ i, I i → Prop) (i) (b : Fin (a' i) → Bool) : Prop :=
  ∃ x, P i x ∧ b = padTo (a' i) (bitsOf x)

/-- The input that the register holds. -/
@[expose] noncomputable def inputHeld (p : (Γ.ext _ (HoldsInput a' P)).ι) : (Γ.ext I P).ι :=
  ⟨p.1, p.2.2.choose, p.2.2.choose_spec.1⟩

variable (fit : ∀ i x, P i x → (bitsOf x).length ≤ a' i)
include fit

private theorem parse_padTo {i x} (hx : P i x) : BinaryTree.parse (.ofFn (padTo (a' i) (bitsOf x))) = enc x := by
  rw [ofFn_padTo (fit i x hx), bitsOf_eq, BinaryTree.parse_prefixCode_append]

theorem inputHeld_eq [∀ i, Enc.Injective (I i)] {i x} (hx : P i x) :
    (inputHeld ⟨i, padTo (a' i) (bitsOf x), x, hx, rfl⟩).2 = ⟨x, hx⟩ :=
  have ex : HoldsInput a' P i (padTo (a' i) (bitsOf x)) := ⟨x, hx, rfl⟩
  Subtype.ext (Enc.Injective.inj (α := I i)
    ((parse_padTo fit ex.choose_spec.1).symm.trans (ex.choose_spec.2 ▸ parse_padTo fit hx)))

theorem small_of_fit (ha' : PolyU Γ a') : Small Γ I P :=
  .of_le ha'.bd fun i x hx => (leafCount_le_length_bitsOf x).trans (fit i x hx)

theorem le_inputHeld (ha' : PolyU Γ a') : (Γ.ext _ (HoldsInput a' P)).Le (Γ.ext I P) inputHeld :=
  have hx : Poly (Γ.ext _ (HoldsInput a' P)) fun p => (inputHeld p).2.1 :=
    Poly.resize_small (PolyT.congr Poly.var.ofFn_fun.val_parse fun p =>
      (congrArg (fun b => BinaryTree.parse (.ofFn b)) (Exists.choose_spec p.2.2).2).trans
        (parse_padTo fit (inputHeld p).2.2))
      (small_of_fit fit ha').weaken fun p => (inputHeld p).2.2
  Ctx.Le.refl.ext.cut hx fun p => (inputHeld p).2.2

theorem ok_of_fit (hΓ : (QCtx.of Γ).Ok) (ha' : PolyU Γ a') : ((QCtx.of Γ).ext I P).Ok :=
  hΓ.ext (small_of_fit fit ha')

end QL
