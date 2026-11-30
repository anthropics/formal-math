/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Rules.Op
import QL.Data.Sizes.Binary

/-! # The parameters of a circuit: a rank, a bound `β` for the bits of the input, and a few further numbers -/

public section

namespace QL.IntLat

variable {α : Type} [Enc α] {ok : α → ℕ → Prop}

/-- A rank, a bound `β` for the bit lengths and a few further parameters; `ok p β` are the conditions on them. -/
structure Par (ok : α → ℕ → Prop) : Type where
  r : ℕ
  β : ℕ
  p : α
  one_le : 1 ≤ r
  le : r ≤ β
  bits : leafCount p ≤ 6 * β
  ok : ok p β

/-- The contents of the input register tell the parameters. -/
theorem Par.eq_of_range [Enc.Injective α] {i i' : Par ok} {X X' : Type} [Enc X] [Enc X'] (x : X)
    (h : (Set.range fun x : X => (enc ((UnaryNumber.mk i.r, UnaryNumber.mk i.β, i.p), x)).prefixCode) =
      .range fun x : X' => (enc ((UnaryNumber.mk i'.r, UnaryNumber.mk i'.β, i'.p), x)).prefixCode) : i = i' := by
  obtain ⟨_, _, _, _⟩ := i
  obtain ⟨_, _, _, _⟩ := i'
  cases Enc.Injective.inj (α := UnaryNumber × UnaryNumber × α) (BinaryTree.eq_of_range_prefixCode x h)
  rfl

/-- The parameters are given; bounds are polynomials in the rank and in `β`. -/
@[expose, reducible] def ranked (ok : α → ℕ → Prop) : Ctx :=
  @Ctx.mk (Par ok) (fun i => enc (UnaryNumber.mk i.r, UnaryNumber.mk i.β, i.p)) (fun i => i.r + i.β)
    ⟨fun i => [i.r, 0, i.β], fun _ => by simp⟩

private theorem ranked_three : (ranked ok).Three Par.r 0 Par.β := fun _ => rfl

private theorem poly_all : Poly (ranked ok) fun i => (UnaryNumber.mk i.r, UnaryNumber.mk i.β, i.p) :=
  ⟨.inp, ranked_three.fst.leafCount_un.add (ranked_three.trd.leafCount_un.add
    (((PBd.const 6).mul ranked_three.trd).of_le Par.bits))⟩

theorem poly_ranked : PolyU (ranked ok) Par.r ∧ PolyU (ranked ok) Par.β ∧ Poly (ranked ok) Par.p :=
  ⟨poly_all.fst.resize ranked_three.fst.leafCount_un, poly_all.snd.fst.resize ranked_three.trd.leafCount_un,
    poly_all.snd.snd.resize (((PBd.const 6).mul ranked_three.trd).of_le Par.bits)⟩

/-- Parameters of known rank and size. -/
theorem le_ranked {Γ : Ctx} {par : Γ.ι → Par ok} (hr : PolyU Γ fun i => (par i).r) (hβ : PolyU Γ fun i => (par i).β)
    (hp : Poly Γ fun i => (par i).p) : Γ.Le (ranked ok) par :=
  ranked_three.le (hr.mk (hβ.mk hp)).1 hr.bd (.const 0) hβ.bd

/-- Circuits can be constructed from the parameters. -/
theorem fine_ranked : (QCtx.of (ranked ok)).Fine :=
  have binary := ranked_three.binary poly_ranked.1.toPoly (.const 0) poly_ranked.2.1.toPoly
  { ok :=
      { unary n hn := have ⟨m, hm, bound, le, _⟩ := binary n hn; ⟨m, .of_bd hm bound, le⟩
        down := .refl
        inp := poly_all.2
        up := .refl
        lg := ⟨_, (ranked_three.fst.add ranked_three.trd).lg, fun i => (i.r + i.β).lt_size_self⟩ }
    short := poly_all.2 }

/-- The parameters, and an input in `X i`. -/
abbrev holding (X : Par ok → Type) [∀ i, Enc (X i)] : QCtx := (QCtx.of (ranked ok)).reg X

/-- Circuits can be constructed if the inputs have at most `β` bits. -/
theorem fine_holding {X : Par ok → Type} [∀ i, Enc (X i)] (small : ∀ i (x : X i), leafCount x ≤ i.β) :
    (holding X).Fine :=
  fine_ranked.ext (.of_le ranked_three.trd fun i x _ => small i x)

end QL.IntLat

namespace QL.Regev

open IntLat

/-- The rank, the bound `β`, further numbers in `E`, and `ε`. -/
abbrev Pars (E : Type) [Enc E] : Type := Par fun (_ : E × ℚ) _ => True

variable {E : Type} [Enc E] (range : Pars E → Prop)

/-- The parameters in a given range, and an input in `X i`. -/
abbrev bounded (X : {i // range i} → Type) [∀ i, Enc (X i)] : QCtx := (QCtx.of ((ranked _).sub range)).reg X

variable {range} {X : {i // range i} → Type} [∀ i, Enc (X i)]

/-- The parameters are given. -/
structure Bounded (X : {i // range i} → Type) [∀ i, Enc (X i)] : Prop where
  fine : (bounded range X).Fine
  rank : PolyU (bounded range X).par (·.1.r)
  bound : PolyU (bounded range X).par (·.1.β)
  further : Poly (bounded range X).par (·.1.p.1)
  eps : Poly (bounded range X).par (·.1.p.2)

/-- Circuits can be constructed if the inputs have at most `β` bits. -/
theorem Bounded.of (small : ∀ i (x : X i), leafCount x ≤ i.1.β) : Bounded X :=
  have ⟨rank, bound, further⟩ := poly_ranked (ok := fun (_ : E × ℚ) _ => True)
  have ⟨⟨unary, _, inp, _, _, lg, lt⟩, short⟩ := fine_ranked (ok := fun (_ : E × ℚ) _ => True)
  have parameters : (QCtx.of ((ranked _).sub range)).Fine :=
    ⟨⟨unary.sub range, .refl, inp.weakenSub, .refl, _, lg.weakenSub, fun i => lt i.1⟩, short.weakenSub⟩
  ⟨parameters.ext (.of_le bound.bd.weakenSub fun i x _ => small i x), rank.weakenSub, bound.weakenSub,
    further.fst.weakenSub, further.snd.weakenSub⟩

/-- Parameters of known rank and size. -/
theorem le_bounded {Γ : Ctx} {par : Γ.ι → {i // range i}} (hr : PolyU Γ fun i => (par i).1.r)
    (hβ : PolyU Γ fun i => (par i).1.β) (hp : Poly Γ fun i => (par i).1.p) : Γ.Le ((ranked _).sub range) par :=
  (le_ranked hr hβ hp).toSub fun i => (par i).2

end QL.Regev
