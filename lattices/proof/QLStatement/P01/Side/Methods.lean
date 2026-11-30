/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Quick
public import QLStatement.Cited.Bab16
public import QLStatement.P01.Side.RankOne
public import QLStatement.P01.Text.Ideals.Runs

/-! TRUSTED. Paper 1, Parts 4 and 5: the time of the methods for the tasks that the algorithms leave open. The
statements take the methods as arguments; `QL/Named` fills in the same methods everywhere and proves `Five.Quick` of
them. Each number in unary is polynomial in the input of the step that calls the method. For `Means` and
`Elimination` see `ModuleLattices.QuickMethods`. -/

public section

namespace QL

open Matrix

/-- [MSW15, Theorem 5] in Lemma 29.8: time polynomial in the coefficients and in `q`. -/
@[expose] def Roots.Quick [∀ d, (Roots.task d).Method] : Prop := Common.Search.AllQuick Roots.task fun _ x => x.2

/-- The basis of the codifferent and the number `m` are computed from the multiplication table. -/
@[expose] def NumberFields.Presents.Quick [NumberFields.Presents] : Prop :=
  FP (fun F : NumberFields.FieldInp => (NumberFields.given (K := F.K)).data.1) fun F =>
    (NumberFields.given (K := F.K)).data

/-- The numbers in step (ii) of Definition 34.4. -/
structure Pair.Sines.Input : Type where
  ν : ℕ
  (sSq g : ℚ)
  (q c : Fin ν → ℚ)
  pos : 0 < ν ∧ 0 < sSq ∧ 0 ≤ g

/-- Theorem 34.3, Step 3. In unary: `g s²` rounded up, which is at most `ν` there. -/
@[expose] def Pair.Sines.Quick [Pair.Sines] : Prop :=
  @QuickApp Input _ _ _ (fun x => mean x.ν x.sSq x.g x.q x.c) (fun x => (x.sSq, x.g, x.q, x.c)) fun x => ⌈x.g * x.sSq⌉₊

/-- Theorem 40.3, Step 4: the flag is computed from the `π`-lattice and its number; lattices are written as bases. -/
@[expose] def Exchange.Numbering.Quick [Exchange.Numbering] : Prop :=
  FP (fun x : Σ m, {p : Submodule ℤ (Fin m → ℚ) × Matrix (Fin m) (Fin m) ℚ × ℕ //
      (∃ S e, IsPi S p.1 p.2.1 e) ∧ p.2.2 < flagCount (corank p.1 p.2.1)} => (List.ofFn (zBasis x.2.1.1), x.2.1.2))
    fun x => (flag x.2.1.1 x.2.1.2.1 x.2.1.2.2).map fun V => List.ofFn (zBasis V)

namespace Pair

/-- Theorem 41.3 (b). In unary: the rank `n`, and the order of the group or the cap, at most `2 n²` there. -/
structure TwostepQuick [∀ n, (elementsTask n).Method] [∀ n, (elementsUpToTask n).Method]
    [∀ n, (classBasisTask n).Method] [∀ n, (spanningTask n).Method] : Prop where
  elements : FPIn (fun x : Σ n, {l // (elementsTask n).IsInstance l} => Nat.card (gen x.2.1))
    (fun x => (unary x.1, x.2))
    fun x => (elementsTask x.1).run x.2.1
  elementsUpTo : FPIn (fun x : Σ n, {p // (elementsUpToTask n).IsInstance p} => x.2.1.2) (fun x => (unary x.1, x.2))
    fun x => (elementsUpToTask x.1).run x.2.1
  classBasis : Common.Search.AllQuick classBasisTask fun n _ => n
  spanning : Common.Search.AllQuick spanningTask fun n _ => n

end Pair

open Pair in
/-- The methods take polynomial time. The routines of [LS19] are called through its Theorem 1.5 only, which `P`
executes in polynomial time. -/
structure Five.Quick [∀ r ν, (smithTask r ν).Method] [∀ d, (Roots.task d).Method] [NumberFields.Presents] [Sines]
    [Exchange.Numbering] [∀ n, (elementsTask n).Method] [∀ n, (elementsUpToTask n).Method]
    [∀ n, (classBasisTask n).Method] [∀ n, (spanningTask n).Method] [Bab16.Methods] [LS.Routines]
    (P : Crypto.Prog Empty Empty) (C : ℕ) : Prop where
  smith : QuickSmith
  roots : Roots.Quick
  presents : NumberFields.Presents.Quick
  sines : Sines.Quick
  numbering : Exchange.Numbering.Quick
  twostep : TwostepQuick
  strings : Bab16.Methods.Quick
  orders : Iso.StandardRankOne P C

end QL
