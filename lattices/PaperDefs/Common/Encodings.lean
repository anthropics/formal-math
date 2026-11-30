/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Batteries.Data.BitVec.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Multiset.Sort

/-! # How objects are written; problems

Trees and strings, index types, the codes of numbers, vectors and finite sets, search and promise problems. -/

@[expose] public section

/-! ## Trees

How objects are written as bit strings: an object is a binary tree, and the tree is written in prefix notation,
`0` for a leaf and `1 a b` for a node. A string begins with at most one tree. -/

namespace QL

/-- Binary trees. -/
inductive BinaryTree : Type
  | nil
  | cons (a b : BinaryTree)
deriving DecidableEq

/-- The tree with these two subtrees. -/
infixr:67 " ⫶ " => BinaryTree.cons

namespace BinaryTree

/-- A bit: `false` is a leaf, `true` is the node of two leaves. -/
def bit (b : Bool) : BinaryTree := bif b then nil ⫶ nil else nil

/-- A list: the empty list is a leaf, any other is the node of its head and its tail. -/
def list (l : List BinaryTree) : BinaryTree := l.foldr (· ⫶ ·) nil

/-- A tree in prefix notation. -/
def prefixCode : BinaryTree → List Bool
  | nil => [false]
  | a ⫶ b => true :: (a.prefixCode ++ b.prefixCode)

end BinaryTree

open QL.BinaryTree

/-- The tree that stands for an object. -/
class Enc (α : Type) where
  enc : α → BinaryTree

export Enc (enc)

variable {α β : Type} [Enc α] [Enc β]

/-! `()` is a leaf and a pair is a node; a member of a sum is the pair of a bit and the member; `some a` is `(true, a)`,
and `none` is `(false, ())`. -/

instance : Enc BinaryTree := ⟨fun t => t⟩
instance : Enc Unit := ⟨fun _ => nil⟩
instance : Enc Empty := ⟨nofun⟩
instance : Enc Bool := ⟨bit⟩
instance : Enc (α × β) := ⟨fun p => enc p.1 ⫶ enc p.2⟩
instance : Enc (α ⊕ β) := ⟨Sum.elim (fun a => nil ⫶ enc a) fun b => (nil ⫶ nil) ⫶ enc b⟩
instance : Enc (Option α) := ⟨fun o => o.elim (nil ⫶ nil) fun a => (nil ⫶ nil) ⫶ enc a⟩
instance : Enc (List α) := ⟨fun l => list (l.map enc)⟩
instance {P : α → Prop} : Enc {a // P a} := ⟨fun a => enc a.1⟩
instance {γ : α → Type} [∀ a, Enc (γ a)] : Enc (Σ a, γ a) := ⟨fun p => enc p.1 ⫶ enc p.2⟩

/-- Binary digits, the lowest first. -/
instance : Enc ℕ := ⟨fun n => enc n.bits⟩

/-- The string of an object. -/
def Enc.bitsOf (a : α) : List Bool := (enc a).prefixCode

export Enc (bitsOf)

/-- The number `n` in unary. -/
def unary (n : ℕ) : List Unit := List.replicate n ()

/-- The length of the string of an object. -/
abbrev bitSize (x : α) : ℕ := (bitsOf x).length

end QL

/-! ## The bits of a word, and the word with given bits -/

namespace QL

/-- The bits of a word, the lowest first. -/
abbrev bitList {n : ℕ} (x : BitVec n) : List Bool := List.ofFn fun i : Fin n => x.getLsbD i

/-- The word of `W` bits that begins with the bits `l`; the rest is zero. -/
def Common.word (W : ℕ) (l : List Bool) : BitVec W := .ofFnLE fun i => l.getD i false

end QL

/-! ## Index types with a fixed order of their elements -/

namespace QL

/-- A finite index type with the list of its elements, in the order in which they are written. -/
class Enumeration (ι : Type) where
  list : List ι
  nodup : list.Nodup
  complete : ∀ i, i ∈ list

namespace Enumeration

variable (ι : Type) [Enumeration ι]

attribute [simp] complete

instance (n : ℕ) : Enumeration (Fin n) := ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩
instance {κ : Type} [Enumeration κ] : Enumeration (ι × κ) := ⟨list ×ˢ list, nodup.product nodup, by simp⟩

end Enumeration

variable {α : Type*} {m : ℕ}

/-- A vector with `m` coordinates, continued by zeros. -/
def extendByZero [Zero α] (c : Fin m → α) (i : ℕ) : α := if h : i < m then c ⟨i, h⟩ else 0

end QL

/-! ### The members with a property -/

namespace QL

namespace Enumeration

variable (ι : Type) [Enumeration ι]

open Classical in
/-- The members with a property, in the order of the type. -/
noncomputable instance {p : ι → Prop} : Enumeration {i // p i} where
  list := list.filterMap fun i => if h : p i then some ⟨i, h⟩ else none
  nodup := nodup.filterMap (by grind)
  complete i := List.mem_filterMap.2 ⟨i.1, complete _, by simp [i.2]⟩

end Enumeration

end QL

/-! ## How numbers, residues, vectors and matrices are written -/

namespace QL

variable {ι κ : Type}

/-- Sign and absolute value. -/
instance : Enc ℤ := ⟨fun z => enc (decide (z < 0), z.natAbs)⟩

/-- Numerator and denominator, in lowest terms. -/
instance : Enc ℚ := ⟨fun q => enc (q.num, q.den)⟩

/-- The number itself. -/
instance {n : ℕ} : Enc (Fin n) := ⟨fun i => enc i.1⟩

/-- The modulus and the representative in `[0, q)`; for `q = 0` the integer itself. -/
instance {q : ℕ} : Enc (ZMod q) := ⟨fun x => enc (q, (x.cast : ℤ))⟩

/-- A function on an index type (a vector): the list of the pairs `(i, f i)`. -/
instance {β : ι → Type} [Enumeration ι] [Enc ι] [∀ i, Enc (β i)] : Enc (∀ i, β i) :=
  ⟨fun f => enc ((Enumeration.list : List ι).map fun i => (⟨i, f i⟩ : Σ i, β i))⟩

/-- A matrix: the function that gives its rows. -/
instance {R : Type} [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ] [Enc R] : Enc (Matrix ι κ R) :=
  inferInstanceAs (Enc (ι → κ → R))

/-- Rational vectors. -/
abbrev RatVector (d : ℕ) : Type := Fin d → ℚ

/-- Rational matrices. -/
abbrev RatMatrix (d n : ℕ) : Type := Matrix (Fin d) (Fin n) ℚ

end QL

/-! ## How finite sets are written

Trees are ordered by their strings. -/

namespace QL

/-- A string begins with at most one tree. -/
theorem BinaryTree.eq_of_prefixCode_append {a b : BinaryTree} {r s : List Bool}
    (h : a.prefixCode ++ r = b.prefixCode ++ s) :
    a = b ∧ r = s := by
  induction a generalizing b r s with
  | nil => cases b <;> simp_all [prefixCode]
  | cons a a' left right =>
    cases b with
    | nil => simp [prefixCode] at h
    | cons b b' =>
      simp only [prefixCode, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
      obtain ⟨rfl, rest⟩ := left h
      obtain ⟨rfl, same⟩ := right rest
      exact ⟨rfl, same⟩

theorem BinaryTree.injective_prefixCode : Function.Injective BinaryTree.prefixCode := fun _ _ h =>
  (BinaryTree.eq_of_prefixCode_append (congrArg (· ++ []) h)).1

/-- Trees in the lexicographic order of their bit strings. -/
instance : LinearOrder BinaryTree := .lift' BinaryTree.prefixCode BinaryTree.injective_prefixCode

/-- A multiset: the sorted list of the trees of its elements. -/
instance {α : Type} [Enc α] : Enc (Multiset α) := ⟨fun s => enc ((s.map enc).sort (· ≤ ·))⟩

/-- A finite set: the sorted list of the trees of its elements. -/
instance {α : Type} [Enc α] : Enc (Finset α) := ⟨fun s => enc s.1⟩

end QL

/-! ## Search problems and promise problems -/

namespace QL

/-- A problem: which inputs are instances (satisfy the promise), and which outputs are solutions (correct answers). -/
structure Common.Search (I : Type) (O : I → Type) : Type where
  IsInstance : I → Prop
  IsSolution : ∀ x, O x → Prop

/-- Every instance has a solution. -/
def Common.Search.Total {I : Type} {O : I → Type} (A : Common.Search I O) : Prop :=
  ∀ x, A.IsInstance x → ∃ y, A.IsSolution x y

/-- The problems `A k` for all `k` with `K k` (for instance, all ranks `1 ≤ k ≤ n`), as one problem. -/
def Common.Search.all {κ : Type} {I : κ → Type} {O : ∀ k, I k → Type} (K : κ → Prop)
    (A : ∀ k, Common.Search (I k) (O k)) :
    Common.Search (Σ k, I k) fun x => O x.1 x.2 :=
  ⟨fun x => K x.1 ∧ (A x.1).IsInstance x.2, fun x => (A x.1).IsSolution x.2⟩

/-- A promise problem: the YES instances and the NO instances. -/
structure Promise (α : Type) : Type where
  (yes no : α → Prop)

/-- `b` is a right answer for `x`; outside the promise both answers are. -/
def Promise.Answer {α : Type} (A : Promise α) (x : α) (b : Bool) : Prop := (A.yes x → b = true) ∧ (A.no x → b = false)

/-- The problem of finding a right answer. -/
def Promise.search {α : Type} (A : Promise α) : Common.Search α fun _ => Bool := ⟨fun x => A.yes x ∨ A.no x, A.Answer⟩

namespace Promise

variable {α : Type} (A : Promise α)

/-- The problem of deciding `L`. -/
def ofLanguage (L : α → Prop) : Promise α := ⟨L, fun x => ¬L x⟩

/-- Yes and no are exchanged. -/
def complement : Promise α := ⟨A.no, A.yes⟩

/-- The instances that satisfy the promise. -/
abbrev Instances : Type := {x // A.yes x ∨ A.no x}

end Promise

end QL
