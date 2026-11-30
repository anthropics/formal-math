/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Bits
public import QLStatement.Base.Tasks.Basic
public import QLStatement.Base.Math.Approx

/-! TRUSTED. The time of the methods for cited tasks. Where the whole algorithm takes more than polynomial time, its
bound does not imply that the values chosen for a task can be computed in polynomial time, as the paper states; these
clauses say so. They speak of the values, not of the way in which a program obtains them. -/

public section

namespace QL

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- `f i` is computed from `x i` in time polynomial in the length of `x i` and in the number `n i`. -/
@[expose] def FPIn (n : ι → ℕ) (x : ∀ i, α i) (f : ∀ i, β i) : Prop := FP (fun i => (unary (n i), x i)) f

/-- The method for `A` takes time polynomial in the length of the instance `x` and in `n x`. -/
@[expose] def Common.Search.Quick {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (A : Common.Search I O) [A.Method]
    (n : I → ℕ) : Prop :=
  FPIn (fun x : {x // A.IsInstance x} => n x) (·.1) fun x => A.run x.1

/-- The same for a family of tasks: one program serves all `A i`. -/
@[expose] def Common.Search.AllQuick {O : ∀ i, α i → Type} [∀ i x, Enc (O i x)] (A : ∀ i, Common.Search (α i) (O i))
    [∀ i, (A i).Method] (n : ∀ i, α i → ℕ) : Prop :=
  FPIn (fun x : Σ i, {x // (A i).IsInstance x} => n x.1 x.2) (·.2.1) fun x => (A x.1).run x.2.1

/-- The number `y i`, which `x i` gives, is approximated to `k` places in time polynomial in the length of `x i`, in
`n i` and in `k`. -/
@[expose] def QuickApp (y : ι → ℝ) [∀ i, HasApp (y i)] (x : ∀ i, α i) (n : ι → ℕ := 0) : Prop :=
  FPIn (fun p : ι × ℕ => n p.1) (fun p => (unary p.2, x p.1)) fun p => app (y p.1) p.2

/-- Smith normal forms; a matrix without rows does not show the number of its columns. -/
@[expose] def QuickSmith [∀ r ν, (smithTask r ν).Method] : Prop :=
  FPIn (fun x : Σ r ν, Matrix (Fin r) (Fin ν) ℤ => x.2.1) (·.2.2) fun x => (smithTask ..).run x.2.2

end QL
