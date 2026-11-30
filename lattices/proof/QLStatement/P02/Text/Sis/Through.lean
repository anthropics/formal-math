/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.MM11
public import QLStatement.P02.Text.Sis.SSTX09
public import QLStatement.P02.Text.Trial

/-! TRUSTED; no machine here. Paper 2, Section 18.3, and paper 3, Remark 12.3: reductions through SIS. -/

public section

namespace QL.P02

open Common

/-- The integer `β² = ⌈m / (4 α²)⌉`. -/
@[expose] def throughSq (m : ℕ) (α2 : ℚ) : ℕ := ⌈m / (4 * α2)⌉₊

/-- One half of `ε³/16`. -/
@[expose] def throughProb (ε : ℚ) : ℚ := ε ^ 3 / 32

variable {n m q : ℕ} {γ : Type}

/-- Theorem A (a), then a shortest one of the vectors; `ε` is the success probability for search LWE. -/
@[expose] noncomputable def svpThrough [Reals] [Draw.Reals] (n m q : ℕ) [NeZero q] (α2 ε : ℚ) (B : RatMatrix n n) :
    Alg (SisAsk n m q) (Option (QVec n)) :=
  (thmA₁ n m q (throughSq m α2) (throughProb ε) B).bind fun o => .step [18, 3, 1] (o.bind fun v => shortest (.ofFn v))

variable [Means] [Prep.Series] [Turns] [Alphabet]

/-- The queries of `t` for SIS are answered by the algorithm of [SSTX09, Theorem 4.1]; the given circuit solves search
LWE and reads `⌊N b + c⌋`. -/
@[expose] def viaSolver (N : ℕ) (c α2 : ℚ) (t : Alg (SisAsk n m q) γ) : Printed γ :=
  .via (fun _ => sisBd m (throughSq m α2)) t (SSTX09.solve N c α2)

/-- The solver is the unitary implementation of the algorithm of [MM11, Proposition 4.10 (ii)] for the advantage `δ`,
whose queries are answered by `test`; it is written down once. -/
@[expose]
def viaTest [MM11.SFT] [MM11.Kernels q] (δ α2 : ℚ) (test : Samples (ZMod q) (ZMod q) m n → Printed (Option Bool))
    (t : Alg (SisAsk n m q) γ) : Printed γ :=
  (viaSolver q (1 / 2) α2 t).afterWriting [18, 3, 2]
    (implementation (fun x => .via (fun _ => 2) (MM11.invert δ x) test) ⊤)

end QL.P02
