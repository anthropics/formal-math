/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.World.Value

/-! # Oracles whose answers may read a classical label, as handlers -/

namespace Crypto

open ITree Crypto.Comp

variable {Ω Ξ χ : Type}

namespace Comp

/-- Answers as functions of a classical label (a transcript, for the machine). -/
public structure Labeled (Θ : QSig Ω Ξ) (χ : Type) : Type where
  cl : (o : Ω) → χ → BitVec (Θ.inW o) → BitVec (Θ.outW o)
  co : (o : Ξ) → χ → BitVec (Θ.a o) → BitVec (Θ.b o)

/-- The transcript after one more exchange. -/
public abbrev _root_.Crypto.Transcript.next {ar : Arity Ω Ξ} (o : Ω) (t : Transcript ar) (x : BitVec (ar.inLen o))
    (y : BitVec (ar.outLen o)) : Transcript ar :=
  ⟨o, x, y⟩ :: t

/-- The oracles of the machine, labeled by transcripts; the coherent one may read the transcript. -/
@[expose] public def Labeled.of {ar : Arity Ω Ξ} (O : Oracle ar) (R : Transcript ar → QOracle ar) :
    Labeled ar.qsig (Transcript ar) :=
  ⟨O, fun o t => R t o⟩

variable {Θ : QSig Ω Ξ} (next : (o : Ω) → χ → BitVec (Θ.inW o) → BitVec (Θ.outW o) → χ)

/-- As a handler whose state is the label. -/
@[expose] public def Labeled.handler (E : Labeled Θ χ) : Handler Θ world χ where
  call o q x := .done (E.cl o x q, next o x q (E.cl o x q))
  qcall o x := (query (E.co o x)).map fun _ => x

end Comp

/-- The oracles of the machine as a handler that logs the transcript. -/
public abbrev Oracle.handler {ar : Arity Ω Ξ} (O : Oracle ar) (R : QOracle ar) :
    Handler ar.qsig world (Transcript ar) :=
  (Labeled.of O fun _ => R).handler Transcript.next

end Crypto
