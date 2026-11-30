/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enum
public import QLStatement.Base.RealModel

/-! TRUSTED; no machine here. Texts that write programs over real numbers and hand them to the oracle of the model. -/

public section

namespace QL.Common

open Matrix

variable {I J : Type} [Enumeration I] [Enumeration J]

/-- The layer that applies `o j` to `(M x + v) j`. -/
@[expose] def layer (M : Matrix J I ℚ) (v : J → ℚ) (o : J → ROp) : List RCell :=
  (Enumeration.list : List J).map fun j => ((Enumeration.list : List I).map (M j), v j, o j)

/-- Run `P` on the registers `0` and read the integer parts of the registers over `J`. -/
@[expose] noncomputable def askReal (J : Type) [Enumeration J] (P : RProg) : Alg (Ask (RProg × ℕ) RAns) (J → ℤ) :=
  (query (P, Enumeration.card J)).bind fun o => .pure fun j => o.elim 0 fun y => y ((Enumeration.equiv J).symm j)

/-- Uniform elements of `{0, …, q - 1}`, as `⌊q u⌋`. -/
@[expose] def unifProg (I : Type) [Enumeration I] [DecidableEq I] (q : ℕ) : RProg :=
  [layer (0 : Matrix I Empty ℚ) 0 fun _ => .unif] ++ [layer (diagonal fun _ : I => (q : ℚ)) 0 fun _ => .keep]

/-- Independent uniform residues. -/
@[expose] noncomputable def drawMod (I : Type) [Enumeration I] (q : ℕ) : Alg (Ask (RProg × ℕ) RAns) (I → ZMod q) := by
  classical exact (askReal I (unifProg I q)).bind fun y => .pure fun i => y i

end QL.Common
