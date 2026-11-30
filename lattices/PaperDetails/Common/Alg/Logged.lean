/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Basic

/-! The transcript of an execution of a text. -/

@[expose] public section

namespace QL.Alg

variable {S : Interface}

/-- The procedure `t`, which also returns its calls (random choices and queries), each with its answer, the last one
first, before the earlier ones `l`. -/
def logged : {α : Type} → Alg S α → History S → Alg S (α × History S)
  | _, pure a, l => pure (a, l)
  | _, note v, l => (note v).bind fun _ => pure ((), l)
  | _, ask q, l => (ask q).bind fun a => pure (a, ⟨q, a⟩ :: l)
  | _, bind t k, l => (t.logged l).bind fun p => (k p.1).logged p.2
  | _, loop b s, l => loop (fun p => ((b p.1).logged p.2).bind fun r => pure (r.1.map (·, r.2) (·, r.2))) (s, l)

end QL.Alg
