/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLMeta.Omega
public import QLMeta.Share
public import QL.Tactic.Empty
public import QL.Tactic.Kernel.Reflect.Tactic

/-! # Small proof terms

Every file from `Comb` on sees three replacements of standard elaborators. They change how large a proof term is,
which decides the time and the memory of an independent checker, and not what is proved. Each falls back on the standard
behavior. The extra work of the first and the third does not count toward the heartbeats of the proof.

* `omega` runs as usual; the proof of its auxiliary lemma is replaced by an evaluation (`QLMeta/Omega`).
* `ring1`, hence `ring` and `linarith`, first tries an evaluation (`Kernel/Reflect`).
* The outermost `by` of a proof names the repeated subterms of its term (`QLMeta/Share`); `extract` undoes this.

These files also see the simproc of `Empty`, which spares `simp` a search. -/
