/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Three.Find
public import PaperDetails.P01.Queries

/-! TRUSTED; no machine here. Corollary 9.11 of paper 1: Verify on an entry of the record. The algorithms of the
corollary are in `PaperDetails/P01/Queries`. -/

public section

namespace QL

/-- Verify, on an entry of the record. -/
@[expose] noncomputable def verifying {S : Interface} [DegreeFacts] [Part3.Apps] [WeylFacts]
    (e : Recorded FiltQuery.Cert) : Alg S Bool :=
  e.1.verify e.2.1 e.2.2

end QL
