/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Products
import QL.LinAlg.Positive.Tensor
import QL.LinAlg.Tensor.By

/-! # Tensor products and exterior powers of lattices are lattices (P01 Definition 10.3 (c)) -/

public section

namespace QL

instance : ProductFacts :=
  ⟨fg_tensorBy, fun h _ => fg_wedgeSpan h, fg_tensorSpanOfFamily, posDef_compound, posDef_tensorMatrixOfFamily⟩

end QL
