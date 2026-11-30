/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Walk.Derive
public import QL.Text.Party.Pi
public import QL.Text.Party.Laws

/-! # The rules of `walk` for parties -/

public section

namespace QL.Cryptography.Process

attribute [text_type] Process
attribute [text_simp] List.length_finRange List.length_reverse List.length_range List.length_map mul_one one_mul
  add_zero zero_add mul_zero zero_mul max_self Nat.zero_max Nat.max_zero Fintype.card_fin
  Fintype.card_prod Fintype.card_sum List.length_product

/-! ## No draw -/

attribute [text_rule] certain_ret certain_put Certain.bind
  Certain.mapM

/-! ## Prices -/

attribute [text_rule] costs_mapM Costs.bind
attribute [text_mono] Costs.le

attribute [text_form] party_bind party_iter party_mapM

end QL.Cryptography.Process
