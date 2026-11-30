/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Tree

/-! TRUSTED. The two subtrees of a tree (`PaperDefs/Common/Encodings`). -/

public section

namespace QL

namespace BinaryTree

/-- The left subtree. -/
@[expose] def hd : BinaryTree → BinaryTree
  | nil => nil
  | a ⫶ _ => a

/-- The right subtree. -/
@[expose] def tl : BinaryTree → BinaryTree
  | nil => nil
  | _ ⫶ b => b

end BinaryTree

end QL
