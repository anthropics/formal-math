/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Loop

/-! # The structural rules by which `poly` follows a term -/

open QL

attribute [poly] Poly.mk Poly.fst Poly.snd Poly.inl Poly.inr Poly.none Poly.some Poly.nil Poly.cons Poly.subtypeMk
  Poly.val Poly.decide Poly.eq_true Poly.not Poly.and Poly.or Poly.true Poly.false Poly.foldl Poly.val_cons Poly.val_hd
  Poly.val_tl Poly.enc PBd.add PBd.mul PBd.pow PBd.max PBd.sub PBd.sz Poly.leafCount

attribute [poly low] PolyU.bd

attribute [poly_fwd] Poly.given
