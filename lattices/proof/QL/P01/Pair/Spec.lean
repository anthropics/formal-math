/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Poly.Tactic.Enc.Derive
public import QL.Text.Alg.Ask.Task
public import QL.LinAlg.Form.Integer
public import QL.Data.Basic.Enc
public import QL.Run.Short.Basic
public import QLStatement.P01.Data.Groups
public import QLStatement.P01.Text.Five.Pairs
public import QL.LinAlg.Canonical.Relations
public import QLStatement.P01.Data.Gram

/-! # The algorithms of Theorems 31.1, 31.2, 31.4 and Proposition 38.2(b) as tasks

Lattices are subgroups of `Fin r → ℚ`; those that are given by the Gram matrix of a basis are `ℤ^r`. The printed
bounds for steps and space are functions of the query, of `β` and of the constant. -/

public section

namespace QL

theorem SmallEps.lt_one {ε : ℚ} (h : SmallEps ε) : 0 ≤ ε ∧ ε < 1 := ⟨h.1.le, h.2.trans_lt (by norm_num)⟩

theorem SmallEps.half {ε : ℚ} (h : SmallEps ε) : SmallEps (ε / 2) := ⟨half_pos h.1, (half_le_self h.1.le).trans h.2⟩

theorem SmallEps.ofReal_half {ε : ℚ} (h : SmallEps ε) :
    ENNReal.ofReal (ε / 2 : ℚ) + .ofReal (ε / 2 : ℚ) = .ofReal ε := by
  have half_nonneg : (0 : ℝ) ≤ (ε / 2 : ℚ) := Rat.cast_nonneg.2 h.half.1.le
  rw [← ENNReal.ofReal_add half_nonneg half_nonneg, ← Rat.cast_add, add_halves]

end QL

namespace QL.Pair

open Matrix

attribute [fields] encFormQuery encPairQuery encFrameQuery encGroupQuery encGramQuery

/-! ## Proposition 38.2(b) -/

/-- The hypotheses of Proposition 38.2 (b). -/
structure FormQuery.Valid (q : FormQuery) : Prop where
  pos : 1 ≤ q.m
  form : q.G.PosDef
  eps : SmallEps q.ε

/-- Short dual vectors. Steps and space: `T₁(m, β)`. -/
@[expose] def dualTask : Task dualSig where
  Valid := FormQuery.Valid
  Ok q o := ∀ X ∈ o, IsShortDual q.G X ((12 * q.m) ^ 2)
  Good _ o := o ≠ none
  eps q := q.ε

/-! ## Theorem 31.2 -/

/-- The hypotheses on a pair and `ε`. -/
structure PairQuery.Valid (q : PairQuery) : Prop where
  pair : IsPair q.S q.N q.L
  eps : SmallEps q.ε

/-- The hypotheses on the full-rank sets and the bases. -/
structure FrameQuery.Valid (q : FrameQuery) : Prop extends q.toPairQuery.Valid where
  frame : IsFrame q.S q.L q.v (gsNormSq q.S q.v)
  frame' : IsFrame q.S (sharp q.S q.N) q.v' (gsNormSq q.S q.v')
  basis : IsBasis q.b q.L ℚ
  basis' : IsBasis q.b' q.N ℚ

/-- `R` -/
@[expose] noncomputable def FrameQuery.R (q : FrameQuery) : ℝ := √q.RSq

/-- The first algorithm of Theorem 31.2. Steps: `framesSteps`; space: `β^C`. -/
@[expose] def framesTask : Task framesSig where
  Valid := FrameQuery.Valid
  Ok q := SummandsOk q.S q.L q.N
  Good q := SummandsAll q.S q.L q.N
  eps q := q.ε

/-- The bound in Theorem 31.2(a). -/
@[expose] noncomputable def framesSteps (C r k : ℕ) (R : ℝ) (β : ℕ) : ℝ :=
  min ((r : ℝ) ^ 2 + 1) (C * (k * r + √(k * r) * Real.logb 2 (4 * r * R))) ^ (Real.logb 2 R + C) * β ^ C

/-- The second algorithm of Theorem 31.2. Steps: `T_k(r, β)`; space: `T₁(r, β)`. -/
@[expose] def summandsTask : Task summandsSig where
  Valid := PairQuery.Valid
  Ok q := SummandsOk q.S q.L q.N
  Good q := SummandsAll q.S q.L q.N
  eps q := q.ε

/-! ## Theorem 31.4 -/

/-- The hypotheses of Theorem 31.4. -/
structure GroupQuery.Valid (q : GroupQuery) : Prop extends toFrames : q.toFrameQuery.Valid where
  endStr : (endStr q.Ω).Valid
  nil : ∃ f, IsNil (rr q.L q.N (Pair.endStr q.Ω)) q.q f

/-- The algorithm of Theorem 31.4. Steps: `groupsSteps`, for every `f` with `𝔮^f ⊆ 2𝔯`; space: `β^C`. -/
@[expose] def groupsTask : Task groupsSig where
  Valid := GroupQuery.Valid
  Ok q l := AllIn l (OrthQ q.S q.L (endStr q.Ω) q.q)
  Good q l := Generates l (OrthQ q.S q.L (endStr q.Ω) q.q)
  eps q := q.ε

/-- The bound in Theorem 31.4. -/
@[expose] noncomputable def groupsSteps (C r D f : ℕ) (R : ℝ) (β : ℕ) : ℝ :=
  ((if f = 1 then D + 1 else D + ⌈C * Real.logb 2 (4 * r * R) ^ 2⌉₊ : ℕ) : ℝ) ^ (Real.logb 2 (R * f) + C) * β ^ C

/-! ## Theorem 31.1 -/

/-- The hypotheses of Theorem 31.1. -/
structure GramQuery.Valid (q : GramQuery) : Prop where
  pos : 1 ≤ q.m
  posDef : q.G.PosDef
  eps : SmallEps q.ε

/-- The algorithm of Theorem 31.1. Steps: `T_m(m, β)`; space: `T₁(m, β)`. -/
@[expose] def blocksTask : Task blocksSig where
  Valid := GramQuery.Valid
  Ok q := Blocks.Ok q.G
  Good q U := U.Good q.G ∧ U.Signed q.G
  eps q := q.ε

/-- An entry of the Gram matrix of the columns of `U`. -/
theorem conj_ratM_apply {m : ℕ} {G : Matrix (Fin m) (Fin m) ℚ} (U : Matrix (Fin m) (Fin m) ℤ) (i j) :
    ((ratM U)ᵀ * G * ratM U) i j = G.bilin (ratV (U.col i)) (ratV (U.col j)) :=
  conj_apply (ratM U)ᵀ G i j

end QL.Pair

namespace QL.Task

/-- A call on a valid query. -/
@[poly] theorem feas_ask {Γ : Ctx} {S : Interface} [InterfaceCode S] {T : Task S} {c : ℕ} {q : Γ.ι → S.Query}
    (hq : PolyT Γ fun i => InterfaceCode.q (q i)) (v : ∀ i, T.Valid (q i)) :
    Feas Γ (fun _ => T.small c) fun i => Alg.ask (q i) :=
  .ask hq (.of_le ((PBd.two_pow c.unpair.1).succ_mul (hq.size.succ_pow c.unpair.2)) fun i _ h =>
    Nat.le_sub_one_of_lt ((h (v i)).2.trans_eq (by
      rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by simp))])))

end QL.Task
