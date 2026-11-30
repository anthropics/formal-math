/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Stored
public import QLStatement.Base.Tie.Circuit.Clocked
public import QLStatement.P01.Text.Two.Stop

/-! TRUSTED. The sampling oracle of (Sampler) in Section 9.3 of paper 1, made of two given programs, in the formats of
`IntLat.HypSampler`. -/

public section

namespace QL

open Alg Crypto

/-- The word that spells an integer matrix. -/
@[expose] def MatrixInMemory.of (κ : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℤ) : MatrixInMemory κ r c :=
  Common.word _ (MLWE.rowsBits κ (.ofFn A))

/-- The words that spell a rational matrix. -/
@[expose] def RatWord.of (κ : ℕ) {r c : ℕ} (A : Matrix (Fin r) (Fin c) ℚ) : RatWord κ r c :=
  (.of κ (A.map Rat.num), .of κ (A.map fun a => a.den))

namespace Sampler

variable (e₀ : ℕ × ℕ) (e T : ℕ)

/-- The Gram matrix in words. -/
@[expose] def gramWord (k : GramKey) : MatrixInMemory (enc k).size k.1 k.1 := .of _ k.2

/-- The output of `𝒜₀`, a string, is stored as `D²` numbers of this many words each; `MatrixInMemory.of` gives the
string back. An output that the bound `T` cuts is not stored (`given`). -/
@[expose] def auxWords (k : GramKey) : ℕ := min (IntLat.storedWords e₀ k.1 (bits (toWords (gramWord k)))) T

/-- `𝒜₀` on a Gram matrix, for `T` steps. -/
@[expose] def prepRun (k : GramKey) : RunQuery :=
  ⟨[k.1, (enc k).size], toWords (gramWord k), T, matrixBits (auxWords e₀ T k) k.1 k.1⟩

/-- The sampling instance in words. -/
@[expose] def instWords (I : SamplingInstance) : List Crypto.Word :=
  let κ := (enc I).size
  toWords (gramWord I.key) ++ (RatWord.of κ (.of fun (_ _ : Fin 1) => I.eps)).words ++ (RatWord.of κ I.S).words ++
    (RatWord.of κ (.of fun _ : Fin 1 => I.c)).words

/-- `𝒜₁` on a sampling instance and an output of `𝒜₀`, for `T` steps. -/
@[expose] def drawRun (I : SamplingInstance) (X : GramAux I.key) : RunQuery :=
  ⟨[I.D, (enc I.key).size, (enc I).size], instWords I ++ toWords (MatrixInMemory.of (auxWords e₀ T I.key) X), T,
    matrixBits (bits (instWords I) ^ e) 1 I.D⟩

/-- Executions of `𝒜₀` and of `𝒜₁`, and random bits. -/
abbrev Programs : Interface := (clockSig ⊞ clockSig) ⊞ coinSig

/-- `T` calls that do nothing. -/
@[expose] def spend : Alg coinSig (List (coinSig.Answer 0)) := collect T fun _ => ask (S := coinSig) 0

/-- The programs inside an algorithm that is stopped after at most `T` calls: they are executed for `T` steps, and if
one has not ended by then, or the output of `𝒜₀` is too long, the budget is used up. The number of steps of an execution
that has ended is not read. For `T` as in the proof of Corollary 9.9, `𝒜₁` has ended and the output of `𝒜₀` is not too
long, by (Sampler); only `𝒜₀` is ever cut. (An output that is too long makes the expected number of calls infinite:
`expected_prep_eq_top`.) In dimension `0` there is nothing to do. -/
@[expose] def given : Texts Programs where
  prep k := if k.1 = 0 then .pure 0 else retry <| (ask (S := Programs) (.inl (.inl (prepRun e₀ T k)))).bind
    fun o : Option (MatrixInMemory _ k.1 k.1 × ℕ) => (o.filter fun _ => auxWords e₀ T k < T).elim
      ((spend T).inr.bind fun _ => .pure none) fun χ => .pure (some χ.1.mat)
  draw I X := if I.D = 0 then .pure 0 else (ask (S := Programs) (.inl (.inr (drawRun e₀ e T I X)))).bind
    fun o : Option (MatrixInMemory _ 1 I.D × ℕ) => o.elim ((spend T).inr.bind fun _ => .pure 0) fun y =>
      .pure (y.1.mat 0)
  coin n := ask (S := Programs) (.inr n)

/-- The oracle that is made of the programs `A₀` and `A₁`. -/
@[expose, reducible] noncomputable def Supplier.given (A₀ A₁ : Prog Empty Empty) : Supplier where
  S := Programs
  texts := Sampler.given e₀ e
  circuits := Sum.rec (fun _ => ∅) fun n => {(Trial.coins n).closed}
  programLaws := Sum.rec (Sum.rec (fun q => {μ | q.IsLaw A₀ μ}) fun q => {μ | q.IsLaw A₁ μ}) fun _ => ∅
  programSeen := Sum.rec (Sum.rec (·.seen A₀) (·.seen A₁)) ⊥

end Sampler

end QL
