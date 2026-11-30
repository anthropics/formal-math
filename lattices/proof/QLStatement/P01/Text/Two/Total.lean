/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Guest.Clerk
public import QLStatement.Base.Tie.Text.Expected
public import QLStatement.P01.Classical
public import QLStatement.P01.Side.Held
public import QLStatement.P01.Text.Two.Given

/-! TRUSTED. Corollary 9.9 of paper 1 by the first paragraph of its proof: the steps of Find, `𝒜₀` and `𝒜₁` are
counted, and the execution is stopped after twice a bound for their expected total number. -/

public section

namespace QL

open Alg Crypto

namespace Sampler

/-- Executions of `𝒜₀` and `𝒜₁`, random bits, and the stored outputs of `𝒜₀`. -/
abbrev Storing : Interface := Programs ⊞ memSig GramKey GramAux

instance : Common.Coins Storing := ⟨fun n => ask (S := Storing) (.inl (.inr n))⟩

variable (e₀ : ℕ × ℕ) (e R : ℕ)

/-- The stored output of `𝒜₀`; if there is none, `𝒜₀` is executed, for the steps that are `left`, and its output is
stored. With it, the steps of `𝒜₀`: the accesses to the store are not counted. An output of `R` words or more for each
number is not read («failure»). -/
@[expose] def recall (k : GramKey) (left : ℕ) : Alg Storing (Option (GramAux k × ℕ)) :=
  (ask (S := Storing) (.inr (.inl k))).bind fun o : Option (GramAux k) => o.elim
    (if auxWords e₀ R k < R then (ask (S := Storing) (.inl (.inl (.inl { prepRun e₀ R k with T := left })))).andThen
      fun r : MatrixInMemory _ k.1 k.1 × ℕ => (ask (S := Storing) (.inr (.inr ⟨k, r.1.mat⟩))).bind fun _ =>
        .pure (some (r.1.mat, r.2)) else .pure none)
    fun X => .pure (some (X, 0))

/-- The sampling oracle of (Sampler), with the steps of `𝒜₀` and `𝒜₁`; these are stopped when they exceed the steps
that are `left`. -/
@[expose] def storedWithin (I : SamplingInstance) (left : ℕ) : Alg Storing (Option ((Fin I.D → ℤ) × ℕ)) :=
  (recall e₀ R I.key left).andThen fun X => (Alg.step [9, 5, 1] X.1).bind fun _ =>
    (ask (S := Storing) (.inl (.inl (.inr { drawRun e₀ e R I X.1 with T := left - X.2 })))).andThen
      fun y : MatrixInMemory _ 1 I.D × ℕ => (Alg.step [9, 5, 2] (y.1.mat 0)).bind fun z => .pure (some (z, X.2 + y.2))

/-- The program `F`, given `x`, its calls being answered by the oracle of (Sampler): the execution is stopped
(«failure») when `F`, `𝒜₀` and `𝒜₁` exceed `N` steps in total. `R` bits of the output are read; the steps that are left
come with them. -/
@[expose] noncomputable def total {α : Type} [Enc α] (F : Prog (Adjoin (Adjoin Empty)) Empty) (x : α) (N : ℕ) :
    Alg Programs (Option (BitVec R × ℕ)) :=
  ((Common.Letter.served (O := sampSig.Answer) (storedWithin e₀ e R) R F x N).hosted memHost []).bind
    fun o => .pure (o.bind Prod.fst)

variable (A₀ A₁ : Prog Empty Empty)

/-- The laws of the executions of `A₀` and `A₁`, and fair bits. -/
@[expose] def programLaws : Laws Programs :=
  .add (.add (S := clockSig) (S' := clockSig) (fun q => {μ | q.IsLaw A₀ μ}) fun q => {μ | q.IsLaw A₁ μ}) .fair

/-- The calls are executions of `A₀` and `A₁`, and runs of the circuit for random bits. -/
@[expose] def Executing [Means] [Elimination] (book : Book) (F : ModuleLattices.Seen Programs) : Prop :=
  letI := Supplier.given e₀ e A₀ A₁
  ∃ (m : Programs.Query → ℕ) (read : ∀ q, BitVec (m q) → Programs.Answer q), ∀ q l a, F q l (some a) →
    (orProgram (.onInputs Supplier.circuits read fun _ => book.1 1) .framed).call q l (some a)

end Sampler

namespace ModuleLattices

open Sampler

variable [Part3.Facts] [Part3.Apps] [Means] [Elimination]

open Classical in
/-- Corollary 9.9, by the first paragraph of its proof, for the programs `F` (Find), `V` (Verify), `A₀` and `A₁`. The
number `T` has the form `2^(C log² m_*) β^C` and bounds the expected total number of steps, an execution that exceeds
`N` steps counting `N + 1`, for every `N`; `P` executes the algorithm that is stopped after `2 T` steps, and holds
qubits only inside a single execution. Outputs are read up to a length: `T` bits for `F`, fewer than `T` words for each
number for `A₀`; by the bound for every `N`, an execution is given up for another reason than the stop with probability
zero. -/
@[expose] def StopsOnSteps (F : Prog (Adjoin (Adjoin Empty)) Empty) (V : Prog Empty Empty) (C₀ : ℕ)
    (A₀ A₁ : Prog Empty Empty) (e₀ : ℕ × ℕ) (e : ℕ) (P : Prog Empty Empty) (C : ℕ) : Prop :=
  Filtration P V C ∧ (∃ cs C', Finder F V C₀ cs C') ∧ ∃ (T : ℕ → ℕ → ℕ → ℕ) (books : Books), ∀ Λ : ModuleLattice,
    let κ := (wordsOf Λ.data).length
    let T := T Λ.n Λ.k κ
    let run := total e₀ e T F Λ.data
    T ≤ steps C Λ.n Λ.k κ ∧ (∀ q, (programLaws A₀ A₁ q).Nonempty) ∧
    (∀ N, (run N).Expects (programLaws A₀ A₁) 0 0 (·.elim (N + 1) fun r => (N - r.2 : ℕ)) T) ∧
    let stopped := (run (2 * T)).andThen fun r =>
      .pure (if h : ∃ y : Λ.Output, Says r.1 y then some h.choose else none)
    ∀ κ' ≥ 1, let book := books [κ'] (enc (Λ.n, Λ.k))
      Performs P κ' Λ.data stopped (Executing e₀ e A₀ A₁ book) ∧ ∀ input, Gives κ' input Λ.data →
        letI := Supplier.given e₀ e A₀ A₁
        HeldInRuns P κ' input stopped Supplier.circuits book

/-- «Assume (Sampler)»: the same for any programs as in Theorem A and in (Sampler). -/
@[expose] def FirstStop (x : Prog (Adjoin (Adjoin Empty)) Empty → ℕ → (ℕ → ℕ) → Prog Empty Empty → Prog Empty Empty →
    ℕ → ℕ × ℕ → ℕ → Prog Empty Empty × ℕ) : Prop :=
  ∀ V C₀ F C A₀ A₁ C₁ e₀ e, TheoremA V C₀ F C → IntLat.HypSampler A₀ A₁ C₁ e₀ e →
    StopsOnSteps F V C₀ A₀ A₁ e₀ e (x F C₀ C A₀ A₁ C₁ e₀ e).1 (x F C₀ C A₀ A₁ C₁ e₀ e).2

end ModuleLattices

end QL
