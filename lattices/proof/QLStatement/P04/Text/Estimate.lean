/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enum
public import QLStatement.Base.Routines.Draw
public import QLStatement.P04.Text.Steps
public import PaperDetails.P04.Estimates
public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED; no machine here. Paper 4, Definition 3.5, Definition 5.3 and Appendices A.4 and A.5: how a machine
estimates an acceptance probability. The marks of Appendix A begin with 9; the shared samplers keep their own. -/

public section

namespace QL.P04

open Matrix
open Draw (Reals intFrom low width)

/-! ## Appendix A.4: sampling -/

/-- The sampler of `D_(ℤ,s,c)` in Appendix A.4: at most `ν³` trials; `⌊c⌋` if none of them succeeds. A trial draws an
integer `v` with `|v - c| ≤ ν s'` uniformly and accepts it with a probability that approximates `ρ_s(v - c)`. Here `s' =
sqrtUp s²`, and the approximations are to `2ν` binary places. -/
@[expose] noncomputable def sampleZ [Reals] (sq c : ℚ) (ν : ℕ) : Alg coinSig ℤ :=
  intFrom sq c (low sq c ν) (width sq c ν) (2 * ν) (ν ^ 3) ⌊c⌋

/-- Exact draws: a uniform element of `{0, …, a - 1}`; an integer from `D_(ℤ,s,c)` for `(s², c)`. -/
@[expose, reducible] def luckSig : Interface := (⟨ℕ, fun _ => ℕ⟩ : Interface) ⊞ ⟨ℚ × ℚ, fun _ => ℤ⟩

/-- The sampling procedures of Appendix A.4. -/
@[expose] noncomputable def lucky [Reals] (ν : ℕ) : ∀ q, Alg coinSig (luckSig.Answer q)
  | .inl a => Draw.unif a ν
  | .inr x => sampleZ x.1 x.2 ν

/-- A uniform element of `ℤ_q`. -/
@[expose] def drawMod (q : ℕ) : Alg luckSig (ZMod q) := (Alg.ask (S := luckSig) (.inl q)).bind fun a : ℕ => .pure a

/-- An integer from `D_(ℤ,s,c)`. -/
@[expose] def drawInt (sq c : ℚ) : Alg luckSig ℤ := .ask (S := luckSig) (.inr (sq, c))

/-- The procedure of Lemma A.3, for `A = Uᵀ diag(δ_l) U`. -/
@[expose] def klein {r : ℕ} (U : Matrix (Fin r) (Fin r) ℚ) (δ : Fin r → ℚ) : Alg luckSig (Fin r → ℤ) :=
  Klein.pass fun l c => (Alg.step [9, 4, 1] (1 / δ l, -∑ j with l < j, U l j * c j)).bind fun x => drawInt x.1 x.2

/-! ## Appendix A.5: estimation -/

namespace Fam

variable {n r : ℕ} (F : Fam n (Fin r)) (k : ℕ)

/-- The basis vectors of the blocks `i < k` in the order of Lemma 5.2. -/
@[expose] def order : List (Fin r) := ((List.finRange r).filter (F.lev · < k)).insertionSort fun a b =>
  F.lev a < F.lev b ∨ F.lev a = F.lev b ∧ F.pos b ≤ F.pos a

/-- The basis vector of block `k`. -/
@[expose] def topIdx : Option (Fin r) := (List.finRange r).find? (F.lev · = k)

/-- The basis vectors of block `i`. -/
@[expose] def atList (i : ℕ) : List (Fin r) := (List.finRange r).filter (F.lev · = i)

end Fam

/-- The removed columns of `U_i`. -/
@[expose] def Removed.at {n : ℕ} (out : Removed n) (i : ℕ) : List (Fin n → ℤ) := (out.filter (·.1 = i)).map (·.2)

/-- The stored matrix `U_i`, by rows: the basis of `Λ_i`, then the removed vectors. -/
@[expose] def Scale.U {𝕜 : Type} {n : ℕ} (x : Scale 𝕜 n) (i : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun j => ((x.F.atList i).map x.F.u ++ x.out.at i).getD j 0

variable [Reals] (P : Par) (a : ℚ) (ν : ℕ)

/-- Exact draws and the oracle. -/
abbrev Par.Lucky : Interface := luckSig ⊞ Common.askSig P.Asked fun _ => Bool

/-- Coins and the oracle. -/
abbrev Par.Coins : Interface := Common.Ask P.Asked fun _ => Bool

variable (x : Scale ℚ P.n)

/-- Change (a): the rational Gram matrix `𝖮`, for the matrix `𝖤`. -/
@[expose] def gramHat (E : Matrix (Fin x.r) (Fin x.r) ℚ) : Alg luckSig (Matrix (Fin x.r) (Fin x.r) ℚ) := do
  let v ← Alg.tab fun _ : Fin P.R × Fin x.r => drawInt (4 ^ ν) 0
  let G : Matrix (Fin P.R) (Fin x.r) ℚ ← .step [9, 5, 1] (Matrix.ofPairs fun p => v p / 2 ^ ν)
  .step [9, 5, 3] (E * Gᵀ * G * Eᵀ)

/-- `𝖮'⁻¹` -/
@[expose] noncomputable def lowInv (Ω : Matrix (Fin x.r) (Fin x.r) ℚ) :
    Matrix (Fin (x.F.order P.k).length) (Fin (x.F.order P.k).length) ℚ :=
  (Ω.submatrix (x.F.order P.k).get (x.F.order P.k).get)⁻¹

/-- The matrices `U_i⁻¹`; for a uniform block, the identity matrix. -/
@[expose] noncomputable def inverses (i : Fin P.k) : Matrix (Fin P.n) (Fin P.n) ℤ :=
  if x.F.atList i = [] then 1 else (x.U i)⁻¹

/-- What the samples of a repetition read: the matrices `U_i⁻¹`, the decomposition `𝖮'⁻¹ = Uᵀ diag(δ_l) U`, the row
`𝖮_k 𝖮'⁻¹` and the number `Sch_k(𝖮)`. -/
structure Forms : Type where
  V : Fin P.k → Matrix (Fin P.n) (Fin P.n) ℤ
  U : Matrix (Fin (x.F.order P.k).length) (Fin (x.F.order P.k).length) ℚ
  (δ row : Fin (x.F.order P.k).length → ℚ)
  sch : ℚ

variable (V : Fin P.k → Matrix (Fin P.n) (Fin P.n) ℤ) (D : Forms P x)

/-- Change (c)(ii): block `i`, for the values `y` on the bases, or a uniform block. -/
@[expose] def block (y : Fin x.r → ℤ) (i : Fin P.k) : Alg luckSig (Fin P.n → ZMod P.q) := do
  let t ← Alg.tab fun j : Fin P.n => match (x.F.atList i)[j.1]? with
    | some b => pure (y b : ZMod P.q)
    | none => drawMod P.q
  .step [9, 5, 6] ((V i).map (↑) *ᵥ t)

/-- Change (c): a sample of a list for `c`, before re-randomization. -/
@[expose] def sampleHat (c : ℕ) : Alg luckSig (Pair (Fin P.k × Fin P.n) P.q) := do
  let y' ← klein D.U D.δ >>= .step [9, 5, 5]
  let blocks ← Alg.tab (block P x D.V fun b =>
    if h : (x.F.order P.k).idxOf b < (x.F.order P.k).length then y' ⟨_, h⟩ else 0)
  let w₂ ← .step [9, 5, 7, 1] (D.sch + a * P.q ^ 2 * c / P.cs)
  let v ← drawInt (4 ^ ν * w₂) 0
  let mean : ℚ ← .step [9, 5, 7] (D.row ⬝ᵥ fun l => y' l)
  .step [9, 5, 8] (fun p => blocks p.1 p.2, (round (mean + v / 2 ^ ν) : ℤ))

/-- A uniform element of `𝒰`. -/
@[expose] def drawTri : Alg luckSig (Matrix ((Fin P.k × Fin P.n) ⊕ Unit) ((Fin P.k × Fin P.n) ⊕ Unit) (ZMod P.q)) := do
  let E ← Alg.tab fun p : ((Fin P.k × Fin P.n) ⊕ Unit) × ((Fin P.k × Fin P.n) ⊕ Unit) =>
    if blk p.1 < blk p.2 then drawMod P.q else pure (if p.1 = p.2 then 1 else 0)
  .step [3, 5, 2, 1] (Matrix.ofPairs E)

/-- The query of a call. -/
@[expose] def queryHat : Option (Fin (P.cs + 1)) → Alg luckSig P.Query
  | some c => do
    let l ← Alg.tab fun _ : Fin P.m => sampleHat P a ν x D c
    let E ← drawTri P
    .step [3, 5, 2] fun j => ((l j).1 ᵥ* E.toBlocks₁₁, (l j).2 + (l j).1 ⬝ᵥ fun b => E (.inl b) (.inr ()))
  | none => Alg.tab fun _ : Fin P.m => do
    let blocks ← Alg.tab fun _ : Fin P.k × Fin P.n => drawMod P.q
    let b ← drawMod P.q
    .step [3, 5, 3, 1] (blocks, b)

/-- Whether the oracle accepts. -/
@[expose] def accepted {I : Type} (y : I) : Alg (Common.askSig I fun _ => Bool) Bool :=
  (Alg.ask (S := Common.askSig I fun _ => Bool) y).bind fun o : Option Bool => .pure (o == some true)

open Classical in
/-- Steps 3 and 4 of Definition 3.5, for the queries `Q`. -/
@[expose] noncomputable def Par.judge (Q : P.Call → P.Query) : Alg (Common.askSig P.Asked fun _ => Bool) Bool := do
  let β ← Alg.tab fun c => accepted (P.write (Q c))
  let μ ← .step [3, 5, 3] (P.frac β)
  .step [3, 5, 4] (decide (P.Differ μ))

/-- The distinguisher, on samples that are formed from `D`. -/
@[expose] noncomputable def distinguisher : Alg P.Lucky Bool := do
  let Q ← (Alg.tab fun c : P.Call => queryHat P a ν x D c.1).inl
  (P.judge Q).inr

/-- A repetition after `𝖮` has been found nonsingular: the other tests of change (b), then the samples; `t` is the
index of the vector of block `k`. -/
@[expose] noncomputable def repeatAt (Ω : Matrix (Fin x.r) (Fin x.r) ℚ) (t : Fin x.r) : Alg P.Lucky Bool := do
  let sch ← .step [9, 5, 4, 3] (Ω⁻¹ t t)⁻¹
  let A ← .step [9, 5, 4, 1] (lowInv P x Ω)
  let ldl ← .step [9, 5, 4, 4] (ldlU A, gsSq A)
  if ← .step [9, 5, 4, 2] (decide (sch < 1 ∨ ∃ l, 2 ^ 8 / 2 ^ P.n < ldl.2 l ^ 4)) then return false
  let row ← .step [9, 5, 4, 5] ((fun l => Ω t ((x.F.order P.k).get l)) ᵥ* A)
  distinguisher P a ν x ⟨V, ldl.1, ldl.2, row, sch⟩

/-- A repetition. -/
@[expose] noncomputable def repeatHat (E : Matrix (Fin x.r) (Fin x.r) ℚ) : Alg P.Lucky Bool :=
  match x.F.topIdx P.k with
  | none => pure false
  | some t => do
    let Ω ← (gramHat P ν x E).inl
    if ← .step [9, 5, 4, 0] (decide (Ω.det = 0)) then return false else repeatAt P a ν x V Ω t

/-- The draws are made with random bits. -/
@[expose] noncomputable def withCoins : ∀ q : P.Lucky.Query, Alg P.Coins (P.Lucky.Answer q)
  | .inl q => (lucky ν q).inl
  | .inr q => Common.query q

/-- The estimate: the fraction of the accepted repetitions among `ε⁻³`. -/
@[expose] noncomputable def estimateHat : Alg P.Coins ℚ := do
  let E ← .step [9, 5, 2] (ldlRoot ν x.H)
  let V ← .step [9, 5, 9] (inverses P x)
  let l ← Alg.collect (2 ^ (3 * P.lg)) fun _ => (repeatHat P a ν x V E).subst (withCoins P ν)
  .step [5, 3, 1] (l.count true / 2 ^ (3 * P.lg))

end QL.P04
