/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Alg.Loops
public import PaperDetails.Common.RealMatrix
public import PaperDetails.P04.States

/-! Paper 4: Algorithms 5.5, 6.2, 7.11 and 7.14, step by step, over a subfield `𝕜` of `ℝ`. Estimates, choices and
Gaussian matrices are calls; `Estimates` and `Choices` say how they are answered. -/

@[expose] public section

namespace QL.P04

open Matrix Real
open scoped MatrixOrder

/-! ## The calls -/

/-- Compute a reduced basis, for a Gram matrix; the rows of the answer are the coordinates. -/
@[reducible]
def redSig (𝕜 : Type) : Interface := ⟨Σ f, Matrix (Fin f) (Fin f) 𝕜, fun x => Matrix (Fin x.1) (Fin x.1) ℤ⟩

/-- Choose an approximate square root. -/
@[reducible]
def rootSig (𝕜 : Type) : Interface := ⟨Σ f, Matrix (Fin f) (Fin f) 𝕜, fun x => Matrix (Fin x.1) (Fin x.1) 𝕜⟩

/-- Choose the vector `z` of Algorithm 5.5, step 4, for `Θ̂` and `τ`. -/
@[reducible] def flatSig (𝕜 : Type) : Interface := ⟨Σ f, Matrix (Fin f) (Fin f) ℚ × ℚ, fun x => Fin x.1 → 𝕜⟩

/-- Find `Z` or `Σ` for `Q`, in Algorithm 7.11, step 2. -/
@[reducible] def dichSig (𝕜 : Type) (n : ℕ) : Interface :=
  ⟨Σ f, Op n f ℚ, fun x => Matrix (Fin x.1) (Fin x.1) 𝕜 ⊕ Op n x.1 𝕜⟩

/-- NO (`none`) or RESTART(`P`), for `Q` and `Z`, in Algorithm 7.11, step 2. -/
@[reducible] def dualSig (𝕜 : Type) (n : ℕ) : Interface :=
  ⟨Σ f, Op n f ℚ × Matrix (Fin f) (Fin f) 𝕜, fun _ => Option (Matrix (Fin n) (Fin n) 𝕜)⟩

/-- Choose the factor `c` of `x = c v` in Algorithm 7.11, step 3. -/
@[reducible] def scaleSig (𝕜 : Type) (n : ℕ) : Interface := ⟨Σ f, Matrix (Fin n) (Fin f) 𝕜, fun _ => 𝕜⟩

/-- Choose one of several candidates, by a number. -/
@[reducible] def placeSig : Interface := ⟨Unit, fun _ => ℕ⟩

/-- The objects that the algorithms compute or choose; Appendices A.1 to A.3 say how a machine does it. -/
abbrev pickSig (𝕜 : Type) (n : ℕ) : Interface :=
  redSig 𝕜 ⊞ (rootSig 𝕜 ⊞ (flatSig 𝕜 ⊞ (dichSig 𝕜 n ⊞ (dualSig 𝕜 n ⊞ (scaleSig 𝕜 n ⊞ placeSig)))))

/-- Estimates and choices. -/
abbrev stepSig (𝕜 : Type) (n : ℕ) : Interface := estSig 𝕜 n ⊞ pickSig 𝕜 n

section
variable {𝕜 : Type} {n f : ℕ}

@[inherit_doc redSig] def pickReduced (G : Matrix (Fin f) (Fin f) 𝕜) :
    Alg (pickSig 𝕜 n) (Matrix (Fin f) (Fin f) ℤ) := .ask (S := pickSig 𝕜 n) (.inl ⟨f, G⟩)

@[inherit_doc rootSig] def pickRoot (N : Matrix (Fin f) (Fin f) 𝕜) :
    Alg (pickSig 𝕜 n) (Matrix (Fin f) (Fin f) 𝕜) := .ask (S := pickSig 𝕜 n) (.inr (.inl ⟨f, N⟩))

@[inherit_doc flatSig] def pickFlat (Θ : Matrix (Fin f) (Fin f) ℚ) (τ : ℚ) : Alg (pickSig 𝕜 n) (Fin f → 𝕜) :=
  .ask (S := pickSig 𝕜 n) (.inr (.inr (.inl ⟨f, Θ, τ⟩)))

@[inherit_doc dichSig] def pickDich (Q : Op n f ℚ) : Alg (pickSig 𝕜 n) (Matrix (Fin f) (Fin f) 𝕜 ⊕ Op n f 𝕜) :=
  .ask (S := pickSig 𝕜 n) (.inr (.inr (.inr (.inl ⟨f, Q⟩))))

@[inherit_doc dualSig] def pickDual (Q : Op n f ℚ) (Z : Matrix (Fin f) (Fin f) 𝕜) :
    Alg (pickSig 𝕜 n) (Option (Matrix (Fin n) (Fin n) 𝕜)) :=
  .ask (S := pickSig 𝕜 n) (.inr (.inr (.inr (.inr (.inl ⟨f, Q, Z⟩)))))

@[inherit_doc scaleSig] def pickScale (v : Matrix (Fin n) (Fin f) 𝕜) : Alg (pickSig 𝕜 n) 𝕜 :=
  .ask (S := pickSig 𝕜 n) (.inr (.inr (.inr (.inr (.inr (.inl ⟨f, v⟩))))))

@[inherit_doc placeSig] def pickPlace : Alg (pickSig 𝕜 n) ℕ :=
  .ask (S := pickSig 𝕜 n) (.inr (.inr (.inr (.inr (.inr (.inr ()))))))

/-- The printed line `line` chooses a member of `l` that passes the test `p`, if there is one. Every number is a choice:
it is read modulo the number of these members. -/
def such {α : Type} [Enc α] (line : List ℕ) (p : α → Bool) (l : List α) : Alg (pickSig 𝕜 n) (Option α) := do
  let passed ← .step (line ++ [1]) (l.filter p)
  let i ← pickPlace
  .step (line ++ [2]) passed[i % passed.length]?

end

/-! ## Algorithm 5.5 -/

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 ℝ] {P : Par}

section
namespace State

variable (s : State 𝕜 P.n)

/-- The printed line `line` chooses an approximate square root of `N`. -/
noncomputable def chooseAt [Enc 𝕜] (line : List ℕ) : Alg (pickSig 𝕜 P.n) (State 𝕜 P.n) := do
  let S ← pickRoot s.N
  .step line { s with S := S }

/-- An approximate square root of `N` is chosen after each operation (Definition 5.4). -/
noncomputable abbrev choose [Enc 𝕜] : Alg (pickSig 𝕜 P.n) (State 𝕜 P.n) := s.chooseAt [5, 4]

/-- `Λ_l` is given by a basis that is reduced with respect to `N`. -/
noncomputable def reduce [Enc 𝕜] : Alg (pickSig 𝕜 P.n) (State 𝕜 P.n) := do
  let T ← pickReduced s.N
  .step [5, 5, 1, 1] (s.rebase T)

/-- Estimate `B(Δ)`. -/
def estB (Δ : Matrix (Fin s.f) (Fin s.f) 𝕜) : Alg (estSig 𝕜 P.n) ℚ :=
  estimate finSumFinEquiv.symm s.fam s.out (s.raised Δ)

/-- Estimate `a^U(x)`. -/
noncomputable def estU (x : Matrix (Fin P.n) (Fin s.f) 𝕜) : Alg (estSig 𝕜 P.n) ℚ :=
  estimate finSumFinEquiv.symm s.fam s.out (s.ext₀ x).toBlocks₂₂

/-- Estimate `a^G(x)`. -/
noncomputable def estG (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (x : Matrix (Fin P.n) (Fin s.f) 𝕜) : Alg (estSig 𝕜 P.n) ℚ :=
  estimate (finSumFinEquiv.symm.trans ((Equiv.refl _).sumCongr finSumFinEquiv.symm)) s.famExt s.out (s.ext B x)

end State

/-- The least index `j₀ ≥ 0` with `β_i ≥ F` for all `i > j₀`, where `β_i² = βsq i` (the indices of Lean start at 0). -/
noncomputable def Par.cut (P : Par) {f : ℕ} (βsq : Fin f → 𝕜) : ℕ :=
  sInf {j | ∀ i : Fin f, j ≤ i → P.F ≤ √(algebraMap 𝕜 ℝ (βsq i))}

/-- The vectors `u_i` (`i = j`) and `u_i + u_j`. -/
def unitSum {ι R : Type} [DecidableEq ι] [Semiring R] (p : ι × ι) : ι → R :=
  if p.1 = p.2 then Pi.single p.1 1 else Pi.single p.1 1 + Pi.single p.2 1

/-- The matrix `Θ̂`, from the numbers `ψ̂(z)`. -/
def thetaHat {f : ℕ} (ψ : Fin f × Fin f → ℚ) : Matrix (Fin f) (Fin f) ℚ := .of fun i j =>
  if i = j then ψ (i, i) else (ψ (min i j, max i j) - ψ (i, i) - ψ (j, j)) / 2

variable (θ : ℚ)

/-- Step 3 of Algorithm 5.5. -/
noncomputable def measure (s : State 𝕜 P.n) : Alg (estSig 𝕜 P.n) (Matrix (Fin s.f) (Fin s.f) ℚ) := do
  let b₀ ← s.estB 0
  let b ← Alg.tab fun p : Fin s.f × Fin s.f =>
    if p.1 ≤ p.2 then s.estB (((P.δ θ : ℚ) : 𝕜) • vecMulVec (unitSum p) (unitSum p)) else pure 0
  .step [5, 5, 3] (thetaHat fun p => (b p - b₀) / P.δ θ)

variable [Enc 𝕜]

/-- Step 1 of Algorithm 5.5, if `j₀ ≠ 0`; `s` has the reduced basis. -/
noncomputable def trim (s : State 𝕜 P.n) (j₀ : ℕ) : Alg (pickSig 𝕜 P.n) (State 𝕜 P.n) :=
  if h : j₀ < s.f then (s.restrict h.le).choose else pure s

/-- The noise addition in step 4 of Algorithm 5.5. -/
noncomputable def addFlat (s : State 𝕜 P.n) (Θ : Matrix (Fin s.f) (Fin s.f) ℚ) : Alg (pickSig 𝕜 P.n) (State 𝕜 P.n) := do
  let z ← pickFlat Θ (P.τ θ)
  let c ← .step [5, 5, 4, 2] (powBelow (P.ω θ / norm₂ (algebraMap 𝕜 ℝ ∘ z) ^ 2))
  (s.noise ((c : 𝕜) • vecMulVec z z)).choose

/-- Steps 3 and 4 of Algorithm 5.5: the next state (`inl`), or the output (`inr`). -/
noncomputable def stopOrAdd (s : State 𝕜 P.n) : Alg (stepSig 𝕜 P.n) (State 𝕜 P.n ⊕ Option (State 𝕜 P.n)) := do
  let Θ ← (measure θ s).inl
  .whether [5, 5, 4, 1] (((P.τ θ : ℚ) : ℝ) • 1 ≤ re Θ ∨ re Θ ≤ -((P.τ θ : ℚ) : ℝ) • 1) (pure (.inr (some s))) do
    let t ← (addFlat θ s Θ).inr
    return .inl t

/-- A round of Algorithm 5.5, with the tests of steps 1 and 2: the next state (`inl`), or the output
(`inr`; `none` is YES). -/
noncomputable def exploreRound (s : State 𝕜 P.n) : Alg (stepSig 𝕜 P.n) (State 𝕜 P.n ⊕ Option (State 𝕜 P.n)) := do
  let s₁ ← s.reduce.inr
  let βsq ← .step [5, 5, 1, 2] (gsSq s₁.N)
  let j₀ ← .step [5, 5, 1, 3] (P.cut βsq)
  if j₀ = 0 then pure (.inr none) else do
    let s₂ ← (trim s₁ j₀).inr
    .whether [5, 5, 2] (s₁.l < P.k ∧ ∃ i : Fin s₁.f, i < j₀ ∧ √(algebraMap 𝕜 ℝ (βsq i)) < P.low s₁.l)
      (pure (.inr none)) (stopOrAdd θ s₂)

/-- The body of the loop; the number is the number of rounds that are left. -/
noncomputable def exploreBody (p : State 𝕜 P.n × ℕ) :
    Alg (stepSig 𝕜 P.n) ((State 𝕜 P.n × ℕ) ⊕ Option (State 𝕜 P.n)) := do
  let p ← .step [5, 5] p
  if p.2 = 0 then pure (.inr none) else do
    let r ← exploreRound θ p.1
    return r.map (·, p.2 - 1) id

/-- Algorithm 5.5; `none` is YES. -/
noncomputable def explore (s : State 𝕜 P.n) : Alg (stepSig 𝕜 P.n) (Option (State 𝕜 P.n)) :=
  .loop (exploreBody θ) (s, ⌊P.M ^ 9 / θ⌋₊)

end

/-! ## Algorithm 6.2 -/

section
/-- The set `𝒫`: zero and the matrices `± i/(2J) u`, `u = u_l` or `u = u_l + u_l'`. -/
def points (𝕜 : Type) [Field 𝕜] (n f J : ℕ) : List (Matrix (Fin n) (Fin f) 𝕜) :=
  0 :: (upperPairs (n * f)).flatMap fun p => (List.range J).flatMap fun i : ℕ => [1, -1].map fun c : ℚ =>
    ((c * (i + 1) / (2 * J) : ℚ) : 𝕜) • Matrix.ofPairs fun a => unitSum p (finProdFinEquiv a)

/-- The basis `B` of `Λ` has Gram-Schmidt norms at least `2^(-n/4) γ`. -/
def Par.Long (P : Par) (B : Matrix (Fin P.n) (Fin P.n) ℝ) : Prop :=
  ∀ i, 2 ^ (-(P.n : ℝ) / 4) * P.γ ≤ √(gsSq (B * Bᵀ) i)

/-- The printed line `line` computes a reduced basis of the lattice with the basis `B` (rows). -/
def reduced [Enc 𝕜] (line : List ℕ) (B : Matrix (Fin P.n) (Fin P.n) 𝕜) :
    Alg (pickSig 𝕜 P.n) (Matrix (Fin P.n) (Fin P.n) 𝕜) := do
  let T ← pickReduced (B * Bᵀ)
  .step line (T.map (↑) * B)

/-- The estimates of `a^G(x)` and `a^U(x)`. -/
noncomputable def estBoth (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (s : State 𝕜 P.n) (x : Matrix (Fin P.n) (Fin s.f) 𝕜) :
    Alg (estSig 𝕜 P.n) (ℚ × ℚ) := do
  let a ← s.estG B x
  let b ← s.estU x
  return (a, b)

variable [Enc 𝕜]

/-- Steps 2 to 4 of Algorithm 6.2: the state after a descent (`inl`), or the output
(`inr`; `true` is YES). -/
noncomputable def fineBody (B : Matrix (Fin P.n) (Fin P.n) 𝕜) (s : State 𝕜 P.n) :
    Alg (stepSig 𝕜 P.n) (State 𝕜 P.n ⊕ Bool) := do
  let s ← .step [6, 2] s
  match ← explore (P.θf s.l) s with
  | none => return .inr true
  | some t =>
    .whether [6, 2, 2] (t.l < P.k ∧ t.real.ndl (re B) ≤ P.γ) (pure (.inr true)) do
      let l ← (Alg.mapA (points 𝕜 P.n t.f P.J) fun x => (estBoth B t x).bind fun a => .pure (x, a)).inl
      match ← (such [6, 2, 3] (fun y => 2 * P.θf (t.l - 1) ≤ |y.2.1 - y.2.2|) l).inr with
      | none => return .inr false
      | some y => if t.l = 1 then return .inr true else do
        let u ← (t.descend B y.1).choose.inr
        return .inl u

/-- Algorithm 6.2, with step 1; the rows of `L` are the given basis; `true` is YES. -/
noncomputable def fine (L : Matrix (Fin P.n) (Fin P.n) 𝕜) (d : 𝕜) : Alg (stepSig 𝕜 P.n) Bool := do
  let B ← (reduced [6, 2, 1, 1] (d⁻¹ • L)).inr
  .whether [6, 2, 1, 2] (¬P.Long (re B)) (pure true) do
    let s ← ((State.top P).chooseAt [6, 2, 1, 3]).inr
    .loop (fineBody B) s

end

/-! ## Algorithms 7.11 and 7.14 -/

/-- The operators `Q` and `Σ` of step 3 of Algorithm 7.11. -/
structure Cand (𝕜 : Type) (n : ℕ) : Type where
  f : ℕ
  Q : Op n f ℚ
  S : Op n f 𝕜

/-- Draw a matrix `v` as in Lemma 7.4. -/
@[reducible] def drawSig (𝕜 : Type) (n : ℕ) : Interface := ⟨Cand 𝕜 n, fun x => Matrix (Fin n) (Fin x.f) 𝕜⟩

/-- Step 3 of Algorithm 7.11 as a whole: a matrix `v`, or YES. -/
@[reducible] def candSig (𝕜 : Type) (n : ℕ) : Interface :=
  ⟨Cand 𝕜 n, fun x => Option (Matrix (Fin n) (Fin x.f) 𝕜)⟩

open Classical in
variable (P) in
/-- Step 3 of Algorithm 7.11: draw at most `60 log₂(1/ε)` matrices, until (7.4) holds. -/
noncomputable def candidate {S : Interface} (x : Cand 𝕜 P.n) (draw : Alg S (Matrix (Fin P.n) (Fin x.f) 𝕜)) :
    Alg S (Option (Matrix (Fin P.n) (Fin x.f) 𝕜)) :=
  .tries (60 * P.lg) do
    let v ← draw
    let good ← .step [7, 11, 3, 1] (decide (GoodV P.h (re x.Q) (re x.S) (re v)))
    return if good then some v else none

/-- The oracles of Algorithms 7.11 and 7.14, with step 3 as one call. -/
abbrev rungSig (𝕜 : Type) (n : ℕ) : Interface := stepSig 𝕜 n ⊞ candSig 𝕜 n

/-- YES (`inl true`), NO (`inl false`), RESTART(`P`), or DESCEND with a state. -/
abbrev RungOut (𝕜 : Type) (n : ℕ) : Type := Bool ⊕ Matrix (Fin n) (Fin n) 𝕜 ⊕ State 𝕜 n

variable (B : Matrix (Fin P.n) (Fin P.n) 𝕜)

/-- `j_* = M³/η`; and `δ' = 1/j_*`. -/
noncomputable def Par.js (P : Par) (l : ℕ) : ℕ := ⌊P.M ^ 3 / P.η l⌋₊

/-- `δ' = η M⁻³` -/
noncomputable def Par.δ' (P : Par) (l : ℕ) : ℚ := P.η l / P.M ^ 3

/-- Step 6 (i): the matrix `g_j`. -/
noncomputable def gradient (s : State 𝕜 P.n) (x : Matrix (Fin P.n) (Fin s.f) 𝕜) (j : ℕ) :
    Alg (estSig 𝕜 P.n) (Matrix (Fin P.n) (Fin s.f) ℚ) := do
  let g ← Alg.tab fun p : Fin P.n × Fin s.f => do
    let a ← s.estG B (((j / P.js s.l : ℚ) : 𝕜) • x + single p.1 p.2 ((P.δ' s.l : ℚ) : 𝕜))
    let b ← s.estG B (((j / P.js s.l : ℚ) : 𝕜) • x - single p.1 p.2 ((P.δ' s.l : ℚ) : 𝕜))
    return (a - b) / (2 * P.δ' s.l)
  .step [7, 11, 6, 1] (Matrix.ofPairs g)

/-- The end of step 4, at `x'`. -/
noncomputable def exitAt [Enc 𝕜] (s : State 𝕜 P.n) (x : Matrix (Fin P.n) (Fin s.f) 𝕜) :
    Alg (pickSig 𝕜 P.n) (RungOut 𝕜 P.n) :=
  if s.l = 1 then pure (.inl true) else do
    let t ← (s.descend B x).choose
    return .inr (.inr t)

/-- Remark 7.10: the noise addition by `κ xᵀ x`. -/
noncomputable def moveAt [Enc 𝕜] (s : State 𝕜 P.n) (x : Matrix (Fin P.n) (Fin s.f) 𝕜) :
    Alg (pickSig 𝕜 P.n) (State 𝕜 P.n) :=
  (s.noise (((P.κ : ℚ) : 𝕜) • (xᵀ * x))).choose

open Classical in
/-- Step 6, for the operator `Q` and the number `u` of earlier updates; `none` is YES. The update that
would be the `M³`-th one is not written down, as nothing reads it. -/
noncomputable def update (s : State 𝕜 P.n) (x : Matrix (Fin P.n) (Fin s.f) 𝕜) (p : Op P.n s.f ℚ × ℕ) :
    Alg (stepSig 𝕜 P.n) (Option (Op P.n s.f ℚ × ℕ)) := do
  let l ← (Alg.collect (P.js s.l + 1) (gradient B s x)).inl
  match ← (such [7, 11, 6, 2] (fun g => ((P.η s.l : ℚ) : ℝ) / 2 ≤ |frobIp (re g) (re x)|) l).inr with
  | none => return none
  | some g =>
    if p.2 + 1 = P.M ^ 3 then return none
    else .step [7, 11, 6, 3] (some (p.1 + (4 * s.f * P.s ^ 2 / P.η s.l ^ 2 : ℚ) • vecMulVec (vec g) (vec g), p.2 + 1))

variable [Enc 𝕜]

/-- Steps 4, 5 and 6 at `x`: back to step 2 (`inl`), back to step 1 (`inr (inl _)`), or the
output. -/
noncomputable def probe (s : State 𝕜 P.n) (x : Matrix (Fin P.n) (Fin s.f) 𝕜) (p : Op P.n s.f ℚ × ℕ) :
    Alg (stepSig 𝕜 P.n) ((Op P.n s.f ℚ × ℕ) ⊕ State 𝕜 P.n ⊕ RungOut 𝕜 P.n) := do
  let a ← (estBoth B s 0).inl
  let b ← (estBoth B s x).inl
  match ← (such [7, 11, 4] (fun y => P.η s.l ≤ |y.2.1 - y.2.2|) [(0, a), (x, b)]).inr with
  | some y => (.inr ∘ .inr) <$> (exitAt B s y.1).inr
  | none =>
    .whether [7, 11, 5] (|b.1 - a.1| < P.η s.l) ((.inr ∘ .inl) <$> (moveAt s x).inr) do
      match ← update B s x p with
      | none => return .inr (.inr (.inl true))
      | some p' => return .inl p'

/-- Steps 2 to 6. -/
noncomputable def innerBody (s : State 𝕜 P.n) (p : Op P.n s.f ℚ × ℕ) :
    Alg (rungSig 𝕜 P.n) ((Op P.n s.f ℚ × ℕ) ⊕ State 𝕜 P.n ⊕ RungOut 𝕜 P.n) := do
  let p ← .step [7, 11, 2] p
  match ← (pickDich p.1).inr.inl with
  | .inl Z =>
    match ← (pickDual p.1 Z).inr.inl with
    | none => return .inr (.inr (.inl false))
    | some P' => return .inr (.inr (.inr (.inl P')))
  | .inr S =>
    match ← (Alg.ask (S := candSig 𝕜 P.n) ⟨s.f, p.1, S⟩).inr with
    | none => return .inr (.inr (.inl true))
    | some v =>
      let c ← (pickScale v).inr.inl
      let x ← .step [7, 11, 3, 2] (c • v)
      (probe B s x p).inl

/-- From step 1 to the next noise addition in step 5; the number is the number of earlier ones. -/
noncomputable def rungBody (p : State 𝕜 P.n × ℕ) : Alg (rungSig 𝕜 P.n) ((State 𝕜 P.n × ℕ) ⊕ RungOut 𝕜 P.n) := do
  let p ← .step [7, 11] p
  match ← (explore (P.θc p.1.l) p.1).inl with
  | none => return .inr (.inl true)
  | some t =>
    .whether [7, 11, 1] (t.l < P.k ∧ t.real.ndl (re B) ≤ P.γ) (pure (.inr (.inl true))) do
      match ← Alg.loop (innerBody B t) (0, 0) with
      | .inl t' => if p.2 + 1 = P.W / 32 then return .inr (.inl true) else return .inl (t', p.2 + 1)
      | .inr o => return .inr o

/-- Algorithm 7.11. -/
noncomputable def rung (s : State 𝕜 P.n) : Alg (rungSig 𝕜 P.n) (RungOut 𝕜 P.n) := .loop (rungBody B) (s, 0)

/-- Step 2 of Algorithm 7.14: the next state, or the output, or the new basis. -/
noncomputable def levelBody (s : State 𝕜 P.n) :
    Alg (rungSig 𝕜 P.n) (State 𝕜 P.n ⊕ Bool ⊕ Matrix (Fin P.n) (Fin P.n) 𝕜) := do
  let s ← .step [7, 14, 2] s
  match ← rung B s with
  | .inl b => return .inr (.inl b)
  | .inr (.inl P') => return .inr (.inr (B * P'ᵀ))
  | .inr (.inr t) => return .inl t

/-- An iteration of Algorithm 7.14, with step 1. -/
noncomputable def iteration : Alg (rungSig 𝕜 P.n) (Bool ⊕ Matrix (Fin P.n) (Fin P.n) 𝕜) := do
  let B' ← (reduced [7, 14, 1, 1] B).inr.inl
  .whether [7, 14, 1] (¬P.Long (re B')) (pure (.inl true)) do
    let s ← ((State.top P).chooseAt [7, 14, 1, 2]).inr.inl
    .loop (levelBody B') s

/-- The number is the number of iterations that are left. -/
noncomputable def coarseBody (p : Matrix (Fin P.n) (Fin P.n) 𝕜 × ℕ) :
    Alg (rungSig 𝕜 P.n) ((Matrix (Fin P.n) (Fin P.n) 𝕜 × ℕ) ⊕ Bool) := do
  let p ← .step [7, 14] p
  if p.2 = 0 then pure (.inr true) else do
    match ← iteration p.1 with
    | .inl b => return .inr b
    | .inr B' => return .inl (B', p.2 - 1)

/-- Algorithm 7.14; the rows of `L` are the given basis; `true` is YES. As in `rung`, step 3 of
Algorithm 7.11 is one call; `coarse` answers it by `candidate`. -/
noncomputable def coarseText (L : Matrix (Fin P.n) (Fin P.n) 𝕜) (d : 𝕜) : Alg (rungSig 𝕜 P.n) Bool :=
  .loop coarseBody (d⁻¹ • L, 24 * P.h ^ 2 + 1)

omit [Enc 𝕜] in
variable (P) in
/-- Step 3 of Algorithm 7.11 is carried out; the other calls stay. -/
noncomputable def drawing : ∀ q, Alg (stepSig 𝕜 P.n ⊞ drawSig 𝕜 P.n) ((rungSig 𝕜 P.n).Answer q)
  | .inl q => (Alg.ask q).inl
  | .inr x => (candidate P x (.ask (S := drawSig 𝕜 P.n) x)).inr

/-- Algorithm 7.14 with step 3 of Algorithm 7.11 carried out; the draws of the matrices `v` are calls. -/
noncomputable def coarse (L : Matrix (Fin P.n) (Fin P.n) 𝕜) (d : 𝕜) : Alg (stepSig 𝕜 P.n ⊞ drawSig 𝕜 P.n) Bool :=
  (coarseText L d).subst (drawing P)

end QL.P04
