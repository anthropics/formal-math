/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Circuits.Sharp
public import QLStatement.P01.Text.Ideals.Runs

/-! TRUSTED. Ideals (Theorem 26.3, Propositions 30.5, 30.6), the bounds of Section 38, and Theorem 26.1 of paper 1.
Nothing is assumed.
The time of the methods that the statements take as arguments is stated in `QLStatement.P01.Side.Methods`. -/

public section

namespace QL

open Crypto

/-- Given `x` in `β` bits, the program `W`, which is classical and has no coin, writes within `N β` steps the number `a`
and the unitary circuit `U` on `a + k ≤ N β` qubits, which has size at most `N β`. -/
@[expose] def WritesCircuit (W : Prog Empty Empty) {α : Type} [Enc α] (x : α) (N : ℕ → ℝ) {𝒢 : GateSet} {a m : ℕ}
    (words : ℕ) (U : List (Placed (a + wordBits * words * m) 𝒢.Gate)) : Prop := ∀ κ input, Gives κ input x →
  ∃ T : ℕ, T ≤ N (64 * κ) ∧ HaltsWith .empty W [κ] T input ∧ Prints W [κ] input T (a, words, U) ∧
    U.length ≤ N (64 * κ) ∧ (a + wordBits * words * m : ℕ) ≤ N (64 * κ)

end QL

namespace QL.NumberFields

open Crypto NumberField Module Program

/-! ## Ideals

Theorem 26.3, Propositions 30.5 and 30.6, with ONE program per algorithm for all number fields that are Galois over a
totally real subfield. `𝒦` is the class of fields for which the claim is made; `S n k β` and `Q n k β` bound the
expected number of steps and the qubits on inputs of `β` bits. -/

variable {K : Type} [Field K] [NumberField K]

/-- The probability of `A` under the discrete Gaussian `D_(I,s,u)`. -/
@[expose] noncomputable def gaussProb (I : FractionalIdealOf K) (sSq : ℝ) (u : K) (A : Set K) : ℝ :=
  gaussianShare (fun z : {z // z ∈ I} => canonicalNorm (z.1 - u) ^ 2 / sSq) {z | z.1 ∈ A}

variable (𝒦 : Fields) (P : Prog Empty Empty) (C : ℝ) (S Q : ℕ → ℕ → ℕ → ℝ)

/-- Theorem 26.3 (a). The output holds the coordinates of the `θ_c`, and `a`. -/
@[expose] def FormsOnIdeals : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], 𝒦 K → ∀ (n k : ℕ) (o : Basis (Fin n) ℤ (𝓞 K)) c
    (x : Tables n k) (B : Matrix (Fin n) (Fin n) ℚ) (𝔪 : FractionalIdealOf K), x.Gives o c →
    IsIdealBasis 𝔪 (fun i => element o (B i)) →
    VegasGiven P (x, B) (S n k) (Q n k) fun r : (Fin k → Fin n → ℚ) × ℚ =>
      IsScaledForm C 𝔪 (fun a => element o (r.1 (c.symm a))) r.2

/-- Theorem 26.3 (b). The output holds the coordinates of the `y_i` in the given basis of `I`. -/
@[expose] def ShortInIdeals : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], 𝒦 K → let n := finrank ℚ K
    ∀ (k : ℕ) (o : Basis (Fin n) ℤ (𝓞 K)) c (x : Tables n k) (B : Matrix (Fin n) (Fin n) ℚ) (I : FractionalIdealOf K),
    x.Gives o c → IsIdealBasis I (fun i => element o (B i)) →
    VegasGiven P (x, B) (S n k) (Q n k) fun r : Matrix (Fin n) (Fin n) ℤ =>
      IsShortSet C I fun i => ∑ j, r i j • element o (B j)

/-- Proposition 30.5. The rows of `A` are a `ℚ`-basis of the subfield `E`, those of `B` a `ℤ`-basis of `I`; both consist
of elements of `K`, given by their coordinates. -/
@[expose] def ShortInSubfields : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], 𝒦 K → ∀ (E : IntermediateField ℚ K) (n k : ℕ)
    (o : Basis (Fin n) ℤ (𝓞 K)) c (x : Tables n k) (A B : Matrix (Fin (finrank ℚ E)) (Fin n) ℚ)
      (I : FractionalIdealOf E), x.Gives o c → Submodule.span ℚ (Set.range fun i => element o (A i)) = E.toSubmodule →
    IsIdealBasisIn I (fun i => element o (B i)) →
    VegasGiven P (x, A, B) (S n k) (Q n k) fun r : Matrix (Fin (finrank ℚ E)) (Fin (finrank ℚ E)) ℤ =>
      ∃ y : Fin (finrank ℚ E) → E, (∀ i, (y i : K) = ∑ j, r i j • element o (B j)) ∧ IsShortSetIn K C I y

/-- Proposition 30.6. `P₀` returns auxiliary data `χ`, of at most `(l + 2)^e` bits on an input of `l` bits. `P₁` reads
`K`, `I`, `ε`, `σ = s²`, `u` and `χ`, and returns the coordinates of a sample in the given basis of `I`; `Q` bounds its
steps as well, and `χ` is not counted in `β`. Every execution starts on fresh qubits, so the bound holds conditionally
on `χ` and on all previous executions. -/
@[expose] def SamplesInIdeals (P₀ P₁ : Prog Empty Empty) (e : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [GaloisOverReal K], 𝒦 K → ∀ (n k : ℕ) (o : Basis (Fin n) ℤ (𝓞 K)) c
    (x : Tables n k) (B : Matrix (Fin n) (Fin n) ℚ) (ε : ℚ) (I : FractionalIdealOf K), x.Gives o c →
    IsIdealBasis I (fun i => element o (B i)) → SmallEps ε →
    VegasGiven P₀ (x, B, ε) (S n k) (Q n k) fun χ : AuxCoords n k =>
      leafCount χ ≤ (leafCount (x, B, ε) + 2) ^ e ∧
      ∀ (σ : ℚ) (u : Fin n → ℚ), WideEnough C I ε σ → let y := (x, B, ε, σ, u, χ)
        ReturnsAfter P₁ (x, B, ε, σ, u) y (Q n k) (Q n k)
          (Samples y e (fun r : Fin n → ℤ => ∑ j, r j • element o (B j)) (gaussProb I σ (element o u)) (2 * ε))

/-- The four statements, of five programs. -/
structure OnIdeals (e : ℕ) (forms vectors subfields aux sample : Prog Empty Empty) : Prop where
  pos : 0 < C
  forms : FormsOnIdeals 𝒦 forms C S Q
  vectors : ShortInIdeals 𝒦 vectors C S Q
  subfields : ShortInSubfields 𝒦 subfields C S Q
  samples : SamplesInIdeals 𝒦 C S Q aux sample e

/-- `k^(lg n) T(n, β)` -/
@[expose] noncomputable def printedSteps (CT n k β : ℕ) : ℝ := k ^ Real.logb 2 n * IntLat.TT CT n β

/-- `T(n, β)` -/
@[expose] noncomputable def printedQubits (CT n _k β : ℕ) : ℝ := IntLat.TT CT n β

end QL.NumberFields

/-! ## The circuit of Proposition 28.4 -/

namespace QL.IntLat

open Crypto

variable [Means] (P : Prog Empty Empty) {m : ℕ} {E : Type} [Enc E]

/-- The circuit of Proposition 28.4 on the input `x`, with the unitary form of the circuit `R β`. Its parameters are the
rank, the bit length `β` of the data, `e` and `ε`. -/
@[expose] def wideCircuits (ok : Ball.WideInput m → Prop) (e : E) (ϱ ε : ℚ)
    (R : ∀ β, Ball.WideInput m → (Ball.wideSize m β ε).OnCosets) (x : Ball.WideInput m) :
    Set (InputTrial (Fin m → ℤ)) :=
  let β := leafCount (x, e, ε)
  let step (y : Ball.WideInputs ok β (e, ε)) := (y.1.draw ϱ ε β).step
  {F | ∃ h : ok x, F ∈ Regev.samplers (UnaryNumber.mk m, UnaryNumber.mk β, e, ε) (Ball.wideSize m β ε)
    (fun y => (step y).gram)
    (fun y => (step y).c) (·.1) (R β ·.1) ⟨x, h, le_rfl⟩}

variable {𝒢 : GateSet} (F : SamplerFamily 𝒢 E Ball.wideSize)

omit [Means] in
/-- The circuit of `F` for `m`, `β`, `e`, `ε`, between the NOT gates that write these parameters and the input `y`. -/
@[expose] noncomputable def wideGates (β : ℕ) (e : E) (ε : ℚ) (y : Ball.WideInput m) :=
  (F m β (e, ε)).gates (bitsOf ((UnaryNumber.mk m, UnaryNumber.mk β, e, ε), y))

/-- For every bound `β` that has an input, the circuit of `F` carries out Construction B.1 with the circuit `R β` on all
inputs, these gates prepare the superposition of Theorem 26.1 (b), and `P` lists the circuit of `F`. -/
@[expose] def SuperposesWide (C : ℕ) (ok : Ball.WideInput m → Prop) (e : E) (ϱ ε : ℚ)
    (R : ∀ β, Ball.WideInput m → (Ball.wideSize m β ε).OnCosets) : Prop :=
  ∀ β (y : Ball.WideInputs ok β (e, ε)),
    (F m β (e, ε)).CarriesSteps (X := Ball.WideInputs ok β (e, ε))
      (fun x => bitsOf ((UnaryNumber.mk m, UnaryNumber.mk β, e, ε), x.1))
      (fun x => (x.1.draw ϱ ε β).step) (·.1) (R β ·.1) ∧
    Prepares (wideGates F β e ε y.1) (fun v => gaussProb y.1.G y.1.Sg y.1.c {v}) ε ∧
    (F m β (e, ε)).IsUniform P (UnaryNumber.mk m, UnaryNumber.mk β, e, ε) ((β + 2) ^ C)

end QL.IntLat

/-! ## The bounds of Section 38 for integral lattices (Theorem 38.3, Corollary 38.4)

Conventions as in `QLStatement.P01.PartOne` and `QLStatement.P01.PartFive`; `k - 1` is the rank of the Gram matrix
modulo `2`. -/

namespace QL.Iso

open Crypto Real IntLat Five Program
open Matrix Sieve

variable [Means] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] (P : Prog Empty Empty) (C : ℕ)

/-- Theorem 38.3 (a). The output: the full-rank set, then the basis of `Λ♯`. -/
@[expose] def DualVectors : Prop := ∃ books, ∀ m ≥ 1, ∀ G : Matrix (Fin m) (Fin m) ℤ, Matrix.PosDef G →
  VegasRuns P books (enc m) G circuits kind ((Sharp.dualBases G).subst calls.dual) (T C 1 m) fun y =>
    IsShortDual G y.1 ((12 * m) ^ 2) ∧ IsUnit y.2 ∧
      Pair.IsFrame (ratM G) (Pair.dualLat G) (Pair.dualRows G y.2) ((12 * m) ^ 2 : ℚ)

/-- The hypotheses of Theorem 38.3 on the Gram matrix, `(χ_i)`, `R₁²` and `ε`. -/
structure IsDualInput (q : UnitsQuery) : Prop where
  rank : 1 ≤ q.r
  form : Matrix.PosDef q.G
  one_le : 1 ≤ q.R
  le : q.R ≤ (12 * q.r) ^ 2
  frame : Pair.IsFrame (ratM q.G) (Pair.dualLat q.G) (Pair.dualRows q.G q.W) q.R
  eps : SmallEps q.ε

/-- `R = max(R₁², min(1/τ, 10 m))`, where `min(1/τ, 10 m) = 10 m` for `τ = 0`. -/
@[expose] def bigR (m : ℕ) (τ Rsq : ℚ) : ℚ := max Rsq (if τ = 0 then 10 * m else min (1 / τ) (10 * m))

/-- `T_(k,R) = (k m)^(lg R) T₀(m, β)`; for `R₁ = 12 m` and `τ = 0` the smaller bound `T_k(m, β)`. -/
@[expose] noncomputable def dualSteps (q : UnitsQuery) (τ : ℚ) (β : ℕ) : ℝ :=
  let k := Sharp.kForm q.G
  if q.R = (12 * q.r) ^ 2 ∧ τ = 0 then T C k q.r β else
    ((k * q.r : ℕ) : ℝ) ^ logb 2 (bigR q.r τ q.R) * T C 0 q.r β

/-- Theorem 38.3 (b), and the last sentence. The set is a list without repetitions. -/
@[expose] def ListDecodes : Prop := ∃ plans, ∀ (q : UnitsQuery) τ t, IsDualInput q → 0 ≤ τ → τ ≤ 1 / 2 →
  let near := Ball.within q.G (1 - τ) t
  let k := Sharp.kForm q.G
  CircuitGiven P plans (q.G, q.W, q.R, τ, q.ε, t)
    {F | ∃ y : SharpData q.r (leafCount ((q.G, q.W, t), UnaryNumber.mk k, q.ε, τ, q.R)) k q.R,
      (y.G, y.W, y.t) = (q.G, q.W, t) ∧ F = y.closePoints q.ε τ}
    (dualSteps C q τ) (· ^ C) (OneSided
      (fun l => leafCount l ≤ (leafCount (q.G, q.W, q.R, τ, q.ε, t) + 2) ^ C ∧ l.Nodup ∧ ∀ v ∈ l, v ∈ near)
      (∀ v, v ∈ · ↔ v ∈ near) q.ε)

/-- The hypotheses of Theorem 38.3 (c), for Gram matrices whose rank modulo `2` is at most `k - 1`. -/
structure IsSharpInput {m : ℕ} (k : ℕ) (τ Rsq ε : ℚ) (y : Ball.WideInput m) : Prop where
  rank : 1 ≤ m
  two : Sharp.kForm y.G ≤ k ∧ k ≤ m + 1
  form : Matrix.PosDef y.G
  radius : 1 ≤ Rsq ∧ Rsq ≤ (12 * m) ^ 2
  frame : Pair.IsFrame (ratM y.G) (Pair.dualLat y.G) (Pair.dualRows y.G y.X) Rsq
  eps : SmallEps ε
  slack : 0 ≤ τ ∧ τ ≤ 1 / 2
  wide : IsWideFor y.G y.Sg ε ((1 - τ : ℚ) * √(8 * π))

/-- The circuit of Theorem 38.3 (c) on the input `x`, with the gate of order `16` as in `Five.circuits`. -/
@[expose] def sharpCircuits {m : ℕ} (τ Rsq ε : ℚ) (x : Ball.WideInput m) : Set (InputTrial (Fin m → ℤ)) :=
  letI := Four.Sixteenth.compiled
  let k := Sharp.kForm x.G
  wideCircuits (IsSharpInput k τ Rsq ε) (UnaryNumber.mk k, τ, Rsq) (1 - τ) ε (Sharp.wideDecoding k τ Rsq · ε) x

/-- Theorem 38.3 (c) under (Width for radius 1-), and the last sentence: the algorithm. -/
@[expose] def WideSamples : Prop := ∃ plans, ∀ (q : UnitsQuery) τ Sg c, IsDualInput q → 0 ≤ τ → τ ≤ 1 / 2 →
  IsWideFor q.G Sg q.ε ((1 - τ : ℚ) * √(8 * π)) →
    let x := (q.G, q.W, q.R, τ, q.ε, Sg, c)
    CircuitGiven P plans x (sharpCircuits τ q.R q.ε (.of q.G q.W Sg c)) (dualSteps C q τ) (dualSteps C q τ)
      (Samples x C id (gaussProb q.G Sg c) q.ε)

/-- Theorem 38.3 (c): the unitary circuit over `𝒢`. It is uniform, with the further parameters `k`, `τ` and `R₁²`: `L`
lists it. `P` writes it for the bit length of the data. -/
@[expose] def WideSuperposes (𝒢 : GateSet) (L : Prog Empty Empty) : Prop :=
  letI := Four.Sixteenth.printed
  ∃ F, (∀ (m k : ℕ) (τ Rsq ε : ℚ), SuperposesWide L F C (IsSharpInput (m := m) k τ Rsq ε) (UnaryNumber.mk k, τ, Rsq)
    (1 - τ) ε
    (Sharp.wideDecoding k τ Rsq · ε)) ∧
  ∀ (q : UnitsQuery) τ Sg c, IsDualInput q → 0 ≤ τ → τ ≤ 1 / 2 → IsWideFor q.G Sg q.ε ((1 - τ : ℚ) * √(8 * π)) →
    let y := Ball.WideInput.of q.G q.W Sg c
    let p := (UnaryNumber.mk (Sharp.kForm q.G), τ, q.R)
    IsSharpInput p.1.n τ q.R q.ε y ∧
      WritesCircuit P (q.G, q.W, q.R, τ, q.ε, Sg, c) (dualSteps C q τ) _
        (wideGates (𝒢 := 𝒢) F (leafCount (y, p, q.ε)) p q.ε y)

/-- Theorem 38.3 (d), and the last sentence; `τ = 1` gives `R = R₁²`. -/
@[expose] def UnimodularSummands : Prop := ∃ books : Books, ∀ q : UnitsQuery, IsDualInput q →
  Solves P books (q.r, rankTwo q.G, q.R) (q.G, q.W, q.R, q.ε) (List.map Sharp.toInt <$> calls.units q)
    (fun β => min (dualSteps C q 1 β) (dualSteps C q 0 β)) (· ^ C) q.ε
    (fun l => (∀ N ∈ l, IsUnimodularSummand q.G N) ∧
      l.Pairwise fun N N' => ∀ u ∈ N, ∀ v ∈ N', (ratM q.G).bilin (ratV u) (ratV v) = 0)
    (IsFullList q.G)

/-- Corollary 38.4, under (Width for radius 1/ 2). (a): `𝒜₀` computes a full-rank set `χ` of norm at most `12 m`. (b):
given any such `χ`, `𝒜₁` samples. Every execution of a program starts on fresh qubits, so the bound holds conditionally
on `χ` and on all previous executions; `χ` is not counted in `β`. -/
@[expose] def SharpSampler (e : ℕ) (A₀ A₁ : Prog Empty Empty) : Prop :=
  (∃ books, ∀ m ≥ 1, ∀ G : Matrix (Fin m) (Fin m) ℤ, Matrix.PosDef G → VegasRuns A₀ books (enc m) G circuits kind
    ((Sharp.prepare G).subst calls.dual) (T C 1 m) (IsShortDual G · ((12 * m) ^ 2))) ∧ ShortData e ∧
  ∃ plans, ∀ m ≥ 1, ∀ (G χ : Matrix (Fin m) (Fin m) ℤ) ε Sg c, IsInput G χ ε → IsWideFor G Sg ε √(4 * π) →
    let x := (G, χ, ε, Sg, c)
    let Φ := Samples x C id (gaussProb G Sg c) ε
    CircuitGiven A₁ plans x
      (sharpCircuits 0 ((12 * m) ^ 2) ε (.of ((2 : ℤ) • G) χ ((1 / 2 : ℚ) • Sg) ((1 / 2 : ℚ) • c)))
      (T C 1 m) (T C 1 m) Φ ∧ ReturnsAfter A₁ (G, ε, Sg, c) x (T C 1 m) (T C 1 m) Φ

end QL.Iso

/-! ## Theorem 26.1 (list decoding up to absolute distance one; Gaussian sampling) -/

namespace QL.IntLat

open Crypto Real Iso Program

variable [Means] [Elimination] (P : Prog Empty Empty) (C : ℕ)

/-- Theorem 26.1 (a). The set is a list without repetitions. -/
@[expose] def CloseVectors : Prop := ∃ plans, ∀ m ≥ 1, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) ε t, IsInput G X ε →
  let near := Ball.within G 1 t
  let β' := leafCount (G, X, t) + leafCount ε
  CircuitGiven P plans (G, X, ε, t)
    (onInput m β' ε (fun x : DecoderData m β' => Ball.closeTrial x.G x.W x.t β' ε) (G, X, t)) (TT C m) (TT C m)
    (OneSided (fun l => l.Nodup ∧ ∀ v ∈ l, v ∈ near) (∀ v, v ∈ · ↔ v ∈ near) ε)

omit [Means] [Elimination] in
/-- The hypotheses of Theorem 26.1 (b). -/
structure IsNarrowInput {m : ℕ} (ε : ℚ) (y : Ball.WideInput m) : Prop where
  rank : 1 ≤ m
  form : Matrix.PosDef y.G
  short : IsShortDual y.G y.X ((12 * m) ^ 2)
  eps : SmallEps ε
  wide : IsWideFor y.G y.Sg ε √(8 * π)

/-- Theorem 26.1 (b): `P` samples. The unitary circuit over `𝒢` is uniform: `L` lists it. `W` writes it for the bit
length of the data. It is the circuit of Proposition 28.4 with that of Corollary 27.2 written in the place of `𝒞₀`. -/
@[expose] def NarrowSamples (𝒢 : GateSet) (W L : Prog Empty Empty) : Prop :=
  ∃ F, (∀ (m : ℕ) (ε : ℚ), SuperposesWide L F C (IsNarrowInput (m := m) ε) () 1 ε (Ball.narrowDecoding · ε)) ∧
  ∃ plans, ∀ m ≥ 1, ∀ (G X : Matrix (Fin m) (Fin m) ℤ) ε Sg c, IsInput G X ε → IsWideFor G Sg ε √(8 * π) →
    let y := Ball.WideInput.of G X Sg c
    IsNarrowInput ε y ∧
    CircuitGiven P plans (G, X, ε, Sg, c) (wideCircuits (IsNarrowInput ε) () 1 ε (Ball.narrowDecoding · _) y)
      (TT C m) (TT C m) (Samples (G, X, ε, Sg, c) C id (gaussProb G Sg c) ε) ∧
    WritesCircuit W (G, X, ε, Sg, c) (TT C m) _ (wideGates (𝒢 := 𝒢) F (leafCount (y, (), ε)) () ε y)

end QL.IntLat

/-! ## The printed algorithms are executed -/

namespace QL.NumberFields

open Crypto Matrix NumberField Module Sampler

variable [Presents] [∀ d, (Roots.task d).Method] (𝒦 : Fields) (C : ℝ) [Means] [Elimination]

/-- Theorem 26.3, Proposition 30.5 and Proposition 30.6, for the constant `C₂` of Lemma 29.11 and the constant `C_T` of
(1.1). -/
@[expose] def PrintedIdeals (C₂ CT : ℕ) (P₁ P₂ P₃ I₀ I₁ : Prog Empty Empty) : Prop :=
  (Setting.printed C₂).Executed 𝒦 C (printedQubits CT) P₁ P₂ P₃ I₀ I₁ ∧
    OnIdeals 𝒦 C (printedSteps CT) (printedQubits CT) CT P₁ P₂ P₃ I₀ I₁

end QL.NumberFields

namespace QL.Iso

open Crypto Real

/-- Theorem 38.5, parts (a) (`P₁`), (b) (`P₂`), (c) (`P₃`) and (d) (`I₀`, `I₁`): `|Conj|^(lg n) T₁(n, β)` steps
(`T₁(n, β)` for `I₁`) and quantum space `T₁(n, β)`, for the fields in `𝒦`; `C'` is the constant `C` of the theorem, and
`C₂` is that of Lemma 29.11. -/
@[expose] def IdealCost [Means] [Elimination] [Pair.Sines] [∀ r ν, (smithTask r ν).Method] [NumberFields.Presents]
    [∀ d, (Roots.task d).Method] (C : ℕ) (𝒦 : NumberFields.Fields) (P₁ P₂ P₃ I₀ I₁ : Prog Empty Empty) (C' : ℝ)
    (C₂ : ℕ) : Prop :=
  (NumberFields.Setting.sharp C₂).Executed 𝒦 C' (fun n _ β => T C 1 n β) P₁ P₂ P₃ I₀ I₁ ∧
    NumberFields.OnIdeals 𝒦 C' (fun n k β => (k : ℝ) ^ logb 2 n * T C 1 n β) (fun n _ β => T C 1 n β) C P₁ P₂ P₃ I₀ I₁

end QL.Iso
