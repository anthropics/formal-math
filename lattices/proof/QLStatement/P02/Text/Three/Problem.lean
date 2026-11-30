/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Wires
public import QLStatement.Base.Tie.Text.OnTape
public import QLStatement.P02.Text.Three.Lwe

/-! TRUSTED. Paper 2, after Problem 23.2: an algorithm for the problem replaces the quantum step. -/

public section

namespace QL.P02

open Alg Common Matrix

variable {n k m q p r : ℕ} {γ : Type}

/-! ## Classical randomized circuits -/

/-- A Boolean circuit whose last `coins` input bits are uniform; the input is written at the beginning of the others. -/
structure Coined : Type where
  coins : ℕ
  C : BoolCircuit

instance : Enc Coined := ⟨fun D => enc (UnaryNumber.mk D.coins, D.C)⟩

namespace Coined

variable {X : Type} [Enc X] (D : Coined)

/-- The bits on the input wires for the input `x` and the coins `u`. -/
@[expose] def input (x : X) (u : List Bool) : List Bool :=
  .ofFn (fun i : Fin (D.C.inputs - D.coins) => (bitsOf x).getD i false) ++ u

/-- What `rd` reads on the output wires; nothing if the input is too long. -/
@[expose] def value (rd : List Bool → Option γ) (x : X) (u : List Bool) : Option γ :=
  if (bitsOf x).length + D.coins ≤ D.C.inputs then rd (D.C.eval (D.input x u)) else none

/-- The circuit as an oracle. -/
@[expose] noncomputable def orc (rd : List Bool → Option γ) : RandomFunction X fun _ => γ := fun x =>
  (fairBits D.coins).map fun u => D.value rd x (.ofFn u)

/-- A run as a test, on fresh coins; the input and the first output bit are recorded. -/
@[expose] def test (x : X) : Alg coinSig (Option Bool) := (ask (S := coinSig) D.coins).bind fun u =>
  (Alg.step [23, 2, 2] (x, D.value List.head? x (.ofFn u))).bind fun z => .pure z.2

/-- For all inputs and coins the circuit carries out `t` with these coins, and outputs what `t` returns. -/
@[expose] def Computes [Enc γ] (t : X → Alg coinSig γ) : Prop := D.C.WellFormed (fun _ => 2) ∧
  D.C.RunsAlg (fun p : X × List Bool => p.2.length = D.coins) (fun p => D.input p.1 p.2)
    (fun p => (t p.1).hosted tape p.2) ∧
  ∀ x u, u.length = D.coins → ∃ y, (t x).onTape u = some y ∧ D.value reading x u = some y

end Coined

/-- The classical polynomial-time algorithm `P` solves Problem 23.2 for `g = c √r` with probability `2/3` if the
randomized algorithm is given as a circuit. -/
@[expose] def End.SolvesShortFrom (P : PolyOracleProgram) (c : ℕ) :
    Prop := ∀ (d r) (B : RatMatrix d r) (s : ℚ) (l) (D : Coined), D.C.WellFormed (fun _ => 2) →
      End.Decodes B s l (D.orc reading) →
    P.Returns 0 (d, r, B, s, 2 ^ l, D) (End.Likely (2 / 3) (End.ShortWithin B s c))

/-! ## Algorithms for the problem as texts -/

/-- An algorithm for Problem 23.2 as a text, for `B`, `s` and `R = 2^l`; it reads answers up to the size `bd`. -/
structure ShortSolver : Type 1 where
  bd {d r : ℕ} : RatMatrix d r → ℚ → ℕ → ℕ
  text {d r : ℕ} : RatMatrix d r → ℚ → ∀ l, Alg (Ask (Coset r l) fun _ => Coefficients r) (Option (Fin r → QVec d))

/-- The text is the run of the program `R`, and with every stateless oracle its output has the law of that of `R`. -/
@[expose] def ShortSolver.Plays (g : ShortSolver) (R : PolyOracleProgram) : Prop :=
  ∀ (d r) (B : RatMatrix d r) (s : ℚ) (l) (𝒪 : RandomFunction (Coset r l) fun _ => Coefficients r) (Φ),
    R.Runs 0 (d, r, B, s, 2 ^ l) 𝒪.spec ⊤ ⊤ Φ → R.RunAs 0 (d, r, B, s, 2 ^ l) (g.text B s l) ∧
      ∃ μ, Φ μ ∧ (g.text B s l).Distributed
        (.fresh (S := Ask ..) (besideBits fun x => (𝒪 x).map (clip (g.bd B s l)))) μ

/-- An algorithm for Problem 23.2 that is given a circuit. -/
abbrev CircuitSolver : Type 1 := ∀ ⦃d r : ℕ⦄, RatMatrix d r → ℚ → ℕ → Coined → Alg coinSig (Option (Fin r → QVec d))

/-- The text is the run of the program `R`, and its output has the law of that of `R`. -/
@[expose]
def CircuitSolver.Plays (g : CircuitSolver) (R : PolyOracleProgram) : Prop :=
  ∀ (d r) (B : RatMatrix d r) (s : ℚ) (l) (D : Coined) (Φ),
  R.Returns 0 (d, r, B, s, 2 ^ l, D) Φ → R.RunAlone 0 (d, r, B, s, 2 ^ l, D) (g B s l D) ∧
    ∃ μ, Φ μ ∧ (g B s l D).Distributed (.fresh fairBits) μ

instance : Coins (finSig n k m q p r) := ⟨fun j => ask (S := finSig n k m q p r) (.inl (.inl j))⟩

/-- A procedure that is given `ω` and `c` and solves the problem for the decoder `Dec_ω` and `g = c √r`. -/
abbrev Handing : Type 1 := ∀ ⦃n⦄ (J : Job n), Omega ℚ n J.k J.m J.q → ℕ → Alg J.Sig (IterOut ℚ n)

/-- A method that writes a circuit for `ω` and the circuit of the distinguisher. -/
abbrev Writer : Type := ∀ ⦃n⦄ (J : Job n), Omega ℚ n J.k J.m J.q → Coined → Coined

variable [Rounding]

namespace Job

variable (J : Job n) (ω : Omega ℚ n J.k J.m J.q)

/-- The decoder `Dec_ω`. -/
@[expose]
noncomputable def decoder (x : Coset J.B.length (J.iter.lgR J.q)) :
    Alg (testSig J.k J.m J.q J.p) (Coefficients J.B.length) :=
  (J.setup.decode J.p (J.iter.lgR J.q) J.ϱ ω x).bind fun y => .pure y.1

/-- The decoder `Dec_ω` whose test is the circuit `C`. -/
@[expose]
noncomputable def decoderOn (C : Coined) (x : Coset J.B.length (J.iter.lgR J.q)) :
    Alg coinSig (Coefficients J.B.length) :=
  (J.decoder ω x).subst fun y => (C.test y).bind fun o => .pure (o == some true)

/-- The test of the output: independent lattice vectors of norm at most `c √r / s`. -/
@[expose] def Passes (c : ℕ) (v : Fin J.B.length → QVec n) : Prop :=
  Indep (.ofFn v) ∧ ∀ u ∈ List.ofFn v, u ∈ listSpan ℤ J.B ∧ normSq u ≤ c ^ 2 * J.B.length / J.setup.s J.ϱ ^ 2

open Classical in
/-- The algorithm for the problem is run, and its output is tested, until it passes, at most `J.iter.runs` times. -/
@[expose]
noncomputable def attempts (run : Alg J.Sig (Option (Fin J.B.length → QVec n))) (c : ℕ) : Alg J.Sig (IterOut ℚ n) :=
  tries J.iter.runs (run.bind fun o =>
    .step [23, 2, 1] (o.bind fun v => if J.Passes c v then some (.inl (.ofFn v)) else none))

end Job

/-- Oracles: `g` is run with the decoder `Dec_ω` as its oracle. -/
@[expose] noncomputable def ShortSolver.handing (g : ShortSolver) : Handing := fun _ J ω =>
  let s := J.setup.s J.ϱ; let l := J.iter.lgR J.q
  J.attempts <| (g.text (rowsOf J.B)ᵀ s l).via (fun _ => g.bd (rowsOf J.B)ᵀ s l) fun x =>
    ((J.decoder ω x).bind fun y => .pure (some y)).inr.inl

/-- Circuits: the circuit for `ω` and `C` is written once and given to `g`. -/
@[expose]
noncomputable def CircuitSolver.handing (g : CircuitSolver) (write : Writer) (C : Coined) : Handing := fun _ J ω c =>
  (Alg.step [23, 2, 3] (write J ω C)).bind fun D =>
    J.attempts (g (rowsOf J.B)ᵀ (J.setup.s J.ϱ) (J.iter.lgR J.q) D).coined c

/-- The circuit that is written computes the decoder `Dec_ω` with its runs of `C`. -/
@[expose] def Writer.Decodes (write : Writer) : Prop :=
  ∀ {n} (J : Job n) (ω C), J.Ok → (write J ω C).Computes (J.decoderOn ω C)

variable [Minimal] (run : Handing) (c : ℕ)

/-- The algorithm of Proposition 22.2, with attempts in place of the procedure of Corollary 19.7. -/
@[expose] noncomputable def Job.shortWith (J : Job n) : Alg J.Sig (IterOut ℚ n) :=
  whether [22, 2, 1] J.iter.Large (J.iter.iterateWith J.draws J.gauss (run J · c)) J.iter.small

/-- The calls are answered by this subroutine. -/
@[expose] noncomputable def Par.solving [Picks] (P : Par) (t : Alg (subSig n) γ) :
    Alg (Ask (Query P.k P.m P.q P.p) fun _ => Bool) γ :=
  t.subst fun x => ((P.call x).shortWith run c).subst viaAsk

end QL.P02
