/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Modulo
public import PaperDetails.P03.Bounds
public import PaperDetails.P03.Copies
public import QLStatement.Base.Tie.Given.Templates

/-! TRUSTED. Paper 3: the distributions of Part 1, circuits as tests, and the notions for Fact 2.2 on unitary
implementations. -/

public section

namespace QL.P03

open QL.Common Matrix MeasureTheory Crypto

export QL.Common (QuantumCircuit)

/-! ## Gaussian noise modulo a lattice on a grid; LWE with rounded errors; Regev's cryptosystem -/

section

variable {n m : ℕ}

/-- The law of `2^p ⌊B⁻¹ z⌉_p` for `z ∼ ν_τ` on `ℝ^n`: each coordinate of `B⁻¹ z` is rounded to the nearest multiple of
`2^(-p)` (ties upward) and reduced modulo `1`. -/
@[expose] noncomputable def noiseOnGrid (B : RatMatrix n n) (p : ℕ) (τ : ℝ) : PMF (Fin n → ZMod (2 ^ p)) :=
  ((Measure.pi fun _ : Fin n => realGaussian τ).map fun z i =>
    ((round (2 ^ p * ((B⁻¹.map (↑) : Matrix _ _ ℝ) *ᵥ z) i) : ℤ) : ZMod (2 ^ p))).toPMF

/-- The advantage at width `τ` of a distinguisher with `p` bits of precision. -/
@[expose] noncomputable def advantage (B : RatMatrix n n) (p : ℕ) (τ : ℝ) (acc : (Fin n → ZMod (2 ^ p)) → PMF Bool) :
    ℝ :=
  Cryptography.testAdvantage acc (noiseOnGrid B p τ) (uniformLaw _)

/-! A point `y` of `(g⁻¹ℤ/qℤ)^m` is held as `g y`. -/

/-- `A s + e'`: `s` is given, `e'` is a Gaussian vector of width `α q` with each coordinate rounded to the nearest
multiple of `1/g`. -/
@[expose] noncomputable def roundedAt (q g : ℕ) (α : ℝ) (A : Matrix (Fin m) (Fin n) ℤ) (s : Fin n → ZMod q) :
    PMF (Fin m → ZMod (g * q)) :=
  (iid (floorLaw (g * (α * q)) (1 / 2)) m).map fun e i =>
    ((g * (A *ᵥ fun j => ((s j).val : ℤ)) i + e i : ℤ) : ZMod (g * q))

/-- The same with a uniform `s`. -/
@[expose]
noncomputable def rounded (q g : ℕ) [NeZero q] (α : ℝ) (A : Matrix (Fin m) (Fin n) ℤ) : PMF (Fin m → ZMod (g * q)) :=
  (uniformLaw (Fin n → ZMod q)).bind (roundedAt q g α A)

/-- `x ∈ ℤ^m ∖ {0}`, `Aᵀ x ≡ 0 mod q` and `‖x‖ ≤ r`. -/
@[expose] def ShortKernel (q : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (r : ℝ) (x : Fin m → ℤ) : Prop :=
  x ≠ 0 ∧ (∀ j, (q : ℤ) ∣ (Aᵀ *ᵥ x) j) ∧ √(∑ i, x i ^ 2 : ℤ) ≤ r

/-- The matrix `𝐀ᵀ` with entries in `[0, q)`. -/
@[expose]
def liftT {q : ℕ} (A : Matrix (Fin n) (Fin m) (ZMod q)) : Matrix (Fin m) (Fin n) ℤ := .of fun i j => (A j i).val

/-- Pairs `(𝐀, 𝐛)`. -/
abbrev Keys (n m q g : ℕ) : Type := Matrix (Fin n) (Fin m) (ZMod q) × (Fin m → ZMod (g * q))

/-- `(𝐀, 𝐛)` with `𝐛 = 𝐀ᵀ 𝐬 + e` and uniform `𝐀`, `𝐬`. The pairs `(𝐀, u)` have the law `uniformLaw (Keys n m q g)`. -/
@[expose] noncomputable def keyLaw (n m q g : ℕ) [NeZero q] (α : ℝ) : PMF (Keys n m q g) :=
  (uniformLaw (Matrix (Fin n) (Fin m) (ZMod q))).bind fun A => (rounded q g α (liftT A)).map (A, ·)

/-- A public key and a ciphertext. -/
abbrev Views (n m q : ℕ) : Type := Keys n m q 1 × (Fin n → ZMod q) × ZMod (1 * q)

/-- The key `(𝐀, 𝐛)` and the encryption `(𝐀 𝐫, ⟨𝐛, 𝐫⟩ + μ ⌊q/2⌋)` of the bit `μ`. -/
@[expose] def viewOf {q : ℕ} (μ : Bool) (r : Fin m → Bool) (k : Keys n m q 1) : Views n m q :=
  (k, k.1 *ᵥ (fun i => (r i).toNat), (k.2 ⬝ᵥ fun i => (r i).toNat) + (μ.toNat * (q / 2) : ℕ))

/-- The same for a uniform `𝐫 ∈ {0,1}^m`. -/
@[expose] noncomputable def encrypt {q : ℕ} (μ : Bool) (k : Keys n m q 1) : PMF (Views n m q) :=
  (uniformLaw (Fin m → Bool)).map (viewOf μ · k)

end

/-! ## Circuits without quantum advice that return a bit; how their inputs are written -/

/-- `D` is a circuit with `a` input bits and one output bit. -/
structure IsTest {G : Type} [Gates G] (D : QuantumCircuit G) (a : ℕ) : Prop where
  wf : D.WellFormed
  ins : D.inputQubits = a
  out : D.outputQubits = 1

/-- Without advice, the answer of `D` to the input `x`, written as `bits x`, has the law `acc x`. -/
@[expose]
def Tests {G α : Type} [Gates G] [Gates.Matrices G] (D : QuantumCircuit G) (bits : α → List Bool)
    (acc : α → PMF Bool) : Prop :=
  ∀ x, (acc x true).toReal = D.prob (fun i => (bits x).getD i false) fun _ => true

section

variable {n m q g N : ℕ}

/-- A vector modulo `N`, each entry with `⌈lg N⌉` binary digits. -/
@[expose] def modBits (y : Fin n → ZMod N) : List Bool := List.ofFn (vecBits (Nat.clog 2 N) y)

/-- The rows of `𝐀`, then `𝐛`. -/
@[expose] def keyBits (k : Keys n m q g) : List Bool := (List.ofFn fun i => modBits (k.1 i)).flatten ++ modBits k.2

/-- The length of `keyBits`. -/
@[expose] def keyLen (n m q g : ℕ) : ℕ := n * (m * Nat.clog 2 q) + m * Nat.clog 2 (g * q)

/-- The key, then the ciphertext. -/
@[expose] def viewBits (v : Views n m q) : List Bool := keyBits v.1 ++ modBits v.2.1 ++ modBits fun _ : Fin 1 => v.2.2

/-- The length of `viewBits`. -/
@[expose] def viewLen (n m q : ℕ) : ℕ := keyLen n m q 1 + n * Nat.clog 2 q + 1 * Nat.clog 2 (1 * q)

end

/-! ## Unitary implementations

Fact 2.2 of paper 3, which is Fact 19.2 of paper 2, is stated in `P03/Lemmas/Unitary` for an arbitrary program `P`
that runs templates (its own circuits and its coherent calls) and the subroutine. Inputs have at most `64 κ` bits; `P`
takes at most `P.time κ u` steps of its own, and its requests have size at most `T` in all, so that `poly(t₀)` is
`(κ + u + T + 2)^e`. The programs `M`, `M'` and the exponents depend on `P`. The hypothesis `Calling` speaks of all
paddings of the input. -/

/-- The probability that the bits begin with a one and `y`. -/
@[expose] noncomputable def spells {n : ℕ} {γ : Type} [Enc γ] (μ : PMF (Fin n → Bool)) (y : γ) : ENNReal :=
  μ.toOuterMeasure {r | true :: bitsOf y <+: List.ofFn r}

/-- What an algorithm with calls asks for: the run of a template, or a run of the subroutine on the input `x`. -/
inductive Request (G : Type) [Gates G] : Type
  | template (T : Template G)
  | run (x : List Bool)

namespace Request

variable {G : Type} [Gates G]

/-- A template keeps its code; the code of a run is not that of a template. -/
instance [Enc G] : Enc (Request G) := ⟨fun | template T => enc T | run x => enc ([true], x)⟩

/-- A run counts as one step. -/
@[expose] def size : Request G → ℕ
  | template T => T.size
  | run _ => 1

/-- For the calls in turn, whether the inverse is applied. -/
@[expose] def directions : Request G → List Bool
  | template T => T.directions
  | run _ => [false]

/-- A template is well formed; a run is on an input in `dom`, written at the beginning of the input register. -/
@[expose] def WF (a o : ℕ) (dom : (Fin a → Bool) → Prop := ⊤) : Request G → Prop
  | template T => T.WellFormed a o
  | run x => dom (x.getD · false)

/-- The number of bits of the answer. -/
@[expose] def width (o : ℕ) : Request G → ℕ
  | template T => T.qubits
  | run _ => o

end Request

/-- The oracles that answer a request by any string of the right length. -/
@[expose] def anyOutcome (G : Type) [Gates G] (a o : ℕ) : OracleClass (Request G) fun _ => List Bool := fun S =>
  {μ | S.WF a o → ∀ y ∈ μ.support, ∃ l ∈ y, l.length = S.width o}

/-- Whatever the outcomes are, `P` halts in time, and `p` lists the directions of the calls in its requests, the first
call first; there are at most `T` calls. (The latest query comes first in `l`.) -/
@[expose]
def FixedCalls (G : Type) [Gates G] [Enc G] {α : Type} [Enc α] (P : PolyOracleProgram) (u : ℕ) (x : α) (a o T : ℕ)
    (p : List Bool) :
    Prop :=
  p.length ≤ T ∧ P.Asks u x (anyOutcome G a o) fun l => l.reverse.flatMap Request.directions = p

section
variable {G : Type} [Gates G] [Gates.Matrices G] (V : QuantumCircuit G) (dom : (Fin V.inputQubits → Bool) → Prop)
  (sub : (Fin V.inputQubits → Bool) → PMF (Fin V.outputQubits → Bool))

/-- The oracle that runs templates with copies of `V`, and the subroutine, whose output on an input `x` in `dom` has the
law `sub x`. -/
@[expose] def serving : OracleClass (Request G) fun _ => List Bool
  | .template T => V.spec G T
  | .run x => {μ | dom (x.getD · false) → μ = (sub (x.getD · false)).map fun y => some (.ofFn y)}

/-- CALLS: as `PolyOracleProgram.Coherent` without advice, but `P` may also run the subroutine, and it has to halt in
time in the runs that occur only. -/
structure Calling {α γ : Type} [Enc α] [Enc γ] [Enc G] (P : PolyOracleProgram) (u : ℕ) (x : α) (T : ℕ)
    (Φ : PMF (Option γ) → Prop) : Prop where
  formed : P.Asks u x (serving V dom sub) (∀ S ∈ ·, S.WF V.inputQubits V.outputQubits dom)
  size : P.Spends u x (serving V dom sub) Request.size T
  output : P.Outputs u x (Obeys · (serving V dom sub)) Φ

end

end QL.P03
