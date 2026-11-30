/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Registers.Residues
public import QLStatement.Base.Tie.Given.Inside
public import QLStatement.Base.Tie.Party.Coined
public import QLStatement.Cited.Text.LWE.Reg09
public import PaperDetails.Common.ResidueVectors
public import PaperDetails.Common.Fourier

/-! TRUSTED; no machine here. The quantum algorithms of [Reg09], Lemmas 3.12 and 3.14, as circuits. The lattice is not
scaled to `d = √n`, and widths are given by their squares. -/

public section

namespace QL.Reg09

open Common Cryptography Matrix Real Staged Ket Regev

variable {n β a o : ℕ} {A N W Ξ : Type}

/-! ## Lemma 3.12, for `r = √w < 2^(β/2)` -/

/-- `⌊√n r⌋` -/
@[expose] def reach (n : ℕ) (w : ℚ) : ℕ := ⌊n * w⌋₊.sqrt

/-- The number of qubits for the state (14), and for a coordinate of `𝐲`. -/
@[expose] def lineBits (n β : ℕ) : ℕ := β + n + 1

/-- The integer for which the content of the register stands. -/
@[expose] def lineVal (n β : ℕ) (w : ℚ) (x : Bits (lineBits n β)) : ℤ := x.val - reach n w

/-- The amplitudes in (14). -/
@[expose] noncomputable def lineAmp (n β : ℕ) (w : ℚ) (x : Bits (lineBits n β)) : ℝ :=
  if |lineVal n β w x| ≤ reach n w then exp (-π * (lineVal n β w x / (√2 * √w)) ^ 2) else 0

/-- Up to a common factor and the relative error `δ` in each term, `F t` is the sum of the first `t` squares of
amplitudes. -/
@[expose] def IsSums (n β : ℕ) (w : ℚ) (F : ℕ → ℚ) (δ : ℝ) : Prop := ∃ c > 0, ∀ x : Bits (lineBits n β),
  |(F (x.val + 1) - F x.val : ℚ) - c * lineAmp n β w x ^ 2| ≤ δ * (c * lineAmp n β w x ^ 2)

/-- The state (14) by the technique of Grover and Rudolph, from the sums `F`. -/
@[expose] noncomputable def lineCircuit [Means] (n β : ℕ) (F : ℕ → ℚ) : Staged Unit (Bits (lineBits n β) × Spare) :=
  map (fun _ => 0) ⨾ ByBits.qubitByQubit (2 * β + n + 5) _ fun d r => F ((r + 1) * 2 ^ d) - F (r * 2 ^ d)

/-- The number of bits of a coefficient of `𝐱 - 𝐲`. -/
@[expose] def coefBits (n β : ℕ) : ℕ := lineBits n β + β + n + 2

/-- The registers of `n` copies of the state (14). -/
abbrev Lines (n β : ℕ) (A : Type) : Type := Fin n → Bits (lineBits n β) × A

/-- The register of `𝐲` and the ancillas. No gate acts on them again, so the measurement of `𝐲` is left to the end. -/
abbrev Rest (n β : ℕ) (A : Type) : Type := Words n (lineBits n β) × (Fin n → A)

instance [DecidableEq A] : DecidableEq (Rest n β A) := inferInstance

/-- The point `𝐱` of `ℤⁿ` that the registers hold. -/
@[expose] def Lines.val (w : ℚ) (z : Lines n β A) : Coef n := fun i => lineVal n β w (z i).1

/-- `𝐲 = 𝐱 mod 𝒫(L)` is computed in a new register, for the reduced basis `L`. -/
@[expose] noncomputable def reduceBy (L : RatMatrix n n) (w : ℚ) (z : Lines n β A) :
    Lines n β A × Words n (lineBits n β) :=
  (z, residueOf _ (latCoef 1 (modCell L (point 1 (z.val w)))))

/-- `𝐲` is subtracted from `𝐱`; the difference is written with respect to the basis `C`. -/
@[expose] noncomputable def takeOff (C : RatMatrix n n) (w : ℚ) (p : Lines n β A × Words n (lineBits n β)) :
    Words n (coefBits n β) × Rest n β A :=
  (residueOf _ (latCoef C (point 1 (p.1.val w - p.2.val))), p.2, fun i => (p.1 i).2)

/-- Lemma 3.12 for a lattice in `ℤⁿ` with the reduced basis `L`; `ℓ` creates the state (14). The first register holds
the coefficients of a point with respect to `C`: for `C = 1` the point itself. -/
@[expose] noncomputable def gaussCircuit [Enc A] (ℓ : Staged Unit (Bits (lineBits n β) × A)) (C L : RatMatrix n n)
    (w : ℚ) :
    Staged Unit (Words n (coefBits n β) × Rest n β A) :=
  map (fun _ _ => ()) ⨾ each n (fun _ => ℓ) ⨾ tidy (writes (reduceBy L w) (·.2)) ⨾ writes (takeOff C w) (·.1) ⨾
    clean enc

/-- The same for a lattice with a rational basis `D`, which is scaled by the common denominator of its entries; points
are given by their coefficients. -/
@[expose] noncomputable def coordCircuit [Enc A] (ℓ : Staged Unit (Bits (lineBits n β) × A)) (D L : RatMatrix n n)
    (w : ℚ) :
    Staged Unit (Words n (coefBits n β) × Rest n β A) := gaussCircuit ℓ ((D.den : ℚ) • D) L (D.den ^ 2 * w)

/-- The length `β` of the data of this circuit. -/
@[expose] noncomputable def coordBits (D : RatMatrix n n) (w : ℚ) : ℕ :=
  leafCount (D.den ^ 2 * w, lllOf ((D.den : ℚ) • D), ((D.den : ℚ) • D)⁻¹)

/-! ## The steps of Lemma 3.14 -/

section
variable {m l w : ℕ} {J : Type}

/-- The first register holds the coordinates of `x`, the second those of `x mod 𝒫(L*)`; `J` is what the preparation of
the Gaussian state leaves behind, and `N` are the ancillas of the Fourier transform. -/
abbrev Regs (m l w : ℕ) (J N : Type) : Type := Short (Words m w) J (Words m l) N

/-- `x mod 𝒫(L*)` is computed in a new register. -/
@[expose] def attach [Zero N] (l : ℕ) (p : Words m w × J) : Regs m l w J N := ((p, residueOf _ p.1.val), 0)

/-- The coordinates of `y - v` with respect to the basis of `L*/R`; `t` holds those of `y`, and `c` are the coordinates
of the vector `v` of `L*` with respect to the basis of `L*`. -/
@[expose] def offset (t : Words m l) (c : Fin m → ℤ) : Fin m → ℤ := fun i => (t i).val - 2 ^ l * c i

/-- `y - v` is subtracted from the first register; `out y u` is the answer `v` of the oracle. -/
@[expose] def uncompute (out : Words m l → W → Fin m → ℤ) (r : Regs m l w J N) (u : W) : Regs m l w J N :=
  r.minus (residueOf _ (offset r.second (out r.second u)))

/-- The circuit `F` is applied to the second register. -/
@[expose] noncomputable def transform (F : Staged (Words m l × N) (Words m l × N)) :
    Staged (Regs m l w J N) (Regs m l w J N) :=
  through (fun r => (r.1.1, r.1.2, r.2)) (onSnd fun _ => F)

variable [Enc J] [Enc N]

/-- The Gaussian state is created by `start`, and `x mod 𝒫(L*)` is computed in a new register. -/
@[expose] noncomputable def attached [Zero N] (l : ℕ) (start : Staged Unit (Words m w × J)) :
    Staged Unit (Regs m l w J N) := start ⨾ writes (attach l) Short.second ⨾ clean enc

/-- The circuit of Lemma 3.14, with the first step `before` and the Fourier transform `F`; the second register is
measured. The oracle is the circuit `𝓢`; for the content `t` of the second register it is given `inp t`, qubits hold its
answer, and `rd t` reads it. -/
@[expose] noncomputable def circuitOf (before : Staged Unit (Regs m l w J N))
    (F : Staged (Words m l × N) (Words m l × N)) (𝓢 : Socket a o) (inp : Words m l → Fin a → Bool)
    (rd : Words m l → (Fin o → Bool) → Fin m → ℤ) : Caller 𝓢.W 1 (Words m l) :=
  let call := guided fun r : Regs m l w J N => 𝓢.call (inp r.second) ⨾ holdsBits (·.1)
  .born (beside (before ⨾ map (·, fun _ => false)) ⨾ call ⨾
      beside (tidy (writes (fun p => (uncompute rd p.1 p.2, p.2)) (·.1.first))) ⨾
      call.adj ⨾ beside (clean enc ⨾ beside (transform F)))
    fun p => p.1.second

end

/-! ## Lemma 3.14 -/

/-- The procedures from which the tools of all quantum steps come; `sums n β w` is used for the state (14). Its
relative error is `O(n / r)`; the bound has content for `r > 39 n`, and the steps have `r > 2^(2n + 6)`. -/
class StepMeans where
  means : Means
  sums (n β : ℕ) (w : ℚ) : ℕ → ℚ
  sums_spec (n β : ℕ) (w : ℚ) : 1 ≤ n → 19 * n ≤ ⌊w⌋₊.sqrt → w < 2 ^ β →
    IsSums n β w (sums n β w) (39 * n / ⌊w⌋₊.sqrt : ℝ)

/-- A basis of `L*/R`, for the basis `D` of `L*`. -/
abbrev fineOf (R : ℕ) (D : RatMatrix n n) : RatMatrix n n := (R : ℚ)⁻¹ • D

/-- The point of `L*/R ∩ 𝒫(L*)` with the coordinates `t`. -/
abbrev targetOf {l : ℕ} (R : ℕ) (D : RatMatrix n n) (t : Words n l) : RatVector n := D *ᵥ fun i => (t i).val / R

/-- What the classical part hands to the circuit; the parts are named below. -/
abbrev Handed (n : ℕ) : Type := (ℕ × RatMatrix n n × RatMatrix n n) × ℕ × RatMatrix n n × RatMatrix n n

namespace Handed

variable (y : Handed n)

/-- `R` -/
abbrev modulus : ℕ := y.1.1

/-- The basis of `L*`. -/
abbrev dual : RatMatrix n n := y.1.2.1

/-- The common denominator `N` of its entries. -/
abbrev scale : ℕ := y.2.1

/-- The basis of `N L*/R ⊆ ℤⁿ`, the lattice for Lemma 3.12. -/
abbrev scaled : RatMatrix n n := y.2.2.1

/-- The reduced basis of this lattice. -/
abbrev reduced : RatMatrix n n := y.2.2.2

/-- The point that the second register holds. -/
abbrev target {l : ℕ} (t : Words n l) : RatVector n := targetOf y.modulus y.dual t

end Handed

namespace Query

variable (x : Query n Ξ)

/-- The length of the basis, its inverse and the width. -/
@[expose] noncomputable def size : ℕ := leafCount (x.B, x.B⁻¹, x.w)

/-- `log R`, for the precision `k` and data of length `b`. -/
@[expose, irreducible] def logOf (n k b : ℕ) : ℕ := 3 * n + 2 * k + 14 + 3 * b

/-- `log R` -/
@[expose] noncomputable def log : ℕ := logOf n x.k x.size

/-- The integer `R`. -/
@[expose] noncomputable def modulus : ℕ := 2 ^ x.log

/-- A basis of `L*/R`. -/
@[expose] noncomputable def fineBasis : RatMatrix n n := fineOf x.modulus (dualB x.B)

/-- The length of the data for Lemma 3.12, which is applied to `L*/R` and the width `d/√(2 n) = 1/(2 √w)`. -/
@[expose, irreducible] noncomputable def bits : ℕ := coordBits x.fineBasis (1 / (4 * x.w))

/-- The precision of the phase shifts in the Fourier transform. -/
@[expose, irreducible] noncomputable def acc : ℕ := x.k + x.log.size + 6

/-- The number of bits of a coordinate in the first register. -/
noncomputable abbrev width : ℕ := coefBits n x.bits

/-- The point of `L*/R ∩ 𝒫(L*)` that the second register holds. -/
@[expose] noncomputable def target (t : Words n x.log) : RatVector n := targetOf x.modulus (dualB x.B) t

/-- The value that the last two lines of `textOf` compute: `x` is recovered from `x mod 𝒫(R L)` by Babai's algorithm. It
names the answers that a quantum step can give. -/
@[expose] noncomputable def recover (t : Words n x.log) : Coef n :=
  offset t (nearest ((x.modulus : ℚ) • x.B) (point x.B fun i => (t i).val))

/-- Lemma 3.14, when `R` and the basis `D` of `L*` have been computed: the lattice and the LLL algorithm for Lemma
3.12, the circuit, and Babai's algorithm. -/
@[expose] noncomputable def textOf (R : ℕ) (D : RatMatrix n n) :
    Alg (functionInterface (Handed n) (Words n x.log)) (Coef n) := do
  let F ← Alg.step [2009, 3, 14, 3] (fineOf R D)
  let N ← Alg.step [2009, 3, 14, 4] F.den
  let A ← Alg.step [2009, 3, 14, 5] ((N : ℚ) • F)
  let L ← basisText A
  let t ← Alg.ask (S := functionInterface (Handed n) (Words n x.log)) ((R, D, F), N, A, L)
  let c ← babaiText ((R : ℚ) • x.B) (point x.B fun i => (t i).val)
  Alg.step [2009, 3, 14, 2] (offset t c)

/-- Lemma 3.14 -/
@[expose] noncomputable def text : Alg (functionInterface (Handed n) (Words n x.log)) (Coef n) := do
  let D ← Alg.step [2009, 3, 14, 0] (dualB x.B)
  let R ← Alg.step [2009, 3, 14, 1] x.modulus
  x.textOf R D

/-- What the paper leaves open: the words for rotations, and the approximation of the sums. -/
structure Tools : Type where
  [means : Means]
  sums : ℕ → ℚ
  sums_spec : IsSums n x.bits (x.fineBasis.den ^ 2 * (1 / (4 * x.w))) sums (1 / 2 ^ (n + x.k))

variable {x} (T : x.Tools) (y : Handed n)

/-- The tools depend on the rank, the length of the data and the width only. -/
@[expose] def Tools.Chosen [S : StepMeans] : Prop :=
  T.means = S.means ∧ T.sums = S.sums n x.bits (x.fineBasis.den ^ 2 * (1 / (4 * x.w)))

/-- The registers. -/
abbrev Tools.Regs (_ : x.Tools) : Type := Reg09.Regs n x.log x.width (Rest n x.bits Spare) Spare

/-- The Gaussian state of `L*/R` is created, and `x mod 𝒫(L*)` is computed in a new register. -/
@[expose] noncomputable def Tools.before : Staged Unit T.Regs :=
  attached x.log
    (gaussCircuit (@lineCircuit T.means n x.bits T.sums) y.scaled y.reduced (y.scale ^ 2 * (1 / (4 * x.w))))

/-- The quantum Fourier transform on `ℤ_R^n`, by Hadamard gates and controlled phase shifts. The sign of the phases is
that of paper 1, Construction B.1; [Reg09] prints the other one, which gives the same amplitudes, as `ρ` is even. -/
@[expose] noncomputable def Tools.fourier : Staged (Words n x.log × Spare) (Words n x.log × Spare) :=
  @ByBits.fourierTransform T.means x.acc x.log (Fin n) _ _ _

/-- The circuit of Lemma 3.14. For the point `v` the oracle is given `inp v`, and `rd v` reads its answer. -/
@[expose]
noncomputable def Tools.circuit (𝓢 : Socket a o) (inp : RatVector n → Fin a → Bool)
    (rd : RatVector n → (Fin o → Bool) → Coef n) :
    Caller 𝓢.W 1 (Words n x.log) :=
  circuitOf (T.before y) T.fourier 𝓢 (fun t => inp (y.target t)) fun t => rd (y.target t)

end Query

end QL.Reg09

/-! ## The step inside a classical text

A classical text that calls the quantum step of [Reg09, Lemma 3.14], whose oracle is a classical text that calls the
given circuit. -/

namespace QL

open Common Cryptography

namespace Reg09

variable {n : ℕ} {Ξ I O β : Type} [Enc Ξ] [Enc I] [Enc O] [Enc β] (rd : List Bool → Option O) (ε : ℝ)

/-- The unitary circuit of the decoder `D`, for the points that occur in the step `x`. -/
@[expose]
def decoding (D : RatVector n → Text (functionInterface I (Option O)) (Coef n)) (x : Query n Ξ) :
    Construction := fun _ _ 𝓢 a o 𝓢' =>
  ∃ (r : ℕ) (R : ∀ ⦃a o⦄ (𝓢 : Socket a o), _ → Caller 𝓢.W r _), purification R 𝓢 𝓢' ∧ ∀ t,
    ((R 𝓢 fun k : Fin a => (bitsOf (x.target t)).getD k false).map fun z : Fin o → Bool =>
      (reading (.ofFn z)).getD 0).Enacts
      (D (x.target t)) ε (𝓢.answer rd)

variable [StepMeans]

/-- Lemma 3.14; the oracle is the given circuit. -/
@[expose] def stepping (x : Query n Ξ) : Printed (Coef n) := fun a _ 𝓢 s => ∃ T : x.Tools, T.Chosen ∧
  s = ⟨functionInterface (Handed n) (Regev.Words n x.log), x.text, fun handed =>
    (T.circuit handed 𝓢 (fun y (k : Fin a) => (bitsOf y).getD k false) fun _ z =>
      (reading (.ofFn z)).getD 0).trial 𝓢.zero⟩

/-- The text `t`, with fair bits for its draws; the oracle of the quantum step for `x` is the decoder `D x`. The draws
of both are made within the distance `ε`; `rd` reads an answer of the given circuit. -/
@[expose] def withSteps (D : Query n Ξ → RatVector n → Text (functionInterface I (Option O)) (Coef n))
    (t : Text (stepSig n Ξ) β) :
    Printed β :=
  fun _ _ 𝓢 s => ∃ (ans : AllowedAnswers (stepSig n Ξ)) (a : _), (∀ x, t.party.Asked ans x → ∀ y, ans x (x.recover y)) ∧
    t.Coined ans ε a ∧ Printed.calling a
      (Sum.rec .toss fun x => (stepping x).after (decoding rd ε (D x) x)) 𝓢 s

end Reg09

end QL
