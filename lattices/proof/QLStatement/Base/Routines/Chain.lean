/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P02.QuantumStep
public import QLStatement.Base.Registers.Residues
public import QLStatement.Base.Routines.Lists
public import QLStatement.Base.Tie.Circuit.Socket
public import QLStatement.Base.Routines.Klein
public import QLStatement.Base.Data.Strings
public import QLStatement.Base.Math.Modulo

/-! TRUSTED; no machine here. Paper 2, Section 19 and Appendix B.1 (paper 3, Section 2): the circuits of the quantum
step. `R = 2^l`; the points of `𝔾 = R⁻¹ X^*` and of `X` are given by their integer coefficients in the bases `R⁻¹ b_j^*`
and `b_j`. -/

public section

namespace QL.P02

open Matrix Real Staged ByBits


variable {k l w : ℕ}

/-- The coefficient vector with the given bits, `w` for each coefficient, in two's complement. -/
@[expose] def coefOf (k w : ℕ) (y : Fin (k * w) → Bool) : Coefficients k :=
  fun j => (BitVec.ofFnLE fun t => y (finProdFinEquiv (j, t))).toInt

/-! ## Controlled rotations and controlled phase shifts -/

/-- Two qubits; the first one is the control. -/
abbrev Two : Type := ZMod 2 × ZMod 2

/-- The controlled rotation by the angle `2π / 2^d`. -/
@[expose] noncomputable def ctlRot (d : ℕ) : Matrix Two Two ℂ :=
  let α := 2 * π / 2 ^ d
  .of fun y x => if y.1 = x.1 then (if x.1 = 1 then Ket.rot (cos α) (sin α) else 1) y.2 x.2 else 0

/-- The controlled phase shift by the angle `-2π / 2^d`. -/
@[expose] noncomputable def ctlShift (d : ℕ) : Matrix Two Two ℂ :=
  diagonal fun x => if x = (1, 1) then Complex.exp (-(2 * π * .I / 2 ^ d)) else 1

/-- The operators of the circuits that approximate these gates within `2^(-e)`, up to a global phase [vMW12, Theorem
4.3]; they may act on `spare` further qubits. -/
class Turns : Type where
  spare : ℕ
  (rot shift : ℕ → ℕ → Matrix (Two × Bits spare) (Two × Bits spare) ℂ)
  rot_near (e d : ℕ) : ∃ z : ℂ, ‖z‖ = 1 ∧ Approximates (rot e d) (z • ctlRot d) (2⁻¹ ^ e)
  shift_near (e d : ℕ) : ∃ z : ℂ, ‖z‖ = 1 ∧ Approximates (shift e d) (z • ctlShift d) (2⁻¹ ^ e)

/-- The further qubits. -/
abbrev Further [Turns] : Type := Bits Turns.spare

open scoped Kronecker in
/-- The rotations are not approximated. -/
@[expose] def Turns.Exact [Turns] : Prop := ∀ e d, Turns.rot e d = ctlRot d ⊗ₖ 1

/-- The qubits for the `j` bits of an angle, and the further qubits. -/
abbrev Dial [Turns] (j : ℕ) : Type := Bits j × Further

section
variable [Turns] (e : ℕ) {j : ℕ}

/-- The bits `κ` of the angle `2π κ / 2^j` are computed, each of them controls a rotation, and they are uncomputed. -/
@[expose] noncomputable def turnBy (κ : Bits j) : Staged (ZMod 2 × Dial j) (ZMod 2 × Dial j) :=
  let add (x : ZMod 2 × Dial j) := (x.1, x.2.1 + κ, x.2.2)
  writes add (·.2.1) ⨾ (rounds j fun b => through (fun x => (Function.update x.2.1 b 0, (x.2.1 b, x.1), x.2.2)) <|
    onSnd fun _ => .step (Turns.rot e (j - b))) ⨾ map add

/-- In the Fourier transform, each lower digit `b` of the coordinate `i` controls a phase shift of the digit `a`. -/
@[expose] noncomputable def shiftDigit (a : Fin l) (i : Fin k) :
    Staged ((Fin l → Fin k → ZMod 2) × Further) ((Fin l → Fin k → ZMod 2) × Further) :=
  rounds a fun b => let b := b.castLE a.2.le
    through (fun x => (fun c j => if j = i ∧ (c = a ∨ c = b) then 0 else x.1 c j, (x.1 b i, x.1 a i), x.2)) <|
      onSnd fun _ => .step (Turns.shift e (a + 1 - b))

end

/-! ## Lemma B.1 -/

namespace Prep

/-- The number `l` of rotations, the least integer with `2^l ≥ 4 σ √n + 2`, for `σ² = q`. -/
@[expose] def depth (n : ℕ) (q : ℚ) : ℕ := Nat.clog 2 ((⌈16 * q * n⌉₊ - 1).sqrt + 3)

/-- The first integer of the interval of length `2^l` that is centered at `-c`. -/
@[expose] def start (l : ℕ) (c : ℚ) : ℤ := ⌈-c⌉ - 2 ^ (l - 1)

/-- The term with the index `j + 1` of the series of Fact 2.3 (a); it is omitted if `σ² (j + 1)² > M`. -/
@[expose] noncomputable def dualTerm (q a : ℚ) (M j : ℕ) : ℝ :=
  if q * (j + 1) ^ 2 ≤ M then exp (-π * (q * (j + 1) ^ 2 : ℚ)) * cos (2 * π * ((j + 1) * a : ℚ)) else 0

/-- The terms with the indices `j` and `-(j + 1)` of the defining series; they are omitted if `j > M`. -/
@[expose] noncomputable def nearTerm (q a : ℚ) (M j : ℕ) : ℝ :=
  if j ≤ M then exp (-π * ((j - a) ^ 2 / q : ℚ)) + exp (-π * ((j + 1 + a) ^ 2 / q : ℚ)) else 0

/-- `θ(σ, a)` for `σ² = q > 0`, computed with `|a| ≤ 1/2`: the defining series if `σ < 1`, and the series of
Fact 2.3 (a) if `σ ≥ 1`, without the late terms. -/
@[expose] noncomputable def mass (q a : ℚ) (M : ℕ) : ℝ :=
  if 1 ≤ q then √q * (1 + 2 * ∑' j, dualTerm q (a - round a) M j)
  else if 0 < q then ∑' j, nearTerm q (a - round a) M j else 0

/-- A method that approximates the sums of these series. -/
class Series where
  mass (q a : ℚ) (M : ℕ) : HasApp (mass q a M)

/-- The methods for the series and the circuits for the rotations and phase shifts. -/
class Angles extends Series, Turns

/-- `θ(σ, a)` with `D` binary digits. -/
@[expose] noncomputable def value [Series] (q a : ℚ) (D : ℕ) : ℚ := app _ (h := Series.mass q a (D + 2)) (D + 1)

/-- The ratio `x` for the bit `b` and the less significant bits `r`, computed from `D` binary digits of two values of
`θ`. -/
@[expose] noncomputable def ratio [Series] (q a : ℚ) (b r D : ℕ) : ℚ :=
  max 0 (min 1 (value (q / 4 ^ (b + 1)) ((a - r) / 2 ^ (b + 1)) D / value (q / 4 ^ b) ((a - r) / 2 ^ b) D))

/-- The squared sine of the angle `arccos √x`, from `O(n + k)` binary digits of the values of `θ`. -/
@[expose]
noncomputable def sineSq [Series] (n k : ℕ) (q a : ℚ) (b r : ℕ) : ℚ := 1 - ratio q a b r (164 * n + (2 * (k + 3) + 2))

/-- The bits of the computed angle, in full turns; the error is at most `2^(-k)`. -/
@[expose] noncomputable def angleBits [Means] [Series] (n k : ℕ) (q a : ℚ) (b r : ℕ) : Bits (k + 5) :=
  turnDigits _ (turnsOf (k + 5) (sineSq n k q a b r))

/-- The residue in the lowest `l` bits is replaced by the integer of the interval. -/
@[expose] def lift (l : ℕ) (c : ℚ) (y : ZMod (2 ^ w)) : ZMod (2 ^ w) :=
  y + (start l c + (y.val % 2 ^ l - start l c) % 2 ^ l - y.val % 2 ^ l : ℤ)

variable [Means] [Series] [Turns] (e k n : ℕ) {m : ℕ}

/-- One dimension: the qubit `b` is rotated by the computed angle, controlled by `a` and the less significant bits. -/
@[expose]
noncomputable def lineCircuit (q a : ℚ) : Staged (Bits (depth n q) × Dial (k + 5)) (Bits (depth n q) × Dial (k + 5)) :=
  rounds _ fun b => tidy <| through (fun x => (Function.update x.1 b 0, x.1 b, x.2)) <| onSnd fun x =>
    turnBy e (angleBits n k q a b (Bits.val x % 2 ^ b.1))

/-- `aᵢ` is computed, the one-dimensional state for `(σᵢ, aᵢ)` is prepared in the register `i`, and `aᵢ` is
uncomputed. -/
@[expose] noncomputable def coordinate (G : Matrix (Fin m) (Fin m) ℚ) (sq : ℚ) (i : Fin m) :
    Staged (Coset m w × Dial (k + 5)) (Coset m w × Dial (k + 5)) :=
  let l := depth n (sq / gsSq G i)
  tidy <| through (fun x => (Function.update x.1 i 0, x.1 i, x.2)) <| onSnd fun z =>
    given (-kleinCenter G (fun j => (z j).valMinAbs) i) fun a =>
      through (fun y => (y.1.val / 2 ^ l, Bits.ofNat l y.1.val, y.2))
        (onSnd fun _ => lineCircuit e k n (sq / gsSq G i) a) ⨾
      writes (fun y => (lift l (-a) y.1, y.2)) Prod.fst

end Prep

open Prep

section
variable {d : ℕ} (B : List (QVec d)) (n l : ℕ) (sq : ℚ)

/-- The Gram matrix of the vectors `gᵢ = bᵢ^* / R`. -/
@[expose] noncomputable def fineGram (l : ℕ) : Matrix (Fin B.length) (Fin B.length) ℚ := (4 ^ l : ℚ)⁻¹ • (gramL B)⁻¹

/-- The angles are computed with additive error at most `2^(-k)`, which is at most `2^(-p)` divided by the number of
rotations. -/
@[expose]
noncomputable def prepDigits (p : ℕ) : ℕ := p + Nat.clog 2 (B.length * ∑ i, depth n (sq / gsSq (fineGram B l) i))

/-- Registers of `w` qubits hold the coefficients that lie in the intervals. -/
@[expose] def Roomy (w : ℕ) : Prop := ∀ (z : Coefficients B.length) i, (∀ j, i ≤ j →
  |z j + kleinCenter (fineGram B l) z j| ≤ 2 ^ (depth n (sq / gsSq (fineGram B l) j) + 1)) → 2 * |z i| < 2 ^ w

/-- The circuit of Lemma B.1 for `τ² = sq`, with `w` qubits for each coefficient: `i = n', …, 1`. Each controlled
rotation is approximated within `2^(-e)`. -/
@[expose] noncomputable def gaussianState [Means] [Series] [Turns] (w p e : ℕ) :
    Staged (Coset B.length w × Dial (prepDigits B n l sq p + 5))
    (Coset B.length w × Dial (prepDigits B n l sq p + 5)) :=
  rounds _ fun t => coordinate e (prepDigits B n l sq p) n (fineGram B l) sq t.rev

/-- The number of controlled rotations in this circuit and of controlled phase shifts in the Fourier transform. -/
@[expose] noncomputable def turnCount (p : ℕ) : ℕ :=
  (∑ i, depth n (sq / gsSq (fineGram B l) i)) * (prepDigits B n l sq p + 5) + B.length * l.choose 2

end

/-! ## Algorithm 19.5, steps 2 and 3, in the version of Appendix B.1 -/

namespace QS

variable {W : ℕ} {N : Type}

/-- The coefficients in `[-R/2, R/2)`. -/
@[expose] def centeredCoset (c : Coset k l) : Coefficients k := fun j => centered (c j)

/-- The input register of the decoder, and the error register with the ancillas of its preparation. -/
abbrev Regs (k l W : ℕ) (N : Type) : Type := Coset k l × Coset k W × N

variable (x₀ : Coefficients k)

/-- `v - x₀` is subtracted from the error register if the output register holds `v`. -/
@[expose] def sub (r : Regs k l W N) (o : Fin (k * w) → Bool) : Regs k l W N :=
  (r.1, r.2.1 - Ket.residueOf (2 ^ W) (coefOf k w o - x₀), r.2.2)

/-- The coset `x₀ + X^*` is added to the input. -/
@[expose] def shift (r : Regs k l W N) : Regs k l W N := (r.1 + Ket.residueOf (2 ^ l) x₀, r.2)

/-- The input is restored. -/
@[expose] def restore (r : Regs k l W N) : Regs k l W N := (r.1 - Ket.residueOf (2 ^ l) x₀, r.2)

variable [Zero N] (𝓤 : Socket (k * l) (k * w)) (X : Staged (Coset k W × N) (Coset k W × N))

/-- The state `∑ ψ(e) |e⟩ |e + X^*⟩ |0⟩` is prepared by means of `X`, and the coset `x₀ + X^*` is added to the input. -/
@[expose] noncomputable def prepare : Staged Unit (Regs k l W N × (Fin (k * w) → Bool)) :=
  map (fun _ => 0) ⨾ X ⨾ writes (fun y => (Ket.residueOf (2 ^ l) (centeredCoset y.1), y)) Prod.fst ⨾
    writes (shift x₀) Prod.fst ⨾ map (·, fun _ => false)

/-- The decoder is applied to the input register; then qubits hold its output. -/
@[expose] noncomputable def decode : Staged ((Regs k l W N × (Fin (k * w) → Bool)) × (Fin 1 → 𝓤.W))
    ((Regs k l W N × (Fin (k * w) → Bool)) × (Fin 1 → 𝓤.W)) :=
  guided fun r => 𝓤.call (vecBits l r.1) ⨾ holdsBits (·.1)

/-- Between the decoder and its inverse: the input is restored, `v - x₀` is subtracted from the error register, and
`x₀ + X^*` is added to the input again. -/
@[expose] noncomputable def between [Enc N] :
    Staged (Regs k l W N × (Fin (k * w) → Bool)) (Regs k l W N × (Fin (k * w) → Bool)) :=
  tidy <| writes (Prod.map (restore x₀) id) (·.1.1) ⨾ writes (fun p => (sub x₀ p.1 p.2, p.2)) (·.1.2.1) ⨾
    writes (Prod.map (shift x₀) id) (·.1.1)

variable [Turns] (e : ℕ)

/-- The input is restored, and the Fourier transform is applied to it; each phase shift is approximated within
`2^(-e)`. -/
@[expose] noncomputable def transform : Staged (Regs k l W N) ((Coset k l × Further) × Coset k W × N) :=
  writes (restore x₀) Prod.fst ⨾ onFst fun _ => map (·, 0) ⨾ fourierBy (shiftDigit e)

/-- Steps 2 and 3 for the decoder `𝓤`, up to the measurement of the coset; the register of the call holds its work
register. -/
@[expose] noncomputable def steps [Enc N] : Caller 𝓤.W 1 (Coset k l) :=
  .born (beside (prepare x₀ X) ⨾ decode 𝓤 ⨾ beside (between x₀) ⨾ (decode 𝓤).adj ⨾
    beside (clean enc ⨾ onFst fun _ => transform x₀ e)) fun t => t.1.1.1

end QS

/-! ## Lemma 19.4 -/

namespace Chain

variable {a o j o' ρ : ℕ}

/-- For each run the qubits for its input and its result register; then for each run the qubits for its output. -/
abbrev Wires (j a o : ℕ) : Type := (Fin j → (Fin a → Bool) × (Fin o → Bool)) × (Fin j → Fin o → Bool)

/-- The first `n` bits. -/
@[expose] def first (n : ℕ) (y : Fin ρ → Bool) : Fin n → Bool := fun k => (List.ofFn y).getD k false

/-- The contents of the first `n` result registers. -/
@[expose] def results (z : Wires j a o) (n : ℕ) : List (List Bool) := (List.ofFn fun i => List.ofFn (z.1 i).2).take n

variable (𝓢 : Socket a o) (work : List (List Bool) → Fin ρ → Bool)

/-- The output register, `ρ` scratch qubits, and the qubits of the runs. -/
abbrev State (o' ρ j : ℕ) : Type := ((Fin o' → Bool) × (Fin ρ → Bool)) × Wires j a o × (Fin j → 𝓢.W)

/-- The output qubits and the other qubits of the copy `i` of the given circuit are set apart. -/
@[expose] def apart (i : Fin j) : State 𝓢 o' ρ j ≃ (((Fin o' → Bool) × (Fin ρ → Bool)) ×
    (Fin j → (Fin a → Bool) × (Fin o → Bool)) × ({k // k ≠ i} → (Fin o → Bool) × 𝓢.W)) × (Fin o → Bool) × 𝓢.W where
  toFun s := ((s.1, s.2.1.1, fun k => (s.2.1.2 k, s.2.2 k)), s.2.1.2 i, s.2.2 i)
  invFun p := (p.1.1, (p.1.2.1, fun k => if h : k = i then p.2.1 else (p.1.2.2 ⟨k, h⟩).1),
    fun k => if h : k = i then p.2.2 else (p.1.2.2 ⟨k, h⟩).2)
  left_inv s := by ext k <;> dsimp only <;> split <;> simp [*]
  right_inv p := by simp [show ∀ k : {k // k ≠ i}, k.1 ≠ i from Subtype.prop]

/-- `work u` is added to the scratch qubits, `u` being the contents of the first `i` result registers. -/
@[expose] noncomputable def compute (i : ℕ) : Staged (State 𝓢 o' ρ j) (State 𝓢 o' ρ j) :=
  map (fun s => ((s.1.1, xorBits s.1.2 (work (results s.2.1 i))), s.2)) ⨾ holdsBits (·.1.2)

/-- The classical computation after `i` runs, by [Ben73]: compute, copy, uncompute. The first `n` scratch qubits hold
its value, which `copy` adds to another register; the next ones hold its records. Before and after, nothing else is
left beside the registers of the given circuit. -/
@[expose] noncomputable def block (i n : ℕ) (copy : Staged (State 𝓢 o' ρ j) (State 𝓢 o' ρ j)) :
    Staged (State 𝓢 o' ρ j) (State 𝓢 o' ρ j) :=
  let erased := cleanBut (fun s => (s.1, s.2.1)) (·.2.2)
  erased ⨾ compute 𝓢 work i ⨾ holds (fun s => .spelt ((List.ofFn s.1.2).drop n)) ⨾ copy ⨾ compute 𝓢 work i ⨾ erased

/-- The input of the run `i` is computed from the earlier result registers, the circuit is applied, and its output is
copied to the result register. -/
@[expose] noncomputable def link (i : Fin j) : Staged (State 𝓢 o' ρ j) (State 𝓢 o' ρ j) :=
  block 𝓢 work i a (map (fun s => (s.1, (Function.update s.2.1.1 i
    (xorBits (s.2.1.1 i).1 (first a s.1.2), (s.2.1.1 i).2), s.2.1.2), s.2.2)) ⨾ holdsBits fun s => (s.2.1.1 i).1) ⨾
  (map (apart 𝓢 i) ⨾ (onSnd fun r => 𝓢.circuit (r.2.1 i).1) ⨾ map (apart 𝓢 i).symm) ⨾
  map (fun s => (s.1, (Function.update s.2.1.1 i ((s.2.1.1 i).1, xorBits (s.2.1.1 i).2 (s.2.1.2 i)), s.2.1.2), s.2.2)) ⨾
  holdsBits fun s => (s.2.1.1 i).2

end Chain

open Chain in
/-- The decoder of Lemma 19.4 with `j` runs of `𝓢`. If the input is `x` and the runs so far have returned `u`, the next
classical computation writes `work x u` on the scratch qubits: its value is the input of the next run, and after `j`
runs the output. That qubits hold the output at the end is seen where the circuit is called (as in `QS.decode`). -/
@[expose] noncomputable def chain {a o a' ρ : ℕ} (𝓢 : Socket a o) (j o' : ℕ)
    (work : (Fin a' → Bool) → List (List Bool) → Fin ρ → Bool) : Socket a' o' where
  W := (Fin ρ → Bool) × Wires j a o × (Fin j → 𝓢.W)
  zero := (fun _ => false, (fun _ => (fun _ => false, fun _ => false), fun _ _ => false), fun _ => 𝓢.zero)
  circuit x := map (Equiv.prodAssoc ..).symm ⨾ (rounds j (link 𝓢 (work x)) ⨾
    block 𝓢 (work x) j o' (map fun s => ((xorBits s.1.1 (first o' s.1.2), s.1.2), s.2))) ⨾ map (Equiv.prodAssoc ..)

namespace Chain

variable {a o a' o' ρ : ℕ} {X α : Type}

/-- A run is seen as its input and its output, and records are seen. -/
@[expose] def seen : Display runsSig ((List Bool × List Bool) ⊕ BinaryTree) :=
  ⟨fun q l y => l = [] ∧ y = none ∨ ∃ b, l = [.inl (q, b)] ∧ ∀ b' ∈ y, b' = b,
    fun v l y => l = [] ∧ y = none ∨ l = [.inr v]⟩

/-- The runs and records before the run `i`. -/
@[expose] def before {R V : Type} : ℕ → List (R ⊕ V) → List (R ⊕ V)
  | _, [] | 0, .inl _ :: _ => []
  | i + 1, .inl r :: l => .inl r :: before i l
  | i, .inr v :: l => .inr v :: before i l

/-- Whatever `j` runs return, `work` of the first `i < j` outputs is the input of the run `i` of `t` (`0` if `t` does
not ask for it) and then spells the runs and records of `t` before this run; `work` of all outputs is the output of `t`,
as `read` reads it, and then spells all runs and records. -/
@[expose]
def Replays (t : Alg runsSig α) (j a o : ℕ) (read : (Fin o' → Bool) → α) (work : List (List Bool) → Fin ρ → Bool) :
    Prop :=
  ∀ u, u.length = j → (∀ y ∈ u, y.length = o) → ∃ events, t.Shown seen events (some (read (first o' (work u)))) ∧
    let l := events.filterMap Sum.getLeft?
    l.map Prod.snd <+: u ∧ (enc events).prefixCode <+: (List.ofFn (work u)).drop o' ∧ ∀ i < j,
      first a (work (u.take i)) = (fun k => (l[i]?.elim [] Prod.fst).getD k.1 false) ∧
        (enc (before i events)).prefixCode <+: (List.ofFn (work (u.take i))).drop a

/-- `𝓤` is the circuit of Lemma 19.4 with `j` runs for the algorithm `t`, which runs `𝓢`; `code x` are the bits of the
input `x`, and `read` reads the output. -/
@[expose]
def Simulates (𝓤 : Socket a' o') (𝓢 : Socket a o) (j : ℕ) (code : X → Fin a' → Bool) (read : (Fin o' → Bool) → α)
    (t : X → Alg runsSig α) : Prop :=
  ∃ ρ, ∃ work : _ → _ → Fin ρ → Bool, 𝓤 = chain 𝓢 j o' work ∧ ∀ x, Replays (t x) j a o read (work (code x))

end Chain

end QL.P02
