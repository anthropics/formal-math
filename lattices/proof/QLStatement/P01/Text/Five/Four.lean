/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Five.Sieve

/-! TRUSTED; no machine here. Paper 1, Sections 37.2 to 37.6: phase estimation for `V / V₃`, the circuit for systems of
equations modulo `2` and `4`, the circuits `W_i` and the preparation circuits of Theorem 37.13. Here `c = μ_c` and
`b = μ_b`; the elements of `Γ` are strings of `n` bits, and a pair is written as the two strings one after the other. -/

public section

namespace QL.Four

open Matrix Staged Sieve F2 Ket Stab
open scoped Kronecker Real

/-! ## The group `S` -/

/-- Lemma 37.3 (c): `S = (ℤ/16)^J × (ℤ/4)^J'`. -/
abbrev Sg (J J' : Type) : Type := (J → ZMod 16) × (J' → ZMod 4)

/-- `v mod 4` -/
@[expose] def low {J : Type} (v : J → ZMod 16) : J → ZMod 4 := fun t => ((v t).val : ZMod 4)

/-- `v / 4`, for `v ∈ 4 (ℤ/16)^J` (`low_eq_zero_iff`). -/
@[expose] def quarter {J : Type} (v : J → ZMod 16) : J → ZMod 4 := fun t => (((v t).val / 4 : ℕ) : ZMod 4)

/-- The component `η_c` of a family. -/
@[expose]
def Sg.at {I J J' : Type} (η : Sg (I × J) (I × J')) (c : I) : Sg J J' := (fun t => η.1 (c, t), fun t => η.2 (c, t))

section
variable {J J' : Type} [Fintype J] [Fintype J']

/-- Hadamard gates on the qubits of a register for `(ℤ/2^l)^J`, which hold the binary digits. -/
@[expose] noncomputable def hadDigits (l : ℕ) (J : Type) [Fintype J] : Matrix (J → ZMod (2 ^ l)) (J → ZMod (2 ^ l)) ℂ :=
  .of fun u v => ∏ a : Fin l, ∏ t, had (Bits.ofNat l (u t).val a) (Bits.ofNat l (v t).val a)

variable (J J') in
/-- Hadamard gates on the qubits for `u ∈ S`. -/
@[expose] noncomputable def hadS : Matrix (Sg J J') (Sg J J') ℂ := hadDigits 4 J ⊗ₖ hadDigits 2 J'

end

/-! ## The Fourier transform of `S` by gates -/

/-- The gate `diag(1, 1, 1, exp(2πi/16))` of Definition A.8, where `c` is the product of the contents of its two qubits.
The ancillas `N` are not touched. -/
@[expose] noncomputable def phaseGate (N : Type) [DecidableEq N] (c : ZMod 2) : Staged N N :=
  step (Complex.exp (2 * π * Complex.I * (c.val / 16)) • 1)

/-- What stands for this gate where it is not at hand (the machine lacks it), as in the paragraph after the proof of
Theorem 37.13: the phase shift by `2π/2^4` of Fact A.10 (b), within `2^(-e)`. -/
@[expose]
noncomputable def compiledGate [Means] (e : ℕ) : ZMod 2 → Staged Spare Spare := ByBits.shiftBy e 4 (.ofNat 4 1)

/-- Which of the two a circuit applies, when the precision `2^(-e)` is wanted. Each statement names its choice. -/
class Sixteenth where
  gate (e : ℕ) : ZMod 2 → Staged Spare Spare

/-- The gate itself. -/
@[expose, reducible] noncomputable def Sixteenth.printed : Sixteenth := ⟨fun _ => phaseGate Spare⟩

/-- The phase shift, in the circuits that the machine executes. The circuits over a set of gates are `printed`, except
in the statement of the paragraph after the proof of Theorem 37.13. -/
@[expose, reducible] noncomputable def Sixteenth.compiled [Means] : Sixteenth := ⟨compiledGate⟩

section
variable {N : Type} (G : ZMod 2 → Staged N N)

/-- For each digit `b` below `a` of the coordinate `i`, the inverse of the gate `G` is applied `2^(3 + b - a)` times to
the digits `a` and `b`. -/
@[expose] noncomputable def gatePowers {l : ℕ} {J : Type} (a : Fin l) (i : J) :
    Staged ((Fin l → J → ZMod 2) × N) ((Fin l → J → ZMod 2) × N) :=
  rounds a fun b => rounds (2 ^ (3 + b - a : ℕ)) fun _ => onSnd fun x => (G (x a i * x (b.castLE a.2.le) i)).adj

/-- After Definition 37.4: the circuit for the quantum Fourier transform of `S`. For each coordinate, Hadamard gates,
inverses of the gate `G`, and the reversal of the digits. The circuit of the paper has `G = phaseGate N`. -/
@[expose] noncomputable def fourierS (J J' : Type) [Fintype J] [Enumeration J] [Fintype J'] [Enumeration J'] :
    Staged (Sg J J' × N) (Sg J J' × N) :=
  through (fun x => (x.1.2, x.1.1, x.2)) (onSnd fun _ => ByBits.fourierBy (l := 4) (gatePowers G)) ⨾
    through (fun x => (x.1.1, x.1.2, x.2)) (onSnd fun _ => ByBits.fourierBy (l := 2) (gatePowers G))

end

/-! ## Systems modulo `2` and `4` -/

section
variable {ι : Type}

/-- The least significant bits `v mod 2` (Definition 37.9). -/
@[expose] def lsb (v : ι → ZMod 4) : ι → ZMod 2 := fun t => ((v t).val : ZMod 2)

/-- The most significant bits (Definition 37.9); for `v ∈ 2 (ℤ/4)^ι` this is `v / 2 mod 2`. -/
@[expose] def msb (v : ι → ZMod 4) : ι → ZMod 2 := fun t => (((v t).val / 2 : ℕ) : ZMod 2)

end

/-- Definition 37.9: a system modulo `2` and `4` of type `(n, n', n'')`. -/
structure System (n n' n'' : ℕ) : Type where
  /-- the matrix `L` -/
  L : Matrix (Fin n') (Fin n) (ZMod 2)
  /-- the vector `l₀` -/
  l₀ : V n'
  /-- the vectors `v_1, …, v_n` -/
  v : Fin n → Fin n'' → ZMod 4
  /-- the vector `f₀` -/
  f₀ : Fin n'' → ZMod 4

variable {n n' n'' a b : ℕ}

/-- The equations `B(u, ·) = 0`, for the `u` of a list; `E` has the columns `v_t mod 2`. -/
@[expose] def pairEqs (E : Matrix (Fin b) (Fin n) (ZMod 2)) (us : List (V n)) : List (V n) :=
  us.flatMap fun u => List.ofFn fun k t => u t * E k t

/-- The basis of `D_j` in reduced row echelon form, for `us = (u_1, …, u_j)`; the rows of `A` are the equations of
`D`. -/
@[expose] noncomputable def pairBasis (A : Matrix (Fin a) (Fin n) (ZMod 2)) (E : Matrix (Fin b) (Fin n) (ZMod 2))
    (us : List (V n)) : List (V n) := perpBasis n (List.ofFn A ++ pairEqs E us)

open Classical in
/-- The first member of `basis` that does not lie in the span of `us`. -/
@[expose] noncomputable def firstOutside (basis us : List (V n)) : V n :=
  (basis.find? fun u => u ∉ Submodule.span (ZMod 2) {x | x ∈ us}).getD 0

/-- Equations for the span of the members of `o` (`spanEqs_mulVec`). -/
@[expose] noncomputable def spanEqs {D : ℕ} (o : List (V D)) : Matrix (Fin D) (Fin D) (ZMod 2) :=
  .of (padRows _ (perpBasis D o))

/-- Equations for the graph of the linear map that has the matrix `M` in the basis `u`. -/
@[expose] noncomputable def graphEqs {m : ℕ} (u : Fin m → V n) (M : Matrix (Fin n'') (Fin m) (ZMod 2)) :
    Matrix (Fin (n + n'')) (Fin (n + n'')) (ZMod 2) :=
  spanEqs (List.ofFn fun i => Fin.append (u i) (M.col i))

namespace System

variable (s : System n n' n'')

/-- Proof of Lemma 37.10, Step 1: `g(z) = ∑ z_t v_t`, where `z_t` is the integer `0` or `1`. -/
@[expose] def g (z : V n) : Fin n'' → ZMod 4 := ∑ t, (z t).val • s.v t

/-- Definition 37.9: `f(y) = f₀ + ∑ y_t v_t`. -/
@[expose] def f (y : V n) : Fin n'' → ZMod 4 := s.f₀ + s.g y

/-- Definition 37.9: the matrix `E` with the columns `v_t mod 2`. -/
@[expose] def E : Matrix (Fin n'') (Fin n) (ZMod 2) := .of fun k t => lsb (s.v t) k

/-- The rows of `L` and `E` together; the system has full rank modulo `2` if they are linearly independent. -/
@[expose] def LE : Matrix (Fin (n' + n'')) (Fin n) (ZMod 2) := .of (Fin.append s.L s.E)

/-- The right-hand side of the equations `L y = l₀`, `E y = f₀ mod 2` of `W`. -/
@[expose] def rhs : V (n' + n'') := Fin.append s.l₀ (lsb s.f₀)

/-! The matrices `s.E` and `s.LE` have been computed, as `E` and `LE`. -/

variable (LE : Matrix (Fin (n' + n'')) (Fin n) (ZMod 2)) (E : Matrix (Fin n'') (Fin n) (ZMod 2))

/-- Step 2 of the proof of Lemma 37.10: the vectors `u_1, …, u_m` are chosen in turn. -/
@[expose] noncomputable def choose (m : ℕ) : Staged Unit (List (V n)) :=
  appending (fun _ us => given (pairBasis LE E us) fun basis => writes (fun _ => firstOutside basis us) id) m

/-- The matrix of `M_y = γ + B(y, ·)` in the basis `u` of `U`, where `B(y, z) = ∑ y_t z_t (v_t mod 2)`. -/
@[expose] def shiftMatrix {m : ℕ} (u : Fin m → V n) (y : V n) : Matrix (Fin n'') (Fin m) (ZMod 2) :=
  .of fun k i => msb (s.g (u i)) k + ∑ t, y t * u i t * E k t

instance : Enc (System n n' n'') := ⟨fun s => enc (s.L, s.l₀, s.v, s.f₀)⟩

end System

open Classical in
/-- The flag qubit is set if `C` holds. -/
@[expose] noncomputable def flag (C : Prop) : Staged (ZMod 2) (ZMod 2) := writes (fun f => if C then f + 1 else f) id

/-- First `C` on the first register, then `D a` on the second one, where `a` is the content of the first; what
`D a` has computed from `a` is erased. -/
@[expose] noncomputable def _root_.QL.Staged.andThen {A B : Type} [Enc A] (C : Staged A A) (D : A → Staged B B) :
    Staged (A × B) (A × B) :=
  (onFst fun _ => C ⨾ clean enc) ⨾ onSnd D ⨾ onFst fun _ => clean enc

open Classical in
/-- The circuit of Lemma 37.10 (Step 3 of the proof) on the qubits of `y`, those of `z` and the flag qubit, under the
control `C`. The rank modulo `2` is tested; the basis `u` of `U`, the matrix of `M_y` and `f(y) / 2` are computed;
`A z = r` are equations for the `z ∈ U` with `M_y z = f(y) / 2`, and it is tested whether there is such a `z`. -/
@[expose] noncomputable def System.circuit (C : Prop) (d : ℕ) (s : System n n' n'') :
    Staged (V n × V n × ZMod 2) (V n × V n × ZMod 2) :=
  given (s.E, s.LE) fun (E, LE) => given (decide (LinearIndependent (ZMod 2) LE.row)) fun full =>
    let run := C ∧ full
    (onSnd fun _ => onSnd fun _ => flag (C ∧ ¬full)) ⨾ givenBy (choose LE E (n'' + d)) fun us =>
      let u (i : Fin (n'' + d)) := us.getD i 0
      (andThen (solveIf run LE s.rhs) fun y₁ => given (s.shiftMatrix E u y₁, msb (s.f y₁)) fun M =>
        given (graphEqs u M.1) fun G =>
          given (G.submatrix id (Fin.castAdd n''), G.submatrix id (Fin.natAdd n) *ᵥ M.2) fun (A, r) =>
          given (decide (∃ z, A *ᵥ z = r)) fun solvable =>
            tensor (solveIf (run ∧ solvable) A r) (flag (run ∧ ¬solvable))) ⨾
      tidy (writes (fun x => if run then (x.1 + x.2.1, x.2) else x) (·.1)) ⨾
      onSnd fun _ => onFst fun _ => (solveIf run (spanEqs (.ofFn u)) 0).adj

/-! ## The circuit `W_i` -/

/-- The set `𝒫`, partitioned into `Y`, `X` (`n` registers each) and `A₁`, `A₂`, `B₁`, `B₂` (`m` registers each). -/
abbrev Pos (n m : ℕ) : Type := Fin n ⊕ Fin n ⊕ Fin m ⊕ Fin m ⊕ Fin m ⊕ Fin m

namespace Pos
variable {n m : ℕ}

/-- A register in `Y`. -/
@[match_pattern] abbrev Y (p : Fin n) : Pos n m := .inl p
/-- A register in `X`. -/
@[match_pattern] abbrev X (p : Fin n) : Pos n m := .inr (.inl p)
/-- A register in `A₁`. -/
@[match_pattern] abbrev A₁ (p : Fin m) : Pos n m := .inr (.inr (.inl p))
/-- A register in `A₂`. -/
@[match_pattern] abbrev A₂ (p : Fin m) : Pos n m := .inr (.inr (.inr (.inl p)))
/-- A register in `B₁`. -/
@[match_pattern] abbrev B₁ (p : Fin m) : Pos n m := .inr (.inr (.inr (.inr (.inl p))))
/-- A register in `B₂`. -/
@[match_pattern] abbrev B₂ (p : Fin m) : Pos n m := .inr (.inr (.inr (.inr (.inr p))))

/-- `c ∈ A(o)`, by Table 37.1. -/
@[expose] def inA (o : Pos n m → ZMod 2) : Pos n m × ZMod 2 → Bool
  | (Y p, j) => j = o (Y p)
  | (X p, j) => j = 1 - o (X p)
  | (A₁ p, j) => j = 0 ∧ o (A₁ p) = 1
  | (A₂ p, _) => o (A₂ p) = 1
  | (B₁ _, _) => false
  | (B₂ _, _) => false

/-- `c ∈ B(o)`, by Table 37.1. -/
@[expose] def inB (o : Pos n m → ZMod 2) : Pos n m × ZMod 2 → Bool
  | (Y _, _) => false
  | (X p, j) => j = o (X p)
  | (A₁ _, _) => false
  | (A₂ _, _) => false
  | (B₁ p, j) => j = 0 ∧ o (B₁ p) = 1
  | (B₂ p, _) => o (B₂ p) = 1

/-- The `o` with the given restrictions to `Y`, `X`, `A₁`, `A₂`, `B₁`, `B₂`. -/
@[expose] def glue (y x : V n) (a₁ a₂ b₁ b₂ : V m) : Pos n m → ZMod 2 :=
  Sum.elim y (Sum.elim x (Sum.elim a₁ (Sum.elim a₂ (Sum.elim b₁ b₂))))

end Pos

open Pos

/-- Construction 37.11: `n₀ = μ_c + μ_b + (μ_b + 1)(μ_b + d)`. -/
@[expose] def n₀ (c b d : ℕ) : ℕ := c + b + (b + 1) * (b + d)

/-- The set `𝒫` of Construction 37.11. -/
abbrev Regs (c b d : ℕ) : Type := Pos (n₀ c b d) (c + d)

/-- The families `η = (η_c)` of characters of `V / V₃`, one for each factor. -/
abbrev Fam (c b d : ℕ) : Type := Sg ((Regs c b d × ZMod 2) × Fin c) ((Regs c b d × ZMod 2) × Fin b)

namespace Fam

variable {c b d : ℕ} (η : Fam c b d)

/-- `η'_(p,0) ≡ η'_(p,1)` modulo `4` for all `p`. -/
@[expose] def Matched : Prop := ∀ p, low (η.at (p, 0)).1 = low (η.at (p, 1)).1

/-- `η(W)` -/
@[expose] def sum (W : Regs c b d × ZMod 2 → Bool) : Sg (Fin c) (Fin b) := ∑ x with W x, η.at x

/-- `τ_p` -/
@[expose] def τ (p : Regs c b d) : Fin c → ZMod 4 := low (η.at (p, 0)).1

/-- `δ_p` -/
@[expose] def δ (p : Regs c b d) : Fin c → ZMod 4 := quarter ((η.at (p, 1)).1 - (η.at (p, 0)).1)

/-- `v_p` -/
@[expose] def v (p : Regs c b d) : Fin b → ZMod 4 := (η.at (p, 1)).2 - (η.at (p, 0)).2

/-! The systems read the values `τ_p`, `δ_p`, `v_p` that have been computed. -/

variable (τ δ : Regs c b d → Fin c → ZMod 4) (v : Regs c b d → Fin b → ZMod 4)

/-- The matrix with the columns `τ_p mod 2`, for the `p` in one of the four sets. -/
@[expose]
def cols (f : Fin (c + d) → Regs c b d) : Matrix (Fin c) (Fin (c + d)) (ZMod 2) := .of fun t p => lsb (τ (f p)) t

/-! ### (37.1) -/

/-- The right-hand side on `A₁`. -/
@[expose] def rhsA₁ : V c := ∑ p, lsb (τ (Y p)) + ∑ p, lsb (τ (X p))

/-- Twice the right-hand side on `A₂`. -/
@[expose] def numA₂ (a₁ : V (c + d)) : Fin c → ZMod 4 := ∑ p, τ (Y p) + ∑ p, τ (X p) + ∑ p, (a₁ p).val • τ (A₁ p)

/-- The right-hand side on `B₁`. -/
@[expose] def rhsB₁ : V c := ∑ p, lsb (τ (X p))

/-- Twice the right-hand side on `B₂`. -/
@[expose] def numB₂ (b₁ : V (c + d)) : Fin c → ZMod 4 := ∑ p, τ (X p) + ∑ p, (b₁ p).val • τ (B₁ p)

/-! ### (37.2) -/

variable (a₁ a₂ b₁ b₂ : V (c + d))

/-- `η(A₀)` -/
@[expose] def sumA₀ : Sg (Fin c) (Fin b) := η.sum (inA (glue 0 0 a₁ a₂ b₁ b₂))

/-- `η(B₀)` -/
@[expose] def sumB₀ : Sg (Fin c) (Fin b) := η.sum (inB (glue 0 0 a₁ a₂ b₁ b₂))

/-! These sums have been computed, as `A₀` and `B₀`. -/

variable (A₀ B₀ : Sg (Fin c) (Fin b))

/-- `d₀` -/
@[expose] def d₀ : Fin c → ZMod 4 := quarter (A₀.1 - B₀.1)

/-- `f₀` -/
@[expose] def f₀ : Fin b → ZMod 4 := A₀.2 + B₀.2

/-- The system on `Y`. -/
@[expose] def sysY (d₀ : Fin c → ZMod 4) (f₀ : Fin b → ZMod 4) : System (n₀ c b d) c b :=
  ⟨.of fun t p => lsb (δ (Y p)) t, lsb d₀, fun p => v (Y p), f₀⟩

/-- Twice the right-hand side of the linear equations on `X`. -/
@[expose] def numX (d₀ : Fin c → ZMod 4) (y : V (n₀ c b d)) : Fin c → ZMod 4 := d₀ + ∑ p, (y p).val • δ (Y p)

/-- The system on `X`, where `num` is this vector. -/
@[expose] def sysX (num : Fin c → ZMod 4) : System (n₀ c b d) c b :=
  ⟨.of fun t p => lsb (δ (X p)) t, msb num, fun p => v (X p), B₀.2⟩

/-- A division by `2` or `4` is not defined, a linear system has no solution, or the flag qubit `f` or `f'` of a circuit
of Lemma 37.10 is `1`. The linear systems have the matrices `M`; the right-hand sides on `A₁`, `B₁` are `rA`, `rB`,
those on `A₂`, `B₂`, `X` the halves of `nA`, `nB`, `nX`. -/
@[expose] def Bad (MA₁ MA₂ MB₁ MB₂ : Matrix (Fin c) (Fin (c + d)) (ZMod 2)) (rA rB : V c) (nA nB nX : Fin c → ZMod 4)
    (f f' : ZMod 2) : Prop :=
  lsb nA ≠ 0 ∨ lsb nB ≠ 0 ∨ low (A₀.1 - B₀.1) ≠ 0 ∨ lsb nX ≠ 0 ∨ (¬ ∃ z, MA₁ *ᵥ z = rA) ∨ (¬ ∃ z, MA₂ *ᵥ z = msb nA) ∨
    (¬ ∃ z, MB₁ *ᵥ z = rB) ∨ (¬ ∃ z, MB₂ *ᵥ z = msb nB) ∨ f = 1 ∨ f' = 1

end Fam

/-- The ancilla qubits of the selection circuit: those of the two circuits of Lemma 37.10, with their flag qubits. -/
abbrev Anc (c b d : ℕ) : Type := (V (n₀ c b d) × ZMod 2) × V (n₀ c b d) × ZMod 2

/-- The qubits of the selection circuit in the order in which they are prepared. -/
abbrev Raw (c b d : ℕ) : Type := V (c + d) × V (c + d) × V (c + d) × V (c + d) ×
  (V (n₀ c b d) × V (n₀ c b d) × ZMod 2) × (V (n₀ c b d) × V (n₀ c b d) × ZMod 2) × ZMod 2

variable {c b d : ℕ}

/-- The qubits of `o`, the ancilla qubits and the flag qubit are put in the order in which they are prepared. -/
@[expose] def arrange (x : (Regs c b d → ZMod 2) × Anc c b d × ZMod 2) : Raw c b d :=
  (x.1 ∘ A₁, x.1 ∘ A₂, x.1 ∘ B₁, x.1 ∘ B₂, (x.1 ∘ Y, x.2.1.1), (x.1 ∘ X, x.2.1.2), x.2.2)

instance : Enumeration (ZMod 2) := ⟨[0, 1], by decide, by decide⟩
instance : Enumeration (Pos n n') := inferInstance
instance : Enc (Pos n n') := inferInstance
instance : Enc (Fam c b d) := inferInstance
instance : Enc ((Regs c b d → ZMod 2) × Anc c b d × ZMod 2) := inferInstance

open Classical in
/-- The selection circuit of Construction 37.11. The test on `η` is made, and the `τ_p`, `δ_p`, `v_p` are computed. The
states of the qubits for `A₁`, `A₂`, `B₁`, `B₂`, `Y` and `X` are prepared in this order, each after its system has been
computed; then the flag is set. -/
@[expose] noncomputable def Fam.selection (η : Fam c b d) : Staged (Raw c b d) (Raw c b d) :=
  given (decide η.Matched) fun run =>
    (onSnd fun _ => onSnd fun _ => onSnd fun _ => onSnd fun _ => onSnd fun _ => onSnd fun _ => flag (¬run)) ⨾
    given (η.τ, η.δ, η.v) fun (τ, δ, v) =>
    given (cols τ A₁, cols τ A₂, cols τ B₁, cols τ B₂) fun (MA₁, MA₂, MB₁, MB₂) =>
    given (rhsA₁ τ, rhsB₁ τ) fun (rA, rB) =>
    andThen (solveIf run MA₁ rA) fun a₁ => given (numA₂ τ a₁) fun nA =>
    andThen (solveIf run MA₂ (msb nA)) fun a₂ =>
    andThen (solveIf run MB₁ rB) fun b₁ => given (numB₂ τ b₁) fun nB =>
    andThen (solveIf run MB₂ (msb nB)) fun b₂ =>
    given (η.sumA₀ a₁ a₂ b₁ b₂, η.sumB₀ a₁ a₂ b₁ b₂) fun (A₀, B₀) => given (d₀ A₀ B₀, f₀ A₀ B₀) fun (d₀, f₀) =>
    andThen (given (sysY δ v d₀ f₀) (System.circuit run d)) fun y => given (numX δ d₀ y.1) fun nX =>
    andThen (given (sysX δ v B₀ nX) (System.circuit run d)) fun x =>
    flag (run ∧ Bad A₀ B₀ MA₁ MA₂ MB₁ MB₂ rA rB nA nB nX y.2.2 x.2.2)

variable {R N : Type}

/-- The representation of `(Γ × Γ)^𝒫` on the registers `p ∈ 𝒫`: the element `g ∈ Γ^𝓘` acts. -/
@[expose] noncomputable def onAll (Δ : Regs c b d → Action (V (n + n)) R) (g : Regs c b d × ZMod 2 → V n) :
    Staged (Regs c b d → R) (Regs c b d → R) :=
  eachOf fun p => given (Fin.append (g (p, 0)) (g (p, 1)) : V (n + n)) (Δ p)

/-- Phase estimation (Definition 37.4) on all factors: Hadamard gates on the qubits for `u`, the operation
`|u⟩|Ξ⟩ ↦ |u⟩ Δ(φ(u)) |Ξ⟩`, and the Fourier transform `F` of `S^𝓘`, which has the ancillas `N`. -/
@[expose] noncomputable def estimateAll (F : Staged (Fam c b d × N) (Fam c b d × N)) (φ : Sg (Fin c) (Fin b) → V n)
    (Δ : Regs c b d → Action (V (n + n)) R) :
    Staged ((Fam c b d × (Regs c b d → R)) × N) ((Fam c b d × (Regs c b d → R)) × N) :=
  (onFst fun _ => andThen (step (hadS _ _)) fun u => onAll Δ fun x => φ (u.at x)) ⨾
    through (fun x => ((x.1.1, x.2), x.1.2)) (onFst fun _ => F)

/-- The qubits of `W_i`: those of `o`, the ancilla qubits and the flag qubit of the selection circuit; those of `η`; the
`w_W` registers. -/
abbrev StageReg (c b d : ℕ) (Y : Type) : Type := ((Regs c b d → ZMod 2) × Anc c b d × ZMod 2) × Fam c b d × Y

/-- Construction 37.11: the circuit `W_i`, which is associated with the selection circuit (Definition 37.5): phase
estimation, the selection circuit, after which what has been computed from `η` is erased, the inverse of the phase
estimation. -/
@[expose] noncomputable def stageCircuit (F : Staged (Fam c b d × N) (Fam c b d × N)) (φ : Sg (Fin c) (Fin b) → V n)
    (Δ : Regs c b d → Action (V (n + n)) R) :
    Staged (StageReg c b d (Regs c b d → R) × N) (StageReg c b d (Regs c b d → R) × N) :=
  through (fun x => (arrange x.1.1, x.1.2, x.2)) <|
    (onSnd fun _ => estimateAll F φ Δ ⨾ onFst fun _ => onFst fun _ => clean enc) ⨾ (onFst fun x => x.1.1.selection) ⨾
      onSnd fun _ => (onFst fun _ => onFst fun _ => clean enc) ⨾ (estimateAll F φ Δ).adj

/-- The first component of a pair. -/
@[expose] def fstOf (g : V (n + n)) : V n := fun k => g (k.castAdd n)

/-- The second component of a pair. -/
@[expose] def sndOf (g : V (n + n)) : V n := fun k => g (k.natAdd n)

/-- The representation `∑ o, |o⟩⟨o| ⊗ Δ ∘ ι_o` of Proposition 37.12. -/
@[expose] noncomputable def stageAction (one : V n) (Δ : Regs c b d → Action (V (n + n)) R) :
    Action (V (n + n)) (StageReg c b d (Regs c b d → R)) := fun g =>
  (onFst fun _ => clean enc) ⨾
    (onSnd fun o => onSnd fun _ => onAll Δ fun x => if inA o.1 x then fstOf g else if inB o.1 x then sndOf g else one) ⨾
    onFst fun _ => clean enc

/-! ## The preparation circuits (Step 1 of the proof of Theorem 37.13) -/

/-- `Γ × Γ` -/
@[expose] def square (S : Strings n) : Strings (n + n) where
  one := Fin.append S.one S.one
  mul g h := Fin.append (S.mul (fstOf g) (fstOf h)) (S.mul (sndOf g) (sndOf h))
  inv g := Fin.append (S.inv (fstOf g)) (S.inv (sndOf g))

/-- The element `γ` acts as `(γ, γ)` (Lemma 37.8). -/
@[expose] noncomputable def onDiagonal (Δ : Action (V (n + n)) R) : Action (V n) R :=
  fun g => given (Fin.append g g : V (n + n)) Δ

/-- The representation of `Γ × Γ` on two registers (Lemma 32.4 (b)). -/
@[expose] noncomputable def onBoth (Δ : Action (V n) R) : Action (V (n + n)) (R × R) :=
  fun g => tensor (given (fstOf g) Δ) (given (sndOf g) Δ)

section
variable {Γ : Type} (elt : (Fin (c + b) → ℕ) → Γ)

/-- Lemma 37.3 (b): `z ↦ 1 + 2^i ∑ z_t x̄_t`, where `t` runs through `m` members of the basis, after the first `lo`,
and `elt a = 1 + ∑ a_t x̄_t`. -/
@[expose] def window (lo m i : ℕ) (z : V m) : Γ :=
  elt fun t => if h : lo ≤ t ∧ t - lo < m then 2 ^ i * (z ⟨t - lo, h.2⟩).val else 0

/-- Lemma 37.3 (c): `φ(u', u'') = 1 + 2^i ∑ u'_t x̄_t + 2^(i+2) ∑ u''_t x̄'_t`. -/
@[expose] def quadMap (i : ℕ) (u : Sg (Fin c) (Fin b)) : Γ :=
  elt (Fin.append (fun t => 2 ^ i * (u.1 t).val) fun t => 2 ^ (i + 2) * (u.2 t).val)

end

section
variable (S : Strings n) (elt : (Fin (c + b) → ℕ) → V n)

/-- (2): conversion along the subquotient with the map `window elt lo μ i`; `Γ` acts by `Δ`. -/
@[expose]
noncomputable def converted [Enc R] (P : Preparation R) (Δ : Action (V n) R) (lo μ i : ℕ) : Preparation (V n) :=
  P.node (μ + 1) (conversion S.one true 1 (window elt lo μ i) Δ)

variable [Zero N] [Enc N] (F : Staged (Fam c b d × N) (Fam c b d × N)) (κ : ℕ) (start : Preparation (V n))

/-- (3): `𝒰(𝔞(i, i + 2))` for `i ∈ {κ - 2, κ - 3}`; `start` is the circuit `𝒰(2^κ 𝔯)` of (1). -/
@[expose] noncomputable def bottom (i : ℕ) : Preparation (V n) :=
  let upper := converted S elt (converted S elt start S.regular 0 c (κ - 1)) S.regular 0 c (κ - 2)
  if i = κ - 2 then upper else converted S elt (converted S elt upper S.regular c b (κ - 1)) S.regular 0 c (κ - 3)

/-- (3) and (4): `𝒰²(i)`. -/
@[expose] noncomputable def double (i : ℕ) : Preparation (V (n + n)) :=
  if i + 4 ≤ κ then
    (double (i + 2)).node (Enumeration.card (Regs c b d))
      (map (fun x => ((0, 0, x ∘ (Enumeration.equiv _).symm), 0)) ⨾
        stageCircuit F (quadMap elt i) (fun _ => (square S).regular) ⨾
        embedding ((stageAction S.one fun _ => (square S).regular).beside N))
  else (bottom S elt κ start i).node 2 (map (fun x => (x 0, x 1)) ⨾ embedding (onBoth S.regular))
termination_by κ - i

/-- (5) and (6): `𝒰(2^j 𝔯)` for `3 ≤ j ≤ κ - 4`, from `𝒰(𝔞(j, j + 2))` through `𝒰(𝔞(j, j + 1))`. -/
@[expose] noncomputable def middle (j : ℕ) : Preparation (V n) :=
  let single := converted S elt (double S elt F κ start j) (onDiagonal (square S).regular) 0 c j
  converted S elt (converted S elt single S.regular c b (j + 1)) S.regular c b j

/-- (6): `𝒰(2^(κ - t) 𝔯)` for `t ≤ 3`. -/
@[expose] noncomputable def top : ℕ → Preparation (V n)
  | 0 => start
  | t + 1 => converted S elt (top t) S.regular 0 (c + b) (κ - 1 - t)

/-- (6): `𝒰(2^j 𝔯)` for `j ≥ 2`. -/
@[expose] noncomputable def preparation (j : ℕ) : Preparation (V n) :=
  if κ ≤ j + 3 then top S elt κ start (κ - j)
  else if 3 ≤ j then middle S elt F κ start j else converted S elt (middle S elt F κ start 3) S.regular 0 (c + b) 2

end

/-- The circuit of Theorem 37.13: Algorithm 32.14 with `𝒰_i = 𝒰(2^(i+1) 𝔯)`; `embedded U prep` is the circuit of (1),
and `G` is the gate `diag(1, 1, 1, exp(2πi/16))` or what stands for it, which enters only through the Fourier transforms
in the circuits `W_i`. -/
@[expose]
noncomputable def stabilizer [Zero N] [Enc N] (G : ZMod 2 → Staged N N) (S : Strings n) (elt : (Fin (c + b) → ℕ) → V n)
    (d κ : ℕ) {Λ : Type} [Enc Λ] (U : Action (V n) Λ) (prep : Staged Unit Λ) : Trial (List (V n)) :=
  S.find (κ - 1) (μ := fun _ => c + b) (fun j => window elt 0 (c + b) (j + 1))
    fun j => preparation S elt (d := d) (fourierS G _ _) κ (embedded U prep) (j + 2)

/-- Construction 37.11: `w_W = 2 n₀ + 4 (μ_c + d)`. -/
@[expose] def wW (c b d : ℕ) : ℕ := 2 * n₀ c b d + 4 * (c + d)

/-- Theorem 37.13: `h = 2 (D + 1)^8 w_W^⌊(κ - 5) / 2⌋`, where `D = μ_c + μ_b`. -/
@[expose] def hh (c b d κ : ℕ) : ℕ := 2 * (c + b + 1) ^ 8 * wW c b d ^ ((κ - 5) / 2)

/-- The `μ̄` of Algorithm 32.14 for the length `ℓ = κ - 1` and `D` generators in each step. -/
@[expose] def muBar₂ (D κ : ℕ) : ℕ := D + Nat.clog 2 (16 * (κ - 1) * (1 + (κ - 1) * D))

/-- `𝖲 = μ̄ ℓ (1 + ℓ D) h` of Theorem 37.13. -/
@[expose] def sz₂ (c b d κ : ℕ) : ℕ := muBar₂ (c + b) κ * (κ - 1) * (1 + (κ - 1) * (c + b)) * hh c b d κ

/-- With this precision for the gate each `W_i` changes by at most `2^(-d) / h` (after the proof of Theorem 37.13). -/
@[expose] def gateBits (c b d κ : ℕ) : ℕ := d + 7 + Nat.clog 2 (2 * wW c b d * (c + b) * hh c b d κ)

end QL.Four
