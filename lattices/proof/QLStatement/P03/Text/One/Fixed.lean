/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Sis.Through
public import QLStatement.P03.Text.One.Reversed
public import QLStatement.P02.Text.Two

/-! TRUSTED. Paper 3, Section 12: the algorithms of Corollaries 5.2 and 12.1, of Remark 12.3 and for search SVP. -/

public section

namespace QL.P03

open Matrix

variable {m n : ℕ}

/-! ## Proof of Corollary 5.2 -/

/-- The matrix with its entries reduced modulo `q`. -/
@[expose] def reduceMod (q : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℤ := A.map (· % q)

/-- `B` is in Hermite normal form, and its columns are a basis of `A ℤ^n + q ℤ^m`. -/
@[expose] def IsQaryBasis (q : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  IsHermiteForm B ∧ ∀ x, (∃ z, x = B *ᵥ z) ↔ ∃ s t, x = A *ᵥ s + (q : ℤ) • t

/-- The basis `B` of `A ℤ^n + q ℤ^m` in Hermite normal form. -/
@[expose] noncomputable def qBasis (q : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin m) ℤ :=
  Classical.epsilon (IsQaryBasis q A)

/-- The same over `ℚ`. -/
noncomputable abbrev qBasisQ (q : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) : RatMatrix m m := (qBasis q A).map (↑)

/-- The least integer `p` with `2^p ≥ 4 g m² (2 q + 1/α) / δ`, where `α2 = α²`. -/
@[expose]
noncomputable def fixP (m q g : ℕ) (α2 δ : ℚ) : ℕ := sInf {p | 4 * g * m ^ 2 * (2 * q + 1 / √(α2 : ℝ)) / δ ≤ 2 ^ p}

/-- The least integer `j` with `2^j ≥ 8 n q / δ`. -/
@[expose] def fixJ (n q : ℕ) (δ : ℚ) : ℕ := ceilLog (8 * n * q / δ)

/-- `[x]`: each coordinate is rounded to the nearest multiple of `1/g` (ties upward) and reduced modulo `q`. -/
@[expose]
def bracket {K : Type} [Field K] [LinearOrder K] [FloorRing K] (g q : ℕ) (x : Fin m → K) : Fin m → ZMod (g * q) :=
  fun i => (round (g * x i) : ℤ)

/-- The output `x = q d`. -/
@[expose] def scaleUp (q : ℕ) (d : RatVector m) : Fin m → ℤ := fun i => ((q : ℚ) * d i).num

/-- Runs of the given test on a string of bits. -/
abbrev bitSig : Interface := .fn (List Bool) fun _ => Bool

/-- The given circuit is run on `x`; then qubits hold its output. The answer is the first output bit. -/
@[expose] noncomputable def firstBit {a o : ℕ} (𝓢 : Socket a o) (x : List Bool) : Caller 𝓢.W 1 Bool :=
  ((𝓢.run fun k => x.getD k false).shown fun z => enc (List.ofFn z)).map fun z => (List.ofFn z).headD false

/-- On the input `x`, Hadamard gates generate the fair bits `ω`, and the circuit follows the text `t x ω`. -/
@[expose] def following {a len : ℕ} (t : (Fin a → Bool) → (Fin len → Bool) → Alg bitSig Bool) : Construction :=
  fun _ _ 𝓢 _ _ 𝓢' => ∃ (r : ℕ) (C : ∀ ⦃a o⦄ (𝓢 : Socket a o), _ → _ → Caller 𝓢.W r Bool),
    (∀ x ω, (t x ω).Reversed (firstBit 𝓢) (C 𝓢 x ω)) ∧
    purification (fun _ _ 𝓢 x => ((Caller.of (.coins len)).bind (C 𝓢 x)).map fun z (_ : Fin 1) => z) 𝓢 𝓢'

/-- The distinguisher `𝒟` on the grid point that `x` spells: it draws `s` and runs `𝒟₀` on `[B y + A s]`. -/
@[expose] def feedText (q g : ℕ) (B : RatMatrix m m) (A : Matrix (Fin m) (Fin n) ℤ) (p j : ℕ)
    (x : Fin (m * p) → Bool) (ω : Fin (n * j) → Bool) : Alg bitSig Bool := do
  let y ← .step [5, 2, 3] (fracVec (vecOfBits m p (2 ^ p) x))
  let s ← .step [5, 2, 4] (vecOfBits n j q ω)
  let By ← .step [5, 2, 5] (B *ᵥ y)
  let As ← .step [5, 2, 6] (A *ᵥ fun k => ((s k).val : ℤ))
  let sum ← .step [5, 2, 7] (By + fun i => (As i : ℚ))
  let b ← .step [5, 2, 8] (bracket g q sum)
  .ask (S := bitSig) (modBits b)

/-- The circuit `𝒟`. -/
@[expose] def feeding (q g : ℕ) (B : RatMatrix m m) (A : Matrix (Fin m) (Fin n) ℤ) (p j : ℕ) : Construction :=
  following (feedText q g B A p j)

/-- P03 Corollary 5.2: `B`, `p`, `j`, the reduced matrix and `τ² = α² q²` are computed, `𝒟` is written down, and the
algorithm `T B τ² δ p` of Theorem A is applied to it. -/
@[expose] def fixedText [Alphabet] (T : ∀ {n}, RatMatrix n n → ℚ → ℚ → ℕ → Printed (Option (RatVector n)))
    (q g : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (α2 δ : ℚ) : Printed (Option (Fin m → ℤ)) :=
  let S : Interface :=
    ⟨RatMatrix m m × UnaryNumber × UnaryNumber × Matrix (Fin m) (Fin n) ℤ × ℚ,
      fun _ => Option (RatVector m)⟩
  .calling (S := S) (do
    let y ← Alg.step [5, 2, 1] (qBasisQ q A, UnaryNumber.mk (fixP m q g α2 δ), UnaryNumber.mk (fixJ n q δ),
      reduceMod q A, α2 * q ^ 2)
    let d ← .ask (S := S) y
    .step [5, 2, 9] (d.map (scaleUp q))) fun (B, p, j, A', τ2) =>
      (T B τ2 (δ / 2) p.n).afterWriting [5, 2, 2] (feeding q g B A' p.n j.n)

/-- The bound in Corollary 5.2 for the size of the circuits on the input `x`, a call being one step; `e` is the degree
of the polynomial. -/
@[expose] def fixedSize {X : Type} [Enc X] (e : ℕ) (δ : ℚ) (x : X) : ℕ := ⌈1 / δ⌉₊ * ((bitsOf x).length + 2) ^ e

/-! ## Proof of Corollary 12.1 -/

variable {q : ℕ}

/-- The rows of `𝐀` are written in front of the input `x`, and the given circuit is run. -/
@[expose] def fixText (A : Matrix (Fin n) (Fin m) (ZMod q)) {a : ℕ} (x : Fin a → Bool) : Alg bitSig Bool := do
  let rows ← .step [12, 1, 3] (List.ofFn fun i => modBits (A i)).flatten
  .ask (S := bitSig) (rows ++ .ofFn x)

/-- The circuit with `𝐀` fixed. -/
@[expose] def fixing (A : Matrix (Fin n) (Fin m) (ZMod q)) (g : ℕ) : Construction :=
  following (a := m * Nat.clog 2 (g * q)) (len := 0) fun x _ => fixText A x

/-- The pair that a bit string spells. -/
@[expose] def unKey (n m q g : ℕ) (l : List Bool) : Keys n m q g :=
  (of fun i => vecOfBits m (Nat.clog 2 q) q fun k => (l.drop (i * (m * Nat.clog 2 q))).getD k false,
    vecOfBits m (Nat.clog 2 (g * q)) (g * q) fun k => (l.drop (n * (m * Nat.clog 2 q))).getD k false)

/-- A uniform bit `μ` is encrypted with the input as the key; the answer is whether the given circuit returns `μ`. -/
@[expose] def guessText (n m q : ℕ) (x : Fin (keyLen n m q 1) → Bool) (ω : Fin (m + 1) → Bool) : Alg bitSig Bool := do
  let k ← .step [12, 1, 5] (unKey n m q 1 (.ofFn x))
  let μ ← .step [12, 1, 6] (ω 0)
  let r ← .step [12, 1, 7] (Fin.tail ω)
  let v ← .step [12, 1, 8] (viewOf μ r k)
  let b ← .ask (S := bitSig) (viewBits v)
  .step [12, 1, 9] (b == μ)

/-- The circuit in the proof of part (b). -/
@[expose] def guessing (n m q : ℕ) : Construction := following (guessText n m q)

variable (H : Type) [Gates H] [Gates.Matrices H] [Enc H]

/-- This circuit is written down over the gates `H`; then `P` is applied to it. -/
@[expose] def afterGuessing {γ : Type} (n m q : ℕ) (P : Printed γ) : Printed γ :=
  let _ := Alphabet.of H
  P.afterWriting [12, 1, 4] (guessing n m q)

variable {γ : Type} (Q : Common.PolyOracleProgram) (e : ℕ) (α2 δ : ℚ) (bsq : ℕ)
  (t : Alg (Common.Ask (P02.End.SisInst n m q) fun _ => Fin m → ℤ) γ)

/-- Part (a): `β² = bsq` and `⌊β⌋` are computed; the queries of `t` for SIS with `‖z‖ ≤ β` are answered by the program
`Q` of Corollary 5.2 (for `δ/2`, with the degree `e`), which is stopped when its time bound is reached. The circuit with
`𝐀` fixed and the circuits of `Q` are written down over the gates `H`. -/
@[expose] def viaKeys (g : ℕ) : Printed γ :=
  .via (fun _ => P02.sisBd m bsq) ((Alg.step [12, 1, 1] (bsq, bsq.sqrt)).bind fun _ => t) fun A =>
    let x := (liftT A, q, g, α2, δ / 2)
    let _ := Alphabet.of H
    (Printed.clocked _ Q 0 x (fixedSize e (δ / 2) x) H).afterWriting [12, 1, 2] (fixing A g)

/-- Part (b), over the gates `H`. -/
@[expose] def viaViews : Printed γ := afterGuessing H n m q (viaKeys H Q e α2 δ bsq t 1)

/-! ## Search SVP -/

/-- P03 Section 5.1: `t` finds vectors that approximate the filtration by minima, and a shortest one is returned
(Section 1.2). The step has the mark of the unnumbered text of Section 5, where it is used. -/
@[expose] def thenShortest {S : Interface} {n : ℕ} (t : Alg S (Option (Fin n → RatVector n))) :
    Alg S (Option (RatVector n)) :=
  t.bind fun o => .step [5, 0, 4] (o.bind fun v => Common.shortest (.ofFn v))

/-! ## Remark 12.3, fifth and sixth sentence -/

/-- The number `max {m, ⌈2 n lg q⌉}` of samples. -/
@[expose] def padded (n m q : ℕ) : ℕ := max m (Nat.clog 2 (q ^ (2 * n)))

/-- The first `m` of `m'` samples, written as a key. -/
@[expose] def firstKey {m' : ℕ} (le : m ≤ m') (x : Common.Samples (ZMod q) (ZMod q) m' n) : Keys n m q 1 :=
  (.of fun j i => x.1 (i.castLE le) j, fun i => (x.2 (i.castLE le)).val)

/-- The given circuit is run on the first `m` samples. -/
@[expose] def onFirst {m' : ℕ} (le : m ≤ m') (x : Common.Samples (ZMod q) (ZMod q) m' n) : Alg runsSig (Option Bool) :=
  (Alg.ask (S := runsSig) (keyBits (firstKey le x))).bind fun l => .pure (some (l.headD false))

/-- Theorem 4.5 (b) in rank `n = k + 1`, with the oracle for SIS that [SSTX09] makes from the algorithm of [MM11] for
search LWE; the latter runs the distinguisher in the proof of Corollary 12.1 (b), whose advantage is `δ`. The
distinguisher and the unitary implementation are written down over the gates `H`. -/
@[expose]
def throughSis [P02.Reals] [Draw.Reals] [MM11.SFT] [Means] [P02.Prep.Angles] (k m q : ℕ) [MM11.Kernels q] [NeZero q]
    [NeZero (padded (k + 1) m q)] (α2 δ : ℚ) (z : RatMatrix k k × RatVector k) :
    Printed (Option (RatVector k)) :=
  let m' := padded (k + 1) m q
  let _ := Alphabet.of H
  afterGuessing H (k + 1) m q (P02.viaTest δ α2 (fun x => P02.runsP (onFirst (le_max_left ..) x))
    (P02.thmA₂ k m' q (P02.throughSq m' α2) (P02.throughProb (MM11.successProb m' q δ)) z))

end QL.P03
