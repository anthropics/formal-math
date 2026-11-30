/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.OnTape
public import QLStatement.P03.Text.Two.Turns
public import QLStatement.P03.Text.One.ThmA
public import QLStatement.P03.Text.Two.Levels
public import QLStatement.Base.Routines.Sockets

/-! TRUSTED. Paper 3, Section 16 and Remark 18.7: the algorithms with their circuits. -/

public section

namespace QL.P03

open P02 QL.Common

namespace Svp

variable {n : ℕ} (γ T : ℚ) (B : QMat n)

/-- A run of the given circuit, which has `a` input qubits, on the basis `M`. -/
@[expose] noncomputable def run (a : ℕ) (M : QMat (n + 1)) : Alg runsSig (Option (QVec (n + 1))) :=
  (runCircuit a reading M).bind fun y => .pure (clip (bound γ M) y)

/-- The decoder that Lemma 2.4 constructs from the decoding algorithm; it is written down in `v`. Its gates outside the
calls are classical reversible gates; in all forms the record names them as gates of the machine. -/
@[expose]
def decoder (v : BinaryTree) : Construction := fun a _ 𝓢 => decoderIn v (fun c => (decode γ T B c).subst (run γ a)) 𝓢

/-- The algorithm of P03 Proposition 16.1. The circuit `𝓓` of the decoder has seven calls. -/
@[expose] def printed [Means] [Prep.Series] [Turns] [Draw.Reals] (j : ℕ) :
    Printed (Option ((Fin j → QVec n) ⊕ QVec n)) :=
  fun _ _ 𝓢 s' => ∃ (𝓓 : Template) (w : ℕ), 𝓓.calls = 7 ∧ let v := enc (𝓓, UnaryNumber.mk w)
  Printed.within (f := fun t => (Alg.step [16, 1, 1] (params γ T B)).bind fun _ => t) (.calling (search γ T B j v)
    (Sum.rec (fun q => .asking (bound γ) (.ask q)) fun _ =>
      (qsampleP (cols B) n (lgR γ T B) (s n γ T ^ 2) (2 / s n γ T ^ 2)).after (decoder γ T B v))) 𝓢 s'

end Svp

/-- Runs of the given test on a string of bits. -/
abbrev testSig : Interface := askSig (List Bool) fun _ => Bool

/-- The given circuit is run on `x`; then qubits hold its output. The answer is the first output bit. -/
@[expose] noncomputable def runBits {a o : ℕ} (𝓢 : Socket a o) (x : List Bool) : Caller 𝓢.W 1 (Option Bool) :=
  ((𝓢.run fun k => x.getD k false).shown fun z => enc (List.ofFn z)).map fun z =>
    if x.length ≤ a then (List.ofFn z).head? else none

/-- With the coins `ω`, an input of the test is computed by `t`, and the test is run on it. -/
@[expose] def testOn {I : Type} [Enc I] (t : Alg coinSig I) (ω : List Bool) : Alg testSig Bool :=
  (t.hosted Alg.tape ω).compute.bind fun r =>
    r.elim (.pure false) fun y => (Alg.ask (S := testSig) (bitsOf y.1)).bind fun z => .pure (z == some true)

/-- On the input `b`, Hadamard gates generate enough coins for `t b`; the computation is a reversible circuit. -/
@[expose] def testing {N : ℕ} {I : Type} [Enc I] (t : (Fin N → Bool) → Alg coinSig I) : Construction :=
  fun _ _ 𝓢 _ _ 𝓢' => ∃ (len r : ℕ) (C : ∀ ⦃a o⦄ (𝓢 : Socket a o), _ → (Fin len → Bool) → Caller 𝓢.W r Bool),
    (∀ b ω, ((t b).onTape (.ofFn ω)).isSome ∧ (testOn (t b) (.ofFn ω)).Reversed (runBits 𝓢) (C 𝓢 b ω)) ∧
    purification (fun _ _ 𝓢 b => ((Caller.of (.coins len)).bind (C 𝓢 b)).map fun z (_ : Fin 1) => z) 𝓢 𝓢'

/-- The procedures of Lemma 3.3: approximations of `ln (2/δ)`, and the comparison of the output of the solver with the
remaining samples. -/
class TestMeans where
  lg (δ : ℚ) : HasApp (Real.log (2 / δ))
  test {k N q p : ℕ} (α : ℚ) : Query k N q p → (Fin k → ZMod q) → Bool
  near {k N q p : ℕ} (α : ℚ) : ChangeCos α (test (k := k) (N := N) (q := q) (p := p) α)

/-- The procedures that approximate real numbers, in Part 1, in Lemma 3.3 and in this section. -/
class LevelMeans where
  one : Reals
  means : Means
  series : Prep.Series
  draw : Draw.Reals
  cdf (x : ℚ) : HasApp (Draw.cdf x)
  parameters : Lv.Apx
  tests : TestMeans

attribute [instance_reducible, instance low] LevelMeans.one LevelMeans.means LevelMeans.series LevelMeans.draw
  LevelMeans.cdf LevelMeans.parameters LevelMeans.tests

/-- The circuits for the rotations and phase shifts, and the gates over which circuits are written down. -/
class Circuits : Type 1 where
  turns : Turns
  gates : Alphabet

attribute [instance_reducible, instance] Circuits.turns Circuits.gates

/-- Circuits over `A` for the rotations and phase shifts that are written in polynomial time. -/
abbrev QuickTurns (A : Alphabet) : Type := {τ : Turns // @Turns.Quick A.G _ _ _ τ}

/-- `Φ` holds for some such circuits, when circuits are written down over `A`. -/
abbrev WithCircuits (A : Alphabet) (Φ : ∀ [Circuits], Prop) : Prop := ∃ τ : QuickTurns A, @Φ ⟨τ, A⟩

namespace Lv

variable [LevelMeans] [Circuits] (P : Lv) (k p₀ : ℕ) {n k' q : ℕ} (B : QMat n) (T : ℚ)

section
variable (p : ℕ) (o : OverData n k' q)

/-- The circuit that «uses `x` only as a control»: its input register holds `x`, in `b` qubits, and the grid point. -/
@[expose] def embTest (χ : ℚ) (b : ℕ) : Construction := testing fun y : Fin (b + (n + 1) * p) → Bool =>
  inEmb o.1 o.lab (P.σ T) χ p k P.m p₀ B ((reading (true :: .ofFn y)).getD 0)
    (vecOfBits (n + 1) p _ (y ∘ .natAdd b))

/-- The circuit `𝒟_(x,χ)`: the bits of `x` are written into the input register. -/
@[expose] def embAt (y : QVec n × ℚ) : Construction := fun _ _ 𝓣 a o' 𝓢 => let x := bitsOf y.1
  ∃ 𝓓 : Socket (x.length + a) o', P.embTest k p₀ B T p o y.2 x.length 𝓣 𝓓 ∧ 𝓢 = 𝓓.fixed x.get

/-- `Find(x, χ)`: a basis of `Λ(x)` is computed and the circuit `𝒟_(x,χ)` is written down; then the runs of the
algorithm of Theorem A for them, the width `1/√2` and the advantage `δ/(4m)`. -/
@[expose] def onEmb (y : QVec n × ℚ) : Printed (Option (QVec (n + 1))) := let M := lamBasis B (P.σ T) y.2 y.1
  .within (f := fun t => (Alg.step [16, 3, 8] M).bind fun _ => t) <|
    ((thmA M (1 / 2) P.gain p).within (P.find B T y.1 y.2)).afterWriting [16, 3, 10] (P.embAt k p₀ B T p o y)

/-- The circuit `𝒟'_(ū,χ)` is written down; then the runs of the algorithm of Theorem A for it, `B`, the width `σ/2` and
the advantage `δ/(4m)`. -/
@[expose] def onTorus (y : QVec n × ℚ) : Printed (Option (QVec n)) :=
  ((thmA B (P.σ T ^ 2 / 4) P.gain p).within (P.findShort B T)).afterWriting [16, 3, 11]
    (testing fun b => inTorus o.1 o.lab (P.σ T) y.2 p k P.m p₀ B y.1 (vecOfBits n p _ b))

/-- The decoding algorithm with subroutine `𝒯`. -/
@[expose] def decodes (c : Coset (cols B).length (P.lgR B T)) : Printed (Coefficients (cols B).length) :=
  .calling ((P.decode B T p c).bind fun r => .pure r.1) (P.onEmb k p₀ B T p o)

/-- The procedure of Corollary 2.7 for the given decoder. -/
@[expose] def sampling : Printed (Option (List (QVec n))) :=
  .calling (collect (cols B) P.nb (P.s2 T) n (54 * (n + 5)) (.ask (S := onceSig _) ()))
    fun _ => qsampleP (cols B) P.nb (P.lgR B T) (P.s2 T) (2 / P.s2 T)

/-- The algorithm `ℛ`, for the overlattice `o`; `Q` is the procedure of Corollary 2.7 for the decoder. -/
@[expose] def transfers (Q : Printed (Option (List (QVec n)))) :
    Printed (Option (TransA ⟨n, B, T⟩)) :=
  .calling (P.levels B T p) (Sum.rec .toss (Sum.rec (P.onEmb k p₀ B T p o)
    (Sum.rec (P.onTorus k p₀ B T p o) fun _ => Q)))

end

/-- The algorithm `ℛ` with the bounds `A`, `H`; `over` computes the overlattice `o`, and `Q o` is the
procedure of Corollary 2.7 for the decoder. -/
@[expose] def printedBy (A H : ℝ) (over : Alg noInterface (OverData n k' q))
    (Q : OverData n k' q → Printed (Option (List (QVec n)))) : Printed (Option (TransA ⟨n, B, T⟩)) :=
  .calling (opening (area (fam (cols B)) (Real.logb 2 T) ≤ A ∧ height (fam (cols B)) (Real.logb 2 T) ≤ H) over
    (P.params B T (P.prec B T k p₀))) fun y => P.transfers k p₀ B T (P.prec B T k p₀) y.1 (Q y.1)

/-- The algorithm of P03 Theorem 16.3: the decoder is the unitary implementation of the decoding algorithm, which is
written down before the procedure of Corollary 2.7; its copies of `𝒯` act on a fixed register. -/
@[expose] def printed (A H : ℝ) (over : Alg noInterface (OverData n k' q)) : Printed (Option (TransA ⟨n, B, T⟩)) :=
  P.printedBy k p₀ B T A H over fun o =>
    (P.sampling B T).afterWriting [16, 3, 12] (decoding (P.decodes k p₀ B T (P.prec B T k p₀) o))
      (Universal.OnFixed ·.steps)

/-- The decoding algorithm as one algorithm with the input `(B, t, x)`; it halts immediately if a bound is exceeded. -/
@[expose] def decodesAll (A H : ℝ) (over : Alg noInterface (OverData n k' q)) (c : Coset (cols B).length (P.lgR B T)) :
    Printed (Coefficients (cols B).length) :=
  .within (f := fun t => t.bind fun o => .pure (o.getD 0)) <|
    .calling (opening (area (fam (cols B)) (Real.logb 2 T) ≤ A ∧ height (fam (cols B)) (Real.logb 2 T) ≤ H) over
      (P.params B T (P.prec B T k p₀))) fun y =>
      (P.decodes k p₀ B T (P.prec B T k p₀) y.1 c).within fun t => t.bind fun v => .pure (some v)

variable (q) (x : TransQ)

/-- Theorem 16.3, for `q = 2^l`: the overlattice is that of Proposition 15.6. -/
@[expose] def forPowers (l : ℕ) : Printed (Option (TransA x)) :=
  P.printed k p₀ x.2.1 x.2.2 (k * l - P.nb) l (overText (min k x.1) q l (cols x.2.1) x.2.2)

/-- Remark 18.7, for all moduli. -/
@[expose] def forModuli : Printed (Option (TransA x)) :=
  P.printed k p₀ x.2.1 x.2.2 (k * Real.logb 2 (q / P.nb)) (Real.logb 2 (q / P.nb))
    (modText k (min k x.1) q (cols x.2.1) x.2.2)

/-- An input `(B, 2^t)` and a coset. -/
abbrev Coded : Type := Σ x : TransQ, Coset (cols x.2.1).length (P.lgR x.2.1 x.2.2)

/-- One unitary implementation for `q = 2^l` and the inputs with `ok`: the first `bits` input qubits hold `(B, 2^t)` and
the next ones the coset; the output has `w x` bits for each coefficient. -/
@[expose] def decodingAll (l bits : ℕ) (ok : TransQ → Prop) (w : TransQ → ℕ) : Construction :=
  implementing (fun z : {z : P.Coded // ok z.1} =>
    (.ofFn fun i : Fin bits => (enc z.1.1).prefixCode.getD i false) ++
      .ofFn (vecBits (P.lgR z.1.1.2.1 z.1.1.2.2) z.1.2))
    (fun z y => coefOf _ (w z.1.1) fun i => y.getD i false) fun z => P.decodesAll k p₀ z.1.1.2.1 z.1.1.2.2
      (k * l - P.nb) l (overText (min k z.1.1.1) q l (cols z.1.1.2.1) z.1.1.2.2) z.1.2

/-- P03 Proposition 16.5: Proposition 16.4 is applied to the algorithm `R`, whose factors are replaced by rational
numbers. -/
@[expose] def spans (C : ℕ) (R : ∀ x, Printed (Option (TransA x))) (B : QMat n) : Printed (Option (Fin n → QVec n)) :=
  .calling ((Alg.step [16, 5, 1] (P.factor C, P.factor' C)).bind (.ask (S := askSig (ℚ × ℚ) fun _ => Fin n → QVec n)))
    fun g => .via (transBd g.1 g.2) (spansByTrans g.1 g.2 B) R

end Lv

end QL.P03
