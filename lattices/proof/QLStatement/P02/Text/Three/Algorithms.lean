/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Written
public import QLStatement.P02.Text.Three.Chained
public import QLStatement.Base.Tie.Guest.Passage
public import QLStatement.P02.Text.Three.Decoder
public import QLStatement.Base.Tie.Text.Chance

/-! TRUSTED; no machine here, except for its gates in `decoderIn` and `afterChain` and in `Rounding.RunBy`. Paper 2,
Sections 19 to 23 and Appendix B: the algorithms with the circuits that they generate around the given circuit. -/

public section

namespace QL.P02

open Matrix Alg Prep

/-! ## Lemma 19.4 and Algorithm 19.5 -/

section
variable {d : ℕ} {α : Type} (B : List (QVec d))

/-- One run of a circuit. -/
@[expose] def single (R : Trial α) : Script α := ⟨⟨Unit, fun _ => α⟩, .ask (S := ⟨Unit, fun _ => α⟩) (), fun _ => R⟩

/-- An algorithm that runs the given circuit on inputs of its choice. -/
@[expose] def runsP (t : Alg runsSig α) : Printed α := .calling t fun x _ _ 𝓢 s =>
  s = single (((𝓢.run fun k => x.getD k.1 false).trial 𝓢.zero).map List.ofFn)

/-- Lemma 19.4: the decoder with `j` runs that belongs to the algorithm `t`. -/
@[expose] def decoderOf {k l : ℕ} (j : ℕ) (t : Coset k l → Alg runsSig (Coefficients k)) :
    Construction := fun _ _ 𝓢 a' o' 𝓤 =>
  ∃ (w : ℕ) (_ : a' = k * l) (_ : o' = k * w) (𝓓 : Socket (k * l) (k * w)),
    HEq 𝓤 𝓓 ∧ Chain.Simulates 𝓓 𝓢 j (vecBits l) (coefOf k w) t

/-- The same decoder, which is written down in `v`: this record consists of a list of gates of the machine and of calls,
which is a circuit of Lemma 19.4 with the same classical computations whatever circuit is called, and of the number of
bits of a coefficient. The decoder applies these gates one by one, with copies of `𝓢` in the calls. They are NOT,
controlled NOT and Toffoli gates, which every set of gates as in Section 19.1 contains. -/
@[expose] def decoderIn {k l : ℕ} (v : BinaryTree) (t : Coset k l → Alg runsSig (Coefficients k)) : Construction :=
  fun a o 𝓢 a' o' 𝓤 => ∃ (j w ρ n r : ℕ) (work : _ → _ → Fin ρ → Bool) (blocks : _) (_ : a' = k * l) (_ : o' = k * w),
    let T : Common.Template := ⟨a' + o' + n, r, blocks⟩
    v = enc (T, UnaryNumber.mk w) ∧ Chained T j ∧ T.WellFormed a o ∧ T.Reads a' ∧ 𝓤 = Common.Template.socket 𝓢 T.steps ∧
    (∀ x, Chain.Replays (t x) j a o (coefOf k w) (work (vecBits l x))) ∧
    ∀ C : Common.QuantumCircuit, C.WellFormed → C.inputQubits = a → C.outputQubits = o →
      T.Carries C (chain (a' := k * l) C.socket j (k * w) work)

/-- A circuit of Lemma 19.4 with `j` runs, which belongs to the construction `B`, is written down in the printed line
`line`, over the gates of the machine; then `P` is applied to it. -/
@[expose] def _root_.QL.Printed.afterChain (P : Printed α) (line : List ℕ) (j : ℕ) (B : Construction) : Printed α :=
  @Printed.afterWriting (.of Crypto.Gate) _ P line B (Chained · j)

/-- The test `τ a`, which runs a given circuit with `a` input bits once, as a circuit. -/
@[expose] def testOf {k m q p : ℕ} (τ : ℕ → Query k m q p → Alg runsSig Bool) : Construction := fun a _ 𝓢 a' o' 𝓤 =>
  ∃ (_ : o' = 1) (𝓓 : Socket a' 1), HEq 𝓤 𝓓 ∧ (∀ y : Query k m q p, (Enc.bitsOf y).length ≤ a') ∧
    Chain.Simulates 𝓓 𝓢 1 (fun y i => (Enc.bitsOf y).getD i false) (· 0) (τ a)

variable [Means] [Series] [Turns] (n l : ℕ)

/-- Steps 2 and 3 for `τ² = τq` after the shift `x₀`; the given circuit is the decoder. The numbers `σᵢ²` and the
coefficients of the linear functions `aᵢ` of Lemma B.1 are recorded first. The error register has `W` qubits for each
coefficient, one more than the points in the support and the outputs of the decoder need, so that their differences
have distinct residues. The error of each rotation and each phase shift is at most `2^(-2n)` divided by their number. -/
@[expose] def stepsP (τq : ℚ) (x₀ : Coefficients B.length) : Printed (Coefficients B.length) := fun a o 𝓤 s =>
  ∃ (w W : ℕ) (_ : a = B.length * l) (_ : o = B.length * w)
    (𝓓 : Socket (B.length * l) (B.length * w)), HEq 𝓤 𝓓 ∧ w < W ∧ Roomy B n l τq (W - 1) ∧
    let e := 2 * n + Nat.clog 2 (turnCount B n l τq (2 * n))
    let run := single ((QS.steps x₀ 𝓓 (gaussianState B n l τq W (2 * n) e) e).trial 𝓓.zero)
    s = ⟨run.S, (Alg.step [19, 5, 2] (Klein.ortho (fineGram B l) τq)).bind fun _ =>
      run.text.bind fun c => .step [19, 5, 3] (QS.centeredCoset c), run.circuit⟩

/-- P02 Algorithm 19.5, P03 Algorithm 2.5, in the version of Appendix B.1, for `s² = sq` and `r² = rq`; `τ = 1 / (2
r)`. -/
@[expose] def qsampleP [Draw.Reals] (sq rq : ℚ) : Printed (Coefficients B.length) :=
  let S : Interface := ⟨Coefficients B.length, fun _ => Coefficients B.length⟩
  .calling (S := coinSig ⊞ S) ((drawG B l (sq - 1 / (4 * rq)) (2 * n)).inl.bind fun x₀ => (Alg.ask (S := S) x₀).inr)
    (Sum.rec .toss (stepsP B n l (1 / (4 * rq))))

end

/-! ## Algorithm 22.1 and Proposition 22.2 -/

section
variable {K : Type} [Field K] [LinearOrder K] [FloorRing K] [Enc K] {S : Interface} {n k m q p : ℕ}

/-- The homomorphism `𝖺(q⁻¹ B j) = j mod q`. -/
@[expose] noncomputable def labQ (B : List (QVec n)) (q : ℕ) (z : QVec n) : Fin B.length → ZMod q :=
  fun j => ((q * coords B z j).num : ZMod q)

/-- The procedures for discrete Gaussian samples and the quantum step. -/
structure Gauss (S : Interface) (K : Type) (n k m q r : ℕ) : Type 1 where
  /-- a sample from `D_(X, r)`, drawn with the basis `B` -/
  onX : K → Alg S (Coefficients r)
  /-- a sample from `D_(𝔾, s)`, for `lg R` and `s` -/
  onG : ℕ → K → Alg S (Coefficients r)
  /-- the circuit of the decoder `Dec_ω` in some written form, for `lg R`, `ϱ` and `ω` -/
  write : ℕ → K → Omega K n k m q → BinaryTree
  /-- `QSample(U, s, r)`, for `lg R`, the decoder `U = Dec_ω` (`ϱ`, `ω` and what was written), `s` and `r²` -/
  qs : ℕ → K → Omega K n k m q → BinaryTree → K → K → Alg S (Coefficients r)

/-- An output: vectors of `X`, a vector with the label (Nearly orthogonal vector), or `⊥`. -/
abbrev IterOut (K : Type) (n : ℕ) : Type := Option (List (QVec n) ⊕ (Fin n → K))

/-- Methods for successive minima and for a shortest nonzero vector of the dual lattice [MV10]. -/
class Minimal where
  minima : ∀ r d, (Common.SMPIn r 1 d).Method
  dual {n : ℕ} (B : List (QVec n)) : QVec n
  dual_spec {n : ℕ} (B : List (QVec n)) : B ≠ [] → Indep B →
    (Common.SVPIn _ 1 n).IsSolution (rowsOf (dualL B))ᵀ (dual B)

/-- Linearly independent vectors whose norms are the successive minima. -/
@[expose] def exactMinima [Minimal] (B : List (QVec n)) : List (QVec n) :=
  List.ofFn ((Common.SMPIn B.length 1 n).run (h := Minimal.minima ..) (rowsOf B)ᵀ)

namespace Iter

variable (I : Iter K n) (q)

/-- The data of Section 21. -/
noncomputable abbrev setup : Setup K n I.B.length q := ⟨I.A, I.α, I.δ, I.B, labQ I.B q⟩

variable {q} (D : Draws S K k m q p) (G : Gauss S K n k m q I.B.length)

/-- The sampler of a round; `U` consists of `ϱ_(i-1)`, `ω` and the written circuit, if `i ≥ 1`. -/
@[expose] noncomputable def sampler (U : Option (K × Omega K n k m q × BinaryTree)) (σ : K) : Alg S (QVec n) :=
  (U.elim (G.onX (q * σ)) fun U => G.qs (I.lgR q) U.1 U.2.1 U.2.2 ((I.setup q).s U.1) ((q * σ) ^ 2)).bind fun y =>
    .step [22, 1, 0, 2] ((q : ℚ)⁻¹ • xptQ I.B y)

/-- The end of step 3 in the last round. -/
@[expose] noncomputable def finish (ω : Omega K n k m q) : Alg S (IterOut K n) :=
  let s := (I.setup q).s I.ϱ
  (Alg.step [22, 1, 3, 0] (G.write (I.lgR q) I.ϱ ω)).bind fun U =>
  (keepShort ((G.qs (I.lgR q) I.ϱ ω U s (2 / s ^ 2)).bind fun y => .pure (xptQ I.B y)) (2 * n / s ^ 2) I.B.length
    I.runs).bind fun V => .step [22, 1, 3] (if V.length < I.B.length then none else some (.inl V))

/-- Round `i`; `fin` is the end of step 3 in the last round. -/
@[expose] noncomputable def roundAt (fin : Omega K n k m q → Alg S (IterOut K n)) (i : ℕ)
    (U : Option (K × Omega K n k m q × BinaryTree)) : Alg S (Option (K × Omega K n k m q × BinaryTree) ⊕ IterOut K n) :=
  (Alg.step [22, 1, 1] (I.rho q i)).bind fun ϱ =>
  ((I.setup q).round D (I.sampler G U) (G.onG (I.lgR q) ((I.setup q).s ϱ)) (I.lgR q) ϱ (I.ε₀ q) I.tests).bind fun
  | .inr x => ((I.setup q).direction D (I.sampler G U) x.1 x.2 I.sigmaUp (I.ε₀ q)).bind fun a =>
    .pure (.inr (some (.inr a)))
  | .inl ω => if i + 1 = I.rounds q then (fin ω).bind fun o => .pure (.inr o) else
    (Alg.step [22, 1, 3, 0] (G.write (I.lgR q) ϱ ω)).bind fun U => .pure (.inl (some (ϱ, ω, U)))

/-- The dual basis, which gives `𝔾`, and the numbers are recorded; then the rounds. -/
@[expose] noncomputable def iterateWith (fin : Omega K n k m q → Alg S (IterOut K n)) : Alg S (IterOut K n) :=
  (Alg.step [22, 1, 0, 0] (dualL I.B, (I.α, I.ε, I.ϱ),
    [I.A.χ₀, I.A.h, I.A.τ, I.A.top, I.floor, I.sigmaUp, I.rhoUp], [I.count, I.tests, I.runs])).bind fun _ =>
  (Alg.step [22, 1, 0, 1] (I.r₀ q, I.rounds q, I.ε₀ q, I.lgR q, I.f₀)).bind fun _ =>
  (forEachUntil (List.range (I.rounds q)) none (I.roundAt D G fin)).bind fun r => .pure (r.elim (fun _ => none) id)

/-- P02 Algorithm 22.1. -/
@[expose] noncomputable def iterate : Alg S (IterOut K n) := I.iterateWith D G (I.finish G)

/-- The algorithm of Proposition 22.2 if (22.1) fails. -/
@[expose] def small [Minimal] : Alg S (IterOut K n) :=
  (Alg.step [22, 2, 2] (exactMinima I.B)).bind fun v => (Alg.step [22, 2, 3] (Minimal.dual I.B)).bind fun y =>
    .step [22, 2, 4]
      (if (2 * n * I.ϱ / I.α) ^ 2 < (normSq (v.getLastD 0) : K) then some (.inr (toK y)) else some (.inl v))

/-- The algorithm of Proposition 22.2. -/
@[expose] noncomputable def short [Minimal] : Alg S (IterOut K n) := whether [22, 2, 1] I.Large (I.iterate D G) I.small

/-- The same with the change of step 3 in the proof of Proposition 23.1: the empty list is returned. -/
@[expose] noncomputable def classical [Minimal] : Alg S (IterOut K n) :=
  whether [22, 2, 1] I.Large (I.iterateWith D G fun _ => .step [23, 1, 1] (some (.inl []))) I.small

end Iter

end

/-! ## Appendix B.2: the finite-precision versions -/

variable {n k m q p r : ℕ}

/-- Calls to the quantum step: `lg R`, the decoder (`ϱ`, `ω` and the written circuit), `s` and `r²`. -/
@[expose, reducible] def stepSig (n k m q r : ℕ) : Interface :=
  ⟨UnaryNumber × ℚ × Omega ℚ n k m q × BinaryTree × ℚ × ℚ, fun _ => Coefficients r⟩

/-- Random bits, runs of the test, and the quantum step. -/
abbrev finSig (n k m q p r : ℕ) : Interface := (coinSig ⊞ testSig k m q p) ⊞ stepSig n k m q r

/-- The input with the precision of Proposition B.2. -/
abbrev Par.job (P : Par) (B : List (QVec n)) (ϱ : ℚ) : Job n := ⟨P, B, ϱ, precOf P.p P.ε ϱ B⟩

/-- What the changes (i)–(iv) leave open: the numbers, and the procedures that draw the samples from random bits. -/
structure Choices (k m q r : ℕ) : Type 1 extends Figures, Lots (Alg coinSig) k m q r

/-- Choices for each input. -/
class Rounding : Type 1 where
  choices : ∀ {n} (J : Job n), Choices J.k J.m J.q J.B.length

/-- With fair bits, the procedures `t` have the laws `μ`. -/
@[expose] def Lots.Draw (t : Lots (Alg coinSig) k m q r) (μ : Lots PMF k m q r) : Prop :=
  let law {α : Type} (t : Alg coinSig α) := t.Distributed (.fresh fun n => .uniformOfFintype (Fin n → Bool))
  (∀ h, law (t.factor h) (μ.factor h)) ∧ (∀ χ, law (t.noise χ) (μ.noise χ)) ∧ law t.bit μ.bit ∧
    law t.rerand μ.rerand ∧ (∀ r, law (t.onX r) (μ.onX r)) ∧ ∀ l s, law (t.onG l s) (μ.onG l s)

/-- The choices have the numbers and the laws `R`. -/
@[expose] def Rounding.Makes [Rounding] (R : Precision) : Prop := ∀ {n} (J : Job n), J.Ok →
  (Rounding.choices J).toFigures = R.figures J ∧ (Rounding.choices J).toLots.Draw (R.laws J)

/-- The samples are drawn by runs of the programs `W`. -/
@[expose] def Rounding.RunBy [Rounding] (W : Makers) : Prop := ∀ {n} (J : Job n), J.Ok →
  let run {A β : Type} [Enc A] [Enc β] (P : Common.PolyOracleProgram) (u : ℕ) (a : A) (t : Alg coinSig β) :=
    ∃ t₀ d, P.RunAlone (J.told + u) (J.written, a) t₀ ∧ t = t₀.bind fun o => .pure (o.getD d)
  let t := Rounding.choices J
  (∀ h, run W.factor ⌈h⌉₊ h (t.factor h)) ∧ (∀ χ, run W.noise 0 χ (t.noise χ)) ∧ run W.bit 0 () t.bit ∧
    run W.rerand 0 () t.rerand ∧ (∀ r, run W.onX 0 r (t.onX r)) ∧ ∀ l s, run W.onG l (l, s) (t.onG l s)

/-- The changes (i), (ii) and (iv): the samples are drawn by the algorithms of Fact A.1 (a) and Lemma A.2. A residue is
drawn with some precision `p`. The numbers `χ'` (for `χ̂`) and `f a` (for `μ̂ = a / 2^(p₁)`) only exist here; `Makes`
and `Allowed` in `Rounded` say which they are. -/
@[expose] def Rounding.ByDraws [Rounding] [Draw.Reals] : Prop := ∃ _ : ∀ x : ℚ, HasApp (Draw.cdf x), ∀ {n} (J : Job n),
  let t := Rounding.choices J
  (∀ r, t.onX r = Draw.kleinZ (gramL J.B) 0 (r ^ 2) J.j) ∧
  (∀ l s, t.onG l s = drawG J.B l (s ^ 2) J.j) ∧ t.bit = ((Draw.flips 1).bind fun x => .pure (x 0)) ∧
  (∃ p, t.rerand = (tab fun _ => tab fun _ => Draw.unifMod J.q p).bind fun a =>
    (tab fun _ => Draw.unifMod J.q p).bind fun z => .pure (.of J.B.length a z)) ∧
  (∀ χ, ∃ χ', t.noise χ = (Draw.cont J.j).bind fun x => .pure (χ' * x)) ∧
  ∃ f : ℕ → ℚ, ∀ h, t.factor h = (Draw.unif (h.num.toNat * 2 ^ J.j) J.j).bind fun x => .pure (f (x / h.den))

namespace Job

variable (J : Job n)

/-- The interface. -/
abbrev Sig : Interface := finSig n J.k J.m J.q J.p J.B.length

/-- The calls to the quantum step. -/
abbrev Step : QL.Interface := stepSig n J.k J.m J.q J.B.length

variable [Rounding]

/-- The choices for this input. -/
abbrev choices : Choices J.k J.m J.q J.B.length := Rounding.choices J

/-- The input of Iterate. -/
abbrev iter : Iter ℚ n := J.iterWith J.choices.toFigures

/-- The data of Section 21. -/
noncomputable abbrev setup : Setup ℚ n J.B.length J.q := J.iter.setup J.q

/-- The random choices of Section 21. -/
@[expose] def draws : Draws J.Sig ℚ J.k J.m J.q J.p where
  factor h := (J.choices.factor h).inl.inl
  noise χ := (J.choices.noise χ).inl.inl
  bit := J.choices.bit.inl.inl
  rerand := J.choices.rerand.inl.inl
  run y := (ask (S := testSig J.k J.m J.q J.p) y).inr.inl

/-- A way to write the circuits of the decoders. -/
abbrev Drafts : Type := ℕ → ℚ → Omega ℚ n J.k J.m J.q → BinaryTree

/-- The discrete Gaussian samples; the quantum step is called. -/
@[expose] def gauss (write : J.Drafts := fun _ _ _ => .nil) : Gauss J.Sig ℚ n J.k J.m J.q J.B.length where
  write := write
  onX r := (J.choices.onX r).inl.inl
  onG l s := (J.choices.onG l s).inl.inl
  qs l ϱ ω U s r := (ask (S := J.Step) (⟨l⟩, ϱ, ω, U, s, r)).inr

/-- The finite-precision version of the algorithm of Proposition 22.2. -/
@[expose]
noncomputable def short [Minimal] (write : J.Drafts) : Alg J.Sig (IterOut ℚ n) := J.iter.short J.draws (J.gauss write)

/-- The same with the change of step 3 in the proof of Proposition 23.1. -/
@[expose] noncomputable def classical [Minimal] : Alg J.Sig (IterOut ℚ n) := J.iter.classical J.draws J.gauss

variable [Means] [Series] [Turns] (τ : Query J.k J.m J.q J.p → Alg runsSig Bool)

/-- The quantum step: QSample for the decoder `Dec_ω` of Lemma 19.4 that was written down, whose test `τ` runs the given
circuit. -/
@[expose] def stepP [Draw.Reals] (x : J.Step.Query) : Printed (Coefficients J.B.length) :=
  (qsampleP J.B n x.1.n (x.2.2.2.2.1 ^ 2) x.2.2.2.2.2).after (decoderIn x.2.2.2.1 fun c =>
    ((J.setup.decode J.p x.1.n x.2.1 x.2.2.1 c).bind fun r => .pure r.1).subst τ)

/-- The algorithm of Proposition 22.2 with its circuits. -/
@[expose] def shortP [Draw.Reals] [Minimal] : Printed (IterOut ℚ n) := fun _ _ 𝓢 s => ∃ write,
  Printed.calling (J.short write) (Sum.rec (Sum.rec .toss fun y => runsP (τ y)) (J.stepP τ)) 𝓢 s

end Job

end QL.P02
