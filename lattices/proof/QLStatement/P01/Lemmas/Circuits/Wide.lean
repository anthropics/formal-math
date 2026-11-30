/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Pairs
public import QLStatement.P01.Lemmas.Circuits.Regev
public import QLStatement.P01.Text.One.Lists

/-! TRUSTED. Paper 1, Construction 28.3 and Proposition 28.4: for every unitary form of `𝒞` (`WideStaged`), and for the
circuit that a program writes without being given `𝒞₀` (`WideCircuit`): gates from a set `𝒢` as in Definition A.8, one
copy of `𝒞₀°` and one copy of its inverse. -/

public section

namespace QL

open Real in
/-- The hypotheses of Proposition 28.4 on the data; `A = H⁻¹ G` for the Gram matrix `H` of `⟨·,·⟩`. The last one is
(Width for radius `ϱ`). -/
structure IntLat.IsWideDraw (q : Ball.Wide) : Prop where
  rank : 1 ≤ q.m
  form : Matrix.PosDef q.G
  posDef : q.H.PosDef
  width_pos : 0 < q.sSq
  radius : 1 / 2 ≤ q.ϱ ∧ q.ϱ ≤ 1
  eps : SmallEps q.ε
  bits : leafCount (q.sSq • q.H, q.c, q.ε) ≤ q.bits
  width : let A : Matrix _ _ ℝ := (q.H⁻¹ * q.G.map (↑) : Matrix _ _ ℚ).map (↑)
    √A.trace + √(28 * log (2 / q.ε) * sSup (spectrum ℝ A)) ≤ q.ϱ * √(8 * π) * √q.sSq

open Crypto Matrix Staged Common Regev IntLat

/-- The data of Construction B.1, and the Gram matrix `H` of `⟨·,·⟩`, which the circuit `𝒞` of Construction 28.3
reads. -/
structure Ball.ListInput (s : Size) (β : ℕ) : Type extends StepInput s where
  H : Matrix (Fin s.m) (Fin s.m) ℚ
  short : leafCount H ≤ β

namespace Ball.ListInput

variable {s : Size} {β : ℕ}

instance : Enc (ListInput s β) := ⟨fun x => enc (x.toStepInput, x.H)⟩

variable (s) in
/-- The list in the output register of `𝒞₀`, which is a row of places of `b` qubits. A place that holds the point `z`
holds a one followed by the string of `z`, as in the output of Corollary 27.2; the other places are empty. -/
@[expose] noncomputable def points (b : ℕ) {o : ℕ} (y : Fin o → Bool) : List (Fin s.m → ℚ) :=
  (List.range (o / b)).filterMap fun k => reading (((List.ofFn y).drop (k * b)).take b)

variable (s) in
/-- The output register of `𝒞`: a qubit, which is zero for «none», and the coordinates of `M z`. -/
abbrev Answer : Type := ZMod 2 × Words s.m s.errWidth

/-- Construction 28.3, the answer of `𝒞` if `𝒞₀` returns `y`: the element of least norm, or «none». -/
@[expose] noncomputable def answer (b : ℕ) {o : ℕ} (x : ListInput s β) (y : Fin o → Bool) : Answer s :=
  (nearest x.H (points s b y)).elim 0 fun z => (1, s.scale z)

/-- `𝒞°` on the coset `t`: the circuit `𝒞₀°`; then the answer is computed, added to the output register, and
uncomputed (Convention A.9). -/
@[expose] noncomputable def choosing (b : ℕ) {a o : ℕ} (𝓢 : Socket a o) (x : ListInput s β) (t : Words s.m s.log) :
    Staged ((Answer s × (Fin o → Bool)) × (Fin 1 → 𝓢.W)) ((Answer s × (Fin o → Bool)) × (Fin 1 → 𝓢.W)) :=
  (guided fun _ => 𝓢.call (StepInput.word t)) ⨾
  beside (computing (x.answer b ·.2) (x.answer b ·.2) fun r => writes (fun p => (p.1 + r, p.2)) (·.1))

variable {G : Type} [Gates G] [Gates.Matrices G] (b : ℕ) (𝒞₀ : QuantumCircuit G) (x : ListInput s β)

/-- The circuit of Construction B.1 for `𝒞`, on its registers, the output registers of `𝒞` and `𝒞₀` and the other qubits
of `𝒞₀`. -/
@[expose] noncomputable def circuit [Means] :
    Staged (s.Regs × (Answer s × (Fin 𝒞₀.outputQubits → Bool)) × (Fin 1 → BitVec 𝒞₀.otherQubits))
    (s.Regs × (Answer s × (Fin 𝒞₀.outputQubits → Bool)) × (Fin 1 → BitVec 𝒞₀.otherQubits)) :=
  Step.circuit ⟨s, x.gram, x.c⟩ (x.choosing b 𝒞₀.socket) fun _ w => if w.1.1.1 = 0 then none else some w.1.1.2

end Ball.ListInput

open Ball in
/-- Proposition 28.4, for every unitary circuit `V` in the place of `𝒞°`, whether it calls `𝒞₀` (`WideCircuit`) or
contains it (Theorems 26.1 (b), 38.3 (c)). `μ t` is the distribution of the output of `𝒞₀` on the coset `t`; the
register for `z` holds all `z` with `b(z, z) ≤ 1`. -/
@[expose] def WideStaged [Means] : Prop :=
  ∀ (q : Wide) (μ : Words q.m q.step.log → PMF (List (Fin q.m → ℚ))), IsWideDraw q → q.m * leafCount q.G + 2 ≤ q.room →
    (∀ t, 1 - (q.ε : ℝ) ^ 2 / 2 ^ 8 ≤ (μ t).prob {l | ∀ z, z ∈ l ↔ z ∈ Decoder.errors q.G q.ϱ (q.step.target t)}) →
    ∀ (W : Type) [Fintype W] [DecidableEq W] [Zero W] (V : _ → Staged W W) out, (∀ t, Ket.IsUnitary (V t).mat) →
      (∀ t, (Trial.born (map (fun _ => 0) ⨾ V t) (out t)).HasLaw
        (((μ t).map (nearest q.H)).map (Option.map q.step.scale))) →
      let D := gaussianLaw fun y : Fin q.m → ℤ => (quad q.H⁻¹ (fun i => y i - q.c i) / q.sSq : ℚ)
      let U := q.step.circuit V out
      StateNear (fun p => (p.1.2.val, p.1.1, p.2)) (U.mat · 0) (besideZero fun y => √(D.real y)) q.ε ∧
      ∃ ν, (Trial.born (map (fun _ => 0) ⨾ U) (·.1.2.val)).HasLaw ν ∧ ν.totalVariation D ≤ q.ε ∧
        ∀ y ∈ ν.support, ∀ i, |y i| ≤ 2 ^ (3 * q.bits + 6)

open Ball in
/-- Proposition 28.4, for every circuit `𝒞₀` over any gates and every bound `β₁`; `A` is the Gram matrix of `b` and
`σ = s²`. The registers for points hold all `z` with `b(z, z) ≤ 1`. In the states, `|0⟩` includes the further input of
`𝒞₀`. The program writes the number of input qubits and the template. -/
@[expose] def WideCircuit [Means] (𝒢 : GateSet) (P : Prog Empty Empty) (C : ℕ) : Prop :=
  ∀ (G : Type) [Gates G] [Gates.Matrices G] [Gates.Lawful G] (𝒞₀ : QuantumCircuit G) (m β β₁ b : ℕ) (ε : ℚ),
    let s : Size := ⟨m, ε, β₁, Step.errBits β₁ (m * β + 2)⟩
    1 ≤ m → SmallEps ε → 𝒞₀.WellFormed → 𝒞₀.inputQubits = m * s.log →
    (b ≤ 𝒞₀.outputQubits → Nonempty (ListInput s β) →
      let N := (β + β₁ + 𝒞₀.outputQubits + 2) ^ C
      DeterministicTime P (UnaryNumber.mk m, UnaryNumber.mk β, UnaryNumber.mk β₁, ε, UnaryNumber.mk b,
        UnaryNumber.mk 𝒞₀.outputQubits) N fun T : ℕ × Template 𝒢.Gate =>
        T.2.size ≤ N ∧ T.2.calls = 2 ∧ T.2.Once ∧ T.2.Applies T.1 𝒞₀ bitsOf (fun x : ListInput s β => x.circuit b 𝒞₀)
          (fun p => qubits p.1.2 p.2.1.2 (p.1.1, p.2.1.1)) fun p => p.2.2 0) ∧
    ∀ (x : ListInput s β) (further : BitVec 𝒞₀.otherQubits) (A : Matrix (Fin m) (Fin m) ℤ) (σ ϱ : ℚ),
      leafCount (A, x.H, x.c, σ, ϱ, ε) ≤ β → IsWideDraw ⟨m, A, x.H, x.c, σ, ϱ, ε, β₁, m * β + 2⟩ → x.gram = σ • x.H →
      (∀ t, 1 - (ε : ℝ) ^ 2 / 2 ^ 8 ≤ (𝒞₀.lawFrom (StepInput.holding 𝒞₀ further) (StepInput.word t)).prob
        {y | ∀ z, z ∈ ListInput.points s b y ↔ z ∈ Decoder.errors A ϱ (s.target t)}) →
      let D := gaussianLaw fun y : Fin m → ℤ => (quad x.H⁻¹ (fun i => y i - x.c i) / σ : ℚ)
      let _ : Zero ((ListInput.Answer s × (Fin 𝒞₀.outputQubits → Bool)) × (Fin 1 → BitVec 𝒞₀.otherQubits)) :=
        ⟨((0, fun _ => false), fun _ => further)⟩
      StateNear (fun p => (p.1.2.val, p.1.1, p.2)) ((x.circuit b 𝒞₀).mat · 0) (besideZero fun y => √(D.real y)) ε ∧
      ∃ μ, (Trial.born (map (fun _ => 0) ⨾ x.circuit b 𝒞₀) (·.1.2.val)).HasLaw μ ∧ μ.totalVariation D ≤ ε ∧
        ∀ y ∈ μ.support, ∀ i, |y i| ≤ 2 ^ (3 * β₁ + 6)

end QL
