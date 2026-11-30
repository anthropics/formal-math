/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Running
public import QLStatement.Cited.Reg09
public import QLStatement.Cited.Text.LWE.PRS17
public import QLStatement.Cited.PRS17
public import QLStatement.Base.Number.Written
public import QLStatement.Cited.Text.LWE.Reg09Circuit
public import QLStatement.Cited.Text.LWE.Reg09Gap

/-! TRUSTED. Programs that call given programs; the programs for [Reg09, Theorem 3.1] and [PRS17, Theorem 5.1,
Corollary 5.2] follow the printed algorithms. -/

public section

namespace QL

open Common Cryptography Process

/-- The quantum program `P` follows `A`, the gates of `C` standing in the place of the calls. -/
@[expose]
def Common.QuantumCircuit.Serves (C : QuantumCircuit) {α β : Type} [Enc α] [Enc β] (P : PolyQuantumProgram)
    (u : ℕ) (x : α) (A : Printed β) : Prop :=
  P.Follows C u x (A.within fun t => t.bind fun y => .pure (some y))

/-- The quantum program `P` follows `A`, whose calls go to the circuit for the runs `R` of given programs. -/
@[expose] def Common.Running {I O : Type} [Enc I] [Enc O] (R : I → Text outcomeSig (Option O)) {α β : Type} [Enc α]
    [Enc β] (P : PolyQuantumProgram) (u : ℕ) (x : α) (A : Printed β) : Prop :=
  QuantumCircuit.Serves ⟨0, 0, 0, []⟩ P u x (A.running R)

/-- A query to a test; a missing answer is read as «no». -/
@[expose] def putTest {I : Type} (x : I) : Text (functionInterface I (Option Bool)) Bool :=
  (put (S := functionInterface I (Option Bool)) x).bind fun b : Option Bool => ret (b.getD false)

namespace Reg09

/-- `Q₁` follows the algorithm `dgs` for `DGS`, `Q₂` follows Lemma 3.17 and `Q₃` the reduction of [GMSS99] and Lemma
3.20, both in front of `dgs`; `F P u x A` says that `P` follows `A`. The oracle of the quantum steps is the decoder `D`,
which runs the given circuit; `rd` reads its answers. The programs are given `z` beside the instance, `u` bounds
their time, and their draws are within `2^(-κ)` of those of the texts. -/
structure Follow {M : Type 1} (F : ∀ {α β : Type} [Enc α] [Enc β], M → ℕ → α → Printed β → Prop) {n : ℕ}
    {Ξ I O Z : Type} [Enc Ξ] [Enc I] [Enc O] [Enc Z] [Cosines] [StepMeans] (Q₁ Q₂ Q₃ : M) (u : ℕ) (z : Z)
    (rd : List Bool → Option O) (κ : ℕ) (D : Query n Ξ → RatVector n → Text (functionInterface I (Option O)) (Coef n))
    (dgs : RatMatrix n n → ℚ → Text (stepSig n Ξ) (Coef n)) : Prop where
  sample : ∀ B w, HasIndependentColumns B → 0 < w →
    F Q₁ u (z, B, w) (withSteps rd (1 / 2 ^ κ) D ((dgs B w).bind fun c => step [2009, 3, 1, 3] (point B c)))
  sivp : ∀ B, HasIndependentColumns B →
    F Q₂ u (z, B) (withSteps rd (1 / 2 ^ κ) D ((givpText B).answered (S := dgsSig n) (dgs B)))
  gap : ∀ B d, HasIndependentColumns B → 0 < d →
    F Q₃ u (z, B, d) (withSteps rd (1 / 2 ^ κ) D ((gapSvpText B d).answered (S := anySig n) fun x => dgs x.1 x.2))

/-- Nothing is assumed; proved for the gates `G` of every standard set (`GateSet.Standard`), on which the programs
depend. `FromCircuit` and `FromCircuits`; the programs follow the printed algorithms. The draws and the words for
missing gates have errors of `2^(-κ-1)` each, as in the other forms for a given circuit. The programs do not use the
number that bounds their time. -/
@[expose] def AsPrinted (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (Q₁ Q₂ Q₃ : QProg) : Prop :=
  (Q₁.Untold ∧ Q₂.Untold ∧ Q₃.Untold) ∧ FromCircuit G Q₁ Q₂ Q₃ ∧ FromCircuits G Q₁ Q₂ Q₃ ∧
  ∃ (_ : Density.Cnot G) (_ : Cosines) (_ : StepMeans), ∀ (n m q p k κ : ℕ) [NeZero q] (a : ℚ), 1 ≤ n → 0 < a →
    Follow (@QProg.FollowsOver G _ _ _ _ (2⁻¹ ^ (κ + 1))) (n := n) Q₁ Q₂ Q₃ (n + m + p + k + κ)
      (n, m, q, p, k, κ, a) reading (κ + 1) (fun x => decoderText m q p k κ a x.B x.ξ) (dgsText m q k κ a)

/-- The programs `P` reach the printed conclusions for the solvers `W n`, and they follow the printed algorithms, with
`n` repetitions; a call of the solver on the samples `s` is a run `R n s` of given programs, as `runs` says. The
number `n + m + p` only bounds the time: the programs compute it from their input. -/
@[expose] def ReachedBy [Cosines] [StepMeans] (P : PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram)
    {m q p : ℕ → ℕ} [∀ n, NeZero (q n)] (α : ℕ → ℝ) (a : ℕ → ℚ) (W : ∀ n, Solver n (m n) (q n) (p n))
    (runs : ∀ n, Samples (ZMod (q n)) (ZMod (2 ^ p n)) (m n) n → Text outcomeSig (Option (Secret n (q n))) → Prop) :
    Prop :=
  P.1.Untold ∧ P.2.1.Untold ∧ P.2.2.Untold ∧ ∃ R : ∀ _, _ → _, (∀ n s, runs n s (R n s)) ∧
    Reaches (fun _ => @PolyQuantumProgram.Returns) (fun n => n + m n + p n) (fun n => (n, m n, q n, p n, a n))
      (fun n => Setting (α n) (a n) (W n)) (· < ·) α (fun n => factor n (m n) (α n)) P.1 P.2.1 P.2.2 ∧
    ∀ n, 1 ≤ n → 0 < a n → Follow (@Running _ _ _ _ (R n)) (n := n) P.1 P.2.1 P.2.2 (n + m n + p n)
      (n, m n, q n, p n, a n) reading n (fun x => decoderText (m n) (q n) (p n) n n (a n) x.B x.ξ)
      (dgsText (m n) (q n) n n (a n))

/-- Nothing is assumed. The uniform form, for a solver that is a classical or a quantum (gates of the machine)
polynomial-time algorithm and uses polynomially many samples. The time is polynomial in the number `p n` of digits and
in the lengths of `q n` and `a n` too. The programs are made from the programs for the solver, and from nothing else:
`P` if it is classical, `Q` if it is quantum. -/
@[expose] def AsymptoticAsPrinted (P : Code → PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram)
    (Q : Code → Code → PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram) : Prop :=
  ∃ (_ : Cosines) (_ : StepMeans),
  ∀ (m q p : ℕ → ℕ) [∀ n, NeZero (q n)] (α : ℕ → ℝ) (a : ℕ → ℚ) (W : ∀ n, Solver n (m n) (q n) (p n)),
  let x := handed m q p a
  PolyBounded m →
    (∀ t : Code, t.Samples x (fun y => W y.1 y.2) → ReachedBy (P t) α a W fun n s => t.Draw (x ⟨n, s⟩)) ∧
    ∀ g f, QPTBy g f x (fun y => W y.1 y.2) → ReachedBy (Q g f) α a W fun n s => RunQ g f (x ⟨n, s⟩)

end Reg09

namespace PRS17

/-! ## Plain `LWE` -/

/-- Nothing is assumed; `G` as in `Reg09.AsPrinted`. Theorem 5.1 and Corollary 5.2, `FromCircuit` and `FromCircuits`;
the programs follow the printed algorithms. A missing answer of the circuit is read as «no». -/
@[expose] def AsPrinted (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (Q₁ Q₂ Q₃ : QProg) : Prop :=
  (Q₁.Untold ∧ Q₂.Untold ∧ Q₃.Untold) ∧ FromCircuit G Q₁ Q₂ Q₃ ∧ FromCircuits G Q₁ Q₂ Q₃ ∧
  ∃ (_ : Density.Cnot G) (_ : Reg09.Cosines) (_ : Reg09.StepMeans) (_ : ∀ t : ℚ, HasApp (Real.exp t)),
  ∀ (n m q p κ : ℕ) [NeZero q] (a : ℚ), 1 ≤ n → 0 < a →
    Reg09.Follow (@QProg.FollowsOver G _ _ _ _ (2⁻¹ ^ (κ + 1))) (n := n) Q₁ Q₂ Q₃ (n + m + p + κ) (n, m, q, p, κ, a)
      List.head? (κ + 1) (fun x y => (decoderText m q p κ a x.B x.ξ y).answered (S := distSig n m q p) putTest)
      (dgsText m q κ a)

/-- As `Reg09.ReachedBy`, for the tests `W n`. -/
@[expose] def ReachedBy [Reg09.Cosines] [Reg09.StepMeans] [∀ t : ℚ, HasApp (Real.exp t)]
    (P : PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram) {m q p : ℕ → ℕ} [∀ n, NeZero (q n)] (κ : ℕ → ℕ)
    (α : ℕ → ℝ) (a : ℕ → ℚ) (W : ∀ n, Test n (m n) (q n) (p n))
    (runs : ∀ n, Samples (ZMod (q n)) (ZMod (2 ^ p n)) (m n) n → Text outcomeSig (Option Bool) → Prop) : Prop :=
  P.1.Untold ∧ P.2.1.Untold ∧ P.2.2.Untold ∧ ∃ R : ∀ _, _ → _, (∀ n s, runs n s (R n s)) ∧
    Reg09.Reaches (fun _ => @PolyQuantumProgram.Returns) (fun n => n + m n + p n + κ n)
      (fun n => (n, m n, q n, p n, κ n, a n))
      (fun n => Setting (κ n) (α n) (a n) (W n)) (· ≤ ·) α (fun n => factor n (κ n) (α n)) P.1 P.2.1 P.2.2 ∧
    ∀ n, 1 ≤ n → 0 < a n → Reg09.Follow (@Running _ _ _ _ (R n)) (n := n) P.1 P.2.1 P.2.2
      (n + m n + p n + κ n) (n, m n, q n, p n, κ n, a n) reading (κ n)
      (fun x y => (decoderText (m n) (q n) (p n) (κ n) (a n) x.B x.ξ y).answered (S := distSig n (m n) (q n) (p n))
        putTest) (dgsText (m n) (q n) (κ n) (a n))

/-- Nothing is assumed. The uniform form, for an advantage of at least the inverse of a polynomial. The programs are
made from the programs for the test, and from nothing else: `P` if it is classical, `Q` if it is quantum. -/
@[expose] def AsymptoticAsPrinted (P : Code → PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram)
    (Q : Code → Code → PolyQuantumProgram × PolyQuantumProgram × PolyQuantumProgram) : Prop :=
  ∃ (_ : Reg09.Cosines) (_ : Reg09.StepMeans) (_ : ∀ t : ℚ, HasApp (Real.exp t)),
  ∀ (m q p κ : ℕ → ℕ) [∀ n, NeZero (q n)] (α : ℕ → ℝ) (a : ℕ → ℚ) (W : ∀ n, Test n (m n) (q n) (p n)),
  let x := Reg09.handed m q p a
  PolyBounded κ →
    (∀ t : Code, t.Samples x (fun y => W y.1 y.2) → ReachedBy (P t) κ α a W fun n s => t.Draw (x ⟨n, s⟩)) ∧
    ∀ g f, QPTBy g f x (fun y => W y.1 y.2) → ReachedBy (Q g f) κ α a W fun n s => RunQ g f (x ⟨n, s⟩)

end PRS17

end QL
