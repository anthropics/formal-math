/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Routines.Repeating
public import QLStatement.P02.Text.TwoRuns
public import QLStatement.Base.Tie.Guest.Clocked
public import QLStatement.Base.Tie.Text.Calls
public import QLStatement.Cited.Text.Lattice.Mic08

/-! TRUSTED. Paper 2, proof of Corollary 17.5: reductions among SVP, SIVP, SMP, SAP and CVP. -/

public section

namespace QL.P02.Five

open Matrix End Alg Common Rand

variable {n : ℕ}

/-- P02 Corollary 17.5, proof: a number `γ̂ ∈ [1, 2] · C N^(3/2) √(lg N) γ²`; Theorem B holds with `C = 2^32`. It is
recorded with the input of the reduction that uses it (`stopped`). -/
@[expose] def hatG (N : ℕ) (γ : ℚ) : ℚ := 2 ^ 32 * ((N ^ 3 * Nat.clog 2 N).sqrt + 1 : ℕ) * γ ^ 2

/-- A rational upper bound for `√n γ̂²`, where `γ̂` is taken for the dimension `n + 1`. -/
@[expose] def midG (n : ℕ) (γ : ℚ) : ℚ := n * hatG (n + 1) γ ^ 2

/-- P02 Corollary 17.5, proof: the orthogonal sum with pairwise orthogonal vectors that are longer than `c ‖b‖` for each
column `b`. -/
@[expose] noncomputable def pad {d k : ℕ} (c : ℚ) (B : RatMatrix d k) : RatMatrix d d :=
  ofCols (complete (cols B) (4 * (c ^ 2 * (∑ j, B.col j ⬝ᵥ B.col j + 1))))

variable [∀ r ν, (smithTask r ν).Method]

/-! ## Compositions of reductions -/

/-- The executions of `B`, with the output mapped by `f`. -/
@[expose] def _root_.QL.Behavior.mapOut {E α β : Type} (f : α → β) (B : Behavior E α) : Behavior E β :=
  fun l o => ∃ o', B l o' ∧ o = o'.map f

section
variable {E J V W : Type}

/-- The program of a cited reduction, and the exponents of a bound for the sizes of its queries and of the answers. -/
structure Timed : Type 1 where
  prog : PolyOracleProgram
  e : ℕ × ℕ

variable {α I : Type} [Enc α] [Enc I] [Enc J] [Enc V] [Enc W] (Q : Timed) (a : α)
  (t : Alg (askSig I fun _ => W) (Option V))

/-- The bound `N = 2^e₁ (|a| + 2)^e₂` for the sizes. -/
@[expose] def Timed.bound : ℕ := 2 ^ Q.e.1 * (leafCount a + 2) ^ Q.e.2

/-- The number of runs for a call: one more than the logarithm of the bound for the steps. -/
@[expose] def Timed.runs : ℕ := Nat.clog 2 (Q.prog.time (wordsOf a).length 0 + 1) + 1

/-- The reduction `t`, stopped («failure») at a query of more than `N` bits, which is not put, and at a call that is not
answered. -/
@[expose] def halting (N : ℕ) : Alg (askSig I fun _ => W) (Option V) :=
  (answered t).subst fun q =>
    tick.bind fun _ => if N < leafCount q then .pure none else ask (S := askSig I fun _ => W) q

/-- A query is passed on; an answer of more than `N` bits is no answer. (No coin is tossed.) -/
@[expose] def relayed (N : ℕ) (q : (Ask I fun _ => W).Query) :
    Alg (askSig I fun _ => W) ((Ask I fun _ => W).Answer q) :=
  tick.bind fun _ => match q with
  | .inl _ => .pure fun _ => false
  | .inr q => (ask (S := askSig I fun _ => W) q).bind fun o => .pure (clip N o)

variable (I V W) in
/-- The run of the program on `a`, stopped («failure») when it exceeds its bound for the steps. -/
@[expose] noncomputable def Timed.run : Alg (askSig I fun _ => W) (Option V) :=
  (Q.prog.clocked (fun _ : I => W) V 0 a).subst (relayed (Q.bound a))

variable (V) in
/-- The reduction on an input `a`. For a call `q` the query `s q` is formed and repeated, and the best answer that
passes the test is kept. Corollary 17.5 has no numbered steps: the mark `[17, 5, 1]` records the input of a run,
`[17, 5, 3]` a query, and `[17, 5, 2]`, `[17, 5, 4]` a choice among the vectors that Theorem B (b) returns. -/
@[expose] noncomputable def stopped (s : I → J) (test : I → W → Bool) (cost : I → W → ℚ) :
    Alg (Ask J fun _ => W) (Option V) :=
  (Alg.step [17, 5, 1] a).bind fun _ => (Q.run V W I a).subst fun q : I => (Alg.step [17, 5, 3] (s q)).bind
    fun x => best (Q.runs a) (test q) (cost q) (query x)

/-- The program tosses no coin and keeps its bound for the steps with every oracle. It executes `t`, up to the stop at
a query or an answer of more than `N` bits or a call without answer, if all answers that are given pass the test. If
all answers are solutions of `A`, then they pass the test and there is no such stop. -/
structure Timed.Reduces (A : Search I fun _ => W) (test : I → W → Bool) : Prop where
  noCoin : Q.prog.NoCoin 0 a
  halts : Q.prog.Halts 0 a
  executes : Q.prog.ExecutesOn 0 a (fun _ => Q.bound a) (fun q => {μ | ∀ o ∈ μ.support, ∀ y ∈ o, test q y})
    (halting t (Q.bound a)).inr
  solutions : ∀ q, t.Asked (fun q (o : Option W) => A.IsInstance q ∧ ∃ y ∈ o, A.IsSolution q y) q →
    leafCount q ≤ Q.bound a ∧ ∀ y, A.IsSolution q y → leafCount y ≤ Q.bound a ∧ test q y

/-- The executions of this text, for a program of the reduction `t` to `A`. -/
@[expose] def clocked (A : Search I fun _ => W) (s : I → J) (test : I → W → Bool) (cost : I → W → ℚ)
    (D : Display (Ask J fun _ => W) E) : Behavior E (Option V) := fun l r =>
  Q.Reduces a t A test ∧ (stopped V Q a s test cost).Shown D l r

/-- The coins of `D`; a query `x` behaves as `B x`, and the answer is read up to the size `bd x`. -/
@[expose]
def served {J' W' : Type} [Enc W'] (D : Display (Ask J fun _ => W) E) (bd : J' → ℕ) (B : J' → Behavior E (Option W')) :
    Display (Ask J' fun _ => W') E := D.withCalls fun
  | .inl k => D.call (.inl k)
  | .inr x => (B x).mapOut (clip (bd x))

end

/-- `Red J W V`: reductions whose oracle answers queries in `J` by elements of `W`, and whose output is in `V`. -/
inductive Red : Type → Type → Type → Type 1
  | text {J W V : Type} (t : Alg (Ask J fun _ => W) (Option V)) : Red J W V
  | post {J W V V' : Type} (r : Red J W V) (f : V → Option V') : Red J W V'
  /-- the queries `x` of `r` are answered by `s x`, for approximation factors up to `c` -/
  | via {J W J' W' V : Type} [Enc J'] [Enc W'] (r : Red J' W' V) (c : ℚ) (s : J' → Red J W W') : Red J W V
  /-- [DH11, Theorem 2] with [LM09, Theorem 4.1]; lattices of smaller rank are replaced by orthogonal sums -/
  | cvpBySvp {n : ℕ} (c : ℚ) (x : RatMatrix n n × QVec n) : Red (RatMatrix (n + 1) (n + 1)) (QVec (n + 1)) (QVec n)
  /-- [GMSS99, Theorem 6] -/
  | svpByCvp {n : ℕ} (c : ℚ) (B : RatMatrix n n) : Red (RatMatrix n n × QVec n) (QVec n) (QVec n)
  /-- [Mic08, Corollary 4] -/
  | smpByCvp {n : ℕ} (c : ℚ) (B : RatMatrix n n) : Red (RatMatrix n n × QVec n) (QVec n) (Fin n → QVec n)

/-- The programs of the three cited reductions. -/
structure Bounds : Type 1 where
  (cvp svp smp : Timed)

/-- The executions of a reduction. -/
@[expose] def Red.shown {E : Type} (e : Bounds) :
    {J W V : Type} → Red J W V → Display (Ask J fun _ => W) E → Behavior E (Option V)
  | _, _, _, text t, D => t.Shown D
  | _, _, _, post r f, D => (r.shown e D).mapOut (·.bind f)
  | _, _, _, via r c s, D => r.shown e (served D (solBd (ceilLog c)) fun x => (s x).shown e D)
  | _, _, _, cvpBySvp (n := n) c x, D =>
    clocked e.cvp (c, x) (DH11.cvpSvp x) (DH11.SVPle _ (n + 1) c) (pad c ·.2) (svpTest ·.2) (svpCost ·.2) D
  | _, _, _, svpByCvp c B, D => clocked e.svp (c, B) (GMSS99.svp B) (CVP _ c) id cvpTest cvpCost D
  | _, _, _, smpByCvp c B, D => clocked e.smp (c, B) (Mic08.smpCvp B) (CVP _ c) id cvpTest cvpCost D

/-- Told `u` and given `x`, whatever the oracle answers, `P` executes `r`. -/
@[expose]
def Red.ExecutedBy {α J W V : Type} [Enc α] [Enc J] [Enc W] [Enc V] (r : Red J W V) (e : Bounds)
    (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : J → ℕ) : Prop :=
  P.Behaves u x (fun _ => ⊤) fun W => r.shown e (askDisplay bd W)

/-- The output is mapped by `f`. -/
@[expose] def Red.map {J W V V' : Type} (f : V → V') (r : Red J W V) : Red J W V' := r.post fun v => some (f v)

/-! ## The reductions -/

variable [Draw.Reals] [Logs] [Reals]

/-- The shortest of the vectors that are not in the span of `G`. -/
@[expose] noncomputable def avoiding (G : List (QVec n)) (v : Fin n → QVec n) : Option (QVec n) :=
  open Classical in shortest ((List.ofFn v).filter (· ∉ listSpan ℚ G))

/-- The vectors, ordered by their norms. -/
@[expose] def sorted (v : Fin n → QVec n) : Fin n → QVec n :=
  toFn ((List.ofFn v).insertionSort fun u w => normSq u ≤ normSq w)

/-- `SAP` from `SIVP_γ`. -/
@[expose]
noncomputable def sapSivp (γ : ℚ) (x : RatMatrix n n × List (QVec n)) :
    Alg (AskM n (Fin n → QVec n)) (Option (QVec n)) :=
  (sameText γ x.1).bind fun o => .step [17, 5, 4] (o.bind (avoiding x.2))

/-- `SVP` from `SIVP_γ`. -/
@[expose] noncomputable def svpSivp (γ : ℚ) (B : RatMatrix n n) : Alg (AskM n (Fin n → QVec n)) (Option (QVec n)) :=
  (sameText γ B).bind fun o => .step [17, 5, 2] (o.bind fun v => shortest (List.ofFn v))

/-- P02 Corollary 17.5: the first reduction. -/
@[expose] noncomputable def cvpSivp (γ : ℚ) (x : RatMatrix n n × QVec n) :
    Red (RatMatrix (n + 1) (n + 1)) (Fin (n + 1) → QVec (n + 1)) (QVec n) :=
  (Red.cvpBySvp (hatG (n + 1) γ) x).via (hatG (n + 1) γ) fun B => .text (svpSivp γ B)

/-- The instances of the five problems. -/
abbrev In (n : ℕ) : Type := RatMatrix n n × QVec n × List (QVec n)

/-- Their solutions. -/
abbrev Sol (n : ℕ) : Type := QVec n ⊕ (Fin n → QVec n)

/-- A query whose answer is read by `h`. -/
@[expose] def askBy {V : Type} (h : Sol n → Option V) (x : In n) : Alg (Ask (In n) fun _ => Sol n) (Option V) :=
  (query x).bind fun o => .pure (o.bind h)

/-- A query for a vector about the lattice with the basis `B`. -/
@[expose] def askVec (B : RatMatrix n n) : Alg (Ask (In n) fun _ => Sol n) (Option (QVec n)) :=
  askBy Sum.getLeft? (B, 0, [])

/-- A query for `n` vectors about the lattice with the basis `B`. -/
@[expose]
def askVecs (B : RatMatrix n n) : Alg (Ask (In n) fun _ => Sol n) (Option (Fin n → QVec n)) :=
  askBy Sum.getRight? (B, 0, [])

/-- A query for a vector that is close to the target `x.2`. -/
@[expose] def askClose (x : RatMatrix n n × QVec n) : Alg (Ask (In n) fun _ => Sol n) (Option (QVec n)) :=
  askBy Sum.getLeft? (x.1, x.2, [])

/-- `SVP` from each of the five problems. -/
@[expose] noncomputable def toSvp (γ : ℚ) : Fin 5 → RatMatrix n n → Red (In n) (Sol n) (QVec n)
  | 0 => fun B => .text (askVec B)
  | 1 => fun B => (Red.text (svpSivp γ B)).via γ fun B => .text (askVecs B)
  | 2 => fun B => .map first (.text (askVecs B))
  | 3 => fun B => .text (askVec B)
  | 4 => fun B => (Red.svpByCvp γ B).via γ fun x => .text (askClose x)

/-- Each of the five problems from `CVP_c`. -/
@[expose] noncomputable def fromCvp (c : ℚ) : Fin 5 → In n → Red (RatMatrix n n × QVec n) (QVec n) (Sol n)
  | 0 => fun x => .map .inl (.svpByCvp c x.1)
  | 1 => fun x => .map .inr (.smpByCvp c x.1)
  | 2 => fun x => .map .inr (.smpByCvp c x.1)
  | 3 => fun x => .map .inl ((Red.text (sapSivp c (x.1, x.2.2))).via c (.smpByCvp c))
  | 4 => fun x => .map .inl (.text (query (x.1, x.2.1)))

/-- `SIVP`, `SMP` and `SAP` from `SIVP_γ`. -/
@[expose] noncomputable def fromSivp (γ : ℚ) (i : Fin 5) (x : In n) : Red (RatMatrix n n) (Fin n → QVec n) (Sol n) :=
  if i = 1 then .map .inr (.text (query x.1))
  else if i = 2 then .map .inr (.map sorted (.text (sameText γ x.1)))
  else .map .inl (.text (sapSivp γ (x.1, x.2.2)))

/-- The reduction from the problem `i` in dimension `n` to the problem `j` in dimension `n + 1`. -/
@[expose] noncomputable def fiveText (i j : Fin 5) (γ : ℚ) (x : In n) : Red (In (n + 1)) (Sol (n + 1)) (Sol n) :=
  (fromCvp (midG n γ) i x).via (midG n γ) fun y =>
    (Red.cvpBySvp (hatG (n + 1) γ) y).via (hatG (n + 1) γ) (toSvp γ j)

/-- The reduction from the problem `i` to the problem `j` in the same dimension. -/
@[expose] noncomputable def flatText (i j : Fin 5) (γ : ℚ) (x : In n) : Red (In n) (Sol n) (Sol n) :=
  if i = j then .text (query x)
  else if i = 0 then .map .inl (toSvp γ j x.1)
  else if j = 4 then (fromCvp γ i x).via γ fun y => .text (askClose y)
  else (fromSivp γ i x).via γ fun B => .text (askVecs B)

/-- The pairs for which the reduction from `CVP` in dimension `n` to `SVP` in dimension `n + 1` is used. -/
@[expose] def raises (i j : Fin 5) : Bool := i ≠ j ∧ i ≠ 0 ∧ (i = 4 ∨ j = 0 ∨ j = 3)

/-- The reduction that raises the dimension, or the one that does not. -/
@[expose] noncomputable def reduction (i j : Fin 5) (γ : ℚ) (x : In n) :
    (up : Bool) → Red (In (n + up.toNat)) (Sol (n + up.toNat)) (Sol n)
  | true => fiveText i j γ x
  | false => flatText i j γ x

end QL.P02.Five
