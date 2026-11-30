/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.PartTwo
public import QLStatement.P01.Text.Decoding.Lists

/-! TRUSTED; no machine here. The algorithms of Section 13 of paper 1: Theorem B (b), (c), (d) and Corollary 13.2. Their
calls are executions of the algorithms of Corollary 9.9 and of Theorem B (d). A line of the proof of Theorem B is
numbered `[13, 0, part, step, line]`, where the parts `2`, `3`, `4` are (b), (c), (d) and part `0` is the paragraph on
terms and quotients; the parts `0` and `2` have no steps. -/

public section

namespace QL

open Matrix Module Real ModuleLattices
open Alg hiding pure bind

variable {r : ℕ} {α β : Type}

/-! ## The calls -/

/-- An execution of the algorithm of Corollary 9.9. -/
@[expose, reducible] def trySig : Interface := ⟨FiltQuery, fun x => Option (List (Submodule ℤ (Fin x.r → ℤ)))⟩

/-- At most `N` executions on the query `x`. -/
@[expose] def tryFiltration (N : ℕ) (x : FiltQuery) : Alg trySig (Option (List (Submodule ℤ (Fin x.r → ℤ)))) :=
  tries N (.ask (S := trySig) x)

/-- The input of the algorithm of Theorem B (d). -/
structure DgsQuery where
  /-- the ring degree -/
  n : ℕ
  /-- the rank over `ℤ` -/
  r : ℕ
  /-- the module lattice -/
  q : Given r
  /-- the coordinates of the center -/
  c : Fin r → ℚ
  /-- the error bound -/
  ε : ℚ
  /-- `ς²` -/
  sq : ℚ

instance instEncDgsQuery : Enc DgsQuery := ⟨fun x => enc (x.n, x.r, x.q, x.c, x.ε, x.sq)⟩

/-- An execution of the algorithm of Theorem B (d). -/
@[expose, reducible] def dgsSig : Interface := ⟨DgsQuery, fun x => Fin x.r → ℤ⟩

/-- The algorithms of Corollary 9.9 and of Theorem B (d). -/
abbrev Both : Interface := trySig ⊞ dgsSig

/-- The list of Corollary 11.15: Construction 11.13 for `J = 1`, with at most `N` executions for its query. Where it is
used, no sublattice is returned. -/
@[expose]
noncomputable def tryBdd (N n : ℕ) (q : Given r) (τ : Fin r → ℚ) (R : ℚ) : Alg trySig (Option (List (Fin r → ℤ))) := do
  let o ← (decode n q τ R 1).attempted (tryFiltration N)
  pure (o.map fun y => y.elim id fun _ => [])

/-! ## Theorem B (d): the decoder -/

/-- The number `δ = ε²/2⁸` in the proof of Theorem B (d). -/
@[expose] def missBound (ε : ℚ) : ℚ := ε ^ 2 / 2 ^ 8

/-- Step 1: given `r`, `ε` and `ς²`, find `λ₀²` with (13.2). -/
@[expose] def lam0Task : Common.Search (ℕ × ℚ × ℚ) fun _ => ℚ where
  IsInstance | (r, ε, sq) => 1 ≤ r ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ 0 < sq
  IsSolution | (r, ε, sq), L => √r + √(2 * log (2 / missBound ε)) ≤ √(2 * π) * √sq * √L ∧
    √(2 * π) * √sq * √L ≤ (1 + 1 / (33 * √r)) * (√r + √(2 * log (2 / missBound ε)))

namespace DgsQuery

variable [lam0Task.Method] (x : DgsQuery)

/-- `λ₀²` -/
@[expose] def lam : ℚ := lam0Task.run (x.r, x.ε, x.sq)

/-- `⌈lg (1/δ)⌉` -/
@[expose] def execs : ℕ := Nat.clog 2 ⌈1 / missBound x.ε⌉₊

/-- Step 2: the decoder, on a coset of `Λ = M^*` in `2⁻ˡ Λ`; the lattice `Λ` and the number `λ₀²` of Step 1 are given to
it (`DgsQuery.further`). -/
@[expose] noncomputable def decoder {l : ℕ} (t : Fin x.r → ZMod (2 ^ l)) : Alg trySig (Option (Fin x.r → ℚ)) := do
  let τ ← Alg.step [13, 0, 4, 2, 1] fun i => ((t i).val / 2 ^ l : ℚ)
  let o ← tryBdd x.execs x.n x.q.dual τ (x.lam / 4)
  Alg.step [13, 0, 4, 2, 3] ((o.bind List.head?).map fun p => τ - fun i => (p i : ℚ))

end DgsQuery

/-! ## Corollary 13.2 -/

/-- Step 1: given `r`, `a` and `L = λ^(2a)`, find `ς²` and `τ²`. -/
@[expose] def denseTask : Common.Search (ℕ × ℕ × ℚ) fun _ => ℚ × ℚ where
  IsInstance | (r, a, L) => 1 ≤ r ∧ 1 ≤ a ∧ 0 < L
  IsSolution | (r, a, L), (s, t) => 0 < s ∧ 0 < t ∧ (√r + 3.17) * √s ≤ √(2 * π) * √t ∧
    ∀ l : ℝ, 0 < l → l ^ (2 * a) = L → (√r + 6.97) * l ≤ √(2 * π) * √s ∧ √t ≤ Phi r * l / kappa r

/-- The span over `ℚ` of a list of points. -/
@[expose] def ratSpan (l : List (Fin r → ℤ)) : Submodule ℚ (Fin r → ℚ) := .span ℚ {v | v ∈ l.map fun y i => (y i : ℚ)}

/-- The vectors `ζⁱ y`, `0 ≤ i < n`, for the members `y` of `l`; they span the span of `l` over `K`. -/
@[expose] def Given.turns (q : Given r) (n : ℕ) (l : List (Fin r → ℤ)) : List (Fin r → ℤ) :=
  l.flatMap fun y => List.ofFn fun i : Fin n => (q.Z.map Rat.num) ^ (i : ℕ) *ᵥ y

section
variable (n : ℕ) (q : Given r)

/-- A sample for the width `ς`, `sq = ς²`, and the center `c`, with `ε = 2⁻⁴`. -/
@[expose]
def denseSample (sq : ℚ) (c : Fin r → ℚ) : Alg dgsSig (Fin r → ℤ) := ask (S := dgsSig) ⟨n, r, q, c, 1 / 16, sq⟩

open Classical in
/-- Step 3, one sample; `w = (ς², τ²)`. The samples that were kept are handed on with their vectors `ζⁱ y`. -/
@[expose] noncomputable def shortRound (w : ℚ × ℚ) (kept : List (Fin r → ℤ) × List (Fin r → ℤ)) :
    Alg dgsSig (List (Fin r → ℤ) × List (Fin r → ℤ) ⊕ List (Fin r → ℤ)) := do
  let x ← denseSample n q w.1 0
  let y ← Alg.step [13, 2, 3, 1] x
  let kept' ← Alg.step [13, 2, 3, 2] (if IsNear q.G 0 w.2 y ∧ (fun i => (y i : ℚ)) ∉ ratSpan kept.2 then
    (kept.1 ++ [y], kept.2 ++ q.turns n [y]) else kept)
  Alg.step [13, 2, 3, 3] (if kept'.1.length = r / n then .inr kept'.2 else .inl kept')

variable [denseTask.Method] (a : ℕ) (L : ℚ)

/-- The algorithm for part (a) of Corollary 13.2 (Step 3); `λ` is given by `a` and `L = λ^(2a)`. -/
@[expose] noncomputable def shortVectors : Alg dgsSig (Option (List (Fin r → ℤ))) := do
  let w ← Alg.step [13, 2, 1] (denseTask.run (r, a, L))
  let o ← forEachUntil (List.replicate (12 * (r / n)) ()) ([], []) fun _ => shortRound n q w
  pure o.getRight?

open Classical in
/-- The algorithm for part (b) of Corollary 13.2 (Step 4). -/
@[expose] noncomputable def closeVector (t : Fin r → ℚ) : Alg dgsSig (Option (Fin r → ℤ)) := do
  let w ← Alg.step [13, 2, 1] (denseTask.run (r, a, L))
  let x ← denseSample n q w.1 t
  let y ← Alg.step [13, 2, 4, 1] x
  Alg.step [13, 2, 4, 2] (if IsNear q.G t w.2 y then some y else none)

end

/-! ## Theorem B (b), (c) -/

/-- Each call is executed at most `⌈lg (2k + 4)⌉` times. -/
@[expose] def reps (k : ℕ) : ℕ := Nat.clog 2 (2 * k + 4)

/-- A sublattice `W` of `ℤ^r` and a module lattice in `rk W` coordinates. -/
abbrev SubGiven (r : ℕ) : Type := Σ W : Submodule ℤ (Fin r → ℤ), Given (finrank ℤ W)

variable (n : ℕ) (q : Given r)

/-- The term `W` as a module lattice, in its HNF basis. -/
noncomputable abbrev Given.onTerm (W : Submodule ℤ (Fin r → ℤ)) : SubGiven r := ⟨W, q.sub W⟩

/-- The quotient `M / W` as a module lattice, in the basis that is dual to the HNF basis of `M^* ∩ W^⊥`. -/
noncomputable abbrev Given.over (W : Submodule ℤ (Fin r → ℤ)) : SubGiven r := ⟨Given.perp W, q.quot W⟩

/-- The terms `M_i` are formed; the pairs of successive terms are handed on. -/
@[expose] noncomputable def formTerms {S : Interface} (Y : List (Submodule ℤ (Fin r → ℤ))) :
    Alg S (List (SubGiven r × SubGiven r)) := do
  let T ← Alg.step [13, 0, 0, 1] (Y.map q.onTerm)
  pure (T.zip T.tail)

/-- The number `α_i`, by `g = rk M_i - rk M_(i-1)` and `α_i^(2g)`. -/
@[expose] noncomputable def alpha {S : Interface} (p : SubGiven r × SubGiven r) : Alg S (ℕ × ℚ) :=
  Alg.step [13, 0, 0, 2] (finrank ℤ p.2.1 - finrank ℤ p.1.1, p.2.2.G.det / p.1.2.G.det)

/-- The shape of both algorithms: the filtration, `f` on each pair of successive terms, then `g`. -/
@[expose] noncomputable def overTerms {S : Interface} (f : SubGiven r × SubGiven r → Alg (trySig ⊞ S) (Option α))
    (g : List α → Alg (trySig ⊞ S) (Option β)) : Alg (trySig ⊞ S) (Option β) :=
  (tryFiltration (reps (r / n)) ⟨n, r, q⟩).inl.andThen fun Y => do
    let P ← formTerms q Y
    (mapTry P f).andThen g

open Classical in
/-- Extend the vectors chosen so far by members of `l` to a basis of the span. -/
@[expose] noncomputable def extendBy (chosen l : List (Fin r → ℤ)) : List (Fin r → ℤ) :=
  l.foldl (fun c y => if (fun i => (y i : ℚ)) ∈ ratSpan c then c else c ++ [y]) chosen

/-- An algorithm with the input and the output of Corollary 13.2 (a), for a fixed ring degree. -/
abbrev ShortAlg (S : Interface) : Type 1 := ∀ g, Given g → ℕ → ℚ → Alg S (Option (List (Fin g → ℤ)))

/-- An algorithm with the input and the output of Corollary 13.2 (b), for a fixed ring degree. -/
abbrev CloseAlg (S : Interface) : Type 1 := ∀ g, Given g → ℕ → ℚ → (Fin g → ℚ) → Alg S (Option (Fin g → ℤ))

/-- The set `𝒴_i`: Corollary 13.2 (a) for `M_i` and `λ = α_i`. -/
@[expose] noncomputable def termVectors {S : Interface} (short : ShortAlg S) (p : SubGiven r × SubGiven r) :
    Alg (trySig ⊞ S) (Option (List (Fin r → ℤ))) := do
  let α ← alpha p
  let o ← (tries (reps (r / n)) (short _ p.2.2 α.1 α.2)).inr
  Alg.step [13, 0, 2, 1] (o.map fun l => l.map (· ᵥ* hnfOf p.2.1))

/-- The proof of Theorem B (b); `short` stands for the algorithm of Corollary 13.2 (a). -/
@[expose] noncomputable def sivpBy {S : Interface} (short : ShortAlg S) :
    Alg (trySig ⊞ S) (Option (List (Fin r → ℤ))) :=
  overTerms n q (termVectors n short) fun ls => do
    let chosen ← forEach ls [] fun l chosen => Alg.step [13, 0, 2, 2] (extendBy chosen l)
    pure (some chosen)

/-- The algorithm of Theorem B (b). -/
@[expose] noncomputable def sivp [denseTask.Method] : Alg Both (Option (List (Fin r → ℤ))) :=
  sivpBy n q fun _ M => shortVectors n M

/-- Part (c), Step 1: given `r`, `D = α^(2g)` and `g`, find `ϱ²` with `½ κ_r^(-1/2) α ≤ ϱ < ½ α`. -/
@[expose] def halfGapTask : Common.Search (ℕ × ℚ × ℕ) fun _ => ℚ where
  IsInstance | (r, D, g) => 1 ≤ r ∧ 0 < D ∧ 1 ≤ g
  IsSolution | (r, D, g), R => ∀ l : ℝ, 0 < l → l ^ (2 * g) = D → l / √(kappa r) / 2 ≤ √R ∧ √R < l / 2

/-- The coordinates of the image of a point in `(M / W) ⊗ ℚ`, for `N = M^* ∩ W^⊥`. -/
@[expose] noncomputable def quotCoords (N : Submodule ℤ (Fin r → ℤ)) (t : Fin r → ℚ) : Fin (finrank ℤ N) → ℚ :=
  (hnfOf N).map (Int.cast : ℤ → ℚ) *ᵥ t

/-- A preimage in `M` of a point of `M / W`. -/
@[expose] noncomputable def quotLift (N : Submodule ℤ (Fin r → ℤ)) (p : Fin (finrank ℤ N) → ℤ) : Fin r → ℤ :=
  zSolve ⊤ (hnfOf N).mulVecLin p

/-- What Step 1 has for one `i < s`. -/
structure Level (r : ℕ) where
  /-- `M_(i+1)` -/
  next : SubGiven r
  /-- `α_(i+1)` -/
  α : ℕ × ℚ
  /-- `ϱ_i²` -/
  R : ℚ
  /-- `M / M_i` -/
  quot : SubGiven r
  /-- `t_i` -/
  τ : Fin (finrank ℤ quot.1) → ℚ
  /-- the list of points of `M / M_i` -/
  list : List (Fin (finrank ℤ quot.1) → ℤ)

variable (t : Fin r → ℚ)

/-- Step 1: decoding in `M / M_i`, with a filtration oracle. -/
@[expose]
noncomputable def quotLevel [halfGapTask.Method] (p : SubGiven r × SubGiven r) : Alg filtSig (Level r) := do
  let Q ← Alg.step [13, 0, 3, 1, 0] (q.over p.1.1)
  let τ ← Alg.step [13, 0, 3, 1, 1] (quotCoords Q.1 t)
  let α ← alpha p
  let R ← Alg.step [13, 0, 3, 1, 2] (halfGapTask.run (r, α.2, α.1))
  let y ← decode n Q.2 τ R 1
  let l ← Alg.step [13, 0, 3, 1, 3] (y.elim id fun _ => [])
  pure ⟨p.2, α, R, Q, τ, l⟩

/-- The same, its query being answered by the algorithm of Corollary 9.9. -/
@[expose] noncomputable def cvpLevel [halfGapTask.Method] {S : Interface} (p : SubGiven r × SubGiven r) :
    Alg (trySig ⊞ S) (Option (Level r)) :=
  ((quotLevel n q t p).attempted (tryFiltration (reps (r / n)))).inl

section
variable (D : List (Level r))

/-- The index `i_*`. -/
@[expose] def starIdx : ℕ := D.findIdx (!·.list.isEmpty)

variable (i : ℕ)

/-- `‖t_i - p‖²` for the element `p` of the list for `i = i_*`; it is `0` for `i = s`. -/
@[expose] noncomputable def starDist : ℚ :=
  D[i]?.elim 0 fun d => quad d.quot.2.G (d.τ - fun j => (d.list.headD 0 j : ℚ))

/-- A preimage of `p` in `M`. -/
@[expose] noncomputable def starLift : Fin r → ℤ := D[i]?.elim 0 fun d => quotLift d.quot.1 (d.list.headD 0)

/-- What Step 1 has for `i - 1`, if `i > 0`. -/
@[expose] def levelBefore : Option (Level r) := (D.take i).getLast?

/-- Step 2: the number `𝖫²`. -/
@[expose]
noncomputable def boundSq : ℚ := (levelBefore D i).elim (starDist D i) fun d => max d.R (starDist D i)

end

section
variable {S : Interface} (close : CloseAlg S)

/-- Step 3: the close vector, for `M = M_(i_*)`, `α = α_(i_*)` and a preimage `y₀`; `c₀` is the projection of
`t - y₀`. -/
@[expose] noncomputable def cvpClose (M : SubGiven r) (α : ℕ × ℚ) (y₀ : Fin r → ℤ) :
    Alg (trySig ⊞ S) (Option (Fin r → ℤ)) := do
  let c₀ ← Alg.step [13, 0, 3, 3, 1]
    (M.2.G⁻¹ *ᵥ ((hnfOf M.1).map (Int.cast : ℤ → ℚ) * q.G) *ᵥ (t - fun i => (y₀ i : ℚ)))
  let y ← Alg.step [13, 0, 3, 3, 2] (y₀ + (fun j => ⌊c₀ j⌋) ᵥ* hnfOf M.1)
  let c ← Alg.step [13, 0, 3, 3, 3] fun j => Int.fract (c₀ j)
  let o ← (tries (reps (r / n)) (close _ M.2 α.1 α.2 c)).inr
  Alg.step [13, 0, 3, 3, 4] (o.map fun z => y + z ᵥ* hnfOf M.1)

/-- Steps 2 and 3, from the results of Step 1. -/
@[expose] noncomputable def cvpEnd (D : List (Level r)) : Alg (trySig ⊞ S) (Option ((Fin r → ℤ) × ℚ)) := do
  let i ← Alg.step [13, 0, 3, 1, 4] (starIdx D)
  let L ← Alg.step [13, 0, 3, 2] (boundSq D i)
  let y₀ ← Alg.step [13, 0, 3, 3, 0] (starLift D i)
  (levelBefore D i).elim (pure (some (y₀, L))) fun d =>
    (cvpClose n q t close d.next d.α y₀).andThen fun y => pure (some (y, L))

/-- The proof of Theorem B (c); `close` stands for the algorithm of Corollary 13.2 (b). -/
@[expose] noncomputable def cvpBy [halfGapTask.Method] : Alg (trySig ⊞ S) (Option ((Fin r → ℤ) × ℚ)) :=
  overTerms n q (cvpLevel n q t) (cvpEnd n q t close)

end

/-- The algorithm of Theorem B (c): it returns `y` and `𝖫²`. -/
@[expose] noncomputable def cvp [denseTask.Method] [halfGapTask.Method] : Alg Both (Option ((Fin r → ℤ) × ℚ)) :=
  cvpBy n q t fun _ M => closeVector n M

/-- After Example 13.3: Steps 1 and 2 with a filtration oracle, for the number `𝖫²`. -/
@[expose] noncomputable def cvpBound [halfGapTask.Method] : Alg filtSig ℚ := do
  let Y ← ask (S := filtSig) ⟨n, r, q⟩
  let P ← formTerms q Y
  let D ← mapA P (quotLevel n q t)
  let i ← Alg.step [13, 0, 3, 1, 4] (starIdx D)
  Alg.step [13, 0, 3, 2] (boundSq D i)

end QL
