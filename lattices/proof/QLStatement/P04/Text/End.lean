/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Party.Course
public import QLStatement.Cited.Reg09
public import QLStatement.P04.Text.Machine
public import QLStatement.Base.Tie.Run.Asking

/-! TRUSTED. Paper 4: the algorithms in the proofs of Theorems 1.2 and 1.3, Lemmas 2.5 and 8.2 (b) and
Corollaries 1.4, 8.3 and 8.4. The columns of `B` are the given basis. -/

public section

namespace QL.P04.End

open Common Matrix Real Reg09

/-- The numbers `n, q, k, m, p` and `a = α²`. -/
structure Numbers : Type where
  (n q k m p : ℕ)
  a : ℚ
  two_le_q : 2 ≤ q

instance (x : Numbers) : NeZero x.q := ⟨by have := x.two_le_q; omega⟩

namespace Numbers

variable (x : Numbers)

/-- How the numbers are written. -/
@[expose] def data : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ := (x.n, x.q, x.k, x.m, x.p, x.a)

/-- The noise rate. -/
@[expose] noncomputable def α : ℝ := √x.a

/-- The hypotheses at the beginning of Section 3, with `n ≥ 3`. -/
structure Basic : Prop where
  n : 3 ≤ x.n
  k : 1 ≤ x.k
  m : 1 ≤ x.m
  p : 1 ≤ x.p
  pos : 0 < x.α
  lt : x.α < 1
  modulus : (2 : ℝ) ^ (x.n / 2 : ℝ) ≤ x.α * x.q

/-- The parameters for the numbers `x` and `ε = 2^(-lg)`; those of Definition 3.7 unless `sharp` is given. -/
@[expose] noncomputable def par (h : x.Basic) (lg : ℕ) (sharp : Bool := false) : Par :=
  ⟨x.k, x.m, x.p, x.n, x.q, x.α, lg, h.k, h.m, h.p, by have := h.n; omega, x.two_le_q, h.pos, h.lt, sharp⟩

/-- The queries. -/
abbrev Asked : Type := Samples (ZMod x.q) (ZMod x.q) x.m (x.k * x.n)

/-- Coins and the oracle. -/
abbrev Sig : QL.Interface := Ask x.Asked fun _ => Bool

variable (h : x.Basic)

/-- The parameters with `ε` as in (6.1); `b = true` is for Remark 1.5. -/
@[expose] noncomputable def fine (b : Bool := false) : Par := x.par h (22 * x.k * (x.par h 0).lgM) b

/-- The parameters with `ε` as in (7.5). -/
@[expose]
noncomputable def coarse (b : Bool := false) : Par := x.par h (20 * (x.par h 0).lgM + 2 * x.k * (x.par h 0).lgW) b

/-- The bit length of the input, as the sum of the sizes `leafCount` of its parts; the string of a value of size `b` has
`2 b - 1` bits. -/
@[expose] def bits (B : RatMatrix x.n x.n) (d : ℚ) : ℕ :=
  leafCount Bᵀ + leafCount d + leafCount x.a + leafCount x.q +
    (leafCount x.n + leafCount x.k + leafCount x.m + leafCount x.p)

end Numbers

/-! ## Theorems 1.2 and 1.3, Corollary 8.4 -/

/-- The algorithm of Lemma 2.5. -/
@[expose] noncomputable def shortText {S : Interface} {n : ℕ} (B : RatMatrix n n) : Alg S (RatVector n) := do
  let z ← shortVector Bᵀ
  .step [2, 5, 9] (B *ᵥ ratV z)

/-- The case of small rank in the proofs of Theorems 1.2 and 1.3: whether `‖u‖² ≤ 1.1 r`. -/
@[expose] noncomputable def smallText {S : Interface} {n : ℕ} (line : List ℕ) (B : RatMatrix n n) (r : ℚ) :
    Alg S Bool := do
  let u ← shortText B
  .step line (decide (u ⬝ᵥ u ≤ 11 / 10 * r))

/-- Texts that are given the numbers, a basis and `d`. -/
abbrev Texts : Type 1 := ∀ x : Numbers, x.Basic → RatMatrix x.n x.n → ℚ → Alg x.Sig Bool

section
variable [Draw.Reals] [HasApp (2 * π)]

/-- The algorithm in the proof of Theorem 1.3; `true` means `nd_min(L) ≤ d`. -/
@[expose] noncomputable def easyText (b : Bool) : Texts := fun x h B d =>
  .whether [1, 3, 1] (x.fine h b).LargeRank (fineHat (x.fine h b) x.a Bᵀ d (x.bits B d))
    (smallText [1, 3, 2] B (x.n * d ^ 2))

/-- The algorithm in the proof of Theorem 1.2; `true` means `λ₁(L) ≤ d`. -/
@[expose] noncomputable def mainText (b : Bool) : Texts := fun x h B d =>
  .whether [1, 2, 1, 1] (x.coarse h b).LargeRank (coarseHat (x.coarse h b) x.a Bᵀ d (x.bits B d))
    (smallText [1, 2, 1, 2] B (d ^ 2))

/-- The algorithm in the proof of Corollary 8.4, for the number `d` there; `true` means `η_ε(L') ≤ s`. -/
@[expose] noncomputable def sppText : Texts := fun x h B d => do
  let dual ← .step [8, 4, 1] (dualOf B)
  let dense ← easyText false x h dual (← .step [8, 4, 2] d)
  .step [8, 4, 3] !dense

/-- The step «The algorithm» in the proof of Corollary 8.3: the algorithm of Theorem 1.2 is run 41 times with each of
three oracles, which are given by the texts `s i`. -/
@[expose] noncomputable def voteText {S : Interface} [Coins S] (x : Numbers) (h : x.Basic)
    (B : RatMatrix x.n x.n) (d : ℚ) (s : Fin 3 → x.Asked → Alg S (Option Bool)) : Alg S (Option Bool) := do
  let votes ← Alg.tab fun i =>
    Alg.majority 41 (((mainText false x h B d).via (fun _ => 8) (s i)).bind fun b => .pure (some b))
  .step [8, 3, 5] (some (decide (∀ i, votes i = some true)))

end

/-! ## Lemma 8.2 (b) and Corollary 1.4 -/

open Classical in
/-- A call of a given probabilistic algorithm on `1^n` and `v`, where `V` is its program and `t`, `r` are the exponents
of its time and of its random tape: the input is written down, the tape is tossed, the states of `V` are listed
(`states`, with `Tabulates V states`), and the answer is the bit that `V` writes. -/
@[expose] noncomputable def callText {I : Type} [Enc I] (V : Crypto.Prog Empty Empty) (t r n : ℕ)
    (states : (List Unit × I) × List Bool → List Snapshot) (v : I) : Alg coinSig (Option Bool) := do
  let x ← .step [1, 4, 1] (unary n, v)
  let tape ← tosses (Cryptography.polyIn r x)
  let _ ← .step [1, 4, 3] (states (x, List.ofFn tape))
  .step [1, 4, 2] (some (decide (Maps V t (x, List.ofFn tape) true)))

/-- The procedure of Lemma 8.2 (b), with the adversary as an oracle. -/
@[expose] def guessText {n m q : ℕ} (pk : PublicKey n m q) : Alg (Ask (View n m q) fun _ => Bool) (Option Bool) := do
  let μ ← Common.toss 1
  let S ← Common.toss m
  let o : Option Bool ← query (pk, ← .step [8, 2, 1] (encryptWith pk (μ 0) S))
  .step [8, 2, 2] (some ((o == some true) == μ 0))

/-- `m = (kn + 1) n + 2n` -/
@[expose] def pairCount (k n : ℕ) : ℕ := (k * n + 1) * n + 2 * n

/-- The numbers in the proof of Corollary 1.4, for an integer `c`. -/
@[expose] def encNumbers (k n c : ℕ) (hn : n ≠ 0) : Numbers :=
  ⟨n, 2 ^ n, k, pairCount k n, 4 * n ^ c, 1 / (64 * Nat.clog 2 n ^ 2 * pairCount k n), Nat.le_self_pow hn 2⟩

/-- `text` is the algorithm `T` with the oracle of Lemma 8.2 (b), for the integer `⌈c⌉` in place of `c`. -/
@[expose] def EncText (T : Texts) (k n : ℕ) (c : ℝ) (y : RatMatrix n n × ℚ)
    (text : Alg (Ask (View (k * n) (pairCount k n) (2 ^ n)) fun _ => Bool) (Option Bool)) : Prop :=
  ∃ (hn : n ≠ 0) (h : (encNumbers k n ⌈c⌉₊ hn).Basic),
    text = ((T _ h y.1 y.2).via (fun _ => 8) guessText).bind fun b => .pure (some b)

end QL.P04.End
