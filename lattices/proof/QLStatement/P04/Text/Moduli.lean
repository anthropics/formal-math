/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Cited.Text.LWE.BLPRS13
public import QLStatement.P04.Text.End
public import QLStatement.P04.Text.Maps

/-! TRUSTED; no machine here. Paper 4: the oracles `O_i`, `Ô_i` and the algorithm in the proof of Corollary 8.3. -/

public section

namespace QL.P04

open Common BLPRS Matrix Real

/-! ## The maps -/

section
variable {k m q : ℕ}

/-- Step 1; the last entries are then divided by `q`, as in [BLPRS13]. -/
@[expose] def blurProg (x : Samples (ZMod q) (ZMod q) m k) : RProg :=
  BLPRS.lay (I := Empty) (fun _ : Fin m => (0, 0, .unif)) ++ BLPRS.lay (I := Fin m) (cells (m := m) (n := k)
    (fun l => (Pi.single l (1 / q), ((x.2 l).val - 1 / 2) / q, .keep)) fun l j => (0, (x.1 l j).val, .keep))

/-- The last entries are multiplied by `q` and rounded. -/
@[expose] def roundProg (m k q : ℕ) : RProg := reduceProg m k q ++ BLPRS.lay (I := Slot m k) (cells (m := m) (n := k)
  (fun l => (Pi.single (l, 0) q, 1 / 2, .keep)) fun l j => (Pi.single (l, j.succ) 1, 0, .keep))

end

namespace Par

variable (P : Par)

/-- The coordinates of a sample. -/
abbrev Coord : Type := (Fin P.k × Fin P.n) ⊕ Unit

/-- The list for a call. -/
@[expose]
def listOf (w : P.Place → Pair (Fin P.k × Fin P.n) P.q) (t : P.Call) : P.Query := t.1.elim 0 fun c j => w (c, t.2, j)

/-- The pairs that the integers hold. -/
@[expose]
noncomputable def pairsOf (z : Slot (Enumeration.card P.Place) (P.k * P.n) → ℤ) (a : P.Place) :
    Pair (Fin P.k × Fin P.n) P.q :=
  (fun p => z ((Enumeration.equiv P.Place).symm a, (finProdFinEquiv p).succ), z ((Enumeration.equiv P.Place).symm a, 0))

variable {m : ℕ} (h : Enumeration.card P.Place ≤ m) (b : ℚ)

/-- Gaussians of width `β √(c/c_*)`, `β² = b`, are added to the last entries of the first `m_*` samples. -/
@[expose] noncomputable def noiseProg : RProg := reduceProg m (P.k * P.n) P.q ++ BLPRS.lay (I := Slot m (P.k * P.n))
  (cells (m := Enumeration.card P.Place) (n := P.k * P.n)
    (fun l => (Pi.single (l.castLE h, 0) 1, 0, .gauss (b * (Enumeration.equiv P.Place l).1 / P.cs)))
    fun l j => (Pi.single (l.castLE h, j.succ) 1, 0, .keep))

/-- The query of a call is formed from the list `l`. -/
@[expose] noncomputable def form (l : P.Query) : Option (Fin (P.cs + 1)) → Alg RAsk P.Query
  | some _ => do
    let r ← drawWhere (fun p : P.Coord × P.Coord => blk p.1 < blk p.2) P.q
    let E ← .step [3, 5, 2, 1] (Matrix.ofPairs fun p => if blk p.1 < blk p.2 then r p else if p.1 = p.2 then 1 else 0)
    .step [3, 5, 2] fun j => ((l j).1 ᵥ* E.toBlocks₁₁, (l j).2 + (l j).1 ⬝ᵥ fun b => E (.inl b) (.inr ()))
  | none => do
    let r ← Common.drawMod (Fin P.m × P.Coord) P.q
    .step [3, 5, 3, 1] fun j => (fun p => r (j, .inl p), r (j, .inr ()))

variable [NeZero (P.k * P.n)] (h' : P.k * P.n ≤ m) (a : ℚ) (i : Fin 3)

/-- What the reduction of step 2 is told. -/
abbrev second (k q : ℕ) [NeZero q] : BLPRS.Par := { i, k, m, n := P.k * P.n, q, α₂ := a, le := h' }

/-- Steps 1 to 3, and the queries of the distinguisher in step 4; `none` if the map in step 2 aborts. Here `a = α²` and
`b = β²`. -/
@[expose]
noncomputable def lists {k q : ℕ} [NeZero q] (h' : P.k * P.n ≤ m) (h : Enumeration.card P.Place ≤ m) (a b : ℚ)
    (i : Fin 3) (x : Samples (ZMod q) (ZMod q) m k) : Alg RAsk (Option (P.Call → P.Query)) := do
  let R₁ ← .step [8, 3, 1] (blurProg x)
  (P.second h' a i k q).text.andThen fun R₂ => do
    let R₃ ← .step [8, 3, 3] (switchProg m (P.k * P.n) q P.q (b / (4 * (P.k * P.n : ℕ))) (P.k * P.n : ℕ))
    let R₄ ← .step [8, 3, 4] (P.noiseProg h b)
    let z ← askReal (Slot (Enumeration.card P.Place) (P.k * P.n))
      (R₁ ++ R₂ ++ R₃ ++ R₄ ++ roundProg (Enumeration.card P.Place) (P.k * P.n) P.q)
    let Q ← Alg.tab fun t : P.Call => P.form (P.listOf (P.pairsOf z) t) t.1
    return some Q

end Par

namespace End

/-! ## The numbers and the oracles -/

/-- The largest integer `k` with `⌈log₂ n⌉^k ≤ n^(c₀)`, for `n ≥ 4`. -/
@[expose] def growing (c₀ n : ℕ) : ℕ := Nat.log (Nat.clog 2 n) (n ^ c₀)

/-- The dimension `n' = (kn + 3) n`. -/
@[expose] def dim (c₀ n : ℕ) : ℕ := (growing c₀ n * n + 3) * n

/-- The conditions of Corollary 8.3 on `q'`, `m'` and `b = β²`. -/
structure Admissible (c c' : ℝ) (c₀ n q m : ℕ) (b : ℚ) : Prop where
  q_le : q ≤ 2 ^ n
  one_le_m : 1 ≤ m
  m_le : m ≤ (n : ℝ) ^ c'
  le_b : (n : ℝ) ^ (-c) ≤ √b
  b_lt : √b < 1
  le_q : 2 * √(n * dim c₀ n) ≤ √b * q

/-- The numbers `n`, `q'`, `m'`, `b = β²` of Corollary 8.3, for integers `c` and `c'`. -/
structure Moduli (c c' c₀ : ℕ) : Type where
  (n q m : ℕ)
  b : ℚ
  four : 4 ≤ n
  range : Admissible c c' c₀ n q m b

namespace Moduli

variable {c c' c₀ : ℕ} (y : Moduli c c' c₀)

theorem n_pos : 0 < y.n := lt_of_lt_of_le (by norm_num) y.four

theorem dim_pos : 0 < dim c₀ y.n := Nat.mul_pos (Nat.succ_pos _) y.n_pos

theorem sqrt_b_pos : 0 < √y.b := (rpow_pos_of_pos (Nat.cast_pos.2 y.n_pos) _).trans_le y.range.le_b

theorem two_le_q : 2 ≤ y.q := by
  have : 1 ≤ √(y.n * dim c₀ y.n) := one_le_sqrt.2 (by exact_mod_cast Nat.mul_pos y.n_pos y.dim_pos)
  exact_mod_cast (by nlinarith [y.range.le_q, y.range.b_lt, y.q.cast_nonneg (α := ℝ)] : (2 : ℝ) ≤ y.q)

/-- The parameters of the distinguisher: `kn + 3`, `m'`, `p = n^c'`, `q'`, `β`. -/
@[expose] noncomputable def par : Par :=
  ⟨growing c₀ y.n * y.n + 3, y.m, y.n ^ c', y.n, y.q, √y.b, 0, by omega, y.range.one_le_m,
    Nat.one_le_pow _ _ (by have := y.four; omega), by have := y.four; omega, y.two_le_q, y.sqrt_b_pos, y.range.b_lt,
    false⟩

/-- `m = n' + m_*` -/
@[expose] noncomputable def count : ℕ := dim c₀ y.n + y.par.ms

/-- The numbers for Theorem 1.2: `q = 2^n`, `k`, `m`, `8m` in place of `p`, and `α² = β²/(20 n')`. -/
@[expose] noncomputable def num : Numbers :=
  ⟨y.n, 2 ^ y.n, growing c₀ y.n, y.count, 8 * y.count, y.b / (20 * dim c₀ y.n),
    le_self_pow₀ one_le_two (by have := y.four; omega)⟩

/-- Coins and the given oracle. -/
abbrev Sig : QL.Interface := Ask y.par.Asked fun _ => Bool

instance : NeZero (y.par.k * y.par.n) := ⟨by have := y.par.one_le_k; have := y.par.two_le_n; positivity⟩
instance : NeZero y.q := ⟨by have := y.two_le_q; omega⟩
instance : NeZero y.count := ⟨(Nat.add_pos_left y.dim_pos _).ne'⟩

theorem dim_le : y.par.k * y.par.n ≤ y.count := Nat.le_add_right ..

theorem places_le : Enumeration.card y.par.Place ≤ y.count :=
  le_add_left (by simp [Enumeration.card, Enumeration.list, List.length_product, Par.ms, mul_assoc])

variable [Draw.Reals]

/-- The oracle `Ô_i`: the computations with real numbers in `O_i` are carried out by the machine of Lemma A.5 for
`t = n + E`. -/
@[expose] noncomputable def answer (i : Fin 3) (x : y.num.Asked) : Alg y.Sig (Option Bool) := do
  let t ← .step [8, 3, 0] (y.n + (2 * Enumeration.card y.par.Call + 9))
  match ← ((y.par.lists y.dim_le y.places_le y.num.a y.b i x).withBits t).coined with
  | none => return some false
  | some Q => return some (← (y.par.judge Q).inr)

end Moduli

/-- `text` finds `q'`, `m'` and `b = β²`, and goes on as the algorithm of the proof of Corollary 8.3, with
`p = n^⌈c'⌉`. -/
@[expose] def ModuliText [Draw.Reals] [HasApp (2 * π)] (c c' : ℝ) (c₀ n q m : ℕ) (b : ℚ) (z : RatMatrix n n × ℚ)
    (text : Alg (Ask (Samples (ZMod q) (ZMod q) m (dim c₀ n)) fun _ => Bool) (Option Bool)) : Prop :=
  ∃ (four : 4 ≤ n) (range : Admissible ⌈c⌉₊ ⌈c'⌉₊ c₀ n q m b),
    let y : Moduli ⌈c⌉₊ ⌈c'⌉₊ c₀ := ⟨n, q, m, b, four, range⟩
    ∃ h, text = (Alg.step [8, 3, 6] (q, m, b)).bind fun _ => voteText y.num h z.1 z.2 y.answer

end End

end QL.P04
