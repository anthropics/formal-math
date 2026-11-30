/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QLStatement.Base.Lattice.Codes
public import QLStatement.Base.Tie.Guest.Passage
public import QL.Algo.Draw.Gaussian.Half
public import Mathlib.InformationTheory.Hamming
public import QL.Lattice.Lwe.Torus
public import QL.Gauss.Continuous.Normal
public import QL.Num.Nat.Recurrence
public import QL.Algo.Lattice.Basis.Poly
public import QL.Cited.Reg09.Eff.LWE
public import QL.Algo.Draw.Lattice.Bits
public import QL.Cited.Reg09.Quantum.Follows
public import QL.Quantum.Texts.Close.Access
public import QL.Quantum.Built.Party.Device
import QL.Prob.Test.Solvers
import QL.Lattice.Lwe.SIS
import Batteries.Data.BitVec.Lemmas
import QL.Lattice.Gauss.Op.Matrix
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import QL.Num.ZMod.Crt
import QL.Quantum.Built.Tables
import QL.Given.Programs.Basic
import QL.Quantum.Density.Read
import QL.Close.Short.ToPoly
import QL.Quantum.Texts.Close.Copies
import QL.Quantum.Closings.Oracles
import QL.Cited.LM09.Embed
public import QLStatement.Base.Model.Complexity
public import QLStatement.Cited.Followed
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Integer.Columns
public import QL.Lattice.Lwe.Test
import QL.Prob.Test.Advantage

/-! # A distinguisher for LWE exists; so does the oracle that runs circuits on copies of a state -/

public section

namespace QL.Consistency.Lwe

open Real Common

/-! ## LWE with `m` samples

The distinguisher reads `p` binary digits of each sample, and `α²` is a rational number `a`. -/

/-- The parameters for one `n`: `1/bound` is a lower bound for the advantage; `t` is a further
bound, which the notions below do not read. -/
structure LwePar : Type where
  (m q p bound t : ℕ)
  a : ℚ

namespace LwePar

variable (x : LwePar) (n : ℕ)

/-- The inputs of a distinguisher. -/
abbrev Input : Type := Samples (ZMod x.q) (ZMod (2 ^ x.p)) x.m n

/-- `𝒲` has advantage at least `δ` at the noise rate `α`. -/
@[expose] def Distinguishes [NeZero x.q] (α δ : ℝ) (𝒲 : RandomFunction (x.Input n) fun _ => Bool) : Prop :=
  δ ≤ |𝒲.signedAdvantage (lweTorus n x.m x.q x.p α) (uniformLaw _)|

end LwePar

/-- `p_𝒲(α) - p_∞ ≥ δ` -/
@[expose] def Above (x : LwePar) (n : ℕ) [NeZero x.q] (α δ : ℝ) (𝒲 : RandomFunction (x.Input n) fun _ => Bool) : Prop :=
  δ ≤ 𝒲.signedAdvantage (lweTorus n x.m x.q x.p α) (uniformLaw _)

end QL.Consistency.Lwe

/-! ## Oracles, numbers and tests -/

namespace QL.Consistency.Lwe

open Real Common

/-- The oracle that runs circuits on copies of a state exists on the machine. -/
theorem obeys_lab {𝒢 : GateSet} [Gates.Kitted 𝒢.Gate] {w : ℕ} (σ : Crypto.QState w) (W : ℕ) :
    ∃ K : AnswerLaw W, Obeys K (Density.laboratory σ 𝒢.Gate).spec := RandomFunction.exists_obeys _ W

private theorem sqrt_cast_sq {α : ℚ} (nonneg : 0 ≤ α) : √((α ^ 2 : ℚ)) = α := by
  push_cast
  exact sqrt_sq (mod_cast nonneg)

/-- The numbers `m = 2n`, `q = 2^(2n)`, advantage `1/2`, `t = 1`, with `p` digits and the noise rate `α`. -/
abbrev numbers (n p : ℕ) (α : ℚ) : LwePar := ⟨2 * n, 2 ^ (2 * n), p, 2, 1, α ^ 2⟩

variable {n m p : ℕ}

/-- For `q = 2^p` the errors are Gaussians that are rounded down. -/
private theorem lweTorus_eq (α : ℝ) : lweTorus n m (2 ^ p) p α = lweInteger n m (2 ^ p) (floorLaw (2 ^ p * α) 0) := by
  refine congrArg _ (funext fun s => ?_)
  rw [lweSamplesAt_errors, lweTorusAt]
  congr 4 with a : 1
  rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity), ← zero_add (ZMod.val _ : ℝ),
    ← Int.cast_natCast (ZMod.val _), floorLaw_add_int]
  simp [PMF.monad_map_eq_map, PMF.map_comp, Function.comp_def, add_comm]

/-- For `numbers` with `2^n α ≤ 1/(8n)` and `p = 2n` digits there is a test with advantage at least `1/2`. -/
theorem exists_test (hn : 12 ≤ n) {α : ℚ} (α0 : 0 < α) (hi : α * 2 ^ n ≤ 1 / (8 * n)) : ∃ f : _ → Bool,
    Above (numbers n (2 * n) α) n √(α ^ 2 : ℚ) (1 / 2) fun x => .pure (some (f x)) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℝ) = 2 ^ n / 8 + 1 := ⟨2 ^ (n - 3) + 1, by
    push_cast
    rw [pow_sub₀ _ two_ne_zero (by omega)]
    norm_num [div_eq_mul_inv]⟩
  have radius : n * (2 ^ (2 * n) * α) + 1 ≤ (T : ℝ) := by logs [(n * (2 ^ (2 * n) * α) : ℝ) ≤ 2 ^ n / 8]
  have real := le_pr_lweInteger_explained (n := n) (m := 2 * n) (q := 2 ^ (2 * n)) (T := T)
    ((PMF.pr_mono _ fun z far => radius.trans (by simpa using (mod_cast far.le : (T : ℝ) ≤ |(z : ℝ)|))).trans
      (floorLaw_tail (by positivity) n.cast_nonneg 0))
  have random := pr_uniformLaw_explained (n := n) (m := 2 * n) (q := 2 ^ (2 * n)) (T := T)
  refine ⟨fun x => decide (x ∈ Explained n (2 * n) (2 ^ (2 * n)) T), ?_⟩
  rw [Above, sqrt_cast_sq α0.le, RandomFunction.adv_decide_mem, lweTorus_eq]
  have missed : ((2 * n : ℕ) : ℝ) * (2 * exp (-π * n ^ 2)) ≤ 1 / 4 := by logs
  have explained : ((2 : ℝ) ^ (2 * n)) ^ n * ((2 * T + 1) / 2 ^ (2 * n)) ^ (2 * n) ≤ 1 / 4 := by
    logs [(2 : ℝ) ^ 12 ≤ 2 ^ n, (2 * T + 1 : ℝ) ≤ 2 ^ n / 2]
  push_cast at random ⊢
  linarith

/-- A distinguisher for `α = n/4^n`. -/
theorem exists_distinguisher (hn : 12 ≤ n) :
    ∃ 𝒲, (numbers n (2 * n) (n / 4 ^ n)).Distinguishes n √((n / 4 ^ n) ^ 2 : ℚ) (1 / 2) 𝒲 :=
  have ⟨_, h⟩ := exists_test hn (α := n / 4 ^ n) (by logs) (by logs)
  ⟨_, h.trans (le_abs_self _)⟩

end QL.Consistency.Lwe
