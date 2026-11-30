/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Worth
public import Crypto.Comp.Cases

/-! # Classical computations: only the answers are random -/

public section

namespace QL.Tape

open Crypto Crypto.Comp Crypto.Quantum ITree
open scoped ENNReal

variable {Ω α : Type} {ar : Arity Ω Empty} {K : OracleLaw ar}

/-- The mean over the answers alone. -/
@[expose] noncomputable def logged (K : OracleLaw ar) : FnT (effSig ar.qsig) (Transcript ar) :=
  lin (fun o q x => K x o q) fun o q a x => ⟨o, q, a⟩ :: x

theorem averages_logged : Averages (logged K) fun _ => 0 := averages_lin

theorem good_logged (K : OracleLaw ar) : (logged K).Good ⊤ := good_lin

/-- Without qubits only the answers are random. -/
theorem worth_eq_val_logged {t : Comp ar.qsig α} (ht : t.Classical) (f : α → Transcript ar → ℝ≥0∞) (x) {n} (ψ : Ket n) :
    worth K t f x ψ = val (logged K) t f x := by
  induction t, ht using Comp.Classical.effect_induction generalizing x with
  | done | abort => rfl
  | call _ _ _ _ ih => simp only [worth_call, val, logged, lin, tsum_fintype, ih]

/-- The law of the result, if there is one, and of the exchanges; an effect on qubits ends the run. -/
@[expose] noncomputable def lawOf (K : OracleLaw ar) : Comp ar.qsig α → Transcript ar → PMF (Option α × Transcript ar)
  | .done a, x => .pure (some a, x)
  | .ask (.call o) q k, x => (K x o q).bind fun a => lawOf K (k a) (⟨o, q, a⟩ :: x)
  | .ask .., x => .pure (none, x)

variable {t : Comp ar.qsig α} {x y : Transcript ar}

theorem worth_eq_lawOf (ht : t.Classical) (f : α → Transcript ar → ℝ≥0∞) (x) {n} (ψ : Ket n) :
    worth K t f x ψ = ∑' z, lawOf K t x z * z.1.elim 0 (f · z.2) := by
  induction t, ht using Comp.Classical.effect_induction generalizing x with
  | done | abort => rw [lawOf, PMF.tsum_pure_mul] <;> first | rfl | nofun
  | call _ _ _ _ ih => simp only [worth_call, lawOf, PMF.tsum_bind_mul, ih, tsum_fintype]

theorem path_of_lawOf {a} (h : lawOf K t x (some a, y) ≠ 0) : ∃ es, t.Path es a := by
  induction t generalizing x with
  | done => cases (PMF.mem_support_pure_iff ..).1 h; exact ⟨_, .done _⟩
  | ask e q k ih =>
    cases e
    case call =>
      obtain ⟨r, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      exact (ih r h).elim fun _ path => ⟨_, .ask r path⟩
    all_goals cases (PMF.mem_support_pure_iff ..).1 h

theorem lawOf_none (total : t.Total) (ht : t.Classical) : lawOf K t x (none, y) = 0 := by
  induction t, ht, total using Comp.Classical.total_induction generalizing x with
  | done => simp [lawOf]
  | call _ _ _ _ _ ih => simp [lawOf, ih]

theorem exists_path_of_lawOf (total : t.Total) (ht : t.Classical) {z} (h : lawOf K t x z ≠ 0) :
    ∃ es a, z.1 = some a ∧ t.Path es a := by
  obtain ⟨_ | a, y⟩ := z
  · exact (h (lawOf_none total ht)).elim
  · exact (path_of_lawOf h).elim fun es path => ⟨es, a, rfl, path⟩

end QL.Tape
