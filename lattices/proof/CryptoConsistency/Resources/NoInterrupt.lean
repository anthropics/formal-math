/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Guests
public import Crypto.Machine.Computes
import Crypto.Machine.Embedding
import Crypto.Machine.Paths

/-! # A host cannot interrupt its guest

Until the guest asks for one of its names, each transition of the machine is a transition of the guest alone. -/

namespace Crypto.Complexity

open ITree Crypto.Comp Prog

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} [DecidableEq Ω'] [DecidableEq Ξ'] {base T : ℕ}

section Embedded
variable {ar : Arity Ω' Ξ'} {E : Embedding Ω Ξ Ω' Ξ'}

omit [DecidableEq Ω'] [DecidableEq Ξ'] in
theorem path_of_moved {n es r} {t : Transition ar.qsig} {t' : Transition Θ} (moved : E.Moved n t t')
    (path : t.Path es r) : ∃ es', t'.Path es' (E.control r.1, r.2) := by
  cases moved <;> cases path
  case silent => exact ⟨_, .done _⟩
  all_goals cases ‹Path (.done _) _ _›; exact ⟨_, .ask ‹_› (.done _)⟩

/-- Whatever lies below the state `g` of a guest: if all paths of the machine end, the guest alone halts or asks. -/
theorem halts_or_asks {k : ℕ} (shift : ∀ i, E.ρ (k + i) = base + (i + E.qubits)) {O R}
    {s : ℕ → Cfg Ω' Ξ' (Transcript ar)} (steps : ∀ i, s (i + 1) ∈ (step ar O R (s i)).map (·.1))
    {g : Control Ω' Ξ' Unit} {K x} (start : s 0 = g.cfg K x) (formed : g.WellFormed False k K.W)
    (total : ((E.control g).tree Θ base T).Total) : ∃ i ≤ T, (s i).Final ∨ AtOracleCall (s i).toControl := by
  induction T generalizing s g K x with
  | zero =>
    refine ⟨0, le_rfl, .inl (start ▸ by_contra fun live => ?_)⟩
    exact not_all_abort _ (Control.tree_zero (E.not_final live) ▸ total)
  | succ T ih =>
    by_cases final : g.Final
    · exact ⟨0, Nat.zero_le _, .inl (start ▸ final)⟩
    rcases E.moved_next (Θ := ar.qsig) (Θ₀ := Θ) shift formed.balanced final with calls | moved
    · refine ⟨0, Nat.zero_le _, .inr (start ▸ ?_)⟩
      cases calls with
      | call hi ho => exact .inl ⟨_, _, _, hi, ho⟩
      | qcall hi ho => exact .inr ⟨_, _, _, hi, ho⟩
    · obtain ⟨first, hfirst, next⟩ := List.mem_map.1 (start ▸ steps 0)
      obtain ⟨_, g', _, _, _, path, e, formed', -⟩ := path_of_mem_step formed hfirst
      obtain ⟨_, path'⟩ := path_of_moved moved path
      rw [Control.tree_succ (E.not_final final), Total, all_bind] at total
      obtain ⟨i, hi, h⟩ := ih (s := fun i => s (i + 1)) (fun i => steps (i + 1)) (next ▸ e) formed'
        (all_map.1 (total.path path'))
      exact ⟨i + 1, Nat.succ_le_succ hi, h⟩

end Embedded

omit [DecidableEq Ω'] [DecidableEq Ξ'] in
/-- A guest that has just been called is the guest alone, above the stores, qubits and stack frames of its hosts. -/
theorem push_eq_control (c : Control Ω Ξ Unit) (A : Prog Ω' Ξ') (top k names qnames dst bits G m) :
    c.push ⟨A, 0, (top + ·), k, c.stores.length, names, qnames⟩ dst bits [G] k m =
      Embedding.control ⟨(top + ·), (top + k + ·), names, qnames, ⟨c.a, dst, bits, 1, k, m⟩ :: c.stack, c.stores, []⟩
        (.root A 0 id k G) := by
  simp only [Control.push, Embedding.control, Embedding.act, Embedding.entry_oracle]
  congr 2
  funext j
  simp only [Embedding.window]
  split
  · rfl
  · simp at *; omega

variable [Fintype Ω'] [Fintype Ξ'] {wid : Ω' → ℕ × ℕ} {emb : Ξ' → Ω'} {A : Prog Ω' Ξ'} {fr : Callee.Frame} {r : ℕ}

/-- If all paths from a call of the program `A` end, then `A` alone halts or asks. -/
public theorem haltsOrAsks_of_total {c : Control Ω Ξ Unit} {h hq}
    (call : c.a.prog.at? c.a.pc = some (.call (.text wid emb A h hq fr) r)) (total : (c.tree Θ base T).Total) :
    HaltsOrAsks A (fr.k.elim 0 c.C.aregs) (c.C.guest (c.C.aregs r) (c.C.aregs fr.ℓ) (c.C.aregs fr.lv)) T := by
  intro ar O R s start steps
  have live : ¬c.Final := fun final => by simp [at?_eq_none_iff.2 final.2] at call
  rw [← Control.tree_eq_of_le (total.mono fun _ _ _ => .inl T.le_succ), Control.tree_succ live,
    Control.next_of_some call] at total
  simp only [nextInstr, bind_map] at total
  generalize fr.k.elim 0 c.C.aregs = k at total start
  obtain ⟨_, _, entry⟩ := (total_alloc (Θ := Θ) k).exists_path
  replace total := all_map.1 ((all_bind.1 total).path entry)
  rw [push_eq_control] at total
  refine halts_or_asks (fun i => ?_) steps start Control.wellFormed_start total
  simp only [Embedding.qubits, Control.qubits, List.map_cons, List.sum_cons]; omega

omit [Fintype Ω'] [Fintype Ξ'] in
/-- The program `jmp 0` stays at its start. -/
public theorem not_haltsOrAsks_loop (emb : Ξ' → Ω') {k : ℕ} {G : Store} :
    ¬HaltsOrAsks (.cons (.jmp 0) .nil : Prog Ω' Ξ') k G T := fun h => by
  have constant := h ⟨0, 0, 0, emb, 0, 0⟩ (fun _ _ _ => 0) (fun _ _ => 0) (fun _ => _) rfl
    fun _ => List.mem_singleton_self _
  obtain ⟨_, -, final | ⟨_, _, _, instr, -⟩ | ⟨_, _, _, instr, -⟩⟩ := constant
  · exact nomatch final.2
  · cases instr
  · cases instr

end Crypto.Complexity
