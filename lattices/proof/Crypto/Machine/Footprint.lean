/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations
import Crypto.Words.Weight
import Crypto.Words.Memory
import Crypto.Util.Finsum

/-! # What a write adds to the footprint -/

namespace Crypto.Prog

variable (C : Store)

public theorem fp_regs (d : ℕ) (w : Word) : Store.fp { C with regs := writeAt C.regs d [w] } ≤ C.fp + 1 := by
  have := ncard_changes_le (p := fun i => writeAt C.regs d [w] i ≠ 0) (q := fun i => C.regs i ≠ 0) {d} fun i hi => by
    rw [writeAt_single_ne _ (by simpa using hi)]
  simp only [Store.fp, Finset.card_singleton] at *; omega

public theorem fp_mem (v : ℕ) (ws : List Word) : Store.fp { C with mem := writeAt C.mem v ws } ≤ C.fp + ws.length := by
  have := ncard_changes_le (p := fun i => writeAt C.mem v ws i ≠ C.input i) (q := fun i => C.mem i ≠ C.input i)
    (.Ico v (v + ws.length)) fun i hi => by rw [writeAt_outside _ _ _ (by simp at hi; omega)]
  simp only [Store.fp, Nat.card_Ico] at *; omega

/-- An address register grows from its weight to that of the new value. -/
public theorem fp_areg (r v c : ℕ) (h : v ≠ 0 → wt v ≤ (if C.aregs r ≠ 0 then wt (C.aregs r) else 0) + c) :
    Store.fp { C with aregs := writeAt C.aregs r [v] } ≤ C.fp + c := by
  let φ (f : ℕ → ℕ) (j : ℕ) : ℕ := if f j ≠ 0 then wt (f j) else 0
  have := finsum_changes_le (f := φ C.aregs) (g := φ (writeAt C.aregs r [v])) {r} (c := fun _ => c)
    (fun j hj => by simp only [φ, writeAt_single_ne _ (mt Finset.mem_singleton.2 hj)])
    (by simp only [φ, Finset.mem_singleton, forall_eq, writeAt_single_self]; split; exacts [h ‹_›, Nat.zero_le _])
  simp only [Store.fp, φ, Finset.sum_singleton] at *; omega

theorem fp_aregs (vs : List ℕ) (r : ℕ) :
    Store.fp { C with aregs := writeAt C.aregs r vs } ≤ C.fp + (vs.map wt).sum := by
  induction vs generalizing C r with
  | nil => simp
  | cons v vs ih =>
    have := ih { C with aregs := writeAt C.aregs r [v] } (r + 1)
    have := fp_areg C r v (wt v) fun _ => Nat.le_add_left ..
    rw [writeAt_cons, List.map_cons, List.sum_cons]; dsimp only at *; omega

/-- A store instruction pays for what it adds. -/
public theorem fp_act (u : Atom) : (u.act C).fp ≤ C.fp + u.cost C := by
  cases u <;> simp only [Atom.act, Atom.cost]
  case aset r d => exact fp_areg _ _ _ _ fun _ => by rw [wt_eq_one (C.regs d).isLt]; omega
  case aadd r d =>
    refine fp_areg _ _ _ _ fun _ => ?_
    split
    · exact wt_add_le_succ _ (C.regs d).isLt
    · next h => rw [not_not.1 h, Nat.zero_add, wt_eq_one (C.regs d).isLt]
  case asub r d =>
    exact fp_areg _ _ _ _ fun h => by rw [ite_eq_left (by omega)]; exact le_add_right (wt_mono (Nat.sub_le ..))
  case acopy => exact fp_areg _ _ _ _ fun _ => Nat.le_add_left ..
  case ald r p l =>
    refine fp_areg _ _ _ _ fun h => (wt_le_of_lt_pow h (wordsNum_lt _)).trans ?_
    rw [length_readWords]; omega
  case st => exact fp_mem ..
  all_goals exact fp_regs ..

public theorem fp_empty (μ : ℕ → Word) : Store.fp { mem := μ, input := μ } = 0 := by simp [Store.fp]

public theorem fp_start (ps : List ℕ) (input : List Word) : (Store.start ps input).fp ≤ (ps.map wt).sum :=
  (fp_aregs { mem := writeAt (fun _ => 0) 0 input, input := writeAt (fun _ => 0) 0 input } ps 1).trans_eq
    (by rw [fp_empty, Nat.zero_add])

public theorem fp_start_level (n : ℕ) (input : List Word) : (Store.start [n] input).fp ≤ wt n := fp_start [n] input

public theorem Store.fp_start_le {ps : List ℕ} {T : ℕ} (h : ∀ v ∈ ps, v ≤ T) (input : List Word) :
    (Store.start ps input).fp ≤ ps.length * wt T :=
  (fp_start ps input).trans <| by
    simpa using List.sum_le_length_nsmul _ _ (List.forall_mem_map.2 fun v hv => wt_mono (h v hv))

public theorem fp_guest (v ℓ lv : ℕ) : (C.guest v ℓ lv).fp ≤ ℓ + wt lv := by
  have mem := fp_mem {} 0 (readWords C.mem v ℓ)
  have := fp_aregs { mem := writeAt (fun _ => 0) 0 (readWords C.mem v ℓ) } [lv] 1
  rw [fp_empty fun _ => 0, length_readWords] at mem
  exact this.trans (by simpa using mem)

end Crypto.Prog
