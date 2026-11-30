/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Heed.Control
import QL.Quantum.GateSets.Spelling
import QL.Quantum.Stages.Rules.Ext

/-! # The law of the answer -/

public section

namespace QL.Deferred

open Crypto Crypto.Quantum Matrix QL.Stream Part1 Ket
open scoped ENNReal

variable {S : Type} {N : ℕ} {op : S → Option (Order Crypto.Gate)} {next : S → Bool → S}

/-! ## The law of the state of the control -/

section
variable {k : ℕ} {s : S} {Φ : Amp (Fin N)}

/-- Only states that are reached by orders count. -/
theorem walk_congr {M : Type} [AddCommMonoid M] {F F' : S → Amp (Fin N) → M}
    (h : ∀ l t, Orders N op next k s l t → F t = F' t) :
    walk op next (Order.elem N) F k s = walk op next (Order.elem N) F' k s := by
  induction k generalizing s with
  | zero => exact h _ _ .done
  | succ k ih =>
    funext Φ
    obtain ⟨order, elem⟩ | ⟨_, _, _, order, elem, -⟩ | ⟨_, order, elem⟩ := Order.elem_cases (N := N) (op s) <;>
      simp only [walk, elem, perform]
    exacts [by rw [ih fun _ _ run => h _ _ (.idle order run)], by rw [ih fun _ _ run => h _ _ (.gate order run)],
      Finset.sum_congr rfl fun b _ => by rw [ih fun _ _ run => h _ _ (.read order run)]]

theorem ofReal_walk {F : S → Amp (Fin N) → ℝ} (nonneg : ∀ t Φ, 0 ≤ F t Φ) : 0 ≤ walk op next (Order.elem N) F k s Φ ∧
    .ofReal (walk op next (Order.elem N) F k s Φ) =
      walk op next (Order.elem N) (fun t Φ => ENNReal.ofReal (F t Φ)) k s Φ := by
  induction k generalizing s Φ with
  | zero => exact ⟨nonneg .., rfl⟩
  | succ k ih =>
    rcases e : (op s).bind (Order.elem N) with _ | _ | _ <;> simp only [walk, e, perform]
    exacts [ih, ih, ⟨Finset.sum_nonneg fun _ _ => ih.1,
      (ENNReal.ofReal_sum_of_nonneg fun _ _ => ih.1).trans (Finset.sum_congr rfl fun _ _ => ih.2)⟩]

open Classical in
private theorem tsum_walk (g : S → ℝ≥0∞) :
    ∑' t, walk (M := S → ℝ≥0∞) op next (Order.elem N) (fun t Φ => Pi.single t (.ofReal (nsq Φ))) k s Φ t * g t =
      walk op next (Order.elem N) (fun t Φ => .ofReal (nsq Φ) * g t) k s Φ := by
  induction k generalizing s Φ with
  | zero => exact (tsum_eq_single s fun t ne => by simp [walk, ne]).trans (by simp [walk])
  | succ k ih =>
    rcases e : (op s).bind (Order.elem N) with _ | _ | _ <;>
      simp only [walk, e, perform, ← ih, Fintype.sum_bool, Pi.add_apply, add_mul, ENNReal.tsum_add]

private theorem walk_nsq : walk op next (Order.elem N) (fun _ => nsq) k s Φ = nsq Φ := by
  induction k generalizing s Φ with
  | zero => rfl
  | succ k ih =>
    rcases e : (op s).bind (Order.elem N) with _ | ⟨g, q⟩ | _ <;> simp only [walk, e, perform, ih]
    exacts [nsq_mulVec_of_isometry _ (QGate.isUnitary_on (isUnitary_gateSet _ g.2) _) _, sum_nsq_sift ..]

variable (N op next k s) in
open Classical in
/-- The state of the control after `k` steps on `N` cells. -/
noncomputable def walkLaw : PMF S :=
  ⟨walk (M := S → ℝ≥0∞) op next (Order.elem N) (fun t Φ => Pi.single t (.ofReal (nsq Φ))) k s (ket fun _ => false),
    ENNReal.summable.hasSum_iff.2 (by
      simpa [← (ofReal_walk fun _ => nsq_nonneg).2, walk_nsq, nsq_ket] using tsum_walk (Φ := ket fun _ => false) 1)⟩

theorem tsum_walkLaw (g : S → ℝ≥0∞) : ∑' t, walkLaw N op next k s t * g t =
    walk op next (Order.elem N) (fun t Φ => .ofReal (nsq Φ) * g t) k s (ket fun _ => false) := tsum_walk g

end

/-! ## The law of the last state of the stream -/

/-- The cells are in the state `Φ`, and the other wires are blank. -/
private noncomputable abbrev laid (Φ : Amp (Fin N)) : Amp Spot := Amp.ext (fun c => (false, c.1)) Φ

private theorem cell_injective : (fun c : Fin N => ((false, c.1) : Spot)).Injective :=
  fun _ _ e => Fin.ext (congrArg Prod.snd e)

private theorem act_laid {g : Crypto.Gate} (q : Fin g.numQubits ↪ Fin N) {l : List ℕ} (hl : ∀ j, l.getD j.1 0 = q j)
    (Φ : Amp (Fin N)) : (Order.given (.inl (g, l))).gates.act (laid Φ) = laid ((gateOf g.mat).on q *ᵥ Φ) := by
  have gates : (Order.given (.inl (g, l))).gates = (Elem.gatesOf ⟨g, q, q.injective⟩).on fun c => (false, c.1) := by
    have wire j : (l.map (false, ·)).getD j default = (false, l.getD j 0) := List.getD_map ..
    have first := fun h => hl ⟨0, h⟩
    have second := fun h => hl ⟨1, h⟩
    have third := fun h => hl ⟨2, h⟩
    cases g <;> simp [Order.given, QL.Order.gates, Elem.gatesOf, Circ.on, Gate.map, -List.getD_eq_getElem?_getD, wire,
      first, second, third]
    rfl
  have op : (gateOf g.mat).on q = gatesOp (Elem.gatesOf ⟨g, q, q.injective⟩) := by
    rw [on_gateOf, show onQubits g.mat q = _ from Elem.onQubits_eq ⟨g, q, q.injective⟩, submatrix_submatrix]
    exact congrArg₂ (submatrix _) (funext (bitsEquiv N).right_inv) (funext (bitsEquiv N).right_inv)
  rw [gates, op, (Elem.wf_gatesOf _).gatesOp_mulVec]
  exact Circ.act_on_push cell_injective ..

private theorem sift_laid (c : Fin N) (b : Bool) (Φ : Amp (Fin N)) :
    sift (· (false, c.1)) b (laid Φ) = laid (sift (· c) b Φ) := by
  funext y
  simp only [sift, laid, Amp.ext_apply cell_injective, Function.comp]
  split_ifs <;> rfl

/-- The steps of the control. -/
private theorem mean_steps {f : List Bool → ℝ≥0∞} {tell : ℕ × S → List Bool} {k k' : ℕ} {s : S} (long : k ≤ k')
    (Φ : Amp (Fin N)) : ((steer N op next).plot tell k' (k, s)).mean (fun s _ => f s) (laid Φ) =
      walk op next (Order.elem N) (fun s' Φ => .ofReal (nsq Φ) * f (tell (0, s'))) k s Φ := by
  induction k' generalizing k s Φ with
  | zero =>
    obtain rfl := Nat.le_zero.1 long
    rw [Steer.plot, Plot.mean, ← (Function.extend_injective (cell_injective (N := N)) fun _ => false).tsum_eq,
      tsum_fintype, walk, nsq,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _, Finset.sum_mul]
    · simp only [laid, Amp.ext_extend cell_injective]
    · exact fun y ne => by_contra fun off => ne (by simp [laid, Amp.ext, Acts.push, Function.extend_apply' _ _ _ off])
  | succ k' ih =>
    obtain _ | k := k
    · exact ih k'.zero_le Φ
    simp only [walk, Steer.plot, steer_succ, (steer_succ false).1]
    obtain ⟨idle, elem⟩ | ⟨gate, l, q, order, elem, -, cells⟩ | ⟨c, order, elem⟩ := Order.elem_cases (N := N) (op s)
    · simp only [elem, perform, idle]
      exact ih (by omega) _
    · simp only [elem, perform, order]
      exact (congrArg _ (act_laid q cells _)).trans (ih (by omega) _)
    · simp only [elem, perform, order]
      exact Finset.sum_congr rfl fun z _ => (congrArg _ (sift_laid ..)).trans (ih (by omega) _)

/-- The last state has the law that it has when the operations are carried out on `N` cells. -/
theorem hasLaw_plot {b k k' : ℕ} {s : S} {tell : ℕ × S → List Bool} (long : k ≤ k') :
    ((steer N op next).plot tell k' (k, s)).HasLaw b ((walkLaw N op next k s).map fun s' => padded b (tell (0, s'))) :=
  fun g => by
    rw [PMF.tsum_map_mul, tsum_walkLaw, ← mean_steps (f := fun s => g (padded b s)) long, ← Amp.ket_eq, laid,
      Amp.ext_ket cell_injective, Function.extend_const]

end QL.Deferred
