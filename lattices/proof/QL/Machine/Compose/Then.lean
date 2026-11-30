/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Compose.Value
public import QL.Machine.Text.Code
public import QL.Machine.Text.Respells
public import QL.Machine.Recorded.Hosts
import Crypto.Asm.Guest
import Crypto.Machine.Footprint
import Crypto.Words.WriteAt

/-! # One text after the other, in the same frame

If the first text leaves through its end only, the second one is run on the store that the first one has left. -/

public section

namespace Crypto

open ITree Crypto.Comp

variable {Ω Ω' Ξ Ξ' α β : Type} {F G A : Prog Ω Ξ}

namespace Prog

theorem size_mapNames (f : Ω → Ω') (g : Ξ → Ξ') : (P : Prog Ω Ξ) → (P.mapNames f g).size = P.size
  | .nil => rfl
  | .cons _ P => congrArg (· + 1) (size_mapNames f g P)

/-- The text is not empty, and no jump leads beyond its end. -/
structure Ends (F : Prog Ω Ξ) : Prop where
  pos : 0 < F.size
  inside : ∀ j i t, F.at? j = some i → i.target = some t → t ≤ F.size

theorem andThen_eq_behind (F A : Prog Ω Ξ) : F.andThen A = A.behind F.toList := by
  rw [behind, foldr_toList, length_toList, andThen]

theorem size_andThen (F A : Prog Ω Ξ) : (F.andThen A).size = A.size + F.size := by
  rw [andThen_eq_behind, size_behind, length_toList]

private theorem later_append (k : ℕ) (Q : Prog Ω Ξ) :
    (P : Prog Ω Ξ) → (P.append Q).later k = (P.later k).append (Q.later k)
  | .nil => rfl
  | .cons _ P => congrArg (cons _) (later_append k Q P)

private theorem later_later (k n : ℕ) : (P : Prog Ω Ξ) → (P.later k).later n = P.later (k + n)
  | .nil => rfl
  | .cons i P => congrArg₂ cons (by cases i <;> simp [Instr.later, Nat.add_assoc]) (later_later k n P)

theorem andThen_assoc (F G A : Prog Ω Ξ) : (F.andThen G).andThen A = F.andThen (G.andThen A) := by
  have assoc (P Q R : Prog Ω Ξ) : (P.append Q).append R = P.append (Q.append R) := by
    rw [← foldr_toList, ← foldr_toList Q P, toList_foldr, List.foldr_append, foldr_toList, foldr_toList]
  rw [andThen, size_andThen, andThen, assoc, andThen, andThen, later_append, later_later]

private theorem append_nil : (P : Prog Ω Ξ) → P.append nil = P
  | .nil => rfl
  | .cons _ P => congrArg (cons _) (append_nil P)

theorem Classical.andThen (hF : F.Classical) (hA : A.Classical) : (F.andThen A).Classical :=
  andThen_eq_behind .. ▸ hA.behind _ (by rwa [foldr_toList, append_nil])

private theorem withholds_toList {n} : (P : Prog Ω Ξ) → P.Withholds n → ∀ i ∈ P.toList, (cons i nil).Withholds n
  | .nil, _ => nofun
  | .cons i P, own => by
    rcases i with _ | _ | ⟨_ | _, _⟩ | _ | _ | _ | _ | _
    case call.text => exact List.forall_mem_cons.2 ⟨⟨own.1, own.2.1, trivial⟩, withholds_toList P own.2.2⟩
    all_goals exact List.forall_mem_cons.2 ⟨trivial, withholds_toList P own⟩

instance {o} [own : QL.Withheld o F] [QL.Withheld o A] : QL.Withheld o (F.andThen A) :=
  andThen_eq_behind .. ▸ .behind (withholds_toList F own.withholds)

namespace Ends

theorem andThen (hF : F.Ends) (hG : G.Ends) : (F.andThen G).Ends := by
  refine ⟨by have := hF.pos; rw [size_andThen]; omega, fun j i t hi ht => ?_⟩
  rw [size_andThen]
  obtain early | late := lt_or_ge j F.size
  · exact le_add_left (hF.inside j i t ((at?_append _ F j early).symm.trans hi) ht)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' late
  rw [andThen_eq_behind, ← length_toList, at?_behind, length_toList] at hi
  obtain ⟨i, here, rfl⟩ := Option.map_eq_some_iff.1 hi
  cases i <;> cases ht <;> exact Nat.add_le_add_right (hG.inside _ _ _ here rfl) _

theorem mapNames (h : F.Ends) (f : Ω → Ω') {g : Ξ → Ξ'} : (F.mapNames f g).Ends := by
  refine ⟨(size_mapNames f g F).symm ▸ h.pos, fun j i t hi ht => ?_⟩
  obtain ⟨i, here, rfl⟩ := Option.map_eq_some_iff.1 (at?_mapNames .. ▸ hi)
  rw [size_mapNames]
  cases i <;> cases ht <;> exact h.inside _ _ _ here rfl

theorem silence {F : Prog (Adjoin Ω) Ξ} (h : F.Ends) : (QL.silence F).Ends := by
  refine ⟨(QL.Machine.size_renameCalls id F).symm ▸ h.pos, fun j i t hi ht => ?_⟩
  obtain ⟨i, here, rfl⟩ := Option.map_eq_some_iff.1 ((QL.Machine.at?_renameCalls id F j).symm.trans hi)
  rw [QL.silence, QL.Machine.size_renameCalls]
  rcases i with _ | _ | ⟨(_ | _) | _, _⟩ | _ | _ | _ | _ | _ <;> cases ht <;> exact h.inside _ _ _ here rfl

/-- The first text stands at the beginning, and its end is the beginning of the second one. -/
private theorem placed (h : F.Ends) (A : Prog Ω Ξ) :
    Placed F (F.andThen A) (min · F.size) fun j => min (j + 1) F.size - 1 := by
  refine ⟨fun j i hi => ?_, fun j => by have := h.pos; omega⟩
  have early := at?_some_lt hi
  refine ⟨?_, by omega⟩
  rw [min_eq_left early.le, Prog.andThen, at?_append _ F j early, hi]
  cases i <;> simp only [Instr.retarget] <;> rw [min_eq_left (h.inside _ _ _ hi rfl)]

end Ends

private theorem toList_injective : ∀ {P Q : Prog Ω Ξ}, P.toList = Q.toList → P = Q := fun {P Q} same => by
  rw [← append_nil P, ← append_nil Q, ← foldr_toList, ← foldr_toList, same]

private theorem toList_later (k : ℕ) : (P : Prog Ω Ξ) → (P.later k).toList = P.toList.map (.later k)
  | .nil => rfl
  | .cons _ P => congrArg (_ :: ·) (toList_later k P)

theorem toList_plugNames (σ : Ω → Callee Ω' Ξ) :
    (P : Prog Ω Ξ) → (P.plugNames σ).toList = P.toList.map (.plugNames σ)
  | .nil => rfl
  | .cons _ P => congrArg (_ :: ·) (toList_plugNames σ P)

variable {Θ : QSig Ω Ξ} {w : ℕ} {C : Store} {t : Comp Θ α} {k : α → Comp Θ β}

/-- The sequence: steps add, the space is the larger one, the qubits are the same. -/
theorem Runs.andThen {S R} (ends : F.Ends) (first : F.Runs Θ w 0 C t S)
    (rest : ∀ a D κ, S a D κ → A.Runs Θ w 0 D (k a) (after κ R)) : (F.andThen A).Runs Θ w 0 C (t.bind k) R := by
  refine Nat.zero_min F.size ▸ (ends.placed A).runs (fun j early => by rw [size_andThen]; omega) first
    fun j late a D κ r => ?_
  rw [min_eq_right late, andThen_eq_behind, ← length_toList]
  exact ((rest a D κ r).along (φ := id) (rest a D κ r).total id fun fuel => rel_eq.2 (tree_behind _ fuel)).of_path
    fun _ _ _ _ _ ⟨_, κ', same, le, r⟩ => by subst same; exact ⟨κ', le, r⟩

theorem plugNames_andThen (σ : Ω → Callee Ω' Ξ) (F A : Prog Ω Ξ) :
    (F.andThen A).plugNames σ = (F.plugNames σ).andThen (A.plugNames σ) := by
  refine toList_injective ?_
  simp only [toList_plugNames, andThen_eq_behind, toList_behind, List.length_map, toList_later, List.map_append,
    List.map_map]
  exact congrArg _ (List.map_congr_left fun i _ => by cases i <;> rfl)

/-- A text behind a host. -/
theorem _root_.QL.Machine.IsHost.andThen {Ωg Ξg : Type} {F : Prog Ωg Ξg → Prog Ω Ξ} (B : Prog Ω Ξ) :
    QL.Machine.IsHost F → QL.Machine.IsHost fun A => (F A).andThen B
  | ⟨.host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) n wid emb h hq fr body inner, _, plug⟩ =>
    ⟨.host n wid emb h hq fr (body.andThen (B.plugNames fun o => .name (.inl o))) inner, trivial, fun A => by
      simp only [plug, HostProgram.plug, plugNames_andThen]
      exact congrArg _ (plugNames_plugNames (φ := Sum.inl) (fun _ => rfl) B).symm⟩

end Prog

/-! ## Code without literals -/

namespace Asm.Code

open Prog (Store)

variable {c : Code Ω Ξ}

theorem ends_text (pos : 0 < c.size) : c.text.Ends :=
  have size : c.text.size = c.size := c.size_emit 0 .nil
  ⟨size ▸ pos, fun _ _ _ hi ht => size ▸ (c.target_emit 0 hi ht).2.trans_eq (Nat.zero_add _)⟩

/-- The code writes registers that it names only. -/
private theorem mem_dests {r} (c : Code Ω Ξ r) {x} (h : x ∈ c.dests) : ∃ d, x = .inl (2 * d) ∨ x = .inr (areg d) := by
  induction c <;> simp only [dests, Finset.mem_union, Finset.mem_biUnion, Finset.notMem_empty] at h
  case atom u =>
    rcases u with ⟨_, _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
      simp only [Atom.lower, dest, Finset.mem_singleton, Finset.notMem_empty] at h <;>
      first | exact ⟨_, .inl h⟩ | exact ⟨_, .inr h⟩
  case measure => exact ⟨_, .inl (Finset.mem_singleton.1 h)⟩
  all_goals grind

/-- From a first store to a first store, within the addresses `n`. -/
theorem Runs.text_start {Θ : QSig Ω Ξ} {w n N : ℕ} {h : ℕ∞} {ps : List ℕ} {input : List Word} {t : Comp Θ α}
    {next : α → List ℕ × List Word} (run : c.Runs Θ 0 (inMemory (.Iio n) h) w (Store.start ps input).forget t
      fun a D k => D = (Store.start (next a).1 (next a).2).forget ∧ k ≤ N) (plain : c.pool ⊆ ∅) (few : ps.length ≤ 4)
    (few' : ∀ a, (next a).1.length ≤ 4) (small : ∀ v ∈ ps, v ≤ n) :
    c.text.Runs Θ w 0 (Store.start ps input).forget t fun a D κ => D = (Store.start (next a).1 (next a).2).forget ∧
      κ.steps ≤ N ∧ κ.space ≤ (input.length + n + (c.dests.card + 4) * (n + N + 2) : ℕ) + h := by
  have loaded : Pool.Loaded ∅ (Store.start ps input).forget :=
    ⟨fun v hv => (NatSet.notMem_empty v hv).elim, fun v hv => (NatSet.notMem_empty v hv).elim⟩
  refine (((decode_forget_start few input).symm ▸ run).text plain loaded rfl).mono ?_
  rintro a E κ ⟨k, ⟨shown, steps⟩, time, -, near, space⟩
  refine ⟨?_, time.trans steps, (space n (.range n) (Prog.aregs_start_le small input) (Finset.coe_range n).ge).trans
    (add_le_add_left (Nat.cast_le.2 ?_) _)⟩
  · have beyond {l : List ℕ} (short : l.length ≤ 4) {x} (far : 5 ≤ x) : writeAt (fun _ => 0) 1 l x = 0 :=
      writeAt_outside _ _ _ (.inr (by omega))
    obtain ⟨regs, aregs, mem, record⟩ := E
    obtain ⟨data, addr, rfl, rfl⟩ := Store.mk.inj shown
    congr 1 <;> funext x
    · by_cases named : .inl x ∈ c.dests
      · obtain ⟨d, e | e⟩ := c.mem_dests named <;> cases e
        exact congrFun data d
      · exact near.regs x named
    · by_cases low : x < 5
      · exact (congrArg aregs (ite_eq_left low).symm).trans (congrFun addr x)
      refine .trans ?_ (beyond (few' a) (not_lt.1 low)).symm
      by_cases named : .inr x ∈ c.dests
      · obtain ⟨d, e | e⟩ := c.mem_dests named <;> cases e
        exact (congrFun addr d).trans (beyond (few' a) (not_lt.1 fun lt => low ((ite_eq_left lt).trans_lt lt)))
      · exact (near.aregs x named).trans (beyond few (not_lt.1 low))
  · have first : (Store.start ps input).forget.fp ≤ (Store.start ps input).fp + input.length := by
      simpa using! Prog.Control.fp_forget_le (c := .root (.nil : Prog Ω Ξ) 0 id 0 (.start ps input))
        (by simpa using Store.inputs_start ps input)
    have told := (Store.fp_start_le small input).trans (Nat.mul_le_mul few (Prog.wt_le_succ n))
    have far : Prog.wt (n + 2 ^ 64 * k) ≤ n + N + 2 := by
      grw [Prog.wt_mono (show n + 2 ^ 64 * k ≤ 2 ^ 64 * (n + k) by omega), Prog.wt_mul_le, Prog.wt_le_succ]
      omega
    have parts := c.dests.card_toLeft_add_card_toRight
    rw [spaceBound, Finset.card_range, ← parts]
    nlinarith [Nat.mul_le_mul_left c.dests.toRight.card far, Nat.zero_le (c.dests.toLeft.card * (n + N))]

end Asm.Code

end Crypto
