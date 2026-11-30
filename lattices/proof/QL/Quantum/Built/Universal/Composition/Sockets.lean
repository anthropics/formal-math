/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Units.Sockets
public import QL.Quantum.Built.Universal.Jobs

/-! # Calls of two subroutines as operators -/

public section

namespace QL

open Crypto Quantum Ket Matrix Function Staged

variable {a o a' o' n A O : ℕ}

variable {β : HBox a o}

/-- One call, on the first input and output wires. -/
private theorem seenAs_once [HMode] [Phase] (γ : HBox A O) (ha : a' ≤ A) (ho : o' ≤ O) :
    γ.stepOf.SeenAs (((HUnit.once false A O).narrow a' o').box HUnit.wf_once.narrow γ).stepOf := by
  classical
  have emb := HUnit.emb_once (β := γ)
  obtain ⟨_, whole⟩ := HUnit.carries_stepOf HUnit.wf_once γ
  obtain ⟨e, narrow⟩ := whole.narrow ha ho
  let cut {W : Type} (p : (Fin O → Bool) × W) := (p.1 ∘ Fin.castLE ho, fun k : {k : Fin O // ¬k < o'} => p.1 k, p.2)
  let join {W : Type} (p : (Fin o' → Bool) × ({k : Fin O // ¬k < o'} → Bool) × W) :=
    (fun k : Fin O => if h : k < o' then p.1 ⟨k, h⟩ else p.2.1 ⟨k, h⟩, p.2.2)
  have back {W} (p : _ × W) : join (cut p) = p :=
    Prod.ext (funext fun k => by dsimp only [join, cut]; split <;> rfl) rfl
  have inj := (injective_id.prodMap e.injective).comp
    ((LeftInverse.injective back).comp (injective_id.prodMap emb.inj))
  refine ⟨_, inj, Prod.ext rfl ((congrArg (fun w => e (_, w)) emb.zero).trans narrow.1),
    fun p k => (by simp [k.2.trans_le ho, Fin.castLE] : p.1 (k.castLE ho) = _), fun y p => ?_⟩
  let _ : Fintype (((HUnit.once false A O).box HUnit.wf_once γ).stepOf.narrowed a' ho).W :=
    instFintypeProd ..
  have acts := narrow.embeds HUnit.wf_once.narrow y
  simp only [Socket.narrowed, mat_seq, mat_map, mat_step] at acts ⊢
  refine .trans (funext fun r => ?_) (Acts.push_eq_mulVec inj _).symm
  have through := acts.comp
    (((Intertwines.funMatrix (f := Prod.map id _) (g := cut ∘ _) (v := fun p => p) fun _ => rfl).mul (emb.V _)).mul
      (.funMatrix (f := cut ∘ _) (v := fun p => p) fun _ => back _))
  simp only [funMatrix_id, Matrix.one_mul, Matrix.mul_one] at through
  exact through.apply r p

/-- Only the operators count. -/
private theorem seenAs_of_mat {δ : HBox A O} {C} (same : ∀ x, (C x).mat = δ.V x) {𝓢 : Socket a o}
    (h : δ.stepOf.SeenAs 𝓢) : Socket.SeenAs ⟨δ.W, δ.zero, C⟩ 𝓢 := by
  simpa only [Socket.SeenAs, same, mat_step] using h

open HUnit in
theorem Universal.joins_sock [mode : HMode] [Phase] (allow : mode.allow) {γ : HBox (a + a') (o + o')} {C U}
    (hC : ∀ x, (C x).mat = γ.V x) (hU : Seconds γ U true) :
    (sock γ C U).Joins ((callFirst a o a' o').box (mode := mode.both) wf_callFirst γ).stepOf
      ((callSecond a o a' o').box (mode := mode.both) (wf_callSecond allow) γ).stepOf :=
  let _ := mode.both
  have ⟨_, given, second⟩ := hU
  ⟨seenAs_of_mat hC (seenAs_once γ le_self_add le_self_add), _, given,
    seenAs_of_mat (δ := γ.flip) second (seenAs_once γ.flip le_add_self le_add_self)⟩

end QL
