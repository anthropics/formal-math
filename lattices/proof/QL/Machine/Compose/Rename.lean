/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Value.Calls
public import QL.Machine.Runs.Partial
import Crypto.Machine.Paths

/-! # The value of a program with renamed oracles -/

public section

open scoped ENNReal

namespace QL.Tape

open Crypto Crypto.Comp ITree
open Prog (Control Store)

universe u

variable {Ω Ω' Ξ Ξ' ω : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} (φ : Θ.Hom Θ') {V' : FnT (effSig Θ') ω} {τ : ℝ≥0∞}

/-- A call of `o` is worth what the call of `φ o` is worth; the other effects keep their worth. -/
@[expose] noncomputable def pulled (V' : FnT (effSig Θ') ω) : FnT (effSig Θ) ω :=
  through V' fun q => mapNames φ (perform q.1 q.2)

theorem good_pulled (h : V'.Good ⊤) : (pulled φ V').Good ⊤ := good_through h

theorem val_pulled {α : Type u} (t : Comp Θ α) (f : α → ω → ℝ≥0∞) :
    val V' (mapNames φ t) f = val (pulled φ V') t f :=
  val_through (fun _ => rfl) (fun e q => mapNames_bind φ (perform e q)) t

variable {φ} in
/-- A bound on the value of the run, with calls valued through `φ`, holds for the renamed program. -/
theorem Goes.mapNames {_ : Watch} {P : Prog Ω Ξ} {post M D μ B w} (hV : V'.Good ⊤)
    (h : Goes (pulled φ V') τ post M w P D μ B) :
    Goes V' τ post M w (P.mapNames φ.call φ.qcall) D μ B := fun n soon m hm => by
  refine ((runValue_le_of_lockstep (R := fun c d => c.Renamed φ d) (φ := Comp.mapNames φ) (x := 0) hV (val_pulled φ)
    (fun _ _ => all_mapNames.2) (fun _ _ r sp => r.fp_eq ▸ sp) (fun c d r => ?_) (fun c d r hc sp μ => ?_)
    (fun c d r hc => ?_) hm
    (.root φ P 0 w D)).trans_eq (zero_add _)).trans (h n soon m hm)
  · obtain ⟨@⟨_, _, _, _, _, _, P, pc⟩⟩ := r
    refine ⟨id, fun ok A le u hu => ok A le u ?_⟩
    obtain ⟨i, hi, e⟩ := Option.map_eq_some_iff.1 (Prog.at?_mapNames .. ▸ hu)
    cases i <;> cases e
    exact hi
  · exact (Upto.final (r.final.2 hc) (r.fp_eq ▸ sp)).mono le_rfl (by simp [r.C_eq])
  · exact ⟨mt r.final.1 hc, (r.next w).flip.mono fun _ _ h => ⟨h.1, h.2.ge⟩⟩

end QL.Tape
