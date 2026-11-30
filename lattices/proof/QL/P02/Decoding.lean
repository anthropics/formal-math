/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Q.Unit
public import QL.Quantum.Texts.Calls.Serves
import QL.Quantum.Built.Universal.Unitary
import QL.Quantum.Stages.Cut
import QL.Quantum.Built.Universal.Basic

/-! # Decoders from the unitary implementation of a decoding algorithm -/

public section

namespace QL.P02

open Alg

/-- An implementation for all inputs. -/
private theorem implementing_top {X Y : Type} {code : X → List Bool} {read : List Bool → Y} {P : X → Printed Y}
    {a o a' o' : ℕ} {𝓢 : Socket a o} {𝓢' : Socket a' o'}
    (h : implementing (fun x : Subtype (⊤ : X → Prop) => code x) (fun _ => read) (P ·.1) True ⊤ 𝓢 𝓢') :
    implementing code (fun _ => read) P True ⊤ 𝓢 𝓢' := by
  obtain ⟨n, l, plan, write, start, timed, plays, reads, zero, finite, decides, lay, compiles, out⟩ := h
  let φ (x : X) : Subtype (⊤ : X → Prop) := ⟨x, trivial⟩
  exact ⟨n, l, plan ∘ φ, write ∘ φ, start, ⟨timed.1, timed.2.1, fun x x' => timed.2.2 (φ x) (φ x')⟩,
    (plays <| φ ·), (reads <| φ ·), zero, finite, decides, _,
    compiles.pull_unitaries fun _ _ => Subtype.mk.inj, (out <| φ ·)⟩

variable [HMode] [Phase] {Γ : Ctx} {a o j k l w : Γ.ι → ℕ}
  {t : ∀ i, Coset (k i) (l i) → Alg holeSig (Coefficients (k i))}
  (fast : HFast (Γ.ext (fun i => Coset (k i) (l i)) ⊤) (fun z => a z.1) (fun z => o z.1) (fun _ => 1) (fun z => j z.1)
    fun z => t z.1 z.2.1) (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (hj : PolyU Γ j) (hk : PolyU Γ k)
  (hl : PolyU Γ l)

include fast hΓ hk hl ha ho hj in
/-- Fact 19.2 (Fact 2.2 of paper 3) for a decoding algorithm. -/
theorem exists_decoding [HSlot.Listed] [Among] (hw : PolyU Γ w)
    (fits : ∀ i x y, (t i x).Out holeAns y → coefOf _ (w i) (coefBits (w i) y) = y)
    (allow : HMode.allow := by trivial) :
    ∃ U : ∀ i, HUnit (k i * l i) (k i * w i), Poly Γ U ∧ (PBd Γ fun i => (U i).cost) ∧
      ∀ i, (U i).WF (a i) (o i) ∧ ((U i).calls ≤ 2 * j i ∧ (U i).OnFixed) ∧
        (∀ wf (β : HBox (a i) (o i)) x, (t i x).Dist (holeLaws β) ((boxDecoder ((U i).box wf β)).law x)) ∧
        ∀ A, (∀ x, Follows (a i) (o i) (A x) (t i x)) → Builds (a i) (o i) (decoding A) (U i) := by
  obtain ⟨U, poly, cost, spec⟩ := fast.exists_implementing hΓ (small_cos hk hl) ha ho
    (.list_replicate hj (.const false)) fast.flags_sublist_replicate (hk.un_mul hl) (hk.un_mul hw)
    (code := fun i x => .ofFn (vecBits (l i) x))
    (back := fun _ b => ⟨vecOfBits _ _ _ b.1, trivial⟩)
    (Ctx.Le.refl.ext.cut (by poly [poly_coset]) fun _ => trivial)
    (fun _ _ _ => Subtype.ext (by simp only [padTo_ofFn, vecOfBits_vecBits le_rfl]))
    (read := fun i _ y => coefOf _ (w i) (padTo _ y)) (write := fun i _ => coefBits (w i))
    (by poly [poly_coefBits]) (fun z y out => by rw [padTo_ofFn, fits _ _ y out])
    allow
  refine ⟨U, poly, cost, fun i => ⟨(spec i).1,
    (spec i).2.1.imp_left (·.trans_eq (congrArg (2 * ·) List.length_replicate)), fun wf β x => ?_,
    fun A follows => ((spec i).2.2.2 A fun x _ => follows x).mono ?_⟩⟩
  · simpa only [law_boxDecoder, padTo_ofFn] using (spec i).2.2.1 wf β x trivial
  · exact fun _ _ built => ⟨_, rfl, implementing_top built⟩

end QL.P02
