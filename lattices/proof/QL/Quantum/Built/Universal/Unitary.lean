/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Built.Universal.Rounds
import QL.Quantum.Uniform.Rules
import QL.Quantum.Built.Universal.Basic
public import QL.Quantum.Built.Universal.Jobs

/-! # Unitary implementations by the universal template

P03 Fact 2.2 and Lemma 18.8, first step. -/

public section

namespace QL

open Matrix Staged Hole Alg

section
variable [HMode] [Phase] [HSlot.Listed] {Γ : Ctx} {a o a' : Γ.ι → ℕ} {I : Γ.ι → Type} [∀ i, Enc (I i)]
  {P : ∀ i, I i → Prop} {c : (Γ.ext I P).ι → ℕ} {p : Γ.ι → List Bool} {keep : Bool}

section
variable {o' : Γ.ι → ℕ} {Y : ∀ i, I i → Type} [∀ i x, Enc (Y i x)] [∀ i x, Enc.Injective (Y i x)]
  {t : ∀ z : (Γ.ext I P).ι, Alg holeSig (Y z.1 z.2.1)}
  (h : HFast (Γ.ext I P) (fun z => a z.1) (fun z => o z.1) (fun _ => 1) c t) (hΓ : (QCtx.of Γ).Ok)
  (small : Small Γ I P) (ha : PolyU Γ a) (ho : PolyU Γ o) (hp : Poly Γ p)
  (H : ∀ z h y, (t z).Shown (.aloud holeAns) h y → ((flagsOf h).map (keep && ·)).Sublist (p z.1)) (ha' : PolyU Γ a')
  (ho' : PolyU Γ o') {code : ∀ i, I i → List Bool}
  {back : ∀ i, {b // ∃ x, P i x ∧ b = padTo (a' i) (code i x)} → Subtype (P i)}
  (decode : (Γ.ext _ fun i b => ∃ x, P i x ∧ b = padTo (a' i) (code i x)).Le (Γ.ext I P) fun z => ⟨z.1, back z.1 z.2⟩)
  (back_code : ∀ i x hx, back i ⟨_, x, hx, rfl⟩ = ⟨x, hx⟩) {read : ∀ i x, List Bool → Y i x}
  {write : ∀ i x, Y i x → Fin (o' i) → Bool}
  (hw : Poly ((Γ.ext I P).ext _ fun z => (t z).Out holeAns) fun z => write z.1.1 z.1.2.1 z.2.1)
  (spelt : ∀ z y, (t z).Out holeAns y → read z.1 z.2.1 (.ofFn (write z.1 z.2.1 y)) = y)
include h hΓ small ha ho hp H ha' ho' decode back_code hw spelt

/-- `HFast.exists_rounds` for one subroutine. -/
theorem HFast.exists_spelling (allow : HMode.allow := by trivial) :
    ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
      ∀ i, (T i).WF (a i) (o i) ∧ ((T i).calls = applications keep (p i) ∧ (T i).OnFixed) ∧
        (∀ wf (β : HBox (a i) (o i)) x hx, (t ⟨i, x, hx⟩).Dist (holeLaws β)
          ((((T i).box wf β).law (padTo (a' i) (code i x))).map fun y => read i x (.ofFn y))) ∧
        ∀ (A : ∀ x, Printed (Y i x)) (𝓑 : Plug) (_ : 𝓑.Ready (a i) (o i)) {any},
          (∀ x hx, Universal.Spells 𝓑 (a i) (o i) (A x) (t ⟨i, x, hx⟩) any) → ∃ 𝓢 e,
            (T i).Carries 𝓑 (a i) (o i) 𝓢 e ∧ implementing (fun x : Subtype (P i) => code i x) (fun x => read i x)
              (A ·.1) any ⊤ (𝓑.socket (a i) (o i)) 𝓢 := by
  obtain ⟨_, known⟩ := HSlot.Listed.known
  obtain ⟨T, poly, cost, spec⟩ := h.exists_rounds known (two := false) (iff_of_false HSlot.Listed.single nofun) hΓ small
    ha ho hp H ha' ho' decode back_code hw spelt allow
  refine ⟨T, poly, cost, fun i => ?_⟩
  obtain ⟨wf, calls, law, tied⟩ := spec i
  exact ⟨wf, calls.imp_left (·.calls_eq), law, fun A 𝓑 ready any =>
    tied (fun x 𝓡 => A x (Universal.fused 𝓡.toSocket)) 𝓑 ready any⟩

/-- `HFast.exists_spelling` for algorithms whose jobs carry out the printed circuits exactly. -/
theorem HFast.exists_implementing [Among] (allow : HMode.allow := by trivial) :
    ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
      ∀ i, (T i).WF (a i) (o i) ∧ ((T i).calls ≤ applications keep (p i) ∧ (T i).OnFixed) ∧
        (∀ wf (β : HBox (a i) (o i)) x hx, (t ⟨i, x, hx⟩).Dist (holeLaws β)
          ((((T i).box wf β).law (padTo (a' i) (code i x))).map fun y => read i x (.ofFn y))) ∧
        ∀ A : ∀ x, Printed (Y i x), (∀ x hx, Follows (a i) (o i) (A x) (t ⟨i, x, hx⟩)) →
          Builds (a i) (o i)
          (implementing (fun x : Subtype (P i) => code i x) (fun x => read i x) (A ·.1)) (T i) :=
  have ⟨T, hT, cost, spec⟩ := h.exists_spelling hΓ small ha ho hp H ha' ho' decode back_code hw spelt allow
  ⟨T, hT, cost, fun i => have ⟨wf, calls, law, tied⟩ := spec i
    ⟨wf, calls.imp_left Eq.le, law, fun A follows 𝓑 ready =>
      tied A 𝓑 ready.any fun x hx => (follows x hx).spells ready.good⟩⟩

end

open Common

variable {kinds : List HSlot} (known : HSlot.Lists kinds) {two : Bool} (modes : HMode.two ↔ two)
  {O : ∀ i, I i → Type} [∀ i, Enc.Injective (I i)] [∀ i x, Enc (O i x)] [∀ i x, Enc.Injective (O i x)]
  {t : ∀ z : (Γ.ext I P).ι, Alg holeSig (Option (O z.1 z.2.1))}
  (h : HFast (Γ.ext I P) (fun z => a z.1) (fun z => o z.1) (fun _ => 1) c t) (hΓ : (QCtx.of Γ).Ok)
  (ha : PolyU Γ a) (ho : PolyU Γ o) (hp : Poly Γ p)
  (H : ∀ z h y, (t z).Shown (.aloud holeAns) h y → ((flagsOf h).map (keep && ·)).Sublist (p z.1)) (ha' : PolyU Γ a')
  (fit : ∀ i x, P i x → (bitsOf x).length ≤ a' i)
include h hΓ ha ho hp H ha' fit

omit [HSlot.Listed] in
include known modes in
open Universal in
/-- The input and the output are written in the usual way. -/
private theorem HFast.exists_written (allow : HMode.allow := by trivial)
    (copies : Γ.ι → List Bool → Prop := fun _ => ⊤)
    (listed : ∀ i t, copies i ((schedule two keep t (p i)).reduceOption.map Prod.snd) := by
      exact fun _ _ => trivial) :
    ∃ m, PolyU Γ m ∧ ∀ o' : Γ.ι → ℕ, PolyU Γ o' → (∀ i, m i ≤ o' i) →
      ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
        ∀ i, (T i).WF (a i) (o i) ∧ ((T i).Shares two (applications keep (p i)) ∧ (T i).OnFixed) ∧
          (∀ wf (β : HBox (a i) (o i)) x hx, (t ⟨i, x, hx⟩).Dist (holeLaws β) (((T i).box wf β).orc (I i) (O i) x)) ∧
          ∀ (A : ∀ x, Universal.Given (a i) (o i) → Script (Option (O i x)) → Prop) (𝓑 : Plug)
            (_ : 𝓑.Ready (a i) (o i)),
            (∀ x hx 𝓡, (given (a i) (o i) 𝓑 two).Admits True 𝓡 → SpellsAt 𝓡 𝓑.env (A x 𝓡) (t ⟨i, x, hx⟩)) →
              ∃ 𝓢 e, (T i).Carries 𝓑 (a i) (o i) 𝓢 e ∧ Implements (fun x : Subtype (P i) => bitsOf x.1)
                (fun _ => reading) (A ·.1) (given (a i) (o i) 𝓑 two) 𝓢 True (copies i) := by
  obtain ⟨k, hk, short⟩ := h.feas.small
  obtain ⟨m, hm, le⟩ := (ok_of_fit fit hΓ ha').exists_le ((PBd.const 2).mul hk)
  refine ⟨m, hm, fun o' ho' hmo => ?_⟩
  have spelt z y (out : (t z).Out holeAns y) : reading (.ofFn (writeOut (o' z.1) y)) = y :=
    reading_writeOut fun v hv => by
      obtain rfl : y = some v := hv
      have : leafCount v ≤ k z := (Nat.le_add_left ..).trans (short z _ out)
      exact ((Nat.mul_le_mul_left 2 this).trans (le z)).trans (hmo _)
  obtain ⟨T, hT, cost, spec⟩ := h.exists_rounds known modes (Y := fun i x => Option (O i x)) hΓ (small_of_fit fit ha')
    ha ho hp H ha' ho' (code := fun _ => bitsOf) (back := fun i b => (inputHeld ⟨i, b⟩).2) (le_inputHeld fit ha')
      (fun _ _ => inputHeld_eq fit)
    (read := fun _ _ => reading) (write := fun i _ => writeOut (o' i)) (poly_writeOut ho'.weaken⁺ .var) spelt
    allow copies listed
  refine ⟨T, hT, cost, fun i => ?_⟩
  obtain ⟨wf, calls, law, tied⟩ := spec i
  refine ⟨wf, calls, fun wf β x hx => ?_, fun A 𝓑 ready => tied A 𝓑 ready True⟩
  rw [HBox.orc, ite_eq_left (fit i x hx)]
  exact law wf β x hx

/-- One subroutine; the input and the output are written in the usual way. -/
theorem HFast.exists_spelt (allow : HMode.allow := by trivial) (copies : Γ.ι → List Bool → Prop := fun _ => ⊤)
    (listed : ∀ i t, copies i ((schedule false keep t (p i)).reduceOption.map Prod.snd) := by
      exact fun _ _ => trivial) :
    ∃ m, PolyU Γ m ∧ ∀ o' : Γ.ι → ℕ, PolyU Γ o' → (∀ i, m i ≤ o' i) →
      ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
        ∀ i, (T i).WF (a i) (o i) ∧ ((T i).calls ≤ applications keep (p i) ∧ (T i).OnFixed) ∧
          (∀ wf (β : HBox (a i) (o i)) x hx, (t ⟨i, x, hx⟩).Dist (holeLaws β) (((T i).box wf β).orc (I i) (O i) x)) ∧
          ∀ (A : ∀ x, Printed (Option (O i x))) (𝓑 : Plug) (_ : 𝓑.Ready (a i) (o i)),
            (∀ x hx, Universal.Spells 𝓑 (a i) (o i) (A x) (t ⟨i, x, hx⟩)) → ∃ 𝓢 e,
              (T i).Carries 𝓑 (a i) (o i) 𝓢 e ∧ implementation A (P i) (copies i) (𝓑.socket (a i) (o i)) 𝓢 := by
  obtain ⟨_, known⟩ := HSlot.Listed.known
  obtain ⟨m, hm, units⟩ := h.exists_written known (two := false) (iff_of_false HSlot.Listed.single nofun) hΓ ha ho hp H
    ha' fit allow copies listed
  refine ⟨m, hm, fun o' ho' le => (units o' ho' le).imp fun _ ⟨poly, cost, spec⟩ => ⟨poly, cost, fun i => ?_⟩⟩
  obtain ⟨wf, calls, law, tied⟩ := spec i
  exact ⟨wf, calls.imp_left (·.calls_eq.le), law, fun A 𝓑 ready spells =>
    have ⟨𝓢, e, carries, implements⟩ := tied (fun x 𝓡 => A x (Universal.fused 𝓡.toSocket)) 𝓑 ready spells
    ⟨𝓢, e, carries, fit i, implements⟩⟩

/-- `HFast.exists_spelt` for algorithms whose jobs carry out the printed circuits exactly. -/
theorem HFast.exists_universal [Among] (allow : HMode.allow := by trivial)
    (copies : Γ.ι → List Bool → Prop := fun _ => ⊤)
    (listed : ∀ i t, copies i ((schedule false keep t (p i)).reduceOption.map Prod.snd) := by
      exact fun _ _ => trivial) :
    ∃ m, PolyU Γ m ∧ ∀ o' : Γ.ι → ℕ, PolyU Γ o' → (∀ i, m i ≤ o' i) →
      ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
        ∀ i, (T i).WF (a i) (o i) ∧ ((T i).calls ≤ applications keep (p i) ∧ (T i).OnFixed) ∧
          (∀ wf (β : HBox (a i) (o i)) x hx, (t ⟨i, x, hx⟩).Dist (holeLaws β) (((T i).box wf β).orc (I i) (O i) x)) ∧
          ∀ A : ∀ x, Printed (Option (O i x)),
            (∀ x hx, Follows (a i) (o i) (A x) (t ⟨i, x, hx⟩)) →
              Builds (a i) (o i) (implementation A (P i) (copies i)) (T i) := by
  obtain ⟨m, hm, units⟩ := h.exists_spelt hΓ ha ho hp H ha' fit allow copies listed
  refine ⟨m, hm, fun o' ho' le => (units o' ho' le).imp fun _ ⟨poly, cost, spec⟩ => ⟨poly, cost, fun i => ?_⟩⟩
  obtain ⟨wf, calls, law, tied⟩ := spec i
  exact ⟨wf, calls, law, fun A follows 𝓑 ready => tied A 𝓑 ready.any fun x hx => (follows x hx).spells ready.good⟩

end

/-- Written in the trusted format, the unit makes all its calls on one register. -/
theorem HUnit.OnFixed.steps {G : Type} [Gates G] [Spelling G] {a' o' : ℕ} {T : HUnit a' o'} (h : T.OnFixed) :
    Universal.OnFixed (T.expand.job.gates.unroll.flatMap (HGate.steps (G := G))) := by
  have last : T.expand.job.gates.strays lastRegister = 0 := (HCirc.strays_on ..).trans h.expand
  refine ⟨T.expand.job.r - 1, fun inv ins outs k mem => ?_⟩
  obtain ⟨g, hg, step⟩ := List.mem_flatMap.1 mem
  have fixed := List.countP_eq_zero.1 last g hg
  cases g <;> simp_all [HGate.steps, HGate.Strays, lastRegister, UnaryNumber.IsLast]
  omega

theorem HUnit.OnFixed.template {G : Type} [Gates G] [Spelling G] {a' o' : ℕ} {T : HUnit a' o'} (h : T.OnFixed) :
    Universal.OnFixed (T.template G).steps := (congrArg Universal.OnFixed HJob.steps_written).mpr h.steps

/-- An algorithm without calls, whose input and output are strings of bits. -/
theorem HFast.exists_bits [HMode] [Phase] [HSlot.Listed] {Γ : Ctx} {a' o' : Γ.ι → ℕ} (hΓ : (QCtx.of Γ).Ok)
    (ha' : PolyU Γ a') {t : ∀ z : (Γ.all fun i => Fin (a' i) → Bool).ι, Alg holeSig (Fin (o' z.1) → Bool)}
    (h : HFast (Γ.all _) (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => 0) t) (ho' : PolyU Γ o')
    (allow : HMode.allow := by trivial) : ∃ T : ∀ i, HUnit (a' i) (o' i), Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
      ∀ i, ∃ wf : (T i).WF 0 0, ∀ β x, (t ⟨i, x, trivial⟩).Dist (holeLaws β) (((T i).box wf β).law x) := by
  obtain ⟨T, hT, cost, spec⟩ := h.exists_spelling (Y := fun i _ => Fin (o' i) → Bool) hΓ
    (QCtx.Reg.pi (Q := .of Γ) (.fin ha') .bool) (.const _) (.const _) .nil h.flags_sublist_replicate ha' ho'
    (code := fun _ => .ofFn) (back := fun _ b => ⟨b.1, trivial⟩) Ctx.Le.refl.all
    (fun _ x _ => Subtype.ext (padTo_ofFn x)) (read := fun i _ => padTo (o' i)) (write := fun _ _ => id) .var
    (fun _ y _ => padTo_ofFn y) allow
  refine ⟨T, hT, cost, fun i => ?_⟩
  obtain ⟨wf, -, law, -⟩ := spec i
  exact ⟨wf, fun β x => by simpa only [padTo_ofFn, PMF.map_id'] using law wf β x trivial⟩

open Common Universal in
/-- P03 Lemma 18.8, first step: «For two subroutines with at most `j` calls in all, both implementations and their
inverses are applied in place of each pair of applications»; here `j = c i`. -/
theorem HFast.exists_spelt_two [mode : HMode] [Phase] [HSlot.Listed] {Γ : Ctx} {a o a' c : Γ.ι → ℕ} {I : Γ.ι → Type}
    [∀ i, Enc (I i)] {P : ∀ i, I i → Prop} {O : ∀ i, I i → Type} [∀ i, Enc.Injective (I i)] [∀ i x, Enc (O i x)]
    [∀ i x, Enc.Injective (O i x)] {t : ∀ z : (Γ.ext I P).ι, Alg holeSig (Option (O z.1 z.2.1))}
    (h : HFast (Γ.ext I P) (mode := mode.both) (fun z => a z.1) (fun z => o z.1) (fun _ => 1) (fun z => c z.1) t)
    (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (hc : PolyU Γ c) (ha' : PolyU Γ a')
    (fit : ∀ i x, P i x → (bitsOf x).length ≤ a' i) (allow : mode.allow := by trivial) :
    ∃ (m : Γ.ι → ℕ) (T : ∀ i, HUnit (a' i) (m i)), PolyU Γ m ∧ Poly Γ T ∧ (PBd Γ fun i => (T i).cost) ∧
      ∀ i, ∃ wf : (T i).WF (mode := mode.both) (a i) (o i), ((T i).Shares true (2 * c i) ∧ (T i).OnFixed) ∧
        (∀ (β : HBox (a i) (o i)) x hx,
          (t ⟨i, x, hx⟩).Dist (holeLaws β) (((T i).box (mode := mode.both) wf β).orc (I i) (O i) x)) ∧
        ∀ (A : ∀ x, Universal.Given (a i) (o i) → Script (Option (O i x)) → Prop) (𝓑 : Plug), 𝓑.Ready (a i) (o i) →
          (∀ x hx 𝓡, Boxed 𝓡 𝓑.env true → SpellsAt 𝓡 𝓑.env (A x 𝓡) (t ⟨i, x, hx⟩)) →
            ∃ 𝓢 e, (T i).Carries 𝓑 (a i) (o i) 𝓢 e ∧ Implements (fun x : Subtype (P i) => bitsOf x.1)
              (fun _ => reading) (A ·.1) (given (a i) (o i) 𝓑 true) 𝓢 := by
  obtain ⟨_, mem, poly, bd⟩ := HSlot.Listed.known
  let _ := mode.both
  obtain ⟨m, hm, units⟩ := h.exists_written ⟨mem, poly, bd⟩ (two := true) (iff_of_true trivial rfl) hΓ ha ho
    (.list_replicate hc (.const false)) h.flags_sublist_replicate ha' fit allow
  obtain ⟨T, poly, cost, spec⟩ := units m hm fun _ => le_rfl
  refine ⟨m, T, hm, poly, cost, fun i => ?_⟩
  obtain ⟨wf, calls, law, tied⟩ := spec i
  have boxed {𝓑 : Plug} (good : 𝓑.Good (a i) (o i)) : Boxed (given (a i) (o i) 𝓑 true) 𝓑.env true :=
    ⟨Plug.inner good true, _, _, rfl, fun _ => rfl, seconds_inner good true, rfl, rfl⟩
  exact ⟨wf, calls.imp_left (by simp [applications]), law wf, fun A 𝓑 ready spells =>
    tied A 𝓑 ready fun x hx 𝓡 admitted => spells x hx 𝓡 (admitted.boxed (boxed ready.good))⟩

end QL
