/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Compare.Costed
import QL.Run.Long.Rules.Flat
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Det
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Texts
public import QL.Run.Inside.Det
public import QL.Run.Long.Rules.Call
public import QL.Run.Long.Rules.Rename
public import QL.Run.Long.Rules.Scan.Loop

/-! # Long data: texts without costs

`Paced Γ V T M ans t`: one program carries out `t i` in time `(T i + 1) · poly` and memory `(M i + 1) · poly`, in every
execution with answers in `ans i`. -/

public section

namespace QL

open QL.BinaryTree Alg Tape

/-- One program carries out `t i` on the long objects `V i` in time `(T i + 1) · poly` and memory `(M i + 1) · poly`; a
call counts as one step. -/
@[expose] def Paced (Γ : Ctx) (V : Γ.ι → List BinaryTree) (T : Γ.ι → ℕ) (M : Γ.ι → ℕ∞) {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)] (ans : ∀ i, AllowedAnswers (S i))
    (t : ∀ i, Alg (S i) (β i)) : Prop :=
  ∃ u n, Big Γ V M ans u ∧ Fit Γ (fun i => T i) n ∧ ∀ i, Costed (ans i) (u i) (t i) (n i)

/-- The deterministic case. -/
abbrev LngText (Γ : Ctx) (V : Γ.ι → List BinaryTree) (T : Γ.ι → ℕ) (M : Γ.ι → ℕ∞) {β : Γ.ι → Type} [∀ i, Enc (β i)]
    (t : ∀ i, Alg noInterface (β i)) : Prop := Paced Γ V T M (S := fun _ => noInterface) (fun _ => ⊤) t

variable {Γ : Ctx} {V V' : Γ.ι → List BinaryTree} {M M' : Γ.ι → ℕ∞} {T T' : Γ.ι → ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {t t' : ∀ i, Alg (S i) (β i)} {P : ∀ i, α i → Prop}
  {a : ∀ i, α i}

namespace Paced

/-- Another text with the same calls, records and outputs. -/
theorem mimic {m : Γ.ι → ℕ} (h : Paced Γ V T M ans t) (e : ∀ i, Mimics (ans i) (t i) (t' i))
    (rounds : ∀ i, (t' i).events (.on (ans i)) ≤ m i) (hm : Fit Γ (fun i => T i) m) : Paced Γ V T M ans t' :=
  have ⟨u, _, big, time, costed⟩ := h
  ⟨u, _, big, time.max hm, fun i => ((costed i).mono (le_max_left ..)).mimic (e i)
    ((rounds i).trans (Nat.cast_le.2 (le_max_right ..)))⟩

/-- The text makes at most `(T + 1) · poly` calls and rounds. -/
theorem events (h : Paced Γ V T M ans t) : ∃ n, Fit Γ (fun i => T i) n ∧ ∀ i, (t i).events (.on (ans i)) ≤ n i :=
  have ⟨_, n, _, time, costed⟩ := h
  ⟨n, time, fun i => (costed i).rounds⟩

/-- The same with no more rounds. -/
theorem mimic_le (h : Paced Γ V T M ans t) (e : ∀ i, Mimics (ans i) (t i) (t' i))
    (fewer : ∀ i, (t' i).events (.on (ans i)) ≤ (t i).events (.on (ans i))) : Paced Γ V T M ans t' :=
  have ⟨_, time, rounds⟩ := h.events
  h.mimic e (fun i => (fewer i).trans (rounds i)) time

theorem same (h : Paced Γ V T M ans t) (e : ∀ i, Same (ans i) (t i) (t' i)) : Paced Γ V T M ans t' :=
  h.mimic_le (fun i => (e i) 0) fun i => ((e i).wp (good_on ..) ..).ge

theorem mono (h : Paced Γ V T M ans t) (hT : Fit Γ (fun i => T' i) T) (hM : FitM Γ M' M) : Paced Γ V T' M' ans t :=
  have ⟨u, n, big, time, costed⟩ := h
  ⟨u, n, big.mono hM, time.trans hT, costed⟩

theorem monoT (h : Paced Γ V T M ans t) (hT : Fit Γ (fun i => T' i) T) : Paced Γ V T' M ans t := h.mono hT .refl

/-- A long object is computed and stored. -/
theorem share (ha : Lng Γ V T M a) (h : Paced Γ (fun i => enc (a i) :: V i) T M ans t) : Paced Γ V T M ans t :=
  have ⟨_, _, big, time, costed⟩ := h
  ⟨_, _, .share ha big, Fit.refl.succ.add time, fun i => (costed i).after (T i)⟩

end Paced

local_rules [le, cond] Paced

local_rules Paced

namespace Paced

/-! ## The long objects -/

/-- A rule for `Big` that keeps the text. -/
private theorem onBig (h : Paced Γ V T M ans t)
    (rule : ∀ {u : ∀ i, Alg (S i) (β i)}, Big Γ V M ans u → Big Γ V' M ans u) :
    Paced Γ V' T M ans t :=
  have ⟨u, n, big, rest⟩ := h
  ⟨u, n, rule big, rest⟩

@[inherit_doc Big.pick]
theorem pick (ix : List ℕ) (nodup : ix.Nodup) (h : Paced Γ V T M ans t)
    (e : ∀ i, List.Forall₂ (fun j v => (V' i)[j]? = some v) ix (V i)) : Paced Γ V' T M ans t :=
  h.onBig fun big => big.pick ix nodup e

@[inherit_doc Big.vars]
theorem vars (ix : List ℕ) (n : ℕ) (h : Paced Γ V T M ans t)
    (e : ∀ i, V i = ix.map ((V' i).getD · nil) ++ (V' i).drop n := by exact fun _ => rfl)
    (le : ∀ i, n ≤ (V' i).length := by exact fun _ => Nat.le_add_left ..)
    (ok : ix.Nodup ∧ ∀ j ∈ ix, j < n := by decide) : Paced Γ V' T M ans t :=
  h.onBig fun big => big.vars ix n e le ok

/-- One family of texts with costs and one factor serve for all values of a small object. -/
theorem of_ext {β : ∀ i, α i → Type} [∀ i y, Enc (β i y)] {f : ∀ i y, Alg (S i) (β i y)} {D : ∀ i, α i → ℕ}
    {V : (Γ.ext α P).ι → List BinaryTree} {M : (Γ.ext α P).ι → ℕ∞}
    (h : Paced (Γ.ext α P) V (fun p => D p.1 p.2.1) M (fun p => ans p.1) fun p => f p.1 p.2.1) (small : Small Γ α P) :
    ∃ (k : ∀ i y, Alg (S i) (β i y)) (K : Γ.ι → ℕ), Big (Γ.ext α P) V M (fun p => ans p.1) (fun p => k p.1 p.2.1) ∧
      PBd Γ K ∧ ∀ i y, P i y → Costed (ans i) (k i y) (f i y) (K i * (D i y + 1)) := by
  obtain ⟨u, _, big, time, costed⟩ := h
  obtain ⟨k, rfl⟩ := Ctx.exists_curry f u
  obtain ⟨K, hK, le⟩ := time.of_ext small
  exact ⟨k, K, big, hK, fun i y h => (costed ⟨i, y, h⟩).mono (by exact_mod_cast le ⟨i, y, h⟩)⟩

omit [∀ i, Enc (α i)] in
/-- The same for a hidden object. -/
theorem of_hid {β : ∀ i, α i → Type} [∀ i y, Enc (β i y)] {f : ∀ i y, Alg (S i) (β i y)} {D : ∀ i, α i → ℕ}
    {V : (Γ.hid α P).ι → List BinaryTree} {M : (Γ.hid α P).ι → ℕ∞}
    (h : Paced (Γ.hid α P) V (fun p => D p.1 p.2.1.val) M (fun p => ans p.1) fun p => f p.1 p.2.1.val) :
    ∃ (k : ∀ i y, Alg (S i) (β i y)) (K : Γ.ι → ℕ), Big (Γ.hid α P) V M (fun p => ans p.1) (fun p => k p.1 p.2.1.val) ∧
      PBd Γ K ∧ ∀ i y, P i y → Costed (ans i) (k i y) (f i y) (K i * (D i y + 1)) :=
  have ⟨k, K, big, hK, costed⟩ := of_ext (α := fun i => Hid (α i)) (β := fun i y => β i y.val)
    (f := fun i y => f i y.val) (D := fun i y => D i y.val) h .hid
  ⟨fun i y => k i ⟨y⟩, K, big, hK, fun i y => costed i ⟨y⟩⟩

/-- The newest long object is short. -/
theorem unhide {f : ∀ i, α i → Alg (S i) (β i)} {D : ∀ i, α i → ℕ} (small : Small Γ α P)
    (hf : Paced (Γ.ext α P) (fun p => V p.1) (fun p => D p.1 p.2.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1) :
    Paced (Γ.hid α P) (fun p => enc p.2.1.val :: V p.1) (fun p => D p.1 p.2.1.val) (fun p => M p.1) (fun p => ans p.1)
      fun p => f p.1 p.2.1.val :=
  have ⟨k, _, big, hK, costed⟩ := of_ext (β := fun i _ => β i) (f := f) (D := D) hf small
  ⟨_, _, .unhide (f := k) small big, .scale hK.weaken, fun p => costed _ _ p.2.2⟩

/-! ## Single lines -/

/-- A text that pays for itself. -/
theorem big {n : Γ.ι → ℕ} (h : Big Γ V M ans t) (events : ∀ i, (t i).events (.on (ans i)) ≤ n i)
    (hT : Fit Γ (fun i => T i) n) : Paced Γ V T M ans t := ⟨t, n, h, hT, fun i => .refl (events i)⟩

/-- A computation on long data. -/
theorem long (h : Lng Γ V T M a) : Paced Γ V T M ans fun i => .pure (a i) :=
  ⟨_, _, .long h, Fit.refl.succ, fun i => .charge (T i)⟩

theorem pure (h : Poly Γ a) : Paced Γ V T M ans fun i => .pure (a i) := long (.small h)

/-- A text on short data. -/
theorem feas (h : Brisk Γ ans t) (short : ∀ i, (t i).Asks (ans i) SigBig.Small) : Paced Γ V T M ans t :=
  have ⟨_, hE, events⟩ := h.events
  big (.feas h.feas short) events (.of_bd hE)

/-- A long value is recorded. -/
theorem noteLong {v : Γ.ι → BinaryTree} (h : Lng Γ V T M v) : Paced Γ V T M ans fun i => .note (v i) :=
  ⟨_, _, .noteLong h, Fit.refl.succ, fun i => .after (T i) (.refl (n := 0) (by simp))⟩

/-- A line whose value is computed from short objects. -/
theorem stepSmall (line : List ℕ) (h : Poly Γ a) : Paced Γ V T M ans fun i => .step line (a i) :=
  feas (.step line h) fun _ => .step

/-! ## One text after another -/

variable {k : ∀ i, β i → Alg (S i) (γ i)}

/-- The output of `t` is a long object. -/
theorem bind (h : Paced Γ V T M ans t)
    (hk : Paced (Γ.hid β fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => k p.1 p.2.1.val) : Paced Γ V T M ans fun i => (t i).bind (k i) := by
  obtain ⟨u, n, big, time, costed⟩ := h
  obtain ⟨k', K, big', hK, costed'⟩ := of_hid (β := fun i _ => γ i) (f := k) (D := fun i _ => T i) hk
  exact ⟨_, _, big.bind (k := k') (big'.le (Ctx.Le.refl.ext.hide _ fun p => (costed _).out.1 p.2.2)),
    time.add (.scale hK), fun i => (costed i).bind (costed' i)⟩

/-- The output of `t` is a short object. -/
theorem bindSmall (h : Paced Γ V T M ans t) (small : Small Γ β fun i => (t i).Out (ans i))
    (hk : Paced (Γ.ext β fun i => (t i).Out (ans i)) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => k p.1 p.2.1) : Paced Γ V T M ans fun i => (t i).bind (k i) := by
  obtain ⟨u, n, big, time, costed⟩ := h
  obtain ⟨k', K, big', hK, costed'⟩ := of_ext (β := fun i _ => γ i) (f := k) (D := fun i _ => T i) hk small
  exact ⟨_, _, big.bindSmall (k := k') (small.mono fun i _ => (costed i).out.1)
    (big'.le (Ctx.Le.refl.ext.cut .var fun p => (costed _).out.1 p.2.2)), time.add (.scale hK),
    fun i => (costed i).bind (costed' i)⟩

/-- A text on short data, then a text on long data. -/
theorem bindFeas (h : Brisk Γ ans t) (short : ∀ i, (t i).Asks (ans i) SigBig.Small)
    (hk : Paced (Γ.ext β fun i => (t i).Out (ans i)) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1)
      (fun p => ans p.1) fun p => k p.1 p.2.1) : Paced Γ V T M ans fun i => (t i).bind (k i) :=
  (feas h short).bindSmall h.small hk

/-- A line whose value is computed from short objects and kept for the rest. -/
theorem step_let {k : ∀ i, α i → Alg (S i) (γ i)} (line : List ℕ) (h : Poly Γ a)
    (hk : Paced (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => T p.1) (fun p => M p.1) (fun p => ans p.1)
      fun p => k p.1 p.2.1) : Paced Γ V T M ans fun i => (Alg.step line (a i)).bind (k i) :=
  bindFeas (.step line h) (fun _ => .step) (hk.le (Ctx.Le.refl.ext.cut .var fun p => out_step.1 p.2.2))

local_rules Paced

theorem map {f : ∀ i, β i → γ i} (h : Paced Γ V T M ans t)
    (hf : Lng (Γ.hid β fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      fun p => f p.1 p.2.1.val) : Paced Γ V T M ans fun i => (t i).bind fun b => .pure (f i b) :=
  h.bind (k := fun i b => .pure (f i b)) (long hf)

/-- A text without long queries: what pays for its outputs and the room for them are given by their size. -/
private theorem refit_of_short (h : Paced Γ V T M ans t)
    (paid : FitAll Γ (fun i => T i) β fun i => (t i).Out (ans i)) (room : FitAll Γ M β fun i => (t i).Out (ans i))
    (quiet : Γ.Bdd fun i K => (t i).Asks (ans i) fun q => SigBig.q q = [] ∧ (InterfaceCode.q q).size ≤ K) :
    Paced Γ V T M ans t := by
  obtain ⟨u, n, big, time, costed⟩ := h
  obtain ⟨K, hK, le⟩ := paid
  obtain ⟨L, hL, quiet⟩ := quiet
  have none i q (o : (u i).Asked (ans i) q) := quiet i q ((costed i).mimics.asked.1 o)
  have short i b (o : (u i).Out (ans i) b) : leafCount b ≤ K i * (T i + 1) := by
    exact_mod_cast show (leafCount b : ℕ∞) ≤ K i * (T i + 1) from le i b ((costed i).out.1 o)
  exact ⟨_, _, .mk big.after.run ⟨K, hK, fun i => (Alg.Credit.of_bound (fun q o => by simp [(none i q o).1])
      (short i)).after (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
      (room.mono fun i _ o => (costed i).out.1 (Alg.out_after.1 o))
      ⟨L, hL, fun i q o => have ⟨e, le⟩ := none i q (Alg.asked_after.1 o); ⟨le, by simp [e]⟩⟩, Fit.refl.succ.add time,
    fun i => (costed i).after (T i)⟩

/-- A text without calls. -/
theorem refit (h : Paced Γ V T M ans t) (paid : FitAll Γ (fun i => T i) β fun i => (t i).Out (ans i))
    (room : FitAll Γ M β fun i => (t i).Out (ans i)) (quiet : ∀ i, (t i).Asks (ans i) ⊥) : Paced Γ V T M ans t :=
  h.refit_of_short paid room ⟨_, .const 0, fun i q o => (quiet i q o).elim⟩

theorem resize (h : Paced Γ V T M ans t) (small : Small Γ β fun i => (t i).Out (ans i))
    (quiet : ∀ i, (t i).Asks (ans i) ⊥) : Paced Γ V T M ans t :=
  have ⟨_, hm, le⟩ := small
  h.refit (.of_fit (.of_bd hm) le) (.of_fit (.of_bd hm) le) quiet

/-- The outputs fit into the memory. -/
theorem fitAll (h : Paced Γ V T M ans t) : FitAll Γ M β fun i => (t i).Out (ans i) :=
  have ⟨_, _, big, _, costed⟩ := h
  big.fitAll.mono fun i _ => (costed i).out.2

/-- The outputs are not longer than the time. -/
theorem size (h : Paced Γ V T M ans t) : FitAll Γ (fun i => T i) β fun i => (t i).Out (ans i) := by
  obtain ⟨_, _, big, time, costed⟩ := h
  obtain ⟨K, hK, pays⟩ := big.pays
  exact .of_fit (time.succ.mul hK) fun i _ o => (pays i).size_le (costed i).events ((costed i).out.2 o)

/-- The output of `t`, as the newest long object. -/
theorem var (h : Paced Γ V T M ans t) :
    Lng (Γ.hid β fun i => (t i).Out (ans i)) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) (fun p => M p.1)
      fun p => p.2.1.val := .var h.size.var h.fitAll.var

/-- The value of a deterministic text without records. -/
theorem toLng_plain {t : ∀ i, Alg noInterface (α i)} (h : LngText Γ V T M t) (sure : ∀ i, (t i).Sure ⊤ (· = a i))
    (plain : ∀ i, (t i).Unmarked) : Lng Γ V T M a :=
  have ⟨_, n, big, time, costed⟩ := h
  .of_sure big (fun i => (costed i).mimics.sure (sure i)) (fun _ => rfl) n (fun i => (costed i).events) time
    fun i ω _ E f μ hE => ((costed i).mimics ω _ E f μ hE).trans
      (((plain i).silent ω _ E f μ hE).trans ((costed i).mimics ω _ E f μ hE).symm)

/-- In polynomial time no costs are needed. -/
theorem toBig (h : Paced Γ V T M ans t) (hT : PBd Γ T) (short : ∀ i, (t i).Asks (ans i) SigBig.Small) :
    Big Γ V M ans t := by
  obtain ⟨K, hK, le⟩ := h.size
  obtain ⟨_, n, big, time, costed⟩ := h
  refine big.refine (fun _ b => b) (time.bd hT) (fun i => (costed i).refines)
    (fun i _ o => ⟨(costed i).out.2 o, rfl⟩) (fun i _ => (costed i).mimics.asked.2)
    ⟨_, hK.mul (hT.add (.const 1)), fun i => ?_⟩
  exact .of_bound (fun q o => by simp [(short i q o).1]) fun b o => by
    have fits := le i b o
    beta_reduce at fits ⊢
    exact_mod_cast fits

/-- Polynomial time, no long objects: a program without stacks. -/
theorem toFeas [∀ i, InterfaceCode.Inj (S i)] {pace : Pace} (h : Paced Γ (fun _ => []) T M ans t) (hT : PBd Γ T)
    (short : ∀ i, (t i).Asks (ans i) SigBig.Small)
    (answers : Small (Γ.query S fun i => (t i).Asked (ans i)) (fun p => (S p.1).Answer p.2.1) fun p => ans p.1 p.2.1) :
    Feas Γ ans t :=
  have ⟨n, time, rounds⟩ := h.events
  ((h.toBig hT short).toFeas short answers (time.bd hT) rounds).brisk ⟨n, time.bd hT, rounds⟩

/-- The value of a deterministic text that runs in polynomial time. -/
theorem _root_.QL.LngText.toPoly {t : ∀ i, Alg noInterface (α i)} (h : LngText Γ (fun _ => []) T M t) (hT : PBd Γ T)
    (sure : ∀ i, (t i).Sure ⊤ (· = a i)) : Poly Γ a :=
  have brisk : Brisk Γ (fun _ => ⊤) t :=
    h.toFeas hT (fun _ q => q.elim) ⟨_, .const 0, fun p => p.2.1.elim⟩
  brisk.poly_of_brisk sure

/-! ## Objects that are computed before the text -/

/-- A short object is computed from long ones and handed to the small machine. -/
theorem given (ha : Lng Γ V T M a) (short : PBd Γ fun i => leafCount (a i))
    (h : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) → Paced (Γ.ext α fun i x => x = a i) (fun p => V p.1)
      (fun p => T p.1) (fun p => M p.1) (fun p => ans p.1) fun p => t p.1) : Paced Γ V T M ans t :=
  ((long (ha.refit (.of_bd short) (.of_bd short))).bindSmall (k := fun i _ => t i)
    (.of_le short fun _ _ e => e ▸ le_rfl) (h (Poly.var.congr fun p => p.2.2))).same fun _ => .pure_bind

long_rules Paced

/-- A line whose value is short. -/
theorem step (line : List ℕ) (h : Lng Γ V T M a) (small : PBd Γ fun i => leafCount (a i)) :
    Paced Γ V T M ans fun i => .step line (a i) := load (f := fun _ => .step line) h small (stepSmall line .var)

/-- A line whose value is long. -/
theorem stepLong (line : List ℕ) (h : Lng Γ V T M a) : Paced Γ V T M ans fun i => .step line (a i) :=
  once h fun stored => (noteLong ((Lng.const line).mk stored).toVal).bindSmall (k := fun i _ => .pure (a i))
    .unit (long stored.weaken)

end Paced

end QL
