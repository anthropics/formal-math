/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Control

/-! # Schedules of calls for the universal template (P03 Fact 2.2 and its variant in the proof of Lemma 18.8) -/

public section

namespace QL

open Next

namespace Hole

variable {B : ℕ} {Y : Type} {nx : Next holeAns Y}

theorem Done.drop {s : List (Option (Bool × Bool))} {l c} (h : Done B nx (s.drop l) c) (x) :
    Done B nx (s.drop (l + 1)) (nxt B nx (s.getD l none) c x) := by
  rcases lt_or_ge l s.length with hl | hl
  · rw [List.drop_eq_getElem_cons hl] at h
    simpa [hl] using h x
  · rw [List.drop_of_length_le hl] at h
    rw [List.drop_of_length_le (hl.trans l.le_succ)]
    obtain ⟨y, e⟩ := Sum.isLeft_iff.1 h
    simpa [nxt, rd, go, cur, e] using h

theorem sum_any_getD {K : Type} (f : K → Bool) (s : List (Option K)) :
    ∑ l ∈ Finset.range s.length, ((s.getD l none).any f).toNat = s.reduceOption.countP f := by
  induction s with
  | nil => rfl
  | cons σ s ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    cases σ <;> simp_all [List.reduceOption, List.countP_cons, Bool.toNat, Bool.cond_eq_ite]

end Hole

open Hole

/-- Both values are computed from the same data, as in `Poly.ite'`. -/
theorem Poly.cond' {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {b : Γ.ι → Bool} {x y : ∀ i, α i} (hb : Poly Γ b)
    (hx : Poly Γ x) (hy : Poly Γ y) : Poly Γ fun i => bif b i then x i else y i := by poly

/-- The control of an algorithm whose jobs have polynomial size. -/
theorem HFast.exists_meek [HMode] [Phase] {Q : QCtx} {a o : Q.par.ι → ℕ} {Y : Q.all.ι → Type} [∀ j, Enc (Y j)]
    {t : ∀ j, Alg holeSig (Y j)} (hQ : Q.Ok) {c : Q.all.ι → ℕ}
    (h : HFast Q.all (fun j => a (Q.π j)) (fun j => o (Q.π j)) (fun _ => 1) c t)
    {w : ∀ j, Cryptography.Text holeSig (Y j)} (play : ∀ j, (w j).Unrolls holeAns (t j)) :
      ∃ B : Q.par.ι → ℕ, PolyU Q.par B ∧ ∀ j, Meek (a (Q.π j)) (o (Q.π j)) (B (Q.π j)) ((w j).control holeAns) := by
  obtain ⟨E, hE, ev⟩ := h.events
  obtain ⟨m, hm, cost⟩ := h.cost
  obtain ⟨B, hB, le⟩ := hQ.exists_le (hE.add hm)
  refine ⟨B, hB, fun j => ⟨fun u J hu e => ⟨h.wf j J ((play j).asked hu e), ?_⟩, fun u hu => ?_⟩⟩
  · have := (Alg.Asked.le_total ((play j).asked hu e)).trans (cost j)
    rw [one_mul, Nat.cast_le] at this
    exact this.trans ((Nat.le_add_left ..).trans (le j))
  · exact (Nat.cast_le.1 (((play j).length_le hu).trans ((Alg.count_le_events fun _ => le_rfl).trans (ev j)))).trans
      ((Nat.le_add_right ..).trans (le j))

/-- There are at most `c` calls. -/
theorem HFast.flags_sublist_replicate [HMode] [Phase] {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type}
    [∀ i, Enc (γ i)] {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) (i l y)
    (T : (t i).Shown (.aloud holeAns) l y) : ((flagsOf l).map (false && ·)).Sublist (.replicate (c i) false) := by
  simpa [length_flagsOf] using Nat.cast_le.1 ((T.sum_calls_le HJob.calls).trans (h.calls i))

end QL
