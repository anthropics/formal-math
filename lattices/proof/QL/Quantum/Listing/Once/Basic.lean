/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Listing.Trusted.Template
public import QL.Quantum.Ops.Calls.Chain

/-! # The box and its inverse are applied at most once to each register (P02, sentence after Theorem C) -/

public section

namespace QL

open Common

variable {ι κ ρ σ : Type} {a' o' : ℕ}

namespace HCirc

variable {C : HCirc ι ρ}

/-- The box is applied at most once to each register, and so is its inverse. -/
@[expose] def Once (C : HCirc ι ρ) : Prop := C.uses.Nodup

/-- There is at most one call on each register. -/
@[expose] def Single (C : HCirc ι ρ) : Prop := (C.uses.map Prod.snd).Nodup

theorem Single.once (h : C.Single) : C.Once := .of_map _ h

theorem single_of_calls (h : C.calls ≤ 1) : C.Single := by
  rw [← length_uses] at h
  unfold Single
  rcases hu : C.uses with _ | ⟨x, _ | _⟩ <;> simp_all

theorem Once.on (h : C.Once) (e : ι → κ) {f : ρ → σ} (hf : f.Injective) : (C.on e f).Once := by
  rw [Once, uses_on]; exact h.map (Function.injective_id.prodMap hf)

/-- As many calls in one direction as in the other, at most three in all. -/
theorem once_of_count (h : C.flags.count false = C.flags.count true) (hc : C.calls ≤ 3) : C.Once := by
  refine .of_map Prod.fst ?_
  rw [map_fst_uses]
  unfold calls at hc
  rcases hu : C.flags with _ | ⟨_ | _, _ | ⟨_ | _, _ | ⟨_ | _, _ | _⟩⟩⟩ <;> simp_all <;> omega

theorem Once.fill {T : HUnit a' o'} (h : C.Once) (hT : T.gates.Single) : (C.fill T).Once := by
  have same {b b' v v'} (hv : v ∈ bif b then T.gates.uses.reverse else T.gates.uses)
      (hv' : v' ∈ bif b' then T.gates.uses.reverse else T.gates.uses) (e : v.2 = v'.2) : v = v' :=
    List.inj_on_of_nodup_map hT (by cases b <;> simpa using hv) (by cases b' <;> simpa using hv') e
  rw [Once, uses_fill, List.nodup_flatMap]
  refine ⟨fun u _ => .map_on (fun v hv v' hv' e => same hv hv' (congrArg (·.2.2) e)) ?_, h.imp fun ne x hx hx' => ?_⟩
  · cases u.1 <;> simpa using hT.of_map
  · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    obtain ⟨v', hv', e⟩ := List.mem_map.1 hx'
    obtain rfl := same hv hv' (congrArg (·.2.2) e).symm
    exact ne (Prod.ext (by simpa using (congrArg (·.1) e).symm) (congrArg (·.2.1) e).symm)

end HCirc

@[expose, inherit_doc HCirc.Once] def HJob.Once (J : HJob) : Prop := J.gates.Once

@[expose, inherit_doc HCirc.Single] def HJob.Single (J : HJob) : Prop := J.gates.Single

@[expose, inherit_doc HCirc.Once] def HUnit.Once (T : HUnit a' o') : Prop := T.gates.Once

@[expose, inherit_doc HCirc.Single] def HUnit.Single (T : HUnit a' o') : Prop := T.gates.Single

namespace HJob

variable {J : HJob} {T : HUnit a' o'}

theorem Single.once (h : J.Single) : J.Once := HCirc.Single.once h

theorem single_of_calls (h : J.calls ≤ 1) : J.Single := HCirc.single_of_calls h

theorem once_ofJob (J : Job) : (ofJob J).Once := (single_of_calls (by simp)).once

theorem once_once (o : ℕ) (x : List Bool) : (once o x).Once := (single_of_calls (by simp)).once

theorem Once.fill (h : J.Once) (hT : T.Single) : (J.fill T).Once :=
  (HCirc.Once.fill h hT).on _ finProdFinEquiv.injective

end HJob

namespace HUnit

variable {T : HUnit a' o'}

theorem Single.once (h : T.Single) : T.Once := HCirc.Single.once h

theorem Once.expand (h : T.Once) : T.expand.Once := by
  obtain ⟨f, hf, uses⟩ := T.uses_expand
  rw [Once, HCirc.Once, uses]
  exact List.Nodup.map (Function.injective_id.prodMap hf) h

theorem Single.expand (h : T.Single) : T.expand.Single := by
  obtain ⟨f, hf, uses⟩ := T.uses_expand
  rw [Single, HCirc.Single, uses]
  simpa only [List.map_map] using! List.Nodup.map hf h

theorem Chain.single {j : ℕ} (h : T.Chain j) : T.Single := by
  refine (h.order ▸ List.nodup_finRange _).sublist ?_
  rw [HCirc.uses]
  induction T.gates.unroll with
  | nil => exact .slnil
  | cons g l ih =>
    cases g with
    | call => exact ih.cons_cons _
    | _ => exact ih.trans (List.sublist_append_right ..)

theorem Once.template {G : Type} [Gates G] [Spelling G] (h : T.Once) : (T.template G).Once := by
  rw [Template.Once, HUnit.template,
    HJob.filterMap_written (q := HGate.use) fun g => by cases g <;> simp [HGate.steps, HGate.use]]
  exact HCirc.Once.on h.expand _ Function.injective_id

end HUnit

theorem HJob.Once.template {G : Type} [Gates G] [Spelling G] {J : HJob} (h : J.Once) : (J.template G).Once :=
  HUnit.Once.template (HCirc.Once.on h _ Function.injective_id)

/-! ## Algorithms -/

namespace Alg.Asks

variable {α : Type} {S S' : Interface}

/-- Whatever is asked, the text that answers it keeps to `ok`. -/
theorem subst_all {t : Alg S α} {h : ∀ q, Alg S' (S.Answer q)} {ans ok} (hh : ∀ q, (h q).Asks ans ok) :
    (t.subst h).Asks ans ok :=
  fun q' o => have ⟨q, _, o'⟩ := asked_subst o; hh q q' o'

variable {ans : AllowedAnswers holeSig}

theorem once_once (o : ℕ) (x : List Bool) : (Hole.once o x).Asks ans HJob.Once := HJob.asks_run (HJob.once_once o x)

end Alg.Asks

end QL
