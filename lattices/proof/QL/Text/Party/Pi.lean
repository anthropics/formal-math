/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Party.Answered
import QL.Prob.Pmf.Enum

/-! # Families of parties that are carried out in turn -/

public section

namespace QL.Cryptography.Process

variable {S S' : Interface} {ι γ : Type} [DecidableEq ι] {β : ι → Type}

private theorem along_bind (f : ∀ i, Process S (β i)) (φ : ∀ i, β i → γ) {l : List ι} (nodup : l.Nodup) :
    ((along f l).bind fun g => ret (l.attach.map fun i => φ i.1 (g i.1 i.2))) =
      l.mapM fun i => (f i).bind fun a => ret (φ i a) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    obtain ⟨fresh, nodup⟩ := List.nodup_cons.1 nodup
    have other (i : {i // i ∈ l}) : j ≠ i := fun e => fresh (e ▸ i.2)
    simp [along, ← ih nodup, other, Function.comp_def]

variable [Enumeration ι]

/-- The list of the outputs. -/
theorem pi_bind_list (f : ∀ i, Process S (β i)) (φ : ∀ i, β i → γ) :
    ((pi f).bind fun x => ret (Enumeration.list.map fun i => φ i (x i))) =
      Enumeration.list.mapM fun i => (f i).bind fun a => ret (φ i a) := by
  rw [← along_bind f φ Enumeration.nodup, pi, bind_assoc']
  exact congrArg _
    (funext fun g => congrArg ret (List.attach_map_val (f := fun i => φ i (g i (Enumeration.complete i)))).symm)

theorem Hom.pi {m : ∀ {α : Type}, Process S α → Process S' α} (h : Hom @m) (f : ∀ i, Process S (β i)) :
    m (pi f) = pi fun i => m (f i) := by
  have along (l : List ι) : m (along f l) = along (fun i => m (f i)) l := by
    induction l <;> simp [Process.along, h.ret, h.bind, *]
  simp [Process.pi, h.ret, h.bind, along]

@[simp] theorem party_pi (f : ∀ i, Text S (β i)) : party (pi f) = pi fun i => party (f i) := hom_party.pi f

theorem out_pi {ans : AllowedAnswers S} {f : ∀ i, Process S (β i)} {x} (h : (pi f).CanReturn ans x) (i) :
    (f i).CanReturn ans (x i) := by
  have along (l : List ι) g (o : (along f l).CanReturn ans g) i hi : (f i).CanReturn ans (g i hi) := by
    induction l with
    | nil => cases hi
    | cons j l ih =>
      obtain ⟨a, first, rest⟩ := out_bind.1 o
      obtain ⟨g, others, rfl⟩ := out_bind.1 rest
      dsimp only
      split
      exacts [by subst_vars; exact first, ih g others _]
  obtain ⟨g, o, rfl⟩ := out_bind.1 h
  exact along _ g o ..

private theorem pi_bind_ofFn {α : Type} {f : ι → Process S α} :
    ((pi f).bind fun x => ret (Enumeration.list.map x)) = Enumeration.list.mapM f := by
  simpa only [bind_ret] using pi_bind_list f fun _ a => a

theorem asked_pi {α : Type} {f : ι → Process S α} {ans : AllowedAnswers S} {y} (h : (pi f).Asked ans y) :
    ∃ j, (f j).Asked ans y :=
  (asked_mapM (pi_bind_ofFn (f := f) ▸ asked_bind.2 (.inl h))).imp fun _ h => h.2

variable [Fintype ι]

@[simp] theorem call_pi (K : ∀ q, PMF (S.Answer q)) (f : ∀ i, Process S (β i)) :
    (pi f).call K = PMF.pi fun i => (f i).call K := by
  have inj : Function.Injective fun x : ∀ i, β i => Enumeration.list.map fun i => Sigma.mk i (x i) := fun _ _ e =>
    funext fun j => sigma_mk_injective (List.map_inj_left.1 e j (Enumeration.complete j))
  have list := congrArg (call K) (pi_bind_list f Sigma.mk)
  simp only [call_bind, call_ret, call_mapM] at list
  have : Nonempty (∀ i, β i) := ((pi f).call K).support_nonempty.nonempty
  have back := congrArg (PMF.map (Function.invFun fun x : ∀ i, β i => Enumeration.list.map fun i => Sigma.mk i (x i)))
    (list.trans (PMF.mapM_enum _ Sigma.mk))
  erw [PMF.map_comp, PMF.map_comp, Function.invFun_comp inj, PMF.map_id, PMF.map_id] at back
  exact back

end QL.Cryptography.Process
