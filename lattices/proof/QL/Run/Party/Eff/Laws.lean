/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Handling
import QL.Prob.Uniform.Coins

/-! # Efficient samplers: the rules of `Eff` -/

public section

namespace QL

open Cryptography Process

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]
  {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {ex : Γ.ι → Bool}
  {ans : ∀ i, AllowedAnswers (S i)} {P : ∀ i, α i → Prop}

namespace Eff

variable {K : ∀ i, PMF (β i)}

/-- A law that is approximated by laws that are sampled. -/
theorem limit {μ : ∀ p : Γ.prec.ι, PMF (β p.1)} (h : Eff Γ.prec (fun _ => false) μ)
    (e : ∀ p, (μ p).support ⊆ (K p.1).support ∧ (μ p).totalVariation (K p.1) ≤ 1 / 2 ^ p.2.1.n) :
    Eff Γ (fun _ => false) K :=
  EffI.limit h fun p => .lift (e p).1 (e p).2

/-- A party without queries. -/
theorem of_silent {t : ∀ i, Process silent (β i)} (h : EffI Γ (S := fun _ => silent) ex (fun _ => ⊤) t) :
    Eff Γ ex fun i => (t i).call fun q : Empty => q.elim := h.same fun i => .of_same (.silent (t i)) nofun

/-- The party behind an exact sampler. -/
theorem exists_runs (h : Eff Γ exact K) : ∃ u, Runs Γ (S := fun _ => silent) (fun _ => ⊤) u ∧
    ∀ i, (u i).call (fun q : Empty => q.elim) = K i :=
  have ⟨u, hu, near⟩ := EffI.prec h .refl (Poly.un_const 0)
  ⟨u, hu, fun i => PMF.eq_of_tv_le_zero (by simpa [err] using (near i).call (K := fun q : Empty => q.elim) nofun)⟩

/-- The values of a law that is sampled exactly are small. -/
theorem small (h : Eff Γ exact K) : Small Γ β fun i a => a ∈ (K i).support :=
  have ⟨_, hu, law⟩ := h.exists_runs
  hu.small.mono fun i _ ha => out_of_mem_support_call nofun (law i ▸ ha)

local_rules Eff from EffI

@[poly] theorem pure {a : ∀ i, β i} (h : Poly Γ a) : Eff Γ ex fun i => .pure (a i) :=
  (of_silent (.ret h)).congr fun _ => rfl

@[poly] theorem pure_do {a : ∀ i, β i} (h : Poly Γ a) : Eff Γ ex fun i => Pure.pure (a i) := pure h

theorem bind' {μ : ∀ i, PMF (α i)} {k : ∀ i, α i → PMF (β i)} (h : Eff Γ ex μ) (hP : ∀ i, ∀ a ∈ (μ i).support, P i a)
    (hk : Eff (Γ.ext α P) (fun p => ex p.1) fun p => k p.1 p.2.1) : Eff Γ ex fun i => (μ i).bind (k i) :=
  (of_silent (EffI.bind' (k := fun i a => lift (k i a)) h (fun i a o => hP i a (out_lift.1 o)) hk)).congr
    fun _ => by simp

/-- The size of the values is also bounded through their type. -/
theorem byType (hs : Small Γ β fun _ _ => True) (h : Eff Γ ex K) : Eff Γ ex K := EffI.byType hs h

@[poly] theorem bind {μ : ∀ i, PMF (α i)} {k : ∀ i, α i → PMF (β i)} (h : Eff Γ ex μ)
    (hk : Eff (Γ.ext α fun i a => a ∈ (μ i).support) (fun p => ex p.1) fun p => k p.1 p.2.1) :
    Eff Γ ex fun i => (μ i).bind (k i) := bind' h (fun _ _ o => o) hk

@[poly] theorem bind_do {μ : ∀ i, PMF (α i)} {k : ∀ i, α i → PMF (β i)} (h : Eff Γ ex μ)
    (hk : Eff (Γ.ext α fun i a => a ∈ (μ i).support) (fun p => ex p.1) fun p => k p.1 p.2.1) :
    Eff Γ ex fun i => μ i >>= k i := bind h hk

@[poly] theorem map {μ : ∀ i, PMF (α i)} {f : ∀ i, α i → β i} (h : Eff Γ ex μ)
    (hf : Poly (Γ.ext α fun i a => a ∈ (μ i).support) fun p => f p.1 p.2.1) : Eff Γ ex fun i => (μ i).map (f i) :=
  bind h (pure hf)

@[poly] theorem fair : Eff Γ ex fun _ => fair := EffI.of_runs .fair

@[poly] theorem coins {n : Γ.ι → ℕ} (hn : PolyU Γ n) : Eff Γ ex fun i => coins (n i) := by
  refine (of_silent (EffI.mapM (f := fun _ _ => lift Cryptography.fair) hn.un_units fair)).congr fun i => ?_
  induction n i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.mapM_cons, Cryptography.coins, ← ih]
    simp
    rfl

@[poly] theorem pi {J : Γ.ι → Type} [∀ i, Fintype (J i)] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)]
    {μ : ∀ i, J i → PMF (β i)} (hJ : PolyEnum Γ J)
    (h : Eff (Γ.ext J fun _ _ => True) (fun p => ex p.1) fun p => μ p.1 p.2.1) :
    Eff Γ ex fun i => PMF.pi (μ i) := by
  classical
  exact (of_silent (EffI.pi (f := fun i j => lift (μ i j)) hJ h)).congr fun _ => by simp

@[poly] theorem iid {m : Γ.ι → ℕ} (hm : PolyU Γ m) (h : Eff Γ ex K) : Eff Γ ex fun i => Common.iid (K i) (m i) :=
  pi (.fin hm) h.weaken

variable {t : ∀ i, Process (S i) (β i)}

/-- A BLACK-BOX REDUCTION whose oracle is an efficient algorithm. -/
theorem call [Γ.Metered] {K : ∀ i q, PMF ((S i).Answer q)} (ok : ∀ i, (S i).Query → Prop) (ht : EffI Γ ex ans t)
    (hok : ∀ i q, (t i).Asked (ans i) q → ok i q) (sure : ∀ i q, ok i q → ∀ a ∈ (K i q).support, ans i q a)
    (hK : Eff (Γ.query S ok) (fun p => ex p.1) fun p => K p.1 p.2.1) : Eff Γ ex fun i => (t i).call (K i) :=
  (of_silent (EffI.subst (h := fun i q => lift (K i q)) ok ht hok (fun i q hq a o => sure i q hq a (out_lift.1 o))
    hK)).congr fun _ => by simp [call_subst]

end Eff

end QL
