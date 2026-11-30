/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.GIVP
import QL.Algo.Lattice.Data.Basis
import QL.Prob.Test.Solvers
public import QLStatement.Base.Model.Oracle
import QL.Prob.Pmf.Tv
import QL.Lattice.Euclid.Minkowski
public import PaperDetails.Common.GapSPP
public import PaperDetails.Common.Laws

/-! # The lattice problems have solutions; monotonicity in the approximation factor -/

public section

namespace QL.Common

open Euclid

/-- `A` is at most as hard as `B` by the identity: its instances are instances of `B`, with at least the same
solutions. -/
@[expose] def Search.Sub {I : Type} {O : I → Type} (A B : Search I O) : Prop :=
  ∀ x, A.IsInstance x → B.IsInstance x ∧ ∀ y, B.IsSolution x y → A.IsSolution x y

section
variable {I : Type} {O : I → Type} {A B C : Search I O}

theorem Search.Sub.refl (A : Search I O) : A.Sub A := fun _ h => ⟨h, fun _ => id⟩

theorem Search.Sub.trans (h : A.Sub B) (h' : B.Sub C) : A.Sub C :=
  fun x hx => ⟨(h' x (h x hx).1).1, fun y hy => (h x hx).2 y ((h' x (h x hx).1).2 y hy)⟩

theorem Search.Sub.total (h : A.Sub B) (hB : B.Total) : A.Total :=
  fun x hx => (hB x (h x hx).1).imp (h x hx).2

theorem Search.Sub.wins_le (h : A.Sub B) {x : I} (hx : A.IsInstance x) (μ : PMF (Option (O x))) :
    B.wins x μ ≤ A.wins x μ :=
  μ.pr_mono fun _ ⟨y, e, hy⟩ => ⟨y, e, (h x hx).2 y hy⟩

theorem Search.wins_map_some (x : I) (ν : PMF (O x)) : A.wins x (ν.map some) = ν.prob {y | A.IsSolution x y} := by
  simp [Search.wins, PMF.pr_map]

/-- A law that is close to a law with few failures. -/
theorem Search.le_wins {x : I} {μ ν : PMF (O x)} {e ε : ℝ} (near : ν.totalVariation μ ≤ ε)
    (rare : μ.prob {y | ¬A.IsSolution x y} ≤ e) :
    1 - (e + ε) ≤ A.wins x (ν.map some) := by
  have close := ν.pr_le_add_tv μ {y | A.IsSolution x y}ᶜ
  rw [PMF.pr_compl] at close
  rw [wins_map_some]
  linarith [show μ.prob {y | A.IsSolution x y}ᶜ ≤ e from rare]

theorem RandomFunction.Solves.of_sub {𝒪 : RandomFunction I O} {q : ℝ} (h𝒪 : 𝒪.Solves B q) (h : A.Sub B) :
    𝒪.Solves A q :=
  fun x hx => (h𝒪 x (h x hx).1).trans (h.wins_le hx _)

theorem Search.total_promise {yes no : I → Prop} (h : ∀ x, yes x → ¬no x) :
    (Promise.search ⟨yes, no⟩).Total := fun x _ => by
  by_cases hy : yes x
  exacts [⟨true, fun _ => rfl, fun hn => (h x hy hn).elim⟩, ⟨false, fun e => (hy e).elim, fun _ => rfl⟩]

theorem Search.sub_promise {yes no yes' no' : I → Prop} (hy : ∀ x, yes x → yes' x) (hn : ∀ x, no x → no' x) :
    (Promise.search ⟨yes, no⟩).Sub (Promise.search ⟨yes', no'⟩) :=
  fun x hx => ⟨hx.imp (hy x) (hn x), fun _ hb => ⟨fun e => hb.1 (hy x e), fun e => hb.2 (hn x e)⟩⟩

/-- A test that accepts YES instances and rejects NO instances with probability at least `r` answers rightly. -/
theorem Search.le_wins_promise {A : Promise I} (total : A.search.Total) {x : I} (hx : A.search.IsInstance x)
    {μ : PMF (Option Bool)} {r : ℝ} (yes : A.yes x → r ≤ μ.prob {o | o = some true})
    (no : A.no x → r ≤ μ.prob {o | o = some false}) : r ≤ A.search.wins x μ := by
  obtain ⟨b, right⟩ := total x hx
  have says_b : r ≤ μ.prob {o | o = some b} := hx.elim (fun h => right.1 h ▸ yes h) fun h => right.2 h ▸ no h
  exact says_b.trans (μ.pr_mono fun _ e => ⟨b, e, right⟩)

theorem Search.total_all {κ : Type} {I : κ → Type} {O : ∀ k, I k → Type} {K : κ → Prop} {A : ∀ k, Search (I k) (O k)}
    (h : ∀ k, K k → (A k).Total) : (all K A).Total := fun x hx => h x.1 hx.1 x.2 hx.2

theorem Search.sub_all {κ : Type} {I : κ → Type} {O : ∀ k, I k → Type} {K K' : κ → Prop} {A B : ∀ k, Search (I k) (O k)}
    (h : ∀ k, K k → K' k ∧ (A k).Sub (B k)) : (all K A).Sub (all K' B) :=
  fun x hx => ⟨⟨(h x.1 hx.1).1, ((h x.1 hx.1).2 x.2 hx.2).1⟩, ((h x.1 hx.1).2 x.2 hx.2).2⟩

end

variable {d n : ℕ} {γ γ' a ε : ℝ}

theorem sub_SVP (le : γ ≤ γ') : (SVPIn n γ' d).Sub (SVPIn n γ d) :=
  fun _ h => ⟨h, fun _ ⟨a, b, c⟩ => ⟨a, b, c.trans (mul_le_mul_of_nonneg_right le (lam_nonneg ..))⟩⟩

theorem CVP.sol_mono {x v} (le : γ ≤ γ') (h : (CVPIn n γ d).IsSolution x v) : (CVPIn n γ' d).IsSolution x v :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right le (distanceTo_nonneg ..))⟩

theorem sub_CVP (le : γ ≤ γ') : (CVPIn n γ' d).Sub (CVPIn n γ d) :=
  fun _ h => ⟨h, fun _ => CVP.sol_mono le⟩

theorem sub_GIVP {φ φ' : ∀ {d}, Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ}
    (le : ∀ B : RatMatrix d n, HasIndependentColumns B → γ * φ (latticeOf B) ≤ γ' * φ' (latticeOf B)) :
    (GIVP n γ' φ' d).Sub (GIVP n γ φ d) :=
  fun B h => ⟨h, fun _ ⟨a, c⟩ => ⟨a, fun i => (c i).trans (le B h)⟩⟩

theorem sub_SIVP_GIVP {φ : ∀ {d}, Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ} (le : ∀ B : RatMatrix d n,
      HasIndependentColumns B → γ * φ (latticeOf B) ≤ γ' * successiveMinimum (latticeOf B) n) :
    (SIVP n γ' d).Sub (GIVP n γ φ d) :=
  sub_GIVP (φ' := (successiveMinimum · n)) le

theorem sub_SIVP (le : γ ≤ γ') : (SIVP n γ' d).Sub (SIVP n γ d) :=
  sub_SIVP_GIVP (φ := (successiveMinimum · n)) fun _ _ => mul_le_mul_of_nonneg_right le (lam_nonneg ..)

theorem sub_SMP (le : γ ≤ γ') : (SMPIn n γ' d).Sub (SMPIn n γ d) :=
  fun _ h => ⟨h, fun _ ⟨a, c⟩ => ⟨a, fun i => (c i).trans (mul_le_mul_of_nonneg_right le (lam_nonneg ..))⟩⟩

theorem sub_SIVP_SMP (hγ : 0 ≤ γ) : (SIVP n γ d).Sub (SMPIn n γ d) :=
  fun B h => ⟨h, fun _ ⟨a, c⟩ => ⟨a, fun i => (c i).trans
    (mul_le_mul_of_nonneg_left (lam_mono (isLat_latP B) i.2 (HasIndependentColumns.rk_latP h).ge) hγ)⟩⟩

theorem sub_SAP (le : γ ≤ γ') : (SAPIn n γ' d).Sub (SAPIn n γ d) :=
  fun _ h => ⟨h, fun _ ⟨a, c⟩ => ⟨a, fun y hy => (c y hy).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩⟩

theorem sub_HSVP (le : γ ≤ γ') : (HSVPIn n γ' d).Sub (HSVPIn n γ d) :=
  fun B h => ⟨h, fun _ ⟨a, b, c⟩ => ⟨a, b, c.trans (mul_le_mul_of_nonneg_right le (isLat_latP B).nd_pos.le)⟩⟩

theorem sub_HSVP_SVP (hγ : 0 ≤ γ) : (HSVPIn n (γ * √n) d).Sub (SVPIn n γ d) :=
  fun B h => ⟨h, fun _ ⟨a, b, c⟩ => ⟨a, b, c.trans (by
    have := lam_one_le_sqrt_mul_nd (isLat_latP B)
    rw [HasIndependentColumns.rk_latP h] at this
    rw [mul_assoc]; gcongr)⟩⟩

theorem sub_BDD_CVP : (BDDIn n a d).Sub (CVPIn n 1 d) := fun _ h => ⟨h.1, fun _ => id⟩

theorem sub_GapSPP (le : γ ≤ γ') : (GapSPP n γ' ε).Sub (GapSPP n γ ε) :=
  Search.sub_promise (fun _ => id) fun _ ⟨a, b, c⟩ => ⟨a, b, (mul_le_mul_of_nonneg_right le (mod_cast b.le)).trans_lt c⟩

private theorem exists_nearest (B : RatMatrix d n) {S : Set (EuclideanSpace ℝ (Fin d))} (h : ¬(latticeOf B : Set _) ⊆ S)
    (t : EuclideanSpace ℝ (Fin d)) :
    ∃ v, toSpace v ∈ (latticeOf B : Set _) \ S ∧ ∀ y ∈ (latticeOf B : Set _) \ S, ‖toSpace v - t‖ ≤ ‖y - t‖ := by
  obtain ⟨x, hx, least⟩ := (isLat_latP B).exists_nearest Set.sdiff_subset (Set.sdiff_nonempty.2 h) t
  obtain ⟨v, rfl⟩ := exists_pt_of_mem hx.1
  exact ⟨v, hx, least⟩

theorem total_SVP (hn : 1 ≤ n) (hγ : 1 ≤ γ) : (SVPIn n γ d).Total := fun _ hB =>
  have ⟨v, hv, h0, e⟩ := HasIndependentColumns.exists_shortest hB hn
  ⟨v, hv, h0, e.le.trans (le_mul_of_one_le_left (lam_nonneg ..) hγ)⟩

theorem total_CVP (hγ : 1 ≤ γ) : (CVPIn n γ d).Total := fun x _ =>
  have ⟨v, hv, e⟩ := exists_closest_pt x.1 (toSpace x.2)
  ⟨v, hv, e.le.trans (le_mul_of_one_le_left (distanceTo_nonneg ..) hγ)⟩

theorem total_GIVP {φ : ∀ {d}, Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hφ : ∀ B : RatMatrix d n, HasIndependentColumns B → successiveMinimum (latticeOf B) n ≤ γ * φ (latticeOf B)) :
    (GIVP n γ φ d).Total := fun B hB =>
  have ⟨v, hv, li, e⟩ := HasIndependentColumns.exists_minima hB
  ⟨v, ⟨hv, li⟩, fun i => (e i).le.trans
    ((lam_mono (isLat_latP B) i.2 (HasIndependentColumns.rk_latP hB).ge).trans (hφ B hB))⟩

theorem total_SIVP (hγ : 1 ≤ γ) : (SIVP n γ d).Total :=
  total_GIVP (φ := (successiveMinimum · n)) fun _ _ => le_mul_of_one_le_left (lam_nonneg ..) hγ

theorem total_SMP (hγ : 1 ≤ γ) : (SMPIn n γ d).Total := fun _ hB =>
  have ⟨v, hv, li, e⟩ := HasIndependentColumns.exists_minima hB
  ⟨v, ⟨hv, li⟩, fun i => (e i).le.trans (le_mul_of_one_le_left (lam_nonneg ..) hγ)⟩

theorem total_SAP (hγ : 1 ≤ γ) : (SAPIn n γ d).Total := fun x hx => by
  obtain ⟨v, hv, h⟩ := exists_nearest x.1 hx.2 0
  exact ⟨v, hv, fun y hy => (by simpa using h y hy : _ ≤ ‖y‖).trans (le_mul_of_one_le_left (norm_nonneg _) hγ)⟩

theorem total_HSVP (hn : 1 ≤ n) (hγ : √n ≤ γ) : (HSVPIn n γ d).Total :=
  ((sub_HSVP (by simpa using hγ)).trans (sub_HSVP_SVP zero_le_one)).total (total_SVP hn le_rfl)

theorem total_uSVP : (uSVPIn n γ d).Total := fun B hB => by
  rcases n.eq_zero_or_pos with rfl | hn
  · have r := HasIndependentColumns.rk_latP hB.1
    have := hB.2
    rw [lam_of_rk_lt (isLat_latP B) (by omega), lam_of_rk_lt (isLat_latP B) (by omega)] at this
    simp at this
  · exact total_SVP hn le_rfl B hB.1

theorem total_BDD : (BDDIn n a d).Total := sub_BDD_CVP.total (total_CVP le_rfl)

theorem total_GapSPP (hγ : 1 ≤ γ) : (GapSPP n γ ε).Total :=
  Search.total_promise fun _ ⟨_, h0, h⟩ ⟨_, _, h'⟩ =>
    (h.trans (le_mul_of_one_le_left (mod_cast h0.le) hγ)).not_gt h'

end QL.Common
