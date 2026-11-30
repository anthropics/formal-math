/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Sound.Models
import CryptoMeta.IndexBound

/-! # How a callee sees the state -/

namespace Crypto.Lang

open Asm
open Prog (Store)

variable {C D : Store} {E E' : Env} {A : Bounds} {n wd : ℕ} {R W R' W' : Ctx} {Q Q' : List Shape} {r : R.Val}
  {w w₀ : W.Val}

/-- `E'` names the arguments `σ` (indices evaluated at `w₀`), or holds copies of read ones. -/
public structure Actuals.Passed (σ : Actuals R W Q R' W' Q') (E E' : Env) (A : Bounds) (C : Store) (n : ℕ)
    (r : R.Val) (w₀ w : W.Val) : Prop where
  nd : E.nd ≤ E'.nd
  na : E.na ≤ E'.na
  top : E'.top = E.top
  laidR : R'.Laid E'.R C A.mem
  laidW : W'.Laid E'.W C A.mem
  writable : ∀ {k} (v : Var W' k), (v.loc E'.W).Writable k
  siteR : ∀ {k} (v : Var R' k), ∀ j < k.size, site E'.R C v.ix j = (σ.r.get v).site E C r w₀ j ∨
    ∃ x ∈ temps E.nd E.na \ temps E'.nd E'.na, site E'.R C v.ix j = .inl x ∧
      x.get C = k.flat ((σ.r.get v).get r w₀ w) j
  siteW : ∀ {k} (v : Var W' k), ∀ j < k.size, site E'.W C v.ix j = (σ.w.get v).site E.W C r w₀ j
  siteQ : ∀ {s} (v : Var Q' s), ∀ j < s.size,
    (v.loc E'.Q).base.eval C.aregs + j = window C Q E.Q ((σ.q.get v).first r w₀ + j)
  boundQ : ∀ {s} (v : Var Q' s), (v.loc E'.Q).base.eval C.aregs + s.size ≤ A.wires
  lengthQ : E'.Q.length = Q'.length
  stable : ∀ l ∈ E'.R ++ E'.W ++ E'.Q, ∀ a, l = .mem (.reg a) →
    (E.na ≤ a ∧ a < E'.na) ∨ (.addr, a) ∉ E.writes C n W

namespace Actuals.Passed

variable {σ : Actuals R W Q R' W' Q'} (h : E.Models C n A wd Q r w) (hσ : σ.Passed E E' A C n r w₀ w)
include hσ

theorem scratch_subset : E'.scratch C n ⊆ E.scratch C n :=
  Env.scratch_mono hσ.nd hσ.na (by rw [hσ.top]) (by rw [hσ.top])

theorem of_mem_cells {x : Cell} (hx : x ∈ W'.cells E'.W C) :
    ∃ k, ∃ v : Var W' k, ∃ j < k.size, (σ.w.get v).site E.W C r w₀ j = .inl x := by
  obtain ⟨_, j, hj, e⟩ := hx
  obtain ⟨_, v, rfl, lt⟩ := Ctx.exists_var hj
  exact ⟨_, v, j, lt, hσ.siteW v j lt ▸ e⟩

theorem cells_subset : W'.cells E'.W C ⊆ W.cells E.W C := fun _ hx =>
  have ⟨_, v, j, hj, e⟩ := hσ.of_mem_cells hx
  ⟨_, _, by have := (σ.w.get v).offset_add_le (r := r) (w := w₀); index_bound, e⟩

public theorem writes_subset : E'.writes C n W' ⊆ E.writes C n W :=
  Set.union_subset_union hσ.cells_subset hσ.scratch_subset

include h

/-- The registers between the two environments are left alone by the callee. -/
public theorem not_mem_writes {x : Cell} (hx : x ∈ temps E.nd E.na \ temps E'.nd E'.na) : x ∉ E'.writes C n W' := by
  rintro (hx' | hx')
  · exact Set.disjoint_left.1 h.keptW.out (hσ.cells_subset hx') (Env.temps_subset_scratch hx.1)
  · obtain ⟨_ | _ | _, _⟩ := x
    exacts [hx.2 hx', hx'.elim hx.2 fun e => Nat.not_le.2 h.na_pos (e ▸ hx.1 :), hx.1]

public theorem placement_eq : Comp.placement (window C Q' E'.Q) (numQubits Q') wd =
    Comp.placement (window C Q E.Q) (numQubits Q) wd ∘
      Comp.placement (σ.q.window r w₀) (numQubits Q') (numQubits Q) := by
  rw [Comp.comp_placement h.placed.above]
  refine Comp.placement_congr (fun i hi => ?_) _
  obtain ⟨_, v, j, hj, rfl⟩ := exists_wire hi
  have := (σ.q.get v).first_add_le (r := r) (w := w₀)
  rw [window_first v hσ.lengthQ hj, hσ.siteQ v j hj, Function.comp, σ.q.window_first v hj,
    Comp.placement_of_lt (by index_bound)]

theorem disjointR (ha : σ.Apart r w₀) : Disjoint (R'.cells E'.R C) (E'.writes C n W') := by
  refine Set.disjoint_left.2 fun x ⟨i, j, hj, e⟩ hx => ?_
  obtain ⟨_, v, rfl, lt⟩ := Ctx.exists_var hj
  obtain e' | ⟨y, hy, e', _⟩ := hσ.siteR v j lt
  · have apart a (e : (σ.r.get v).span r w₀ = some a) :=
      ha.2.2 a (List.reduceOption_mem_iff.2 (σ.r.mem_toList.2 ⟨_, v, e⟩))
    rw [e] at e'
    generalize σ.r.get v = p at e' apart
    cases p with
    | r p =>
      exact Set.disjoint_left.1 h.keptR.out
        ⟨_, _, by have := p.offset_add_le (r := r) (w := w₀); index_bound, e'.symm⟩ (hσ.writes_subset hx)
    | w p =>
      have le := p.offset_add_le (r := r) (w := w₀)
      rcases hx with hx | hx
      · obtain ⟨_, v', j', hj', e''⟩ := hσ.of_mem_cells hx
        have le' := (σ.w.get v').offset_add_le (r := r) (w := w₀)
        have := h.injW _ _ (by omega) _ _ (by index_bound) (e'.symm.trans e''.symm)
        have := apart _ rfl _ (σ.w.mem_toList.2 ⟨_, v', rfl⟩)
        simp only [Span.Apart, Place.span] at this; index_bound
      · exact Set.disjoint_left.1 h.keptW.out ⟨_, _, by omega, e'.symm⟩ (hσ.scratch_subset hx)
    | _ => cases e'
  · cases e.symm.trans e'; exact hσ.not_mem_writes h hy hx

theorem stable_writes {l} (hl : l ∈ E'.R ++ E'.W ++ E'.Q) : l.Stable (E'.writes C n W') := fun a e =>
  (hσ.stable l hl a e).elim (fun ha => hσ.not_mem_writes h ⟨ha.1, Nat.not_le.2 ha.2⟩)
    fun ha hx => ha (hσ.writes_subset hx)

/-- The store represents the callee's arguments. -/
public theorem models (ha : σ.Apart r w₀) :
    E'.Models C n A wd Q' (σ.r.val (Src.get r w₀ w)) (σ.w.val (Place.get r w₀ w)) where
  keptR := by
    refine ⟨fun i j hj => ?_, hσ.laidR, fun _ hl => hσ.stable_writes h (by simp [hl]), hσ.disjointR h ha⟩
    obtain ⟨_, v, rfl, lt⟩ := Ctx.exists_var hj
    rw [← v.flat_get, σ.r.get_val]
    obtain e | ⟨x, _, e, hx⟩ := hσ.siteR v j lt
    · rw [e, Src.site_get _ h lt]
    · rw [e]; exact hx
  keptW := by
    refine ⟨fun i j hj => ?_, hσ.laidW, fun _ hl => hσ.stable_writes h (by simp [hl]),
      h.keptW.out.mono hσ.cells_subset hσ.scratch_subset⟩
    obtain ⟨_, v, rfl, lt⟩ := Ctx.exists_var hj
    rw [← v.flat_get, σ.w.get_val, hσ.siteW v j lt, Place.site_get _ h.holdsW lt]
  writable := hσ.writable
  injW i j hj i' j' hj' e := by
    obtain ⟨_, v, rfl, lt⟩ := Ctx.exists_var hj
    obtain ⟨_, v', rfl, lt'⟩ := Ctx.exists_var hj'
    have le := (σ.w.get v).offset_add_le (r := r) (w := w₀)
    have le' := (σ.w.get v').offset_add_le (r := r) (w := w₀)
    rw [hσ.siteW v j lt, hσ.siteW v' j' lt'] at e
    have := h.injW _ _ (by index_bound) _ _ (by index_bound) e
    by_cases ne : v.ix = v'.ix
    · obtain ⟨rfl, rfl⟩ := v.eq_of_ix_eq v' ne; index_bound
    · have := σ.w.pairwise_get (fun _ _ => Span.Apart.symm) ha.1 v v' ne
      simp only [Span.Apart, Place.span] at this; index_bound
  stableTop := hσ.top ▸ h.stableTop.mono hσ.writes_subset
  boundTop := hσ.top ▸ h.boundTop
  na_pos := h.na_pos.trans_le hσ.na
  stableQ _ hl := hσ.stable_writes h (by simp [hl])
  boundQ := hσ.boundQ
  lengthQ := hσ.lengthQ
  placed := hσ.placement_eq h ▸ h.placed.comp ha.isPlacement

/-- What the callee leaves in its writable parameters is found in the caller's places. -/
public theorem returns (ha : σ.Apart r w₀) {x : W'.Val} (hD : Agree (E'.writes C n W') C D)
    (hx : W'.Holds E'.W D x) : W.Holds E.W D (σ.w.put r w₀ x w) := by
  intro i j hj
  rw [h.keptW.site_eq (hD.mono hσ.writes_subset)]
  refine σ.w.flat_put x w (F := fun i j => (site E.W C i j).get D) (fun k v j hj => ?_) hj ?_
  · rw [v.flat_get, ← hx _ _ (v.sizeAt_ix ▸ hj), (hσ.models h ha).keptW.site_eq hD, hσ.siteW v j hj]
  · refine or_iff_not_imp_right.2 fun hn => (hD.get ?_).trans (h.holdsW i j hj)
    rintro y (hy | hy) e
    · obtain ⟨_, v, j', hj', e'⟩ := hσ.of_mem_cells hy
      have le := (σ.w.get v).offset_add_le (r := r) (w := w₀)
      exact hn ⟨_, v, j', hj', h.injW _ _ hj _ _ (by index_bound) (e.trans e'.symm)⟩
    · exact Set.disjoint_left.1 h.keptW.out ⟨i, j, hj, e⟩ (hσ.scratch_subset hy)

end Actuals.Passed

end Crypto.Lang
