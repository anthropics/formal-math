/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Sound.Models

/-! # The same store in another environment: less room, other wires, a variable more or less -/

namespace Crypto.Lang

open Asm
open Prog (Store)

variable {C : Store} {E E' : Env} {A A' : Bounds} {n n' wd : ℕ} {R W : Ctx} {Q : List Shape} {r : R.Val} {w : W.Val}
  {k : Kind} {l : Loc}

theorem Loc.site_inj {i j : ℕ} (h : ∀ n, l ≠ .lit n) (e : l.site C i = l.site C j) : i = j := by
  cases l <;> first | exact (h _ rfl).elim | exact Nat.add_left_cancel (congrArg (·.2) (Sum.inl.inj e))

public theorem Ctx.cells_cons {Γ : Ctx} {L : List Loc} :
    Ctx.cells (k :: Γ) (l :: L) C = cellsAt (l.site C) k.size ∪ Γ.cells L C := by
  ext x
  exact ⟨fun | ⟨0, h⟩ => .inl h | ⟨i + 1, h⟩ => .inr ⟨i, h⟩, fun | .inl h => ⟨0, h⟩ | .inr ⟨i, h⟩ => ⟨i + 1, h⟩⟩

theorem Ctx.Kept.cons {Γ : Ctx} {L : List Loc} {g : Γ.Val} {T : ℕ} {S O : Set Cell} (h : Γ.Kept L C g T S O) {x : k.Val}
    (laid : l.Laid k C T) (holds : ∀ j < k.size, (l.site C j).get C = k.flat x j)
    (stable : l.Stable S) (out : Disjoint (cellsAt (l.site C) k.size) O) : Ctx.Kept (k :: Γ) (l :: L) C (x, g) T S O :=
  ⟨fun | 0 => holds | i + 1 => h.holds i, fun | _, .z => laid | _, .s v => h.laid v,
    List.forall_mem_cons.2 ⟨stable, h.stable⟩, Ctx.cells_cons ▸ Set.disjoint_union_left.2 ⟨out, h.out⟩⟩

namespace Env.Models

variable (h : E.Models C n A wd Q r w)
include h

/-- Part of the scratch space is set aside. -/
public theorem shrink (eR : E'.R = E.R) (eW : E'.W = E.W) (eQ : E'.Q = E.Q) (mem : A.mem ≤ A'.mem)
    (wires : A.wires ≤ A'.wires) (sub : E'.scratch C n' ⊆ E.scratch C n)
    (top : (Loc.mem E'.top).Stable (E'.writes C n' W)) (bound : E'.top.eval C.aregs ≤ A'.mem) (pos : 0 < E'.na) :
    E'.Models C n' A' wd Q r w :=
  have sub' : E'.writes C n' W ⊆ E.writes C n W := Set.union_subset_union (eW ▸ le_rfl) sub
  have keptW := h.keptW.mono mem sub' sub
  ⟨eR ▸ h.keptR.mono mem sub' sub', eW ▸ keptW, eW ▸ h.writable, eW ▸ h.injW, top, bound, pos,
    eQ ▸ fun l hl => (h.stableQ l hl).mono sub', eQ ▸ fun v => (h.boundQ v).trans wires, eQ ▸ h.lengthQ, eQ ▸ h.placed⟩

/-- More registers are set aside. -/
public theorem raise {nd na : ℕ} (hd : E.nd ≤ nd) (ha : E.na ≤ na) :
    ({ E with nd := nd, na := na } : Env).Models C n A wd Q r w :=
  have sub := scratch_mono (E' := { E with nd := nd, na := na }) hd ha le_rfl le_rfl
  h.shrink rfl rfl rfl le_rfl le_rfl sub (h.stableTop.mono (Set.union_subset_union_right _ sub)) h.boundTop
    (h.na_pos.trans_le ha)

/-- Other wires. -/
public theorem wires {Q' : List Shape} {L : List Loc} {B wd' : ℕ}
    (stable : ∀ l ∈ L, l.Stable (E.writes C n W))
    (bound : ∀ {s} (v : Var Q' s), (v.loc L).base.eval C.aregs + s.size ≤ B) (len : L.length = Q'.length)
    (placed : Comp.IsPlacement (numQubits Q') wd' (Comp.placement (window C Q' L) (numQubits Q') wd')) :
    ({ E with Q := L } : Env).Models C n { A with wires := B } wd' Q' r w :=
  { h with stableQ := stable, boundQ := bound, lengthQ := len, placed := placed }

variable {x : k.Val} (laid : l.Laid k C A.mem) (holds : ∀ j < k.size, (l.site C j).get C = k.flat x j)
include laid holds

/-- One more read-only variable. -/
public theorem consR (out : Disjoint (cellsAt (l.site C) k.size) (E.writes C n W))
    (stable : l.Stable (E.writes C n W)) : ({ E with R := l :: E.R } : Env).Models (R := k :: R) C n A wd Q (x, r) w :=
  { h with keptR := h.keptR.cons laid holds stable out }

/-- One more writable variable. -/
public theorem consW (writable : l.Writable k) (out : Disjoint (cellsAt (l.site C) k.size) (E.writes C n W))
    (outR : Disjoint (R.cells E.R C) (cellsAt (l.site C) k.size)) (stable : l.Stable (E.writes C n W))
    (bases : ∀ l' ∈ l :: .mem E.top :: (E.R ++ E.W ++ E.Q), l'.Stable (cellsAt (l.site C) k.size)) :
    ({ E with W := l :: E.W } : Env).Models (W := k :: W) C n A wd Q r (x, w) :=
  have writes : ({ E with W := l :: E.W } : Env).writes C n (k :: W) = cellsAt (l.site C) k.size ∪ E.writes C n W := by
    rw [Env.writes, Ctx.cells_cons, Set.union_assoc]; rfl
  have ne i j (hj : j < W.sizeAt i) j' (hj' : j' < k.size) (e : l.site C j' = site E.W C i j) : False :=
    have ⟨y, hy⟩ := h.exists_cell hj
    Set.disjoint_left.1 out ⟨j', hj', e.trans hy⟩ (.inl ⟨i, j, hj, hy⟩)
  have more {l'} (hl : l' ∈ l :: .mem E.top :: (E.R ++ E.W ++ E.Q)) (old : l'.Stable (E.writes C n W)) :
      l'.Stable (cellsAt (l.site C) k.size ∪ E.writes C n W) := fun a e => not_or.2 ⟨bases l' hl a e, old a e⟩
  { h with
    keptR := writes ▸ { h.keptR with
      stable l hl := more (by simp [hl]) (h.keptR.stable l hl)
      out := Set.disjoint_union_right.2 ⟨outR, h.keptR.out⟩ }
    keptW := writes ▸ Ctx.Kept.cons { h.keptW with stable l hl := more (by simp [hl]) (h.keptW.stable l hl) } laid holds
      (more (.head _) stable) (out.mono_right Set.subset_union_right)
    writable := fun | .z => writable | .s v => h.writable v
    injW := fun
      | 0, _, _, 0, _, _, e => ⟨rfl, Loc.site_inj writable.1 e⟩
      | 0, _, hj, _ + 1, _, hj', e => (ne _ _ hj' _ hj e).elim
      | _ + 1, _, hj, 0, _, hj', e => (ne _ _ hj _ hj' e.symm).elim
      | i + 1, j, hj, i' + 1, j', hj', e => (h.injW i j hj i' j' hj' e).imp_left (congrArg (· + 1))
    stableTop := writes ▸ more (by simp) h.stableTop
    stableQ l hl := writes ▸ more (by simp [hl]) (h.stableQ l hl) }

end Env.Models

/-- A read-only index may be seen below any bound on its value. -/
public theorem Env.Models.narrow {m k : ℕ} {x : Fin m}
    (hC : E.Models (R := .idx m :: R) C n A wd Q (x, r) w) (h : x < k) :
    E.Models (R := .idx k :: R) C n A wd Q (⟨x, h⟩, r) w :=
  have sizeAt : Ctx.sizeAt (.idx k :: R) = Ctx.sizeAt (.idx m :: R) := funext fun | 0 | _ + 1 => rfl
  { hC with keptR := { hC.keptR with
      holds := fun | 0 => hC.keptR.holds 0 | i + 1 => hC.keptR.holds (i + 1)
      laid := fun | _, .z => { hC.keptR.laid .z with } | _, .s v => hC.keptR.laid (.s v)
      out := by simpa only [Ctx.cells, sizeAt] using hC.keptR.out } }

end Crypto.Lang
