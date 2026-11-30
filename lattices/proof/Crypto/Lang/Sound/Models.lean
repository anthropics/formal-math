/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Env
import Crypto.Words.WriteAt

/-! # How a represented state survives writes -/

namespace Crypto.Lang

open Asm
open Prog (Store)

variable {S S' : Set Cell} {C D : Store} {E E' : Env} {A : Bounds} {n n' wd : ℕ} {R W Γ : Ctx} {Q : List Shape}
  {r : R.Val} {w w₀ w' : W.Val} {l : Loc} {L : List Loc} {k : Kind}

/-- Cell `j` of a place. -/
public abbrev Place.site (p : Place R W Γ k) (L : List Loc) (C : Store) (r : R.Val) (w : W.Val) (j : ℕ) : Spot :=
  Lang.site L C p.v.ix (p.path.offset r w + j)

public theorem Loc.base_of_site {l : Loc} {C : Store} {a : ℕ} (h : l.site C 0 = .inl (.mem, a)) :
    l.base.eval C.aregs = a := by
  cases l <;> cases h; rfl

/-- Cell `j` of a source. -/
@[expose] public def Src.site (E : Env) (C : Store) (r : R.Val) (w : W.Val) (j : ℕ) : {k : Kind} → Src R W k → Spot
  | _, .r p => p.site E.R C r w j
  | _, .w p => p.site E.W C r w j
  | _, word c => .inr c.toNat
  | _, idx i => .inr i
  | _, nat k => .inr k

public theorem _root_.Crypto.Asm.Agree.get (h : Agree S C D) {s : Spot} (hs : ∀ x ∈ S, s ≠ .inl x) :
    s.get D = s.get C := by
  cases s with
  | inl x => exact h.cell fun hx => hs x hx rfl
  | inr => rfl

public theorem Loc.Stable.mono (h : l.Stable S') (hS : S ⊆ S') : l.Stable S := fun r e hr => h r e (hS hr)

public theorem Loc.Stable.memBase (h : l.Stable S) : (Loc.mem l.base).Stable S := by
  cases l <;> first | exact h | exact nofun

public theorem Loc.Stable.base (h : l.Stable S) (hD : Agree S C D) : l.base.eval D.aregs = l.base.eval C.aregs := by
  rcases l with _ | _ | _ | r | _ <;> first | rfl | exact hD.aregs r (h r rfl)

public theorem Loc.Stable.site (h : l.Stable S) (hD : Agree S C D) (j : ℕ) : l.site D j = l.site C j := by
  cases l <;> first | rfl | exact congrArg (fun a => Sum.inl (Storage.mem, a + j)) (h.base hD)

public theorem Loc.Stable.getD (h : ∀ l ∈ L, l.Stable S) (i : ℕ) : (L.getD i (.lit 0)).Stable S := by
  rw [List.getD_eq_getElem?_getD]
  cases e : L[i]? with
  | none => exact nofun
  | some l => exact h l (List.mem_of_getElem? e)

public theorem Ctx.Laid.congr {T : ℕ} (h : Γ.Laid L C T) (stable : ∀ l ∈ L, l.Stable S) (hD : Agree S C D) :
    Γ.Laid L D T := fun _ v => ⟨(h v).suits, fun b e => by
  have := (Loc.Stable.getD stable v.ix).base hD
  rw [← Var.loc, e] at this; exact this ▸ (h v).endsBy b e⟩

/-- Data of several cells lie in memory. -/
public theorem Ctx.Laid.mem {T : ℕ} {s : Shape} (h : Γ.Laid L C T) (v : Var Γ (.data s)) (ne : s ≠ .one := by nofun) :
    ∃ b, v.loc L = .mem b ∧ b.eval C.aregs + s.size ≤ T :=
  ((h v).suits.resolve_left ne).imp fun b e => ⟨e, (h v).endsBy b e⟩

public theorem Ctx.Laid.mono {T T' : ℕ} (h : Γ.Laid L C T) (le : T ≤ T') : Γ.Laid L C T' :=
  fun _ v => ⟨(h v).suits, fun b e => ((h v).endsBy b e).trans le⟩

namespace Ctx.Kept

variable {O O' : Set Cell} {T T' : ℕ} {g g' : Γ.Val} (h : Γ.Kept L C g T S O)
include h

public theorem mono (hT : T ≤ T') (hS : S' ⊆ S) (hO : O' ⊆ O) : Γ.Kept L C g T' S' O' :=
  ⟨h.holds, h.laid.mono hT, fun l hl => (h.stable l hl).mono hS, h.out.mono_right hO⟩

variable (hD : Agree S C D)
include hD

public theorem site_eq : site L D = site L C := funext₂ fun i => (Loc.Stable.getD h.stable i).site hD

/-- After writes inside `S`, whatever the locations now hold is kept. -/
theorem step (holds : Γ.Holds L D g') : Γ.Kept L D g' T S O :=
  ⟨holds, h.laid.congr h.stable hD, h.stable, by simpa only [cells, h.site_eq hD] using h.out⟩

/-- Writes inside `O` change nothing. -/
theorem holds_congr (hO : Agree O C D) : Γ.Holds L D g := fun i j hj => by
  rw [h.site_eq hD, hO.get fun x hx e => Set.disjoint_left.1 h.out ⟨i, j, hj, e⟩ hx, h.holds i j hj]

end Ctx.Kept

theorem window_congr (h : ∀ l ∈ L, l.Stable S) (hD : Agree S C D) : window D Q L = window C Q L := by
  funext j
  induction Q generalizing L j with
  | nil => rfl
  | cons s Q ih =>
    cases L with
    | nil => rfl
    | cons l L => simp only [window, (h l (.head _)).base hD, ih fun l hl => h l (.tail _ hl)]

public theorem window_first {s : Shape} (v : Var Q s) (hL : L.length = Q.length) {j : ℕ} (h : j < s.size) :
    window C Q L (v.first + j) = (v.loc L).base.eval C.aregs + j := by
  induction v generalizing L with
  | z => obtain ⟨l, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hL; simp [window, Var.loc, h]
  | s v ih =>
    obtain ⟨l, L, rfl⟩ := List.exists_cons_of_length_eq_add_one hL
    simpa [window, Var.loc, Nat.add_assoc] using ih (by simpa using hL) h

namespace Env

public theorem temps_subset_scratch : temps E.nd E.na ⊆ E.scratch C n :=
  fun | (.data, _), h => h | (.addr, _), h => .inl h | (.mem, _), h => h.elim

public theorem scratch_subset_writes : E.scratch C n ⊆ E.writes C n W := Set.subset_union_right

public theorem temps_subset_writes : temps E.nd E.na ⊆ E.writes C n W :=
  temps_subset_scratch.trans scratch_subset_writes

public theorem scratch_mono (hd : E.nd ≤ E'.nd) (ha : E.na ≤ E'.na) (lo : E.top.eval C.aregs ≤ E'.top.eval C.aregs)
    (hi : E'.top.eval C.aregs + n' ≤ E.top.eval C.aregs + n) : E'.scratch C n' ⊆ E.scratch C n :=
  fun | (.data, _), h => hd.trans h | (.addr, _), h => h.imp_left ha.trans
      | (.mem, _), h => ⟨lo.trans h.1, h.2.trans_le hi⟩

public theorem writes_mono (h : n' ≤ n) : E.writes C n' W ⊆ E.writes C n W :=
  Set.union_subset_union_right _ (scratch_mono le_rfl le_rfl le_rfl (by omega))

namespace Models

variable (h : E.Models C n A wd Q r w)
include h

public theorem holdsW : W.Holds E.W C w := h.keptW.holds

public theorem stable (hl : l ∈ E.R ++ E.W ++ E.Q) : l.Stable (E.writes C n W) :=
  (List.mem_append.1 hl).elim (fun hl => (List.mem_append.1 hl).elim (h.keptR.stable l) (h.keptW.stable l))
    (h.stableQ l)

/-- No writable variable is kept in a free register. -/
public theorem disjointTemps : Disjoint (W.cells E.W C) (temps E.nd E.na) := h.keptW.out.mono_right temps_subset_scratch

/-- A smaller stack suffices. -/
public theorem mono (hn : n' ≤ n) : E.Models C n' A wd Q r w :=
  { h with
    keptR := h.keptR.mono le_rfl (writes_mono hn) (writes_mono hn)
    keptW := h.keptW.mono le_rfl (writes_mono hn) (scratch_mono le_rfl le_rfl le_rfl (by omega))
    stableTop := h.stableTop.mono (writes_mono hn)
    stableQ l hl := (h.stableQ l hl).mono (writes_mono hn) }

variable (hD : Agree (E.writes C n W) C D)
include hD

public theorem baseW {k : Kind} (v : Var W k) : (v.loc E.W).base.eval D.aregs = (v.loc E.W).base.eval C.aregs :=
  (Loc.Stable.getD h.keptW.stable v.ix).base hD

public theorem top_eq : E.top.eval D.aregs = E.top.eval C.aregs := h.stableTop.base hD

public theorem window_eq : window D Q E.Q = window C Q E.Q := window_congr h.stableQ hD

public theorem scratch_eq (m : ℕ) : E.scratch D m = E.scratch C m := by
  funext ⟨b, _⟩; cases b <;> simp only [scratch, h.top_eq hD]

public theorem writes_eq (m : ℕ) : E.writes D m W = E.writes C m W := by
  simp only [writes, Ctx.cells, h.keptW.site_eq hD, h.scratch_eq hD]

/-- After writes inside the write set, the store represents whatever `W` now holds. -/
public theorem step (hw : W.Holds E.W D w') : E.Models D n A wd Q r w' where
  keptR := h.writes_eq hD n ▸ h.keptR.step hD (h.keptR.holds_congr hD hD)
  keptW := h.writes_eq hD n ▸ h.scratch_eq hD n ▸ h.keptW.step hD hw
  writable := h.writable
  injW := h.keptW.site_eq hD ▸ h.injW
  stableTop := h.writes_eq hD n ▸ h.stableTop
  boundTop := h.top_eq hD ▸ h.boundTop
  na_pos := h.na_pos
  stableQ := h.writes_eq hD n ▸ h.stableQ
  boundQ v := (Loc.Stable.getD h.stableQ v.ix).base hD ▸ h.boundQ v
  lengthQ := h.lengthQ
  placed := h.window_eq hD ▸ h.placed

omit hD

/-- Writes to scratch space change nothing. -/
public theorem scratch (hD : Agree (E.scratch C n) C D) : E.Models D n A wd Q r w :=
  have hD' := hD.mono (scratch_subset_writes (W := W))
  h.step hD' (h.keptW.holds_congr hD' hD)

public theorem temps (hD : Agree (temps E.nd E.na) C D) : E.Models D n A wd Q r w :=
  h.scratch (hD.mono temps_subset_scratch)

/-- A writable variable is kept in cells. -/
public theorem exists_cell {i j : ℕ} (hj : j < W.sizeAt i) : ∃ x, site E.W C i j = .inl x := by
  obtain ⟨_, v, rfl, -⟩ := Ctx.exists_var hj
  have := (h.writable v).1
  unfold site; rw [← Var.loc]
  cases e : v.loc E.W <;> first | exact ⟨_, rfl⟩ | exact (this _ e).elim

/-- A write to the cells of a place and to scratch space sets the place. -/
public theorem put (p : Place R W W k) {x : k.Val}
    (hD : Agree ({y | ∃ j < k.size, site E.W C p.v.ix (p.path.offset r w₀ + j) = .inl y} ∪ E.scratch C n) C D)
    (hx : ∀ j < k.size, (site E.W C p.v.ix (p.path.offset r w₀ + j)).get D = k.flat x j) :
    W.Holds E.W D (p.put r w₀ w x) := by
  have le := p.offset_add_le (r := r) (w := w₀)
  intro i j hj
  rw [h.keptW.site_eq (hD.mono (Set.union_subset_union_left _ fun y ⟨j, hj, e⟩ => ⟨_, _, by omega, e⟩)),
    p.flat_put _ _ hj]
  split
  · rename_i c; simpa [c.1, c.2.1] using hx (j - p.path.offset r w₀) (by omega)
  · rename_i c
    rw [hD.get, h.holdsW i j hj]
    rintro y (⟨j', hj', e'⟩ | hy) e
    · have := h.injW i j hj _ _ (by omega) (e.trans e'.symm); omega
    · exact Set.disjoint_left.1 h.keptW.out ⟨i, j, hj, e⟩ hy

/-! A vector is kept in memory. -/

variable {q : ℕ}

public theorem site_vec (v : Var W (.vec q)) (j : ℕ) :
    site E.W C v.ix j = .inl (.mem, (v.loc E.W).base.eval C.aregs + j) := by
  obtain ⟨b, e, -⟩ := h.keptW.laid.mem v
  unfold site; rw [← Var.loc, e]; rfl

public theorem mem_vec (v : Var W (.vec q)) (j : Fin q) :
    C.mem ((v.loc E.W).base.eval C.aregs + j) = v.get w j := by
  have := (h.holdsW v.ix j (by simp [v.sizeAt_ix])).trans (v.flat_get w j).symm
  rw [h.site_vec] at this
  exact BitVec.eq_of_toNat_eq (by simpa [Kind.flat, Shape.flat, Spot.get, Cell.get] using this)

public theorem covers_vec (v : Var W (.vec q)) {hosted : ℕ∞} {l : ℕ} (hl : l ≤ q) :
    WriteSet.Covers ⟨E.writes C n W, hosted⟩ ((v.loc E.W).base.eval C.aregs) l :=
  fun j hj => .inl ⟨v.ix, j, by simp [v.sizeAt_ix]; omega, h.site_vec v j⟩

/-- Words written at the start of a vector. -/
public theorem write_vec (v : Var W (.vec q)) {l : ℕ} (hl : l ≤ q) (x : Fin l → Word) :
    Agree (E.writes C n W) C (C.write ((v.loc E.W).base.eval C.aregs) (List.ofFn x)) ∧
      W.Holds E.W (C.write ((v.loc E.W).base.eval C.aregs) (List.ofFn x)) (v.set w (splice 0 (v.get w) x)) := by
  refine ⟨Agree.write (by simpa using h.covers_vec (hosted := 0) v hl),
    h.put (w₀ := w) (.var v) (Agree.write fun j hj => ?_) fun j hj => ?_⟩
  · exact .inl ⟨j, by simp at *; omega, by simpa using h.site_vec v j⟩
  · replace hj : j < q := by simpa using hj
    simp only [Path.offset, Nat.zero_add, h.site_vec, Spot.get, Sum.elim_inl, Cell.get, Kind.flat,
      Shape.flat, Shape.size, Nat.div_one, hj, dite_true, writeAt_apply, ← h.mem_vec v ⟨j, hj⟩]
    simp

end Models

end Env

public theorem Place.site_get {g : Γ.Val} (p : Place R W Γ k) (h : Γ.Holds L C g) {j : ℕ} (hj : j < k.size) :
    (p.site L C r w j).get C = k.flat (p.get r w g) j := by
  rw [p.flat_get g hj, h _ _ (by have := p.offset_add_le (r := r) (w := w); omega)]

public theorem Src.site_get (p : Src R W k) (h : E.Models C n A wd Q r w) {j : ℕ} (hj : j < k.size) :
    (p.site E C r w₀ j).get C = k.flat (p.get r w₀ w) j := by
  cases p with
  | r p => exact p.site_get h.keptR.holds hj
  | w p => exact p.site_get h.holdsW hj
  | _ => rfl

end Crypto.Lang
