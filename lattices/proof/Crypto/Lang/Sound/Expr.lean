/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.GuardSound
public import Crypto.Lang.Sound.Access
import Crypto.Words.Memory

/-! # Erased expressions, places and conditions are correct -/

namespace Crypto.Lang

open Asm
open Prog (Store)

variable {S : Set Cell} {C : Store} {E : Env} {A : Bounds} {n wd td ta T N B v : ℕ} {R W Γ : Ctx} {Q : List Shape}
  {r : R.Val} {w : W.Val} {L : List Loc} {k : Kind} {e : Arith} {a : Access} {c : Bool}

public theorem Ctx.Kept.valid {g : Γ.Val} {O} (h : Γ.Kept L C g B (E.writes C n W) O) (v : Var Γ k) (hT : B ≤ T) :
    (Access.mk (v.loc L) (.lit 0)).Valid (E.writes C n W) E.nd E.na T N C k.size B :=
  ⟨Env.temps_subset_writes, Loc.Stable.getD h.stable _, fun b e => ⟨.zero, (h.laid v).endsBy b e⟩, hT⟩

namespace Env.Models

variable (h : E.Models C n A wd Q r w)
include h

public theorem validQ {s : Shape} (v : Var Q s) (hT : A.wires ≤ T) :
    (Access.mk (E.pointer v) (.lit 0)).Valid (E.writes C n W) E.nd E.na T N C s.size A.wires :=
  ⟨temps_subset_writes, (Loc.Stable.getD h.stableQ v.ix).memBase, by rintro _ ⟨⟩; exact ⟨.zero, h.boundQ v⟩, hT⟩

/-- A pointer into wires is the number of the machine's qubit. -/
public theorem site_wires {s : Shape} (q : Wires R W Q s) (w₀ : W.Val) {j : ℕ} (hj : j < s.size) :
    (E.pointer q.v).site C (q.path.offset r w₀ + j) = .inl (.mem, window C Q E.Q (q.first r w₀ + j)) := by
  have := q.offset_add_le (r := r) (w := w₀)
  rw [Wires.first, Nat.add_assoc, window_first _ h.lengthQ (by omega)]; rfl

end Env.Models

public theorem Path.loc_erase {k₀ : Kind} (p : Path R W k₀ k) (l : Loc) : (p.erase E l).loc = l := by
  induction p <;> first | rfl | assumption

public theorem Path.suits {k₀ : Kind} (p : Path R W k₀ k) {l : Loc} (h : l.Suits k₀) : l.Suits k := by
  induction p with
  | nil => exact h
  | snoc p st ih =>
    refine ih.imp_left ?_
    rintro rfl; cases st
    exacts [Shape.Iso.one_iff ‹_› |>.1 rfl, rfl]

public theorem Path.writable {k₀ : Kind} (p : Path R W k₀ k) {l : Loc} (h : l.Writable k₀) : l.Writable k := by
  cases p; exacts [h, ⟨h.1, nofun⟩]

theorem Ctx.Kept.load {g : Γ.Val} {O} (h : Γ.Kept L C g B S O) (hS : temps td ta ⊆ S) (hO : temps td ta ⊆ O)
    (v : Var Γ k) (hk : 0 < k.size) (cheap : Cheap T (k.flat (v.get g) 0)) (hT : (∃ b, v.loc L = .mem b) → B ≤ T)
    (hN : c → k.flat (v.get g) 0 ≤ N) : Evaluates (v.loc L).load td ta T N c C (k.flat (v.get g) 0) := by
  have hi : 0 < Γ.sizeAt v.ix := v.sizeAt_ix ▸ hk
  have val : ((Access.mk (v.loc L) (.lit 0)).site C 0).get C = k.flat (v.get g) 0 := by
    rw [Access.site_zero, v.flat_get]; exact h.holds _ _ hi
  have valid : (Access.mk (v.loc L) (.lit 0)).Valid S td ta T N C 0 T :=
    ⟨hS, Loc.Stable.getD h.stable _, fun b e =>
      ⟨.zero, (Nat.le_add_right ..).trans (((h.laid v).endsBy b e).trans (hT ⟨b, e⟩))⟩, le_rfl⟩
  exact Access.load_zero _ ▸ val ▸ valid.load
    (fun x hx e => Set.disjoint_left.1 h.out ⟨_, _, hi, (Access.site_zero _ 0).symm.trans e⟩ (hO hx)) (val ▸ cheap)
    (val ▸ hN)

theorem le_cond {m : ℕ} (h : v ≤ m) : c → v ≤ bif c then m else 0 := by rintro rfl; exact h

/-- A word operation whose value `u` is at most `m`. -/
theorem evaluates_op {f : Op} {e' : Arith} {N' v' u m : ℕ} (h : Evaluates e td ta T N false C v)
    (h' : Evaluates e' td ta T N' false C v') (val : (f.eval (.ofNat _ v) (.ofNat _ v')).toNat = u) (le : u ≤ m) :
    Evaluates (.mkOp f e e') td ta T (max (bif c then min m maxWord else 0) (max N N')) c C u :=
  ((h.mono (hN := by simp)).op f (h'.mono (hN := by simp)) fun hc => le_max_of_le_left
    (le_cond (le_min (val.trans_le le) (Nat.le_sub_one_of_lt (BitVec.isLt _))) hc)).cast val

theorem Ix.eval_le_ub (e : Ix R W) (hw : e.WF r w) : e.eval r w ≤ e.ub := by
  induction e with
  | lit | nat => rfl
  | idx x => exact Nat.le_sub_one_of_lt (x.get r w).2
  | word x => exact Nat.le_sub_one_of_lt (x.get r w).isLt
  | add _ _ ih ih' => exact Nat.add_le_add (ih hw.1) (ih' hw.2)
  | mul _ _ ih ih' => exact Nat.mul_le_mul (ih hw.1) (ih' hw.2)
  | sub _ _ ih | diff _ _ ih => exact (Nat.sub_le ..).trans (ih hw.1)
  | div _ _ ih => exact (Nat.div_le_self ..).trans (ih hw.1)
  | mod x _ ih => exact (Nat.mod_le ..).trans (le_min (ih hw.1) (Nat.le_sub_one_of_lt hw.2.2.1))
  | small _ ih => exact le_min (ih hw.1) (Nat.le_sub_one_of_lt hw.2)
  | len e _ ih => exact (e.eval_le_peak _).trans (e.peak_mono (ih hw))

section Models

variable (h : E.Models C n A wd Q r w)
include h

public theorem Ref.evaluates (x : Ref R W k) (hk : 0 < k.size) (cheap : Cheap T (k.flat (x.get r w) 0))
    (hT : k = .word → A.mem ≤ T) (hw : k = .word ∨ ∀ l : Loc, l.Suits k → ∀ b, l ≠ .mem b)
    (hN : c → k.flat (x.get r w) 0 ≤ N) : Evaluates (x.loc E).load E.nd E.na T N c C (k.flat (x.get r w) 0) := by
  cases x with
  | r v =>
    exact h.keptR.load Env.temps_subset_writes Env.temps_subset_writes v hk cheap
      (fun ⟨b, e⟩ => hw.elim hT fun hw => (hw _ (h.keptR.laid v).suits b e).elim) hN
  | w v =>
    exact h.keptW.load Env.temps_subset_writes Env.temps_subset_scratch v hk cheap
      (fun ⟨b, e⟩ => hw.elim hT fun hw => (hw _ (h.keptW.laid v).suits b e).elim) hN

variable (hA : A.Within T 0 0)
include hA

public theorem Ix.evaluates (e : Ix R W) (hw : e.WF r w) (hT : e.peak ≤ T) (c : Bool) :
    Evaluates (e.erase E) E.nd E.na T (e.addend c) c C (e.eval r w) := by
  have ub := e.eval_le_ub hw
  induction e generalizing c <;> simp only [peak, max_le_iff] at hT
  case lit => exact .lit (.inl hT) (le_cond le_rfl)
  case nat x => exact x.evaluates h Nat.one_pos (.inl hT) nofun (.inr fun _ => And.left) (le_cond le_rfl)
  case idx x => exact x.evaluates h Nat.one_pos (.inl ((x.get r w).2.le.trans hT)) nofun (.inr fun _ => id) (le_cond ub)
  case word x =>
    exact ((x.evaluates (c := false) h Nat.one_pos (.inr (x.get r w).isLt) (fun _ => hA.mem) (.inl rfl) nofun).low
      (le_cond ((Nat.mod_le ..).trans ub))).cast (Nat.mod_eq_of_lt (x.get r w).isLt)
  case small x ih =>
    exact (((ih hw.1 hT false (x.eval_le_ub hw.1)).mono (hN := le_max_right ..)).low
      fun hc => le_max_of_le_left (le_cond ((Nat.mod_le ..).trans ub) hc)).cast (Nat.mod_eq_of_lt hw.2)
  case len e x ih =>
    have level := ih hw hT.2 true (x.eval_le_ub hw)
    exact e.evaluates_arith (fun _ => level) level.le
      ((e.reach_le_peak _).trans ((e.peak_mono (x.eval_le_ub hw)).trans hT.1))
  all_goals rename_i x y ih ih'; replace ih hT c := ih hw.1 hT c (x.eval_le_ub hw.1)
  case add => exact (ih hT.2.1 c).add (ih' hw.2 hT.2.2 true (y.eval_le_ub hw.2)) (.inl (ub.trans hT.1))
  case mul =>
    exact ((ih hT.2.1 true).mono (hN := by simp [addend])).mul
      ((ih' hw.2 hT.2.2 true (y.eval_le_ub hw.2)).mono (hN := by simp [addend])) (.inl (ub.trans hT.1))
      (le_max_of_le_left ub)
  case sub =>
    exact ((ih hT.1 c).mono (hN := le_max_left ..)).sub
      ((ih' hw.2 hT.2 true (y.eval_le_ub hw.2)).mono (hN := le_max_right ..))
  all_goals
    refine evaluates_op (ih hT.1 false) (ih' hw.2.1 hT.2 false (y.eval_le_ub hw.2.1)) ?_ (ub.trans (by simp [Ix.ub]))
  case div | mod => simp [Op.eval, Nat.mod_eq_of_lt hw.2.2.1, Nat.mod_eq_of_lt hw.2.2.2]
  case diff =>
    have := hw.2.2
    simp only [Op.eval, BitVec.toNat_sub, BitVec.toNat_ofNat, eval, wordBits]; omega

public theorem Num.evaluates {P : ℕ → Prop} (e : Num R W P) (hT : e.e.peak ≤ T) (c : Bool) :
    Evaluates (e.e.erase E) E.nd E.na T (e.e.addend c) c C (e.e.eval r w) :=
  e.e.evaluates h hA (e.ok r w).1 hT c

public theorem Sz.evaluates {m : ℕ} (z : Sz R W m) (hT : z.e.peak ≤ T) (c : Bool) :
    Evaluates (z.e.erase E) E.nd E.na T (z.e.addend c) c C m :=
  (z.e.evaluates h hA (z.ok r w).1 hT c).cast (z.ok r w).2

public theorem Stride.evaluates {m : ℕ} {s : Shape} (z : Stride R W m s) (hT : z.z.e.peak ≤ T)
    (he : Evaluates e E.nd E.na T N true C v) (hv : v ≤ m) (fits : v * s.size ≤ T) :
    Evaluates (z.scale E e) E.nd E.na T (z.addend N) true C (v * s.size) := by
  have le : v * s.size ≤ z.addend N := le_max_of_le_left <| by
    cases z.small
    exacts [Nat.mul_le_mul_right _ he.le, Nat.mul_le_mul_right _ hv]
  have product c := (he.mono (hN := by simp [addend])).mul (c := c)
    ((z.z.evaluates h hA hT true).mono (hN := by simp [addend])) (.inl fits) le
  unfold scale; split
  · exact ((product false).low fun _ => (Nat.mod_le ..).trans le).cast
      (Nat.mod_eq_of_lt ((Nat.mul_le_mul_right _ hv).trans_lt (z.fits ‹_›)))
  · exact product true

theorem Step.evaluates {s t : Shape} (st : Step R W s t) (hT : st.demand.peak ≤ T) (fits : s.size ≤ T) :
    Evaluates (st.erase E) E.nd E.na T st.demand.addend true C (st.offset r w) := by
  have := (Nat.le_add_right ..).trans ((st.offset_add_le (r := r) (w := w)).trans fits)
  cases st with
  | fst | iso | sized => exact .zero
  | snd z => exact z.evaluates h hA hT true
  | elem i z =>
    exact z.evaluates h hA (le_of_max_le_right hT) (Num.evaluates h hA i (le_of_max_le_left hT) true)
      (i.ok r w).2.le this
  | slice l o z =>
    exact z.evaluates h hA (le_of_max_le_right hT) (o.evaluates h hA (le_of_max_le_left hT) true)
      ((Nat.le_add_right ..).trans (o.ok r w).2) this

theorem Step.shift {s t : Shape} {hi : ℕ} (st : Step R W s t) (hT : st.demand.peak ≤ T)
    (ha : a.Valid S E.nd E.na T N C s.size hi) :
    (a.shift (st.erase E)).Valid S E.nd E.na T (N + st.demand.addend) C t.size hi ∧
      ∀ b, a.loc = .mem b → ∀ j, (a.shift (st.erase E)).site C j = a.site C (st.offset r w + j) :=
  have c b hb := st.evaluates h hA hT ((Nat.le_add_left ..).trans ((ha.off b hb).2.trans ha.le))
  ⟨ha.shift c st.offset_add_le, fun b hb j => (c b hb).eval ▸ Access.site_shift hb j⟩

/-- The access reaches the part of what is kept at `l`. -/
public theorem Path.reaches {k₀ : Kind} (p : Path R W k₀ k) {l : Loc}
    (whole : (Access.mk l (.lit 0)).Valid S E.nd E.na T 0 C k₀.size B) (fits : l.Suits k₀) (hT : p.demand.peak ≤ T) :
    (p.erase E l).Valid S E.nd E.na T p.demand.addend C k.size B ∧
      ∀ j < k.size, (p.erase E l).site C j = l.site C (p.offset r w + j) := by
  induction p with
  | nil => exact ⟨whole, fun j _ => by simp [erase, Access.site_zero]⟩
  | snoc p st ih =>
    obtain ⟨valid, sites⟩ := ih (le_of_max_le_left hT)
    obtain ⟨valid', sites'⟩ := st.shift h hA (le_of_max_le_right hT) valid
    have le := st.offset_add_le (r := r) (w := w)
    refine ⟨valid', fun j hj => ?_⟩
    obtain rfl | ⟨b, hb⟩ := p.suits fits
    · cases st
      case' iso e => obtain rfl := e.one_iff.1 rfl
      all_goals
        refine Eq.trans ?_ (sites j hj)
        rw [erase]; generalize p.erase E l = a
        obtain ⟨_ | _ | _ | _, _⟩ := a <;> simp [Access.shift, Access.site, Step.erase, Arith.eval]
    · rw [erase, sites' b ((p.loc_erase l).trans hb), sites _ (by simp only [Kind.size] at hj ⊢; omega), offset,
        Nat.add_assoc]

/-- The access reaches the place. -/
public theorem Place.reaches {g : Γ.Val} {O} (hL : Γ.Kept L C g A.mem (E.writes C n W) O) (p : Place R W Γ k)
    (hT : p.path.demand.peak ≤ T) :
    (p.erase E L).Valid (E.writes C n W) E.nd E.na T p.path.demand.addend C k.size A.mem ∧
      (p.erase E L).loc.Suits k ∧ ∀ j < k.size, (p.erase E L).site C j = p.site L C r w j :=
  have := p.path.reaches h hA (hL.valid p.v hA.mem) (hL.laid p.v).suits hT
  ⟨this.1, (p.path.loc_erase _).symm ▸ p.path.suits (hL.laid p.v).suits, this.2⟩

omit hA in
public theorem Place.writable (p : Place R W W k) : (p.erase E E.W).loc.Writable k :=
  (p.path.loc_erase _).symm ▸ p.path.writable (h.writable p.v)

omit h hA in
public theorem Place.site_mem (p : Place R W Γ k) {j : ℕ} (hj : j < k.size) {x : Cell}
    (e : p.site L C r w j = .inl x) : x ∈ Γ.cells L C :=
  ⟨_, _, by have := p.offset_add_le (r := r) (w := w); omega, e⟩

omit hA in
/-- Two areas that begin at `v`: the first is read, the second is written. -/
public theorem Place.areas {a b v : ℕ} (q : Place R W W (.data (.block a b)))
    (site : ∀ j < a * 1 + b * 1, q.site E.W C r w j = .inl (.mem, v + j)) :
    readWords C.mem v a = List.ofFn (q.get r w w).1 ∧ (∀ j < b, (.mem, v + a + j) ∈ E.writes C n W) ∧
      ∀ y, W.Holds E.W (C.write (v + a) (List.ofFn y)) (q.put r w w ((q.get r w w).1, y)) := by
  have old (j) (hj : j < a) : C.mem (v + j) = (q.get r w w).1 ⟨j, hj⟩ := BitVec.eq_of_toNat_eq <| by
    simpa [site j (by omega), Spot.get, Cell.get, Kind.flat, Shape.flat, hj] using
      q.site_get (r := r) (w := w) h.holdsW (j := j) (by simp; omega)
  have room j (hj : j < b) : a + j < a * 1 + b * 1 ∧ q.site E.W C r w (a + j) = .inl (.mem, v + a + j) :=
    ⟨by omega, Nat.add_assoc .. ▸ site _ (by omega)⟩
  refine ⟨List.ext_getElem (by simp) fun i _ hi => by simpa [readWords] using old i (by simpa using hi),
    fun j hj => .inl (q.site_mem (room j hj).1 (room j hj).2), fun y => h.put q
      (Agree.write fun j hj => .inl ⟨_, room j (List.length_ofFn ▸ hj :)⟩) fun j hj => ?_⟩
  refine (congrArg (Spot.get _) (site j hj)).trans ?_
  obtain low | high := Nat.lt_or_ge j a
  · simp [Spot.get, Cell.get, Kind.flat, Shape.flat, writeAt_apply, low, low.not_ge, old]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le high
    simp [Spot.get, Cell.get, Kind.flat, Shape.flat, writeAt_apply, ← Nat.add_assoc, show j < b by simp at hj; omega]

/-- The access reaches the source. -/
public theorem Src.reaches (p : Src R W k) (hT : p.demand.peak ≤ T) :
    (p.erase E).Valid (E.writes C n W) E.nd E.na T p.demand.addend C k.size A.mem ∧ (p.erase E).loc.Suits k ∧
      ∀ j < k.size, (p.erase E).site C j = p.site E C r w j := by
  cases p with
  | r p => exact p.reaches h hA h.keptR hT
  | w p => exact p.reaches h hA h.keptW hT
  | word => exact ⟨⟨Env.temps_subset_writes, nofun, nofun, hA.mem⟩, .inl rfl, fun _ _ => rfl⟩
  | idx | nat => exact ⟨⟨Env.temps_subset_writes, nofun, nofun, hA.mem⟩, by simp [erase, Loc.Suits], fun _ _ => rfl⟩

/-- A source of several cells lies in memory: its address, its cells and their content. -/
public theorem Src.addr {s : Shape} (p : Src R W (.data s)) (hT : p.demand.peak ≤ T) (ne : s ≠ .one) :
    ∃ v ≤ T, Evaluates (p.erase E).addr E.nd E.na T p.demand.addend false C v ∧
      (∀ j < s.size, p.site E C r w j = .inl (.mem, v + j)) ∧ p.get r w w = s.read C.mem v := by
  obtain ⟨valid, fits, sites⟩ := p.reaches h hA hT
  obtain ⟨b, hb⟩ := fits.resolve_left ne
  have site j (hj : j < s.size) :
      p.site E C r w j = .inl (.mem, b.eval C.aregs + (p.erase E).off.eval C + j) := by
    rw [← sites j hj]; generalize p.erase E = a at hb; obtain ⟨_, _⟩ := a; subst hb; rfl
  refine ⟨_, (Nat.le_add_right ..).trans ((valid.off b hb).2.trans valid.le), valid.addr hb, site,
    Shape.ext_flat 0 fun j hj => BitVec.eq_of_toNat_eq ?_⟩
  rw [Shape.flat_read hj]
  exact (p.site_get h hj).symm.trans (by rw [site j hj]; rfl)

/-- The access reaches the wires. -/
public theorem Wires.reaches {s : Shape} (q : Wires R W Q s) (hT : q.path.demand.peak ≤ T) :
    (q.erase E).Valid (E.writes C n W) E.nd E.na T q.path.demand.addend C s.size A.wires ∧
      ∃ b, (q.erase E).loc = .mem b ∧
      ∀ j < s.size, b.eval C.aregs + (q.erase E).off.eval C + j = window C Q E.Q (q.first r w + j) := by
  obtain ⟨valid, sites⟩ := q.path.reaches h hA (h.validQ q.v hA.wires) (.inr ⟨_, rfl⟩) hT
  have hb := q.path.loc_erase (E := E) (E.pointer q.v)
  refine ⟨valid, _, hb, fun j hj => ?_⟩
  have := (sites j hj).trans (h.site_wires q w hj)
  rw [erase]; generalize q.path.erase E (E.pointer q.v) = a at this hb
  obtain ⟨_, _⟩ := a; subst hb
  exact congrArg (·.2) (Sum.inl.inj this)

public theorem WExp.evaluates (e : WExp R W) (hT : e.demand.peak ≤ T) :
    Evaluates (e.erase E) E.nd E.na T e.demand.addend false C (e.eval r w).toNat := by
  induction e with
  | get p =>
    obtain ⟨valid, -, sites⟩ := p.reaches h hA hT
    have val := (congrArg _ (sites 0 Nat.one_pos)).trans (p.site_get h Nat.one_pos)
    refine ((valid.load (fun x hx e => ?_) (.inr (val ▸ BitVec.isLt _))).cast val).low.cast
      (Nat.mod_eq_of_lt (BitVec.isLt _))
    rw [sites 0 Nat.one_pos] at e
    cases p with
    | r p => exact Set.disjoint_left.1 h.keptR.out (p.site_mem Nat.one_pos e) (Env.temps_subset_writes hx)
    | w p => exact Set.disjoint_left.1 h.disjointTemps (p.site_mem Nat.one_pos e) hx
    | word => cases e
  | ix e => exact (e.evaluates h hA hT false).low
  | op f _ _ ih ih' =>
    exact (((ih (le_of_max_le_left hT)).mono (hN := le_max_left ..)).op f
      ((ih' (le_of_max_le_right hT)).mono (hN := le_max_right ..))).cast (by simp)

/-! ## Conditions -/

public theorem Cond.decides (c : Cond R W) (hT : c.demand.peak ≤ T) :
    (c.guard E).Decides E.nd E.na T c.demand.addend C (c.eval r w) := by
  induction c with
  | zero e =>
    simp only [guard, demand]
    convert Guard.decides_zero (e.evaluates h hA hT) using 1
    simp [Nat.mod_eq_of_lt (BitVec.isLt _), BitVec.toNat_eq, eval]
  | eq x y =>
    simpa [guard, demand] using Guard.decides_eq
      ((x.evaluates h hA (le_of_max_le_left hT) false).mono (hN := le_max_left ..))
      ((y.evaluates h hA (le_of_max_le_right hT) false).mono (hN := le_max_right ..))
  | lt x y =>
    simpa [guard, demand] using Guard.decides_lt
      ((x.evaluates h hA (le_of_max_le_left hT) true).mono (hN := le_max_left ..))
      ((y.evaluates h hA (le_of_max_le_right hT) false).mono (hN := le_max_right ..))
  | not c ih => simpa [guard, demand] using (ih hT).not

end Models

end Crypto.Lang
