/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Sound.Expr
public import Crypto.Lang.Program.Layout
public import Crypto.Machine.Computes

/-! # The code of a layout establishes its environment -/

namespace Crypto.Lang

open Asm
open Prog (Store)

public theorem _root_.Crypto.Asm.Arith.Evaluates.operand {e : Arith} {td ta t T N v : ℕ} {C : Store}
    (h : Evaluates e td ta T N false C v) (ht : ta ≤ t) : ∃ D, Exec (operand td t e).1 (temps td t) T C D N ∧
      (operand td t e).2.eval D.aregs = v ∧ ((operand td t e).2 = .lit v ∨ (operand td t e).2 = .reg t) := by
  unfold Lang.operand; split
  · exact ⟨C, .nil, h.eval, .inl (congrArg _ h.eval)⟩
  · obtain ⟨D, x, hD⟩ := h.exec_toA ht t.lt_succ_self
    exact ⟨D, x.enlarge (Set.insert_subset (le_refl t) (temps_mono le_rfl t.le_succ)), hD, .inr rfl⟩

section

variable {R W : Ctx} {Q : List Shape} {E : Env} {A : Bounds} {C : Store} {stack wd m : ℕ} {r : R.Val} {w : W.Val}

public theorem Env.Models.eval_size (h : E.Models C stack A wd Q r w) (v : Var R (.nat m)) :
    (E.size v.ix).eval C.aregs = m ∧ (Loc.mem (E.size v.ix)).Stable (E.writes C stack W) := by
  have hj : 0 < R.sizeAt v.ix := v.sizeAt_ix ▸ Nat.one_pos
  have val := (h.keptR.holds _ 0 hj).trans (v.flat_get r 0).symm
  have cell x (e : site E.R C v.ix 0 = .inl x) := Set.disjoint_left.1 h.keptR.out ⟨_, 0, hj, e⟩
  have suits := (h.keptR.laid v).suits
  unfold site at val cell; unfold Env.size; rw [← Var.loc] at val cell ⊢
  rcases e : v.loc E.R with _ | _ | _ | _ <;> rw [e] at val cell suits
  exacts [⟨val, nofun⟩, (suits.2 _ rfl).elim, ⟨val, fun _ e => by cases e; exact cell _ rfl⟩, (suits.1 _ rfl).elim]

public theorem Src.exec_ret (p : Src R W (.vec m)) (h : E.Models C stack A wd Q r w) :
    ∃ D, Exec (p.ret E) (insert (.addr, 0) (temps E.nd E.na)) (A.upTo p.demand.peak) C D p.demand.addend ∧
      p.get r w w = D.words m ∧ D.aregs 0 ≤ A.upTo p.demand.peak := by
  obtain ⟨v, le, addr, -, get⟩ := p.addr h Bounds.within_upTo Bounds.le_upTo nofun
  obtain ⟨D, x, hD⟩ := addr.exec_assignA h.na_pos
  refine ⟨D, x, get.trans (funext fun j => ?_), hD ▸ le⟩
  simpa [Store.words, hD] using (x.agree.mem (v + j) (by simp)).symm

end

variable {n : ℕ} {b : Bool} {k : Kind} {Γ R W : Ctx} {Q : List Shape}

namespace Homes

/-- The location uses no address register but `1, …, t - 1`, and no data register. -/
@[expose] public def Low (t : ℕ) : Loc → Prop
  | .lit _ | .mem (.lit _) => True
  | .areg r | .mem (.reg r) => 0 < r ∧ r < t
  | .reg _ => False

public theorem Low.mono {t t' : ℕ} {l : Loc} (h : Low t l) (ht : t ≤ t') : Low t' l := by
  rcases l with _ | _ | _ | _ | _ <;> first | exact h | exact ⟨h.1, h.2.trans_le ht⟩

public theorem Low.stable {t td : ℕ} {l : Loc} (h : Low t l) : l.Stable (temps td t) := by
  rintro r rfl; exact Nat.not_le.2 h.2

variable {C : Store} {T a t : ℕ} {c : AOp}

theorem exists_mem {s : Shape} (σ : Homes n true Γ) (c : AOp) (t : ℕ) (v : Var Γ (.data s)) :
    ∃ c', v.loc (σ.load c t).2.1 = .mem c' := by
  generalize e : Kind.data s = k at v
  induction v generalizing c t with
  | z => subst e; obtain _ | ⟨_ | _ | _ | _, _⟩ := σ <;> exact ⟨_, rfl⟩
  | s v ih => obtain _ | ⟨_, σ⟩ := σ; exact ih σ _ _ e

/-- A home uses the register `t` for its number or for the next address, not for both. -/
theorem load_cases (h : Home n b k) (c : AOp) (t : ℕ) :
    ((h.load c t).2.1 = .mem c ∧ ((∃ v, (h.load c t).2.2 = .lit v) ∨ (h.load c t).2.2 = .reg t) ∧
        (h.far = false → k.size = h.cells) ∧ ∃ s, k = .data s) ∨
      (((∃ v, (h.load c t).2.1 = .lit v) ∨ (h.load c t).2.1 = .areg t) ∧ (h.load c t).2.2 = c ∧ k.size = 1 ∧
        h.far = false) := by
  cases h with
  | len e =>
    exact .inr ⟨(operand_snd 0 t _).imp (.imp fun _ => congrArg Loc.ofOperand) (congrArg Loc.ofOperand), rfl, rfl, rfl⟩
  | counter => exact .inr ⟨.inr rfl, rfl, rfl, rfl⟩
  | mem => exact .inl ⟨rfl, operand_snd .., fun _ => rfl, _, rfl⟩
  | beyond => exact .inl ⟨rfl, operand_snd .., nofun, _, rfl⟩

theorem le_of_areg_mem (σ : Homes n b Γ) {r : ℕ} (h : .areg r ∈ (σ.load c t).2.1) : t ≤ r := by
  induction σ generalizing c t with
  | nil => cases h
  | cons v σ ih =>
    refine (List.mem_cons.1 h).elim (fun e => ?_) fun h => Nat.le_of_succ_le (ih h)
    cases far : v.far <;> rw [far] at e
    · obtain ⟨e', -⟩ | ⟨⟨_, e'⟩ | e', -⟩ := load_cases v c t <;> cases e.trans e'
      rfl
    · cases e

/-- The registers that hold addresses do not hold variables. -/
theorem areg_notMem (σ : Homes n b Γ) {r : ℕ} (h : .mem (.reg r) ∈ .mem (σ.load c t).2.2 :: (σ.load c t).2.1) :
    c = .reg r ∨ .areg r ∉ (σ.load c t).2.1 ∧ t ≤ r := by
  induction σ generalizing c t with
  | nil => exact .inl (Loc.mem.inj (List.mem_singleton.1 h)).symm
  | cons v σ ih =>
    have later := mt (le_of_areg_mem σ (c := (v.load c t).2.2) (t := t + 1) (r := t)) (Nat.not_succ_le_self t)
    replace ih := @ih (t + 1) (v.load c t).2.2
    simp only [load, List.mem_cons] at h ih ⊢
    obtain ⟨e, ⟨_, e'⟩ | e', -⟩ | ⟨⟨_, e⟩ | e, e', -, near⟩ := load_cases v c t <;> simp only [e, e'] at * <;>
      cases far : v.far <;> simp only [far, Bool.cond_true, Bool.cond_false] at * <;> grind

theorem le_free (σ : Homes n b Γ) (a : ℕ) : a ≤ σ.free a ∧ σ.free a ≤ a + σ.cells := by
  induction σ generalizing a with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons h _ ih =>
    have := ih (a + h.cells)
    rw [free, cells]; cases h.far <;> simp only [Bool.cond_true, Bool.cond_false] <;> omega

/-- The variables are found at `L`, those in memory from address `a` on and outside a stack of `stack` cells. -/
structure Placed (σ : Homes n b Γ) (L : List Loc) (a t stack : ℕ) (C : Store) : Prop where
  low : ∀ l ∈ L, Low t l
  holds : Γ.Holds L C (σ.read (memFrom a C.mem))
  laid : Γ.Laid L C (a + σ.cells + σ.beyond)
  var : b → ∀ {k} (v : Var Γ k), (v.loc L).Writable k ∧ ∀ s, k = .data s → (v.loc L).base.eval C.aregs = σ.start a v
  range : ∀ x ∈ Γ.cells L C, (x.1 = .mem ∧ a ≤ x.2 ∧ x.2 < a + σ.cells + σ.beyond ∧
    (x.2 < σ.free a ∨ σ.free a + stack ≤ x.2)) ∨ (x.1 = .addr ∧ .areg x.2 ∈ L)
  inj : b → ∀ i, ∀ j < Γ.sizeAt i, ∀ i', ∀ j' < Γ.sizeAt i', site L C i j = site L C i' j' → i = i' ∧ j = j'

theorem exec_operand {e : Arith} {v N : ℕ} (h : Evaluates e 0 t T N false C v) (ht : 0 < t) :
    ∃ D, Exec (operand 0 t e).1 (temps 0 t) T C D ∧ (operand 0 t e).2.eval D.aregs = v ∧
      Low (t + 1) (.mem (operand 0 t e).2) :=
  have ⟨D, x, val, e⟩ := h.operand le_rfl
  ⟨D, x.atPeak, val, e.elim (· ▸ trivial) (· ▸ ⟨ht, t.lt_succ_self⟩)⟩

theorem exec_home (h : Home n b k) (hn : C.aregs 1 = n) (ht : 1 < t) (low : Low t (.mem c))
    (hT : c.eval C.aregs + h.cells ≤ T) (hr : h.reach ≤ T) :
    ∃ D, Exec (h.load c t).1 (temps 0 t) T C D ∧ Low (t + 1) (h.load c t).2.1 ∧
      Low (t + 1) (.mem (h.load c t).2.2) ∧ (h.load c t).2.2.eval D.aregs = c.eval C.aregs + h.cells ∧
      ∀ μ m, (∀ s, k ≠ .data s) → ((h.load c t).2.1.site D 0).get D = k.flat (h.read μ m) 0 := by
  cases h with
  | len e h =>
    obtain ⟨D, x, hD, low'⟩ := exec_operand (e.evaluates_level hn ht hr) (by omega)
    refine ⟨D, x, ?_, low.mono t.le_succ, low.stable.base x.agree, fun _ _ _ => ?_⟩ <;>
      simp only [Home.load, Loc.ofOperand] <;> split <;> simp_all [Low, Loc.site, Spot.get, Cell.get, Kind.flat]
  | counter =>
    obtain ⟨D, x, hD⟩ :=
      (Arith.Evaluates.zero (C := C) (td := 0) (ta := t) (T := T) (N := 0)).exec_toA le_rfl t.lt_succ_self
    replace x := x.enlarge (Set.insert_subset (le_refl t) (temps_mono le_rfl t.le_succ))
    exact ⟨D, x.atPeak, ⟨by omega, t.lt_succ_self⟩, low.mono t.le_succ, low.stable.base x.agree, fun _ _ _ => hD⟩
  | mem e h =>
    have base : Evaluates (.ofAOp c) 0 t T 0 false C (c.eval C.aregs) := .base low.stable (.inl (le_of_add_le_left hT))
    obtain ⟨D, x, hD, low'⟩ := exec_operand (base.add (e.evaluates_level hn ht hr) (.inl (h ▸ hT))) (by omega)
    exact ⟨D, x, low.mono t.le_succ, low', hD.trans (congrArg _ h), fun _ _ ne => (ne _ rfl).elim⟩
  | beyond e =>
    have base : Evaluates (.ofAOp c) 0 t T 0 false C (c.eval C.aregs) := .base low.stable (.inl (le_of_add_le_left hT))
    obtain ⟨D, x, hD, low'⟩ := exec_operand (base.add (e.evaluates_level hn ht hr) (.inl hT)) (by omega)
    exact ⟨D, x, low.mono t.le_succ, low', hD, fun _ _ ne => (ne _ rfl).elim⟩

variable {stack : ℕ}

theorem Placed.congr {σ : Homes n b Γ} {L : List Loc} {D : Store} (h : σ.Placed L a t stack C)
    (hD : Agree (temps 0 t) C D) : σ.Placed L a t stack D := by
  have stable : ∀ l ∈ L, l.Stable (temps 0 t) := fun l hl => (h.low l hl).stable
  have sites : site L D = site L C := funext₂ fun i => (Loc.Stable.getD stable i).site hD
  have mem : D.mem = C.mem := funext (hD.mem · id)
  have base {k} (v : Var Γ k) : (v.loc L).base.eval D.aregs = (v.loc L).base.eval C.aregs :=
    (Loc.Stable.getD stable v.ix).base hD
  refine ⟨h.low, fun i j hj => ?_, h.laid.congr stable hD, fun hb _ v => base v ▸ h.var hb v,
    by simpa only [Ctx.cells, sites] using h.range, sites ▸ h.inj⟩
  rw [sites, mem, hD.get, h.holds i j hj]
  rintro ⟨_ | _ | _, x⟩ hx e <;> have := h.range _ ⟨i, j, hj, e⟩ <;> simp at this hx
  exact Nat.not_le.2 (h.low _ this).2 hx

/-- One more variable, before the others. -/
theorem Placed.cons {σ : Homes n b Γ} {h : Home n b k} {L : List Loc} {t' : ℕ}
    (hσ : σ.Placed L (a + h.cells) t' stack C) (near : h.far = false) (ha : c.eval C.aregs = a)
    (low : Low t' (h.load c t).2.1) (fresh : .areg t ∉ L)
    (val : ∀ μ m, (∀ s, k ≠ .data s) → ((h.load c t).2.1.site C 0).get C = k.flat (h.read μ m) 0) :
    Placed (.cons h σ) ((h.load c t).2.1 :: L) a t' stack C := by
  have := σ.le_free (a + h.cells)
  -- Its cells lie before those of the others, or it is the register `t`.
  have head {j x} (hj : j < k.size) (e : (h.load c t).2.1.site C j = .inl x) :
      (x.1 = .mem ∧ a ≤ x.2 ∧ x.2 < a + h.cells) ∨ (x = (.addr, t) ∧ (h.load c t).2.1 = .areg t) := by
    obtain ⟨e', -, size, -⟩ | ⟨⟨_, e'⟩ | e', -, one, -⟩ := load_cases h c t <;> rw [e'] at e <;> cases e
    · exact .inl ⟨rfl, by omega, by have := size near; omega⟩
    · exact .inr ⟨congrArg (Storage.addr, t + ·) (show j = 0 by omega), e'⟩
  refine ⟨List.forall_mem_cons.2 ⟨low, hσ.low⟩, fun i j hj => ?holds, fun _ v => ?laid, fun hb _ v => ?var, ?range,
    fun hb i j hj i' j' hj' e => ?inj⟩
  case holds =>
    cases i with
    | succ i => rw [read, memFrom_memFrom]; exact hσ.holds i j hj
    | zero =>
      cases h with
      | mem => simp [Ctx.flat, Kind.flat, Shape.flat_read hj, site, Home.load, Loc.site, Spot.get, Cell.get, memFrom,
          ha]
      | beyond => cases near
      | _ =>
        obtain rfl : j = 0 := by simpa [Ctx.sizeAt] using hj
        exact val C.mem 0 nofun
  case laid =>
    cases v with
    | s v => simp only [cells, beyond, near, Bool.cond_false, Nat.zero_add, ← Nat.add_assoc]; exact hσ.laid v
    | z =>
      cases h with
      | len => simp only [Var.loc, Home.load, Loc.ofOperand]; split <;> exact ⟨⟨nofun, nofun⟩, nofun⟩
      | counter => exact ⟨nofun, nofun⟩
      | mem => exact ⟨.inr ⟨_, rfl⟩, fun _ e => by cases e; exact ha ▸ le_add_right (Nat.add_le_add_left le_self_add _)⟩
      | beyond => cases near
  case var =>
    subst hb
    cases v with
    | s v => simpa only [start, near, Bool.cond_false] using! hσ.var rfl v
    | z =>
      cases h with
      | counter => exact ⟨⟨nofun, fun _ _ => .inr ⟨_, rfl⟩⟩, nofun⟩
      | mem => exact ⟨⟨nofun, nofun⟩, fun _ _ => ha⟩
      | beyond => cases near
  case range =>
    simp only [cells, beyond, free, near, Bool.cond_false]
    rintro x ⟨_ | i, j, hj, e⟩
    · exact (head hj e).imp (fun h => ⟨h.1, h.2.1, by omega, by omega⟩) fun ⟨e, e'⟩ => by simp [e, e']
    · exact (hσ.range x ⟨i, j, hj, e⟩).imp (fun h => ⟨h.1, by omega, by omega, h.2.2.2⟩) (.imp_right (.tail _))
  case inj =>
    have apart {i j j'} (hj : j < k.size) (hj' : j' < Γ.sizeAt i) : (h.load c t).2.1.site C j ≠ site L C i j' := by
      intro e
      obtain ⟨x, hx⟩ : ∃ x, (h.load c t).2.1.site C j = .inl x := by subst hb; cases h <;> exact ⟨_, rfl⟩
      have := head hj hx; have := hσ.range x ⟨i, j', hj', e ▸ hx⟩
      grind
    rcases i with _ | i <;> rcases i' with _ | i'
    · subst hb; cases h <;> simpa [site, Home.load, Loc.site] using e
    · exact (apart hj hj' e).elim
    · exact (apart hj' hj e.symm).elim
    · simpa using hσ.inj hb i j hj i' j' hj' e

/-- One more variable, after the others; the stack takes its place. -/
theorem Placed.beyond {σ : Homes n true Γ} {s : Shape} {z : LenExpr} {L : List Loc} {t' : ℕ}
    (hσ : σ.Placed L (a + z.eval n) t' 0 C) (near : σ.Room ⊤) (room : stack ≤ z.eval n)
    (ha : c.eval C.aregs = a + z.eval n + σ.cells) (low : Low t' (.mem c)) :
    Placed (.cons (.beyond (s := s) z) σ) (.mem c :: L) a t' stack C := by
  have rest {x} (hx : x ∈ Γ.cells L C) (mem : x.1 = .mem) : a + z.eval n ≤ x.2 ∧ x.2 < a + z.eval n + σ.cells := by
    simpa [near.near.1, mem] using ((hσ.range x hx).resolve_right (by simp [mem])).2.imp_right And.left
  have head (j) : site (.mem c :: L) C 0 j = .inl (.mem, a + z.eval n + σ.cells + j) := ha ▸ rfl
  refine ⟨List.forall_mem_cons.2 ⟨low, hσ.low⟩, ?holds, fun _ v => ?laid, fun _ _ => ?var, ?range, fun _ => ?inj⟩
  case holds =>
    rintro (_ | i) j hj
    · simp [head, Ctx.flat, Kind.flat, Shape.flat_read hj, Spot.get, Cell.get, memFrom, Nat.add_assoc]
    · rw [read, memFrom_memFrom]; exact hσ.holds i j hj
  case laid =>
    cases v with
    | z => exact ⟨.inr ⟨_, rfl⟩, fun _ e => by cases e; simp [ha]; omega⟩
    | s v => exact hσ.laid.mono (by simp; omega) v
  case var => exact fun | .z => ⟨⟨nofun, nofun⟩, fun _ _ => ha⟩ | .s v => hσ.var rfl v
  case range =>
    rintro x ⟨_ | i, j, hj, e⟩
    · cases (head j).symm.trans e
      exact .inl ⟨rfl, by simp [Ctx.sizeAt] at hj ⊢; omega⟩
    · exact (hσ.range x ⟨i, j, hj, e⟩).imp (fun h => ⟨h.1, by have := rest ⟨i, j, hj, e⟩ h.1; simp; omega⟩)
        (.imp_right (.tail _))
  case inj =>
    have apart {i j j'} (hj' : j' < Γ.sizeAt i) : site (.mem c :: L) C 0 j ≠ site L C i j' := fun e => by
      have := rest ⟨i, j', hj', e.symm.trans (head j)⟩ rfl
      omega
    rintro (_ | i) j hj (_ | i') j' hj' e
    · simpa [head] using e
    · exact (apart hj' e).elim
    · exact (apart hj e.symm).elim
    · simpa using hσ.inj rfl i j hj i' j' hj' e

theorem exec (σ : Homes n b Γ) (room : σ.Room stack) (hn : C.aregs 1 = n) (ht : 1 < t) (low : Low t (.mem c))
    (ha : c.eval C.aregs = a) (hT : a + σ.cells ≤ T) (hr : σ.reach ≤ T) :
    ∃ D, Exec (σ.load c t).1 (temps 0 t) T C D ∧ σ.Placed (σ.load c t).2.1 a (t + Γ.length) stack D ∧
      Low (t + Γ.length) (.mem (σ.load c t).2.2) ∧ (σ.load c t).2.2.eval D.aregs = σ.free a := by
  induction σ generalizing C c a t stack with
  | nil => exact ⟨C, .nil, ⟨fun _ => nofun, nofun, nofun, nofun, fun _ => nofun, nofun⟩, low, ha⟩
  | cons h σ ih =>
    subst ha
    obtain ⟨D, x, lowl, lowc, hc, val⟩ := exec_home h hn ht low (le_of_add_le_left (Nat.add_assoc .. ▸ hT))
      (le_of_max_le_left hr)
    have rest {stack} (room : Room σ (stack : ℕ)) := ih room ((x.agree.aregs 1 (Nat.not_le.2 ht)).trans hn) (by omega)
      lowc hc (Nat.add_assoc .. ▸ hT) (le_of_max_le_right hr)
    have whole {F l} (y : Exec l (temps 0 (t + 1)) T D F) : Exec _ _ T C F :=
      x.append (y.enlarge (temps_mono le_rfl t.le_succ))
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_right_comm]
    cases far : h.far
    · obtain ⟨F, y, hσ, lowc', hc'⟩ := rest (by simpa only [Room, far, Bool.cond_false] using room)
      simp only [load, free, far, Bool.cond_false]
      refine ⟨F, whole y, hσ.cons far (low.stable.base (whole y).agree) (lowl.mono (Nat.le_add_right ..))
        (mt (le_of_areg_mem σ) (Nat.not_succ_le_self t)) fun μ m ne => ?_, lowc', hc'⟩
      rw [lowl.stable.site y.agree, y.agree.get, val μ m ne]
      obtain ⟨-, -, -, _, e⟩ | ⟨⟨_, e⟩ | e, -⟩ := load_cases h c t
      exacts [(ne _ e).elim, e ▸ fun _ _ => nofun, e ▸ by rintro _ h ⟨⟩; exact Nat.not_succ_le_self t h]
    · cases h <;> cases far
      obtain ⟨F, y, hσ, lowc', hc'⟩ := rest (stack := 0) (room.2.mono le_top)
      exact ⟨F, whole y, hσ.beyond room.2 (Nat.cast_le.1 room.1) (hc'.trans (room.2.near.2.1 _)) lowc',
        low.mono (by omega), low.stable.base (whole y).agree⟩

end Homes

namespace Layout

variable {room : ℕ∞} {L : Layout n R W room} {o stack wd : ℕ} {C D : Store} {r : R.Val} {w w' : W.Val}

public theorem Ready.step (h : L.Ready o Q stack wd C r w) (hD : Agree ((L.env o Q).writes C stack W) C D)
    (hw : W.Holds (L.env o Q).W D w') : L.Ready o Q stack wd D r w' :=
  ⟨h.models.step hD hw, fun v => (h.models.baseW hD v).trans (h.base v),
    h.inMem, h.models.writes_eq hD _ ▸ h.params,
    h.models.writes_eq hD _ ▸ h.mem, h.models.window_eq hD ▸ h.window⟩

variable (L o) in
theorem placement_env (C : Store) (wd : ℕ) (hQ : Q.length ≤ 1) :
    Comp.placement (window C Q (L.env o Q).Q) (numQubits Q) wd = Comp.placement id (numQubits Q) wd :=
  Comp.placement_congr (fun j hj => by rcases Q with _ | ⟨s, _ | _⟩ <;> simp_all [env, window, Loc.base]) _

variable (L o C) in
theorem boundQ_env (hQ : Q.length ≤ 1) {s : Shape} (v : Var Q s) :
    (v.loc (L.env o Q).Q).base.eval C.aregs + s.size ≤ numQubits Q := by
  rcases Q with _ | ⟨s, _ | _⟩ <;> rcases v with _ | ⟨_ | _⟩ <;> simp_all [env, Var.loc, Loc.base]

variable (L o stack) in
public theorem exec (hn : C.aregs 1 = n) (hQ : Q.length ≤ 1) (hw : numQubits Q ≤ wd)
    (fits : stack ≤ room := by exact le_top) :
    ∃ D, Exec (L.block o) (temps 0 5) (L.reach o) C D ∧
      L.Ready o Q stack wd D (L.readR (memFrom o C.mem)) (L.readW (memFrom o C.mem)) := by
  have top : o + L.r.cells + L.w.cells ≤ L.reach o := le_max_left ..
  obtain ⟨D, x, hr, low, ha⟩ := L.r.exec (c := .lit o) (a := o) (t := 5) (stack := 0)
    (L.r.room_of_readOnly.mono le_top) hn (by decide) trivial rfl (le_of_add_le_left top)
    (le_max_of_le_right (le_max_left ..))
  obtain ⟨none, free, -⟩ := L.r.room_of_readOnly.near
  obtain ⟨F, y, hw', low', hb⟩ := L.w.exec (L.roomy.mono fits) ((x.agree.aregs 1 (by simp)).trans hn) (by omega) low
    (ha.trans (free o)) top (le_max_of_le_right (le_max_right ..))
  have bottom := L.w.le_free (o + L.r.cells)
  have xy : Exec (L.block o) (temps 0 5) _ C F := x.append (y.enlarge (temps_mono le_rfl (Nat.le_add_right ..)))
  have mem : F.mem = C.mem := funext (xy.agree.mem · id)
  replace hr := hr.congr y.agree
  -- What is written: the counters, the registers above the layout's, register 0, and the workspace.
  have counter {a} (h : Loc.areg a ∈ (L.env o Q).W) : 5 + R.length ≤ a ∧ a < 5 + R.length + W.length :=
    ⟨L.w.le_of_areg_mem h, (hw'.low _ h).2⟩
  have regs (a) (h : (Storage.addr, a) ∈ (L.env o Q).writes F stack W) :
      .areg a ∈ (L.env o Q).W ∨ 5 + R.length + W.length ≤ a ∨ a = 0 :=
    h.imp_left fun h => ((hw'.range _ h).resolve_left (by simp)).2
  have cells (a) (h : (Storage.mem, a) ∈ (L.env o Q).writes F stack W) : a ∈ L.workspace o stack :=
    h.elim (fun h => ((hw'.range _ h).resolve_right (by simp)).2.imp_right (·.1.trans_le (Nat.le_add_right ..)))
      fun h => ⟨bottom.1.trans (hb ▸ h.1 :), (hb ▸ h.2 :).trans_le (Nat.add_le_add_right (le_add_right bottom.2) _)⟩
  have early {a} (h : 0 < a ∧ a < 5 + R.length) : (Storage.addr, a) ∉ (L.env o Q).writes F stack W := fun h' =>
    (regs a h').elim (fun e => by have := counter e; omega) (by omega)
  have stable : ∀ l ∈ .mem (L.env o Q).top :: (L.env o Q).W, l.Stable ((L.env o Q).writes F stack W) := by
    rintro _ hl a rfl
    have : 0 < a ∧ a < 5 + R.length + W.length :=
      (List.mem_cons.1 hl).elim (fun e => (e ▸ low' : Homes.Low _ (.mem (.reg a)))) (hw'.low _)
    obtain e | ⟨other, -⟩ := L.w.areg_notMem hl
    exacts [early (e ▸ low :), fun h => (regs a h).elim other (by omega)]
  have window := L.placement_env o F wd hQ
  refine ⟨F, xy, {
    models := {
      keptR := ⟨mem ▸ hr.holds, hr.laid.mono (none ▸ le_add_right le_self_add),
        by rintro _ hl a rfl; exact early (hr.low _ hl), Set.disjoint_left.2 ?outR⟩
      keptW := ⟨by rw [readW, memFrom_memFrom, ← mem]; exact hw'.holds, hw'.laid, fun l hl => stable l (.tail _ hl),
        Set.disjoint_left.2 ?outW⟩
      writable v := (hw'.var rfl v).1
      injW := hw'.inj rfl
      stableTop := stable _ (.head _)
      boundTop := hb.trans_le (le_add_right bottom.2)
      na_pos := by simp [env]
      stableQ := by simp [env, Loc.Stable]
      boundQ := L.boundQ_env o F hQ
      lengthQ := List.length_map _
      placed := window ▸ Comp.isPlacement_placement (fun _ _ _ _ => id) fun _ h => h.trans_le hw }
    base v := (hw'.var rfl v).2 _ rfl
    inMem := L.w.exists_mem _ _
    params a ha h₀ := early (by omega)
    mem := cells
    window }⟩
  case outR =>
    rintro ⟨_, a⟩ hx hx'
    obtain ⟨⟨⟩, -, lt, -⟩ | ⟨⟨⟩, h⟩ := hr.range _ hx
    exacts [Nat.not_le.2 (lt.trans_eq (congrArg _ none)) (cells a hx').1, early (hr.low _ h) hx']
  case outW =>
    rintro ⟨_, a⟩ hx hx'
    obtain ⟨⟨⟩, -, -, apart⟩ | ⟨⟨⟩, h⟩ := hw'.range _ hx
    exacts [apart.elim (Nat.not_lt.2 (hb ▸ hx'.1 :)) (Nat.not_le.2 (hb ▸ hx'.2 :)),
      hx'.elim (Nat.not_le.2 (counter h).2) (by have := counter h; omega)]

end Layout

end Crypto.Lang
