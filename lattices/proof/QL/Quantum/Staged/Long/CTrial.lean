/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.Long.CStg
import Mathlib.Data.Set.Finite.List
import QL.Quantum.Uniform.Rules
public import QL.Quantum.Staged.LongRules.Basic
import QL.Quantum.Stages.Rules.Mat
import QL.Quantum.Stages.Rules.Forms

/-! # Long circuits that discard qubits and measure, stage by stage -/

public section

namespace QL

open Crypto QL.BinaryTree Staged

variable {Q Q' : QCtx} {N N' W W' e g n p : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞} {X Y Z T : Q.all.ι → Type} [∀ j, Enc (X j)]
  [∀ j, Enc (Y j)] [∀ j, Enc (Z j)]

theorem QCtx.Occ.finite {P : ∀ j, X j → Prop} (h : Q.Occ X P) (i) : {a | P i a}.Finite := by
  obtain ⟨⟨m, -, le⟩, inj⟩ := h
  have read a (ha : P i a) : parse (pad (2 * m i) (enc a)) = enc a :=
    parse_pad (by have := le i a ha; unfold leafCount at this; omega)
  exact .of_finite_image (f := fun a => pad (2 * m i) (enc a))
    ((List.finite_length_eq Bool (2 * m i)).subset (by rintro _ ⟨a, -, rfl⟩; simp [pad]))
    fun a ha a' ha' e => inj i _ _ ha ha' ((read a ha).symm.trans ((congrArg parse e).trans (read a' ha')))

theorem Small.finite [∀ j, Enc.Injective (X j)] {P : ∀ j, X j → Prop} (h : Small Q.all X P) (i) : {a | P i a}.Finite :=
  (QCtx.Occ.of_small h).finite i

theorem Small.reg {P : ∀ j, X j → Prop} (h : Small Q.all X P) : Q.Reg fun j => {x // P j x} :=
  have ⟨_, hm, le⟩ := h; .of_le hm fun j y _ => le j y.1 y.2

theorem Lay.InjOn.pile {A : Type} {B : A → Type} {γ : Lay A} {g : ℕ} {β : ∀ x, Lay (B x)} {P} {P' : ∀ x, B x → Prop}
    (h : γ.InjOn P) (hw : γ.w = 0) (h' : ∀ x, P x → (β x).w = 0 ∧ (β x).g = g ∧ (β x).InjOn (P' x)) :
    (γ.pile g β).InjOn fun x => P x.1 ∧ P' _ x.2 :=
  (Lay.Inj.pile (β := fun x : {x // P x} => (β x).comap (Subtype.val (p := P' x))) h hw fun x => h' x x.2).comap
    (f := fun x : {x : Σ x, B x // P x.1 ∧ P' _ x.2} => ⟨⟨x.1.1, x.2.1⟩, x.1.2, x.2.2⟩) fun _ _ e =>
      Subtype.ext (congrArg (fun x : Σ x : {x // P x}, {b // P' x b} => (⟨x.1, x.2⟩ : Σ x, B x)) e)

namespace Lay

variable {A B C D E : Type} [Enc C] [Enc D] [Enc E] {γ : Lay A} {c : A → C} {t : A}

/-- Marking a layout without work cells gives one work cell. -/
private theorem mark_w (flat : γ.w = 0) : (mark c γ).w = 1 := by
  dsimp only [mark, comap, prod, cell]
  rw [flat]

/-- Marking does not change the height of the trash. -/
private theorem mark_g : (mark c γ).g = γ.g := Nat.zero_add _

/-- In front of a layout without work cells, the work cells are those of `κ`. -/
private theorem front_w {κ : Lay B} {o : A → B} (flat : γ.w = 0) : (front κ o γ).w = κ.w := by
  dsimp only [front, comap, prod]
  rw [flat, Nat.add_zero]

/-- A front without trash does not change the height of the trash. -/
private theorem front_g {κ : Lay B} {o : A → B} (clean : κ.g = 0) : (front κ o γ).g = γ.g := by
  dsimp only [front, comap, prod]
  rw [clean, Nat.zero_add]

/-- The cell in use lies above the trash `γ`. -/
private theorem same_mark (flat : γ.w = 0) {a : D} (same : enc a = enc (c t)) :
    (mark c γ).Same t (γ.prod (mark (fun x => x) (unit.comap fun _ => ()))) (t, a) := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [mark, comap, prod, cell, unit] at *
  · omega
  · rcases k with _ | k <;> simp [flat, same]
  · simp [show k < γ.g by omega]

/-- The cell that holds `f t` lies above `γ` with `c t` on top of it, whichever register the values are read from. -/
private theorem same_remark (flat : γ.w = 0) {f : A → E} {f' : D → E} {a : D} (same : enc a = enc (c t))
    (same' : f' a = f t) :
    (mark f (γ.shed c)).Same t (γ.prod (mark f' ((unit.comap fun _ => ()).shed fun x => x))) (t, a) := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [mark, shed, comap, prod, cell, junk, unit] at *
  · omega
  · rcases k with _ | k <;> simp [flat, same']
  · simp [same]

/-- Marking `γ` with `c t` lays out the same cells as `γ` beside one cell whose content is encoded like `c t`. -/
private theorem same_cell (flat : γ.w = 0) {a : D} (same : enc a = enc (c t)) :
    (mark c γ).Same t (γ.prod cell) (t, a) := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [mark, comap, prod, cell] at *
  · omega
  · rcases k with _ | k <;> simp [flat, same]
  · simp [show k < γ.g by omega]

/-- Two cells that hold `c t` in front of `γ` are the same cells as `γ` beside two copies of `a`. -/
private theorem same_double (flat : γ.w = 0) {a : D} (same : enc a = enc (c t)) :
    (front (cell.prod cell) (fun t => (c t, c t)) γ).Same t (γ.prod ((cell.prod cell).comap fun a => (a, a)))
      (t, a) := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [front, comap, prod, cell] at *
  · omega
  · rcases k with _ | _ | k <;> simp [flat, same]
  · simp [show k < γ.g by omega]

-- `above` writes the encoding of `t : A` in the first cell. Here that cell holds `c t`, so the two statements below
-- pass the encoding `fun t => enc (c t)` of `A` by hand.

/-- Marking `γ` with `c` agrees with `above` when the block above the first cell is empty. -/
private theorem agreeOn_above (flat : γ.w = 0) (O : A → Prop) :
    (mark c γ).AgreeOn O (@above _ ⟨fun t => enc (c t)⟩ _ γ 0 0 fun _ => unit) (⟨·, ()⟩) := by
  refine ⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩ <;> dsimp only [above, mark, comap, prod, cell, sigma, unit] at *
  · omega
  · rcases k with _ | k <;> simp [flat]
  · simp [show k < γ.g by omega]

/-- Both before (first conjunct) and after (second conjunct) the content `c x.1` of the first cell is moved to the
trash, the cells are those of the trash `γ.pile g δ` beside a register that holds `a` and the output `o _ x.2`. -/
private theorem same_passed {G : A → Type} {δ : ∀ t, Lay (G t)} {κ : Lay B} {o : ∀ t, G t → B} {P : B → Prop}
    {n g : ℕ} {x : Σ t, G t} (flat : γ.w = 0) (flat' : (δ x.1).w = 0) (wide : κ.w = n) (clean : κ.g = 0)
    {a : D} (same : enc a = enc (c x.1)) (occ : P (o _ x.2)) :
    (@above _ ⟨fun t => enc (c t)⟩ _ γ n g fun t => front κ (o t) (δ t)).Same x
      ((γ.pile g δ).prod (cell.prod (κ.comap Subtype.val))) (x, a, ⟨_, occ⟩) ∧
    (front κ (fun x : Σ t, G t => o _ x.2) ((γ.pile g δ).shed fun x => c x.1)).Same x
      ((γ.pile g δ).prod ((κ.comap Subtype.val).prod junk |>.comap Prod.swap)) (x, a, ⟨_, occ⟩) := by
  refine ⟨⟨?_, fun _ k i => ?_, fun _ k hk => ?_⟩, ?_, fun _ k i => ?_, fun _ k hk => ?_⟩
  all_goals
    dsimp only [above, front, shed, pile, comap, prod, cell, junk, sigma, Prod.swap]
    simp [flat, flat', wide, clean, same, add_assoc]
  · rcases k with _ | k <;> simp [add_comm 1]
    grind
  · exact fun beyond => absurd (show k < γ.g + g from hk) beyond.not_gt

end Lay

namespace LStgX

variable {rev : Prop} {γ : ∀ j, Lay (T j)} {O : ∀ j, T j → Prop} {R : ∀ j, X j → Prop} {c : ∀ j, T j → X j}
  [∀ j, Enc.Injective (X j)]

/-- A move of the cells in use, above the trash. -/
theorem over [Extra] {A : Q.all.ι → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] {α β : ∀ j, Lay (A j)}
    {α' β' : ∀ j, Lay (T j)} (h : LOp Q N S e α β fun _ => 1)
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn (O j))
    (hα : ∀ j, (α' j).w ≤ e (Q.π j) ∧ (α' j).g = (γ j).g + (α j).g ∧ (α' j).InjOn (O j))
    (hβ : ∀ j, (β' j).w ≤ e (Q.π j) ∧ (β' j).g = (γ j).g + (β j).g ∧ (β' j).InjOn (O j))
    (same : ∀ j t, O j t → ∃ a, (α' j).Same t ((γ j).prod (α j)) (t, a) ∧ (β' j).Same t ((γ j).prod (β j)) (t, a)) :
    LStg Q rev N S e α' O β' O fun _ => .map id := by
  classical
  refine asMap (under (move (P := ⊤) h) (fun j => (hγ j).2.2)
    fun j => (hγ j).imp_right And.left) hα hβ (fun j t o => ⟨o, ?_⟩) fun _ _ b hb => ⟨b, hb, fun _ => .rfl⟩
  obtain ⟨a, s, s'⟩ := same j t o
  refine ⟨(t, a), (t, a), ⟨o, trivial⟩, s, s', by simp [Ket.ctl, funMatrix_apply], fun b hb => ?_⟩
  simpa [Ket.ctl, funMatrix_apply, Prod.ext_iff] using hb

/-- The same cells, described in another way. -/
theorem relaid [Extra] [Sockets] {A T : Q.all.ι → Type} {Z H} {α : ∀ j, Lay (A j)} {P} {β β' : ∀ j, Lay (T j)}
    {O O' : ∀ j, T j → Prop} {C} (h : LStgX Q False Z H N S e α P β O C)
    (agree : ∀ j, (β j).AgreeOn (O j) (β' j) _root_.id) (hβ' : ∀ j, (β' j).w ≤ e (Q.π j) ∧ (β' j).InjOn (O' j))
    (keeps : ∀ j t, O j t → O' j t) :
    LStgX Q False Z H N S e α P β' O' C :=
  h.after (recast h.fine h.win agree (fun j => ⟨h.tgt_le j, h.tgt_inj j⟩) hβ' keeps False.elim)

/-- `f (c t)` is computed from `c t`, which is put on the trash. -/
theorem remark [Extra] {f : ∀ j, X j → Y j} (hQ : Q.Fine) (hX : Small Q.all X R) (ok : ∀ j t, O j t → R j (c j t))
    (hf : Poly (Q.all.ext X R) fun p => f p.1 p.2.1) (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn (O j))
    (he : Poly Q.par e) (two : ∀ i, 2 ≤ e i) : LStg Q rev N S e (fun j => .mark (c j) (γ j)) O
      (fun j => .mark (fun t => f j (c j t)) ((γ j).shed (c j))) O fun _ => .map id := by
  classical
  let C j := {x // R j x}
  have : ∀ j, Fintype (C j) := fun j => (hX.finite j).fintype
  refine over (LOpX.remark (C := C) (c := fun _ x => x) (δ := fun _ => .unit) (d := fun _ _ => ())
    (f := fun j x => f j x.1) hQ hX.reg
    (hf.feed Ctx.Le.refl.ext (Poly.var (α := C)).val fun p => p.2.1.2) (fun _ => rfl) he fun _ => two _)
    hγ (fun j => ⟨?_, ?_, (hγ j).2.2.mark _⟩)
    (fun j => ⟨?_, ?_, ((hγ j).2.2.shed _).mark _⟩) fun j t o =>
      ⟨⟨c j t, ok j t o⟩, Lay.same_mark (hγ j).1 rfl, Lay.same_remark (hγ j).1 rfl rfl⟩
  · exact (Lay.mark_w (hγ j).1).trans_le (one_le_two.trans (two _))
  · exact Lay.mark_g
  · exact (Lay.mark_w (γ := (γ j).shed (c j)) (hγ j).1).trans_le (one_le_two.trans (two _))
  · exact Lay.mark_g

/-- The content of the cell in use is copied to the next cell. -/
theorem double [Extra] (hQ : Q.Fine) (hX : Small Q.all X R) (ok : ∀ j t, O j t → R j (c j t))
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn (O j)) (he : Poly Q.par e) (two : ∀ i, 2 ≤ e i) :
    LStg Q rev N S e (fun j => .mark (c j) (γ j)) O
      (fun j => .front (Lay.cell.prod .cell) (fun t => (c j t, c j t)) (γ j)) O fun _ => .map id := by
  classical
  let C j := {x // R j x}
  have : ∀ j, Fintype (C j) := fun j => (hX.finite j).fintype
  have copied := ((LOpX.small hQ (QOp.funMatrix hQ.ok hX.reg (hX.reg.prod hX.reg) (f := fun _ a => (a, a))
    (fun _ => Prod.snd) (Poly.var.mk .var) Poly.var.snd fun _ _ => rfl)).widen (.const 2) fun _ => one_le_two).relay
      (.split hQ hX.reg hX.reg)
  have twice := copied.onto (γ' := fun j => (Lay.cell.prod .cell).comap fun a : C j => (a, a))
    (fun _ _ _ e => congrArg Prod.fst e) (fun _ => .comap ..) fun _ => le_rfl
  refine over (twice.fit (p := 0) (fun _ => le_rfl) (fun _ => zero_le) he fun _ => two _)
    hγ (fun j => ⟨?_, ?_, (hγ j).2.2.mark _⟩)
    (fun j => ⟨?_, ?_, (hγ j).2.2.front _ _⟩) fun j t o =>
      ⟨⟨c j t, ok j t o⟩, Lay.same_cell (hγ j).1 rfl, Lay.same_double (hγ j).1 rfl⟩
  · exact (Lay.mark_w (hγ j).1).trans_le (one_le_two.trans (two _))
  · exact Lay.mark_g
  · exact (Lay.front_w (hγ j).1).trans_le (two _)
  · exact Lay.front_g rfl

/-- A further circuit on fresh qubits, which depends on the content `c t` of the cell in use; this is put on the
trash. The output of the further circuit lies on `n` cells, as `κ` says. -/
theorem extend [Extra] [Sockets] {Y : Q.all.ι → Type} {Z : Q.par.ι → Reach} {H g' : Q.par.ι → ℕ} {G : ∀ j, X j → Type}
    {δ : ∀ j x, Lay (G j x)} {κ : ∀ j, Lay (Y j)}
    {o : ∀ j x, G j x → Y j} {O' : ∀ j x, G j x → Prop} {C : ∀ j x, Staged Unit (G j x)} {R' : ∀ j, Y j → Prop}
    (hQ : Q.Fine) (hX : Small Q.all X R) (hn : Poly Q.par n) (finite : ∀ j, {y | R' j y}.Finite)
    (hκ : ∀ j, (κ j).w = n (Q.π j) ∧ (κ j).g = 0 ∧ (κ j).InjOn (R' j)) (ne : ∀ j, ∃ t, O j t)
    (ok : ∀ j t, O j t → R j (c j t)) (ok' : ∀ j x z, R j x → O' j x z → R' j (o j x z))
    (h : LStgX (Q.ext X R) False Z H N S e (fun _ => .unit) ⊤
      (fun p => .front (κ p.1) (o p.1 p.2.1) (δ p.1 p.2.1)) (fun p => O' p.1 p.2.1) fun p => C p.1 p.2.1)
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn (O j))
    (hδ : ∀ j x, R j x → (δ j x).w = 0 ∧ (δ j x).g = g' (Q.π j) ∧ (δ j x).InjOn (O' j x)) :
    LStgX Q False Z H (fun i => N i + n i) S (fun i => e i + n i + 1) (fun j => .mark (c j) (γ j)) O
      (fun j => .front (κ j) (fun x : Σ t, G j (c j t) => o j _ x.2)
        (((γ j).pile (g' (Q.π j)) fun t => δ j (c j t)).shed fun x => c j x.1))
      (fun j x => O j x.1 ∧ O' j _ x.2) fun j => .map (⟨·, ()⟩) ⨾ .ctl fun t => C j (c j t) := by
  classical
  have wide := (h.widen (h.win.nat_add hn) fun _ => Nat.le_add_right ..).mono (fun _ => le_rfl)
    (fun i => Nat.le_add_right _ (n i)) fun _ => le_rfl
  have main :=
    ctlOn (α := fun _ _ => .unit) (β := fun j x => .front (κ j) (o j x) (δ j x)) (P := fun _ _ _ => True)
      (w := fun _ => 0) (w' := fun j => n (Q.π j)) (g₁ := fun _ => 0) (g₂ := fun j => g' (Q.π j)) hQ hX ne ok
      (fun j => ⟨(hγ j).1, (hγ j).2.1, (hγ j).2.2.mark _⟩) wide
      (fun _ _ _ => ⟨le_rfl, rfl⟩) (fun j x r => by
        dsimp only [Lay.front, Lay.comap, Lay.prod]; simp [hδ j x r, hκ])
      fun j => ⟨Nat.zero_le _, Nat.le_add_left ..⟩
  have piled j : ((γ j).pile (g' (Q.π j)) fun t => δ j (c j t)).InjOn fun x => O j x.1 ∧ O' j _ x.2 :=
    (hγ j).2.2.pile (hγ j).1 fun t o => hδ j _ (ok j t o)
  have : ∀ j, Fintype {x // R j x} := fun j => (hX.finite j).fintype
  have : ∀ j, Fintype {y // R' j y} := fun j => (finite j).fintype
  have : ∀ j, ((κ j).comap (Subtype.val (p := R' j))).Faithful := fun j => ⟨(hκ j).2.2⟩
  have window := main.win
  have pass := letI := Sockets.none
    ((LOpX.pass (C := fun j => {x // R j x}) (β := fun j => (κ j).comap (Subtype.val (p := R' j))) hQ hn
    fun j => (hκ j).1).mono (fun _ => le_rfl) (fun i => Nat.le_add_left _ (N i)) fun i => zero_le (a := S i)).widen
      window fun _ => Nat.succ_le_succ (Nat.le_add_left ..)
  have enter : LStg Q False (fun i => N i + n i) S (fun i => e i + n i + 1) (fun j => .mark (c j) (γ j)) O
      (fun j => @Lay.above _ ⟨fun t => enc (c j t)⟩ _ (γ j) 0 0 fun _ => .unit) (fun j x => O j x.1 ∧ True)
      fun j => .map (⟨·, ()⟩) := by
    refine recast hQ main.win (fun j => ?_) (fun j => ⟨?_, (hγ j).2.2.mark _⟩)
      (fun j => ⟨main.src_le j, main.src_inj j⟩) (fun _ _ o => ⟨o, trivial⟩) nofun
    · exact Lay.agreeOn_above (hγ j).1 _
    · exact (Lay.mark_w (hγ j).1).trans_le (Nat.le_add_left ..)
  refine (seq enter.slack (main.after (over (g := fun i => g i + g' i) pass
    (fun j => ⟨rfl, congrArg (· + _) (hγ j).2.1, piled j⟩) (fun j => ?_) (fun j => ?_)
    fun j x occ => ?_).opened)).mono (fun _ => (Nat.zero_add _).le) (fun _ => le_rfl) fun _ => le_rfl
  · refine ⟨main.tgt_le j, ?_, main.tgt_inj j⟩
    dsimp only [Lay.above, Lay.comap, Lay.prod, Lay.sigma, Lay.pile, Lay.cell]
    rw [(hκ j).2.1, Nat.add_zero]
  · refine ⟨?_, ?_, ((piled j).shed _).front _ _⟩
    · rw [Lay.front_w rfl, (hκ j).1]
      omega
    · dsimp only [Lay.front, Lay.shed, Lay.comap, Lay.prod, Lay.pile, Lay.junk]
      rw [(hκ j).2.1, Nat.zero_add, Nat.zero_add]
  have flat := (hγ j).1
  obtain ⟨flat', -, -⟩ := hδ j _ (ok j _ occ.1)
  obtain ⟨wide, clean, -⟩ := hκ j
  have same : enc (⟨_, ok j _ occ.1⟩ : {x // R j x}) = enc (c j x.1) := rfl
  exact ⟨(⟨_, ok j _ occ.1⟩, ⟨_, ok' j _ _ (ok j _ occ.1) occ.2⟩), Lay.same_passed (c := c j)
    (δ := fun t => δ j (c j t)) (o := fun t => o j (c j t)) flat flat' wide clean same _⟩

end LStgX

namespace QCtx.Kept

omit [∀ j, Enc (X j)] [∀ j, Enc (Y j)] [∀ j, Enc (Z j)]

variable {K : Type}

theorem via {Y : Q'.all.ι → Type} {R : ∀ j, Trial (Y j)} {f : ∀ j, (R j).T → K → Bool} (h : Q'.Kept R f) {φ₀ φ}
    (hφ : Q.Hom Q' φ₀ φ) : Q.Kept (fun j => R (φ j)) fun j => f (φ j) :=
  h.pull φ₀ fun j t o => ⟨φ j, t, hφ.comm j, o, rfl, rfl⟩

/-- The second of two circuits, whose input contains the output of the first. -/
theorem later [∀ j, Enc (Y j)] {P : ∀ j, Y j → Prop} {R : ∀ j, Trial (Y j)} {L : ∀ j, Y j → Trial (Z j)}
    {f : ∀ j y, (L j y).T → K → Bool} (h : (Q.ext Y P).Kept (fun p => L p.1 p.2.1) fun p => f p.1 p.2.1)
    (ok : ∀ j y, (R j).Occurs y → P j y) :
    BitsOf Q.π (fun j (x : Σ t, (L j ((R j).out t)).T) => (R j).amp x.1 ≠ 0 ∧ (L j _).amp x.2 ≠ 0)
      (fun j x => f j _ x.2) fun j x => (L j _).kept x.2 :=
  h.pull id fun j x o => ⟨⟨j, _, ok j _ ⟨x.1, o.1, rfl⟩⟩, x.2, rfl, o.2, rfl, rfl⟩

/-- A case distinction on the parameters. -/
theorem cases {C : Q.par.ι → Prop} {R : ∀ j, Trial (Y j)} {f : ∀ j, (R j).T → K → Bool}
    (h : (Q.extPar (fun _ => Unit) fun i _ => C i).Kept (fun p => R p.1) fun p => f p.1)
    (h' : (Q.extPar (fun _ => Unit) fun i _ => ¬C i).Kept (fun p => R p.1) fun p => f p.1) : Q.Kept R f :=
  BitsOf.cases C (h.pullOn (fun i c => ⟨i, (), c⟩) fun j t o => ⟨o.1, ⟨j, (), o.1⟩, t, rfl, o.2, rfl, rfl⟩)
    (h'.pullOn (fun i c => ⟨i, (), c⟩) fun j t o => ⟨o.1, ⟨j, (), o.1⟩, t, rfl, o.2, rfl, rfl⟩)

end QCtx.Kept

namespace CTrial

variable [Extra] [so : Sockets] {R R' : ∀ j, Trial (Y j)}

theorem intro {γ : ∀ j, Lay (R j).T} {O : ∀ j, (R j).T → Prop} (small : Small Q.all Y fun j => (R j).Occurs)
    (occ : ∀ j t, O j t ↔ (R j).amp t ≠ 0) (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).InjOn (O j))
    (out : BitsOf Q.π O (fun j t => (enc ((R j).out t)).bitAt) fun j => (R j).kept)
    (tidy : Lay.Tidy Q.π γ O fun j => (R j).kept)
    (h : CStg Q False N W (fun _ => .unit) ⊤ (fun j => .mark (R j).out (γ j)) O fun j => (R j).circuit) :
    CTrial Q N W R := by
  obtain rfl : O = _ := funext₂ fun j t => propext (occ j t)
  exact ⟨small, out, γ, hγ, tidy, h⟩

theorem small (h : CTrial Q N W R) : Small Q.all Y fun j => (R j).Occurs := h.1

/-- The output is kept. -/
theorem out (h : CTrial Q N W R) : Q.Kept R fun j t => (enc ((R j).out t)).bitAt := h.2.1

theorem fine (h : CTrial Q N W R) : Q.Fine := have ⟨_, _, _, _, _, h⟩ := h; h.fine

theorem space (h : CTrial Q N W R) : Poly Q.par W := have ⟨_, _, _, _, _, h⟩ := h; h.1

/-- More may be kept. -/
theorem widen (h : CTrial Q N W R) {v : ∀ j, (R j).T → List Bool × ℕ → Bool}
    (hv : BitsOf Q.π (fun j => ((R j).amp · ≠ 0)) (fun j => (R j).kept) v) :
    CTrial Q N W fun j => (R j).leaving (v j) :=
  have ⟨hs, out, γ, hγ, tidy, h⟩ := h; ⟨hs, out.trans hv, γ, hγ, tidy.trans hv, h⟩

theorem keeping (h : CTrial Q N W R) : CTrial Q N W fun j => (R j).keeping := h.widen (.right .refl)

theorem congr (h : CTrial Q N W R) (eq : ∀ j, R j = R' j) : CTrial Q N W R' := funext eq ▸ h

/-- Polynomial factors are not counted. -/
theorem absorb (h : CTrial Q N W R) (hp : PBd Q.par p) (hN : ∀ i, N i ≤ p i * (N' i + 1)) : CTrial Q N' W R :=
  have ⟨hs, out, γ, hγ, tidy, h⟩ := h; ⟨hs, out, γ, hγ, tidy, h.absorb hp hN⟩

theorem absorbSpace (h : CTrial Q N W R) (hW' : Poly Q.par W') (hp : PBd Q.par p) (hW : ∀ i, W i ≤ p i * (W' i + 1)) :
    CTrial Q N W' R :=
  have ⟨hs, out, γ, hγ, tidy, h⟩ := h; ⟨hs, out, γ, hγ, tidy, h.absorbSpace hW' hp hW⟩

theorem mono (h : CTrial Q N W R) (hN : ∀ i, N i ≤ N' i) (hW' : Poly Q.par W') (hW : ∀ i, W i ≤ W' i) :
    CTrial Q N' W' R :=
  have ⟨hs, out, γ, hγ, tidy, h⟩ := h; ⟨hs, out, γ, hγ, tidy, h.mono hN hW' hW⟩

theorem via {N W : Q'.par.ι → ℕ} {Y : Q'.all.ι → Type} [∀ j, Enc (Y j)] {R : ∀ j, Trial (Y j)} (h : CTrial Q' N W R)
    (hQ : Q.Fine) {φ₀ φ} (hφ : Q.Hom Q' φ₀ φ) : CTrial Q (fun i => N (φ₀ i)) (fun i => W (φ₀ i)) fun j => R (φ j) :=
  have ⟨hs, out, γ, hγ, tidy, h⟩ := h
  ⟨hs.le hφ.all, out.via hφ, fun j => γ (φ j), fun _ => hγ _, tidy.via hφ, h.via hQ hφ⟩

theorem weaken (h : CTrial Q N W R) {P : ∀ j, X j → Prop} (hX : Small Q.all X P) :
    CTrial (Q.ext X P) N W fun p => R p.1 := h.via (h.fine.ext hX) (.weaken Q X P)

theorem weakenPar (h : CTrial Q N W R) {α : Q.par.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} :
    CTrial (Q.extPar α P) (fun p => N p.1) (fun p => W p.1) fun p => R p.1 :=
  h.via (h.fine.extPar α P) (.weakenPar Q α P)

/-- A circuit on fresh qubits leaves `c t` in the first cell and the rest on the trash, all of them bits of `v`; the
output is computed from `c t`. -/
theorem born [∀ j, Enc.Injective (X j)] {C : ∀ j, Staged Unit (T j)} {O : ∀ j, T j → Prop} {γ : ∀ j, Lay (T j)}
    {c : ∀ j, T j → X j} (h : CStg Q False N W (fun _ => .unit) ⊤ (fun j => .mark (c j) (γ j)) O C)
    (hγ : ∀ j, (γ j).w = 0) (inj : ∀ j, (γ j).InjOn ((C j).mat · () ≠ 0))
    (hX : Small Q.all X fun j x => ∃ t, (C j).mat t () ≠ 0 ∧ c j t = x) {out : ∀ j, X j → Y j}
    (ho : Poly (Q.all.ext X fun j x => ∃ t, (C j).mat t () ≠ 0 ∧ c j t = x) fun p => out p.1 p.2.1)
    {v : ∀ j, T j → List Bool × ℕ → Bool}
    (hc : BitsOf Q.π (fun j => ((C j).mat · () ≠ 0)) (fun j t => (enc (c j t)).bitAt) v)
    (tidy : Lay.Tidy Q.π γ (fun j => ((C j).mat · () ≠ 0)) v) :
    CTrial Q N W fun j => ((Trial.born (C j) fun t => out j (c j t)).leaving (v j)).keeping := by
  obtain ⟨g, hg⟩ := h.exists_g
  refine ⟨(hX.image ho).mono fun j y ⟨t, o, e⟩ => ⟨_, ⟨t, o, rfl⟩, e.symm⟩, .left .refl, fun j => (γ j).shed (c j),
    fun j => ⟨(Nat.add_zero _).trans (hγ j), (inj j).shed _⟩,
    .right (tidy.shed hc fun j _ _ => ⟨hγ j, (Nat.zero_add _).symm.trans (hg j)⟩), h.imp fun two h => ?_⟩
  exact (LStgX.settled h (fun j t o => LStgX.reached h j trivial o) fun _ _ _ _ => id).after (LStgX.remark h.fine hX
    (fun _ t o => ⟨t, o, rfl⟩) ho (fun j => ⟨hγ j, (Nat.zero_add _).symm.trans (hg j), inj j⟩) h.win two).opened

theorem pure (hQ : Q.Fine) (hW : Poly Q.par W) {a : ∀ j, Y j} (ha : Poly Q.all a) :
    CTrial Q N W fun j => (Trial.pure (a j)).keeping := by
  classical
  have : ∀ j, Enc.Injective {y // y = a j} := fun _ => ⟨fun y y' _ => Subtype.ext (y.2.trans y'.2.symm)⟩
  have write :=
    LOpX.small hQ
      (QState.ket hQ.ok (A := fun j => {y // y = a j}) (.of_le ha.leafCount fun _ y _ => (congrArg leafCount y.2).le)
    (a := fun j => ⟨a j, rfl⟩) ha)
  have one j : (Lay.unit).InjOn ((Trial.pure (a j)).amp · ≠ 0) := fun _ _ _ _ => Subsingleton.elim (α := Subtype _) ..
  have written : LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .unit) ⊤
      (fun j => .mark (fun _ => a j) .unit) (fun j => ((Trial.pure (a j)).amp · ≠ 0)) fun _ => .map id := by
    refine LStgX.asMap write.opened (fun _ => ⟨zero_le_one, rfl, fun _ _ _ _ => Subsingleton.elim ..⟩)
      (fun j => ⟨le_rfl, rfl, (one j).mark _⟩) (fun j _ _ => ⟨by simp, (), ⟨a j, rfl⟩, trivial, ?_, ?_, by simp,
        fun b _ => Subtype.ext b.2⟩) nofun
    all_goals
      refine ⟨rfl, fun _ k i => ?_, nofun⟩
      dsimp only [Lay.mark, Lay.comap, Lay.prod, Lay.cell, Lay.unit]
      cases k <;> simp [show Lay.code (enc ()) = _ from Lay.code_nil] <;> rfl
  have sized := LJob.cjob written hW (.const 1) (fun _ => zero_le) fun _ => by omega
  exact ⟨.of_le ha.leafCount fun _ y h => (congrArg leafCount (Trial.occurs_pure.1 h)).ge, .left .refl, fun _ => .unit,
    fun j => ⟨rfl, one j⟩, Lay.Tidy.empty fun _ => ⟨rfl, rfl⟩, sized.absorb (.const 0) fun _ => zero_le⟩

theorem exists_amp (h : CTrial Q N W R) (j) : ∃ t, (R j).amp t ≠ 0 := by
  obtain ⟨-, -, _, -, -, -, _, -, h⟩ := h
  exact LStgX.exists_ne h j trivial

theorem exists_lay (h : CTrial Q N W R) : ∃ (γ : ∀ j, Lay (R j).T) (g : Q.par.ι → ℕ),
    (∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn ((R j).amp · ≠ 0)) ∧ Q.Kept R (fun j => (γ j).bits) ∧
    CStg Q False N W (fun _ => .unit) ⊤ (fun j => .mark (R j).out (γ j)) (fun j => ((R j).amp · ≠ 0))
      fun j => (R j).circuit :=
  have ⟨_, _, γ, hγ, tidy, h⟩ := h
  have ⟨g, hg⟩ := h.exists_g
  ⟨γ, g, fun j => ⟨(hγ j).1, (Nat.zero_add _).symm.trans (hg j), (hγ j).2⟩, tidy, h⟩

/-- A value is computed from the output, which is put on the trash. -/
theorem exists_lay_map [∀ j, Enc.Injective (Y j)] (h : CTrial Q N W R) {f : ∀ j, Y j → Z j}
    (hf : Poly (Q.all.ext Y fun j => (R j).Occurs) fun p => f p.1 p.2.1) : ∃ γ : ∀ j, Lay (R j).T,
    (∀ j, (γ j).w = 0 ∧ (γ j).InjOn ((R j).amp · ≠ 0)) ∧ Q.Kept R (fun j => (γ j).bits) ∧
      CStg Q False N W (fun _ => .unit) ⊤ (fun j => .mark (fun t => f j ((R j).out t)) (γ j))
        (fun j => ((R j).amp · ≠ 0)) fun j => (R j).circuit :=
  have ⟨γ, _, hγ, tidy, laid⟩ := h.exists_lay
  ⟨fun j => (γ j).shed (R j).out, fun j => ⟨(Nat.add_zero _).trans (hγ j).1, (hγ j).2.2.shed _⟩,
    Lay.Tidy.shed tidy h.out fun j _ _ => (hγ j).imp_right And.left, laid.imp fun two laid =>
      LStgX.after laid (LStgX.remark laid.fine h.small (fun _ t o => ⟨t, o, rfl⟩) hf hγ laid.win two).opened⟩

theorem map [∀ j, Enc.Injective (Y j)] (h : CTrial Q N W R) {f : ∀ j, Y j → Z j}
    (hf : Poly (Q.all.ext Y fun j => (R j).Occurs) fun p => f p.1 p.2.1) :
    CTrial Q N W fun j => ((R j).map (f j)).keeping :=
  have ⟨γ, hγ, tidy, laid⟩ := h.exists_lay_map hf
  ⟨(h.small.image hf).mono fun _ _ ⟨t, o, e⟩ => ⟨_, ⟨t, o, rfl⟩, e.symm⟩, .left .refl, γ, hγ, .right tidy, laid⟩

/-- The output matters only where it occurs. -/
theorem reread {f : ∀ j, Y j → Y j} (h : CTrial Q N W fun j => ((R j).map (f j)).keeping)
    (same : ∀ j y, (R j).Occurs y → f j y = y) : CTrial Q N W fun j => (R j).keeping := by
  obtain ⟨small, -, γ, hγ, tidy, h⟩ := h
  refine ⟨small.mono fun j y hy => Trial.occurs_map.2 ⟨y, hy, same j y hy⟩, .left .refl, γ, hγ,
    tidy.trans (.both (.left (.congr .refl fun j t o => ?_)) (.right .refl)), h.imp fun _ h => LStgX.relaid h
    (fun j => ⟨rfl, fun t k i => ?_, fun _ _ _ => rfl⟩) (fun j => ⟨LJob.tgt_le h j, (hγ j).2.mark _⟩) fun _ _ => id⟩
  · exact congrArg (fun y => (enc y).bitAt) (same j _ ⟨t, o, rfl⟩)
  · simp only [Lay.mark, Lay.comap, Trial.map, Trial.keeping, Trial.leaving, id_eq, same j _ ⟨t.1, t.2, rfl⟩]
    rfl

/-- The output lies in the first cell. -/
theorem shown (h : CTrial Q N W fun j => (R j).keeping) : CTrial Q N W fun j => (R j).shown enc := by
  obtain ⟨small, out, γ, hγ, tidy, h⟩ := h
  exact intro (small.mono fun _ _ => Trial.occurs_shown.1)
    (fun j t => (Trial.amp_shown (R := R j) _ t).congr_left.not.symm) hγ out tidy
    (h.imp fun _ h => LStgX.seq (H' := fun _ => 0) h (LStgX.holds h.fine h.win
    (fun _ => 0) 0 (fun j => ⟨Nat.add_pos_left one_pos _, LJob.tgt_le h j, LJob.tgt_inj h j⟩)
    fun j t o => ⟨_, .refl, rfl⟩))

/-- A copy of the output is put on the trash and measured. -/
theorem measured [∀ j, Enc.Injective (Y j)] (h : CTrial Q N W fun j => (R j).keeping) :
    CTrial Q N W fun j => (R j).measured enc := by
  obtain ⟨small, out, γ, hγ, tidy, h⟩ := h.shown
  obtain ⟨g, hg⟩ := h.exists_g
  have size j : (γ j).w = 0 ∧ (γ j).g = g (Q.π j) := ⟨(hγ j).1, (Nat.zero_add _).symm.trans (hg j)⟩
  refine intro (γ := fun j => (γ j).shed (R j).out)
    (small.mono fun _ _ occurs => Trial.occurs_shown.2 (Trial.occurs_measured.1 occurs))
    (fun j t => (Trial.amp_shown (R := (R j).shown enc) enc t).congr_left.not.symm)
    (fun j => ⟨(Nat.add_zero _).trans (hγ j).1, (hγ j).2.shed _⟩) out (Lay.Tidy.shed tidy out fun j _ _ => size j)
    (h.imp fun two h => ?_)
  exact LStgX.seq (H' := fun _ => 0) h ((LStgX.measured h.fine h.win two hγ).before (LStgX.double h.fine small
    (fun _ t o => ⟨t, o, rfl⟩) (fun j => ⟨(size j).1, (size j).2, (hγ j).2⟩) h.win two).opened)

/-- The circuit for the next round. -/
private theorem exists_step [∀ j, Enc.Injective (Y j)] [∀ j, Enc.Injective (Z j)] (hQ : Q.Fine) {P : ∀ j, Y j → Prop}
    {L : ∀ j, Y j → Trial (Z j)} (small : Small Q.all Y P) (hL : CTrial (Q.ext Y P) N W fun p => L p.1 p.2.1) :
    ∃ (g' : Q.par.ι → ℕ) (δ : ∀ j y, Lay (L j y).T),
      (∀ j y, P j y → (δ j y).w = 0 ∧ (δ j y).g = g' (Q.π j) ∧ (δ j y).InjOn ((L j y).amp · ≠ 0)) ∧
      (Q.ext Y P).Kept (fun p => L p.1 p.2.1) (fun p => (δ p.1 p.2.1).bits) ∧
      ∀ (R : ∀ j, Trial (Y j)) (γ : ∀ j, Lay (R j).T) (g : Q.par.ι → ℕ), (∀ j y, (R j).Occurs y → P j y) →
        (∀ j, ∃ t, (R j).amp t ≠ 0) → (∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j) ∧ (γ j).InjOn ((R j).amp · ≠ 0)) →
        CStg Q False N W (fun j => .mark (R j).out (γ j)) (fun j => ((R j).amp · ≠ 0))
          (fun j => .mark ((R j).bind (L j)).out
            (((γ j).pile (g' (Q.π j)) fun t => δ j ((R j).out t)).shed fun x => (R j).out x.1))
          (fun j x => (R j).amp x.1 ≠ 0 ∧ (L j _).amp x.2 ≠ 0) fun j => .map (⟨·, ()⟩) ⨾ .ctl fun t =>
            (L j ((R j).out t)).circuit := by
  classical
  obtain ⟨short, -, δ₀, hδ, tidy, hW, q, hq, h⟩ := hL
  let δ j y : Lay (L j y).T := if hy : P j y then δ₀ ⟨j, y, hy⟩ else Lay.unit.comap fun _ => ()
  have eq p : δ₀ p = δ p.1 p.2.1 := (dite_eq_left p.2.2 : δ p.1 p.2.1 = _).symm
  rw [show δ₀ = _ from funext eq] at hδ tidy h
  obtain ⟨g', hg⟩ := LStgX.exists_g h (g := fun _ => 0) fun _ => rfl
  have fits j y (o : P j y) : (δ j y).w = 0 ∧ (δ j y).g = g' (Q.π j) ∧ (δ j y).InjOn ((L j y).amp · ≠ 0) :=
    ⟨(hδ ⟨j, y, o⟩).1, (Nat.zero_add _).symm.trans (hg ⟨j, y, o⟩), (hδ ⟨j, y, o⟩).2⟩
  refine ⟨g', δ, fits, tidy, fun R γ g ok ne hγ => ?_⟩
  have window i : (q i + 2) * (W i + 1) + 1 + 1 ≤ (q i + 4) * (W i + 1) := by nlinarith
  have extended := LStgX.extend (o := fun j y => (L j y).out) (C := fun j y => (L j y).circuit) (κ := fun _ => .cell)
    hQ small (.const 1) (small.bind short).finite (fun _ => ⟨rfl, rfl, Lay.inj_cell.injOn _⟩) ne
    (fun j t o => ok j _ ⟨t, o, rfl⟩) (fun j y z o o' => ⟨y, o, z, o', rfl⟩) h hγ fits
  exact (extended.absorb (.const 1) fun _ => (one_mul _).ge).cjob hW (hq.bd.add (.const 4))
    (fun i => Nat.cast_le.2 ((Nat.le_add_right _ 2).trans (window i))) window

/-- The output of one circuit is a part of the input of the next. -/
theorem bind [∀ j, Enc.Injective (Y j)] [∀ j, Enc.Injective (Z j)] (h : CTrial Q N W R) {L : ∀ j, Y j → Trial (Z j)}
    (hL : CTrial (Q.ext Y fun j => (R j).Occurs) N W fun p => L p.1 p.2.1) :
    CTrial Q N W fun j => (R j).bind (L j) := by
  obtain ⟨g', δ, hδ, tidy', op⟩ := exists_step h.fine h.small hL
  obtain ⟨γ, g, hγ, tidy, first⟩ := h.exists_lay
  have next := op R γ g (fun _ _ => id) h.exists_amp hγ
  exact intro ((h.small.bind hL.small).mono fun j z hz => (Trial.occurs_bind.1 hz).imp fun _ h => ⟨h.1, h.2⟩)
    (fun _ x => mul_ne_zero_iff.symm.trans (Trial.amp_bind x).congr_left.not.symm)
    (fun j => ⟨rfl, ((hγ j).2.2.pile (hγ j).1 fun t o => hδ j _ ⟨t, o, rfl⟩).shed _⟩)
    (.right (hL.out.later (f := fun j y t => (enc ((L j y).out t)).bitAt) fun _ _ => _root_.id))
    (.next h.out tidy (tidy'.later (f := fun j y => (δ j y).bits) fun _ _ => _root_.id) (fun _ _ => And.left)
      fun j x o => ⟨(hγ j).2.1, (hδ j _ ⟨x.1, o.1, rfl⟩).2.1⟩) (CStg.seq first next)

omit [Extra] [Sockets] in
/-- The outputs of all rounds are short. -/
private theorem small_round {T : Q.all.ι → ℕ → Type} [∀ j l, Enc (T j l)] {O : ∀ j l, T j l → Prop}
    (hn : Poly Q.all fun j => n (Q.π j)) (h₀ : Small Q.all (T · 0) (O · 0))
    (next : Small (Q.extPar (fun _ => ℕ) fun i l => l < n i).all (fun p => T p.1 (p.2.1 + 1)) fun p =>
      O p.1 (p.2.1 + 1)) :
    Small Q.all (fun j => T j (n (Q.π j))) fun j => O j (n (Q.π j)) := by
  obtain ⟨a, ha, first⟩ := h₀
  obtain ⟨_, hm, next⟩ := next
  obtain ⟨b, hb, uniform⟩ := hm.of_ext ((Small.nat_le hn).mono fun _ _ => le_of_lt)
  refine .of_le (ha.max hb) fun j => ?_
  suffices ∀ l ≤ n (Q.π j), ∀ s, O j l s → leafCount s ≤ max (a j) (b j) from this _ le_rfl
  rintro (_ | l) hl s hs
  exacts [le_max_of_le_left (first j s hs), le_max_of_le_right ((next ⟨j, l, hl⟩ s hs).trans (uniform ..))]

/-- The rounds of `Trial.iter`. -/
noncomputable abbrev round {T : ℕ → Type} (R : Trial (T 0)) (L : ∀ l, T l → Trial (T (l + 1))) (l : ℕ) :
    Staged (R.iter L l).T (R.iter L (l + 1)).T := .map (⟨·, ()⟩) ⨾ .ctl fun t => (L l ((R.iter L l).out t)).circuit

theorem carries_iter {K : Type} {T : K → ℕ → Type} {R : ∀ k, Trial (T k 0)}
    {L : ∀ k l, T k l → Trial (T k (l + 1))} {τ : ∀ k l, Lay ((R k).iter (L k) l).T}
    {O : ∀ k l, ((R k).iter (L k) l).T → Prop} {N : K → ℕ} {n l e S} {inp : K → BinaryTree} (hN : ∀ k, N k = n)
    (h : Carries False l e S inp fun k =>
      ⟨.unit, ⊤, τ k (N k), O k (N k), (R k).circuit ⨾ .iter (round (R k) (L k)) (N k)⟩) :
    Carries False l e S inp fun k => ⟨.unit, ⊤, τ k (N k), O k (N k), ((R k).iter (L k) (N k)).circuit⟩ := by
  obtain rfl := funext hN
  refine h.imp fun φ q lay lay' h => ?_
  clear * - h
  induction n generalizing q with
  | zero => exact h.seq_id
  | succ n ih =>
    obtain ⟨_, _, _, rfl, h, h'⟩ := h.assoc.of_seq fun _ => rfl
    exact (ih _ _ h).seq h'

/-- `n` rounds of the sizes `N' i l`, the number being given in binary; the output of a round is a part of the input of
the next. -/
theorem iterBig {T : Q.all.ι → ℕ → Type} [∀ j l, Enc (T j l)] [∀ j l, Enc.Injective (T j l)] {R : ∀ j, Trial (T j 0)}
    {L : ∀ j l, T j l → Trial (T j (l + 1))} {N' : Q.par.ι → ℕ → ℕ} (hn : Poly Q.par n) (h₀ : CTrial Q N W R)
    (hL : CTrial ((Q.extPar (fun _ => ℕ) fun i l => l < n i).ext (fun p => T p.1 p.2.1)
      fun p => ((R p.1).iter (L p.1) p.2.1).Occurs) (fun p => N' p.1 p.2.1) (fun p => W p.1)
        fun p => L p.1.1 p.1.2.1 p.2.1) :
    CTrial Q (fun i => N i + ∑ l ∈ Finset.range (n i), (N' i l + 1)) W fun j => (R j).iter (L j) (n (Q.π j)) := by
  have fine := h₀.fine.extPar (fun _ => ℕ) fun i l => l < n i
  obtain ⟨_, hs, hs'⟩ := hL.fine.ok.exists_bd Poly.var.leafCount
  have small := Small.of_le (fine.ok.pbd hs) fun p s h => hs' ⟨p, s, h⟩
  obtain ⟨g₀, δ₀, hδ, tidy', op⟩ := exists_step fine (L := fun p => L p.1 p.2.1) small hL
  obtain ⟨γ₀, g, hγ, tidy₀, first⟩ := h₀.exists_lay
  let g' i l : ℕ := if h : l < n i then g₀ ⟨i, l, h⟩ else 0
  let δ j l s : Lay (L j l s).T := if h : l < n (Q.π j) then δ₀ ⟨j, l, h⟩ s else Lay.unit.comap fun _ => ()
  have eg : g₀ = fun p => g' p.1 p.2.1 := funext fun p => (dite_eq_left p.2.2 : g' p.1 p.2.1 = _).symm
  have eδ p s : δ₀ p s = δ p.1 p.2.1 s := (dite_eq_left p.2.2 : δ p.1 p.2.1 s = _).symm
  rw [show δ₀ = _ from funext₂ eδ] at hδ tidy' op
  rw [eg] at hδ op
  let γ j : ∀ l, Lay ((R j).iter (L j) l).T := Nat.rec (γ₀ j) fun l γ =>
    (γ.pile (g' (Q.π j) l) fun t => δ j l (((R j).iter (L j) l).out t)).shed fun x => ((R j).iter (L j) l).out x.1
  have fits j : ∀ l ≤ n (Q.π j), (∃ t, ((R j).iter (L j) l).amp t ≠ 0) ∧ (γ j l).w = 0 ∧
      (γ j l).g = g (Q.π j) + ∑ k ∈ Finset.range l, (g' (Q.π j) k + 1) ∧
        (γ j l).InjOn (((R j).iter (L j) l).amp · ≠ 0) := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨h₀.exists_amp j, hγ j⟩
    | succ l ih =>
      intro hl
      obtain ⟨⟨t, o⟩, w, tall, inj⟩ := ih (by omega)
      obtain ⟨t', o'⟩ := hL.exists_amp ⟨⟨j, l, hl⟩, _, t, o, rfl⟩
      refine ⟨⟨⟨t, t'⟩, (Trial.amp_bind _).trans_ne (mul_ne_zero o o')⟩, rfl, ?_,
        ((inj.pile w fun t o => hδ ⟨j, l, hl⟩ _ ⟨t, o, rfl⟩).shed _).mono fun x o => ?_⟩
      · rw [Finset.sum_range_succ, ← Nat.add_assoc, ← tall]; rfl
      · exact mul_ne_zero_iff.1 ((Trial.amp_bind x).symm.trans_ne o)
  choose occurs flat tall inj using fits
  let O l j t := l ≤ n (Q.π j) ∧ ((R j).iter (L j) l).amp t ≠ 0
  have amps {l j x} (o : O (l + 1) j x) := mul_ne_zero_iff.1 ((Trial.amp_bind x).symm.trans_ne o.2)
  let Q' := (Q.extPar (fun _ => ℕ) fun i l => l < n i).ext _ fun p => ((R p.1).iter (L p.1) p.2.1).Occurs
  have later {K : Type} {f : ∀ j l s, (L j l s).T → K → Bool} l
      (h : Q'.Kept (fun p => L p.1.1 p.1.2.1 p.2.1) fun p => f _ _ p.2.1) :
      BitsOf Q.π (O (l + 1)) (fun j x => f j l _ x.2) fun j x => (L j l _).kept x.2 :=
    h.pullOn (fun i hl => ⟨i, l, hl⟩)
      fun j x o => ⟨o.1, ⟨⟨j, l, o.1⟩, _, x.1, (amps o).1, rfl⟩, x.2, rfl, (amps o).2, rfl, rfl⟩
  have out : ∀ l, BitsOf Q.π (O l) (fun j t => (enc (((R j).iter (L j) l).out t)).bitAt)
      fun j => ((R j).iter (L j) l).kept
    | 0 => h₀.out.mono fun _ _ => And.right
    | l + 1 => .right (later (f := fun j l s t => (enc ((L j l s).out t)).bitAt) l hL.out)
  have tidy l : Lay.Tidy Q.π (γ · l) (O l) fun j => ((R j).iter (L j) l).kept := by
    induction l with
    | zero => exact tidy₀.mono fun _ _ => And.right
    | succ l ih =>
      exact .next (g := fun i => g i + ∑ k ∈ Finset.range l, (g' i k + 1)) (g' := (g' · l))
        (δ := fun j t => δ j l (((R j).iter (L j) l).out t)) (out l) ih
        (later (f := fun j l s => (δ j l s).bits) l tidy') (fun _ _ o => ⟨Nat.le_of_succ_le o.1, (amps o).1⟩)
        fun j x o => ⟨tall j l (Nat.le_of_succ_le o.1), (hδ ⟨j, l, o.1⟩ _ ⟨x.1, (amps o).1, rfl⟩).2.1⟩
  have rounds := op (fun p => (R p.1).iter (L p.1) p.2.1) (fun p => γ p.1 p.2.1)
    (fun p => g p.1 + ∑ k ∈ Finset.range p.2.1, (g' p.1 k + 1)) (fun _ _ => id) (fun p => occurs _ _ p.2.2.le)
    fun p => ⟨flat _ _ p.2.2.le, tall _ _ p.2.2.le, inj _ _ p.2.2.le⟩
  let τ j l := Lay.mark ((R j).iter (L j) l).out (γ j l)
  have all := CStg.iterBig (τ := τ) (O := fun j l => (((R j).iter (L j) l).amp · ≠ 0))
    (V := fun j => round (R j) (L j)) hn first (rounds.congr fun p => congrArg (CellTask.mk _ _ _ · _)
      (funext fun x => propext (mul_ne_zero_iff.symm.trans (Trial.amp_bind x).congr_left.not.symm)))
  exact ⟨small_round (O := fun j l => ((R j).iter (L j) l).Occurs) (h₀.fine.ok.poly hn) h₀.small
      ((small.bind hL.small).mono fun p z hz => (Trial.occurs_bind.1 hz).imp fun _ h => ⟨h.1, h.2⟩), .at_stage out,
    (γ · _), fun j => ⟨flat j _ le_rfl, inj j _ le_rfl⟩, .at_stage tidy, all.imp fun _ h => h.imp h.win fun i _ _ =>
      carries_iter (R := fun j : Q.Over i => R j) (L := fun j => L j) (N := fun j => n (Q.π j)) (τ := fun j => τ j)
        (O := fun j l => (((R j).iter (L j) l).amp · ≠ 0)) fun j => congrArg n j.2⟩

/-- `iterBig` with the number of the round given in unary. -/
theorem iter {T : Q.all.ι → ℕ → Type} [∀ j l, Enc (T j l)] [∀ j l, Enc.Injective (T j l)] {R : ∀ j, Trial (T j 0)}
    {L : ∀ j l, T j l → Trial (T j (l + 1))} {N' : Q.par.ι → ℕ → ℕ} (hn : PolyU Q.par n) (h₀ : CTrial Q N W R)
    (hL : CTrial ((Q.round n).ext (fun p => T p.1 p.2.1.n) fun p => ((R p.1).iter (L p.1) p.2.1.n).Occurs)
      (fun p => N' p.1 p.2.1.n) (fun p => W p.1) fun p => L p.1.1 p.1.2.1.n p.2.1) :
    CTrial Q (fun i => N i + ∑ l ∈ Finset.range (n i), (N' i l + 1)) W fun j => (R j).iter (L j) (n (Q.π j)) := by
  have fine := h₀.fine.extPar (fun _ => ℕ) fun i l => l < n i
  have hl : PolyU (Q.extPar (fun _ => ℕ) fun i l => l < n i).par fun p => p.2.1 :=
    .of_le .var hn.weaken fun p => p.2.2.le
  have up := (QCtx.Hom.weakenPar Q ..).toExtPar fine.ok (P := fun i (l : UnaryNumber) => l.n < n i) hl fun p => p.2.2
  obtain ⟨_, hs, hs'⟩ := hL.fine.ok.exists_bd Poly.var.leafCount
  have small := (Small.of_le ((h₀.fine.round n).ok.pbd hs) fun p s h => hs' ⟨p, s, h⟩).le up.all
  exact iterBig hn.toPoly h₀ (hL.via (fine.ext small) (φ := fun p => ⟨_, p.2⟩)
    ⟨fun p => up.comm p.1, up.par, up.all.ext.cut .var fun p => p.2.2⟩)

/-- Independent executions, one after the other. -/
theorem each [∀ j, Enc.Injective (Y j)] {R : ∀ j, ℕ → Trial (Y j)} (hQ : Q.Fine) (hW : Poly Q.par W)
    (hn : PolyU Q.par n) (h : CTrial (Q.round n) (fun p => N p.1) (fun p => W p.1) fun p => R p.1 p.2.1.n) :
    CTrial Q (fun i => n i * (N i + 1)) W fun j => .each (n (Q.π j)) fun k => R j k := by
  have fine := hQ.round n
  obtain ⟨_, bound, short⟩ := h.small
  obtain ⟨m, hm, uniform⟩ := bound.of_ext (.of_le (hQ.ok.pbd hn.bd) fun _ l hl => (size_ofUnary l.n).trans_le hl)
  have entry : Small (Q.round n).all (fun p => Y p.1) fun p y => leafCount y ≤ m p.1 := .of_le hm.weaken fun _ _ h => h
  have small :
      Small (Q.round n).all (fun p => Fin p.2.1.n → Y p.1) fun p => (Trial.each p.2.1.n fun k => R p.1 k).Occurs :=
    (Small.pi (.fin (fine.ok.poly Poly.var.un_n)) entry).mono fun ⟨j, l, hl⟩ s hs k =>
      (short ⟨j, ⟨k⟩, k.2.trans hl⟩ _ (Trial.occurs_each hs k)).trans (uniform ..)
  simp only [Trial.each_eq_iter] at small ⊢
  exact (iter (N' := fun i _ => N i) (T := fun j l => Fin l → Y j) hn (pure (N := fun _ => 0) hQ hW (PolyT.const nil))
    ((h.weaken small).map (Q := (Q.round n).ext _ _) (Z := fun p => Fin (p.1.2.1.n + 1) → Y p.1.1)
      (f := fun p y => Fin.snoc p.2.1 y) (Poly.fin_snoc (Poly.weaken .var) .var))).mono (by simp) hW fun _ => le_rfl

/-- A case distinction on the parameters: only one of the circuits is constructed. -/
theorem cases {C : Q.par.ι → Prop} (hQ : Q.Fine) (hC : Poly Q.par C) (hW : Poly Q.par W)
    (h : CTrial (Q.extPar (fun _ => Unit) fun i _ => C i) (fun p => N p.1) (fun p => W p.1) fun p => R p.1)
    (h' : CTrial (Q.extPar (fun _ => Unit) fun i _ => ¬C i) (fun p => N p.1) (fun p => W p.1) fun p => R p.1) :
    CTrial Q N W R := by
  classical
  obtain ⟨⟨_, bound, short⟩, out, γ, hγ, tidy, h⟩ := h
  obtain ⟨⟨_, bound', short'⟩, out', γ', hγ', tidy', h'⟩ := h'
  obtain ⟨m, hm, uniform⟩ := bound.of_ext .unit
  obtain ⟨m', hm', uniform'⟩ := bound'.of_ext .unit
  let δ j : Lay (R j).T := if c : C (Q.π j) then γ ⟨j, (), c⟩ else γ' ⟨j, (), c⟩
  have if_true p : γ p = δ p.1 := (dite_eq_left p.2.2 : δ p.1 = _).symm
  have if_false p : γ' p = δ p.1 := (dite_eq_right p.2.2 : δ p.1 = _).symm
  rw [show γ = _ from funext if_true] at hγ tidy h
  rw [show γ' = _ from funext if_false] at hγ' tidy' h'
  refine ⟨⟨_, hm.max hm', fun j y hy => ?_⟩, out.cases out', δ, fun j => ?_, tidy.cases tidy', .cases hQ hC hW h h'⟩ <;>
    by_cases c : C (Q.π j)
  · exact le_max_of_le_left ((short ⟨j, (), c⟩ y hy).trans (uniform ..))
  · exact le_max_of_le_right ((short' ⟨j, (), c⟩ y hy).trans (uniform' ..))
  exacts [hγ ⟨j, (), c⟩, hγ' ⟨j, (), c⟩]

end CTrial

end QL
