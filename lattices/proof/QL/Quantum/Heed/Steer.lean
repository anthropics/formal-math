/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Text
public import QL.Data.Sizes.Unary

/-! # A classical control that sees the outcomes, as a stream -/

public section

namespace QL

open Crypto QL.BinaryTree

/-- A control with the states `X`. -/
structure Steer (X : Type) : Type where
  /-- the order and the next state -/
  step : X → Order × X
  /-- the state when the outcome is known -/
  told : X → Bool → X

namespace Steer

variable {X : Type} (D : Steer X)

/-- The state after a step; `z` is the outcome if it is told. -/
@[expose] def after (x : X) (z : Bool) : X := bif (D.step x).1.reads then D.told (D.step x).2 z else (D.step x).2

/-- What is done in `k` steps; `tell x` is the last state of the stream if the control ends in `x`. -/
@[expose] def plot (tell : X → List Bool) : ℕ → X → Plot
  | 0, x => .done (tell x)
  | k + 1, x => .next (D.step x).1 fun z => plot tell k (D.after x z)

/-- Nothing more is done. -/
abbrev Rests (x : X) : Prop := D.step x = (.idle, x)

/-- The orders on one way from a state to the last state, with the outcomes. -/
inductive Way : X → List (Order × Bool) → X → Prop
  | done {x} : D.Rests x → Way x [] x
  | next {x z l y} : Way (D.after x z) l y → Way x (((D.step x).1, z) :: l) y

/-- The stream `J` does what the control does from the state `x`; this ends after `M` steps. -/
structure Drives (J : Stream) (tell : X → List Bool) (x : X) (M : ℕ) : Prop where
  reports : J.reports
  grows : ∀ k ≥ M, Stream.Grows J.b J.code k J.state (D.plot tell k x) ∧ (D.plot tell k x).Tidy J.b J.b 0
  way : ∀ l s, Stream.Way J.b J.code J.state l s → ∃ y, D.Way x l y ∧ s = tell y

/-- After `k` steps nothing more is done, whatever the outcomes are. -/
@[expose] def Ends : ℕ → X → Prop
  | 0, x => D.Rests x
  | k + 1, x => ∀ z, Ends k (D.after x z)

variable {D}

theorem Ends.mono {k k' x} (h : D.Ends k x) (le : k ≤ k') : D.Ends k' x := by
  have succ {k x} (h : D.Ends k x) : D.Ends (k + 1) x := by
    induction k generalizing x with
    | zero => exact fun z => by rwa [after, show D.step x = _ from h]
    | succ k ih => exact fun z => ih (h z)
  exact le.rec h fun _ => succ

theorem Drives.reacts {J tell x M μ} (h : D.Drives J tell x M) (law : ∀ k ≥ M, (D.plot tell k x).HasLaw J.b μ) :
    J.Reacts M μ :=
  ⟨h.reports, fun k hk => ⟨_, (h.grows k hk).1, (h.grows k hk).2, law k hk⟩⟩

/-! ## The program -/

variable [Enc X]

/-- The outcome, whether it is to be told, and the state of the control. -/
private abbrev Mark (X : Type) : Type := Bool × Bool × X

/-- The state of the stream: the outcome, the report on the state of the control, and what the program has to know,
`v` among it. -/
private abbrev word (report : X → BinaryTree) (v : BinaryTree) (m : Mark X) : List Bool :=
  m.1 :: ((report m.2.2).prefixCode ++ (enc (m.2.1, v, m.2.2)).prefixCode)

private theorem drop_word (report : X → BinaryTree) (v : BinaryTree) (m : Mark X) :
    (word report v m).tail.drop (parse (word report v m).tail).prefixCode.length =
      (enc (m.2.1, v, m.2.2)).prefixCode := by
  rw [List.tail_cons, parse_prefixCode_append, List.drop_left]

variable (D) in
/-- The state of the control. -/
private def current (m : Mark X) : X := bif m.2.1 then D.told m.2.2 m.1 else m.2.2

variable (D) in
/-- On the states in `I` the program `c` carries out the steps. -/
private structure Coded (I : X → Prop) (b : ℕ) (c : BinaryTree) (report : X → BinaryTree) (v : BinaryTree) : Prop where
  step : ∀ x, I x → I (D.step x).2 ∧ ∀ z, I (D.after x z)
  short : ∀ m : Mark X, I m.2.2 ∧ I (D.current m) → (word report v m).length ≤ b
  near : ∀ x, I x → ((D.step x).1.Fits b ∧ (D.step x).1.Near b 0) ∧ (D.step x).1.taken 0 = 0
  eval : ∀ m : Mark X, I m.2.2 ∧ I (D.current m) →
    Eval c (BinaryTree.bits (word report v m)) (enc (D.step (D.current m)).1 ⫶
    BinaryTree.bits (word report v (true, (D.step (D.current m)).1.reads, (D.step (D.current m)).2))) b

section
variable {I : X → Prop} {b : ℕ} {c v : BinaryTree} {report : X → BinaryTree} {m : Bool × Bool × X}

private theorem Coded.next (h : D.Coded I b c report v) (inv : I m.2.2 ∧ I (D.current m)) (z) :
    I (D.step (D.current m)).2 ∧ I (D.current (z, (D.step (D.current m)).1.reads, (D.step (D.current m)).2)) :=
  (h.step _ inv.2).imp_right (· z)

private theorem told_word (o : Order) (x z) : ∃ z', o.told (word report v (true, o.reads, x)) z =
    word report v (z', o.reads, x) ∧ D.current (z', o.reads, x) = bif o.reads then D.told x z else x := by
  cases h : o.reads
  exacts [⟨true, by simp [Order.told, h], rfl⟩, ⟨z, by simp [Order.told, h], rfl⟩]

private theorem Coded.grows (h : D.Coded I b c report v) (inv : I m.2.2 ∧ I (D.current m)) {k : ℕ}
    (ends : D.Ends k (D.current m)) :
    Stream.Grows b c (k + 1) (word report v m)
      (D.plot (fun x => word report v (true, false, x)) (k + 1) (D.current m)) ∧
      (D.plot (fun x => word report v (true, false, x)) (k + 1) (D.current m)).Tidy b b 0 := by
    induction k generalizing m with
  | zero =>
    have rests : D.step (D.current m) = (.idle, D.current m) := ends
    have again := h.eval (true, false, D.current m) ⟨inv.2, inv.2⟩
    rw [show D.current (true, false, D.current m) = D.current m from rfl, rests] at again
    refine ⟨.next (h.short m inv) (h.eval m inv) (fun _ => nofun) fun z => ?_, (h.near _ inv.2).1, fun _ => trivial⟩
    simp only [after, rests]
    exact .done ⟨h.short (true, false, _) ⟨inv.2, inv.2⟩, again⟩
  | succ k ih =>
    have later z : Stream.Grows b c (k + 1) ((D.step (D.current m)).1.told (word report v
        (true, (D.step (D.current m)).1.reads, (D.step (D.current m)).2)) z)
          (D.plot (fun x => word report v (true, false, x)) (k + 1) (D.after (D.current m) z)) ∧
          (D.plot (fun x => word report v (true, false, x)) (k + 1) (D.after (D.current m) z)).Tidy b b 0 := by
      obtain ⟨z', e, e'⟩ := told_word (D := D) (report := report) (v := v) (D.step (D.current m)).1
        (D.step (D.current m)).2 z
      have := ih (m := (z', _, _)) (h.next inv z') (e'.symm ▸ ends z)
      rwa [← e, e'] at this
    exact ⟨.next (h.short m inv) (h.eval m inv) (fun _ => nofun) fun z => (later z).1, (h.near _ inv.2).1,
      fun z => (h.near _ inv.2).2.symm ▸ (later z).2⟩

private theorem Coded.way [Enc.Injective X] (h : D.Coded I b c report v) (inv : I m.2.2 ∧ I (D.current m)) {l t}
    (way : Stream.Way b c (word report v m) l t) :
    ∃ y, D.Way (D.current m) l y ∧ t = word report v (true, false, y) := by
  generalize e : word report v m = s at way
  induction way generalizing m with
  | done rests =>
    subst e
    obtain ⟨act, state⟩ := Stream.step_unique rests.2 (h.eval m inv)
    rw [← act] at state
    obtain ⟨z, told, x'⟩ := m
    have code := (drop_word report v _).symm.trans (state ▸ drop_word report v (true, false, _))
    have same : (told, v, x') = (false, v, (D.step (D.current (z, told, x'))).2) :=
      Enc.Injective.inj (by rw [← parse_prefixCode (enc _), code, parse_prefixCode])
    obtain ⟨rfl, -, same⟩ : told = false ∧ v = v ∧ x' = _ := by simpa only [Prod.mk.injEq] using same
    exact ⟨_, .done (Prod.ext act.symm same.symm), state.trans (by rw [← same]; rfl)⟩
  | @next _ _ _ z _ _ ev _ ih =>
    subst e
    obtain ⟨rfl, rfl⟩ := Stream.step_unique ev (h.eval m inv)
    obtain ⟨z', e, e'⟩ := told_word (D := D) (report := report) (v := v) _ (D.step (D.current m)).2 z
    exact (ih (m := (z', _, _)) (h.next inv z') e.symm).imp fun _ => .imp_left fun way => .next (by rwa [e'] at way)

end

/-- One program does what the controls `D i` do from the states `x i`; `I i` holds of the states that occur. Its last
state begins with a one and the report on the last state of the control. -/
theorem exists_drives [Enc.Injective X] {Γ : Ctx} {D : Γ.ι → Steer X} {I : Γ.ι → X → Prop} {x : Γ.ι → X} {M b : Γ.ι → ℕ}
    {report : Γ.ι → X → BinaryTree} (un : Γ.Unary) (input : PolyT Γ Γ.inp) (hb : PBd Γ b) (hx : Poly Γ x)
    (small : Small Γ (fun _ => X) I) (step : Poly (Γ.ext _ I) fun p => (D p.1).step p.2.1)
    (told : Poly (Γ.ext (fun _ => X × Bool) fun i y => I i y.1) fun p => (D p.1).told p.2.1.1 p.2.1.2)
    (reports : Poly (Γ.ext _ I) fun p => report p.1 p.2.1)
    (start : ∀ i, I i (x i)) (stepped : ∀ i y, I i y → I i ((D i).step y).2 ∧ ∀ z, I i ((D i).after y z))
    (near : ∀ i y, I i y → (((D i).step y).1.Fits (b i) ∧ ((D i).step y).1.Near (b i) 0) ∧ ((D i).step y).1.taken 0 = 0)
    (ends : ∀ i, (D i).Ends (M i) (x i)) :
    ∃ (J : Γ.ι → Stream) (tell : Γ.ι → X → List Bool), PolyT Γ (fun i => (J i).raw) ∧ ∀ i, b i ≤ (J i).b ∧
      (∀ y, true :: (report i y).prefixCode <+: tell i y) ∧ (∀ y, I i y → (tell i y).length ≤ (J i).b) ∧
      (D i).Drives (J i) (tell i) (x i) (M i + 1) := by
  let Δ := Γ.pull (κ := {k : Γ.ι × Mark X // I k.1 k.2.2.2 ∧ I k.1 ((D k.1).current k.2)}) (·.1.1)
    fun k => enc (word (report k.1.1) (Γ.inp k.1.1) k.1.2)
  obtain ⟨_, bound, short⟩ := id small
  obtain ⟨_, boundReport, shortReport⟩ := reports.leafCount.of_ext small
  have size : PBd Δ fun k => leafCount (k.1.2.2.1, Γ.inp k.1.1, k.1.2.2.2) :=
    (((PBd.const 3).add (input.2.add bound)).pull _).of_le fun k => Nat.add_le_add
      (by cases k.1.2.2.1 <;> decide) (Nat.add_le_add_left (short _ _ k.2.1) _)
  have len : PBd Δ fun k => (word (report k.1.1) (Γ.inp k.1.1) k.1.2).length :=
    ((PBd.const 2).mul ((boundReport.pull _).add size)).of_le fun k => by
      have : (report k.1.1 k.1.2.2.2).size ≤ _ := shortReport _ _ k.2.1
      have := length_prefixCode (report k.1.1 k.1.2.2.2)
      have := length_prefixCode (enc (k.1.2.2.1, Γ.inp k.1.1, k.1.2.2.2))
      simp only [List.length_cons, List.length_append, leafCount] at *
      omega
  have state : Poly Δ fun k => word (report k.1.1) (Γ.inp k.1.1) k.1.2 :=
    ⟨.inp, ((len.mul (.const 2)).add (.const 1)).of_le fun k => leafCount_le_mul fun x _ => by cases x <;> decide⟩
  have held : Poly Δ fun k => (k.1.2.2.1, Γ.inp k.1.1, k.1.2.2.2) :=
    ((state.list_tail.val_parse.val_prefixCode.list_length.list_drop state.list_tail).val_parse.of_enc fun k =>
      (congrArg parse (drop_word ..)).trans (parse_prefixCode _)).resize size
  have known : Δ.Le Γ (·.1.1) := Ctx.Le.refl.pull held.snd.fst.1
  have outcome : Poly Δ (·.1.2.1) := state.list_headD (.const false)
  have heard := told.feed (f := fun i (y : X × Bool) => (D i).told y.1 y.2) known (held.snd.snd.mk outcome) (·.2.1)
  have now : Poly Δ fun k => (D k.1.1).current k.1.2 := held.fst.cond_bool heard.weakenSub held.snd.snd.weakenSub
  have next := step.feed (f := fun i => (D i).step) known (now.resize_small (small.le known) (·.2.2)) (·.2.2)
  have write {Δ : Ctx} {φ} (le : Δ.Le Γ φ) {v : Δ.ι → BinaryTree} {z : Δ.ι → Bool} {y : Δ.ι → X} (hv : Poly Δ v)
      (hz : Poly Δ z) (hy : Poly Δ y) (inv : ∀ k, I (φ k) (y k)) :
      Poly Δ fun k => word (report (φ k)) (v k) (true, z k, y k) :=
    (Poly.const true).cons ((reports.feed (f := report) le hy inv).val_prefixCode.list_append
      (hz.mk (hv.mk hy)).enc.val_prefixCode)
  have program : Poly Δ fun k => let r := (D k.1.1).step ((D k.1.1).current k.1.2)
      (r.1, word (report k.1.1) (Γ.inp k.1.1) (true, r.1.reads, r.2)) :=
    next.share fun next => next.fst.mk (write known.ext held.snd.fst.weaken next.fst.order_reads next.snd
      fun k => (stepped _ _ k.1.2.2).1)
  obtain ⟨c, _, time, ev⟩ := program.1
  obtain ⟨_, bound', le⟩ := (time.max len).of_pull
  obtain ⟨p, hp, le'⟩ := un _ (bound'.max hb)
  simp only [max_le_iff] at le'
  refine ⟨fun i => ⟨p i, c, word (report i) (Γ.inp i) (true, false, x i), true⟩,
    fun i y => word (report i) (Γ.inp i) (true, false, y),
      Stream.polyT_raw hp (write .refl input (.const false) hx start) .., fun i => ?_⟩
  have fit (m : Mark X) inv := max_le_iff.1 ((le ⟨(i, m), inv⟩).trans (le' i).1)
  have coded : (D i).Coded (I i) (p i) c (report i) (Γ.inp i) :=
    { step := stepped i
      short m inv := (fit m inv).2
      near y inv := (near i y inv).imp_left (.imp (·.mono (le' i).2) (·.mono (le' i).2))
      eval m inv := by simpa only [Δ, enc_bits, enc_mk] using! (ev ⟨(i, m), inv⟩).mono (fit m inv).1 }
  refine ⟨(le' i).2, fun y => (List.prefix_cons_inj _).2 (List.prefix_append ..), fun y inv =>
    coded.short (true, false, y) ⟨inv, inv⟩,
    rfl, fun k hk => ?_, fun l s => coded.way (m := (true, false, x i)) ⟨start i, start i⟩⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt hk)
  exact coded.grows (m := (true, false, x i)) ⟨start i, start i⟩ ((ends i).mono (by omega))

end Steer

end QL
