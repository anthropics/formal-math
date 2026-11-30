/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Staged.LongRules.Basic
public import QL.Quantum.Stages.Rules.Along
import QL.Quantum.Staged.Long.CTrial
public import QL.Quantum.Uniform.Calls.QTrial
public import QL.Quantum.Staged.Long.CStg

/-! # Long staged circuits on larger registers; registers on the trash beside a circuit; short circuits as trials -/

public section

namespace QL

open QL.BinaryTree Ins Staged

private theorem Lay.AgreeOn.of_eq {A B : Type} {α : Lay A} {P} {β : Lay B} {f : A → B} (e : α = β.comap f) :
    α.AgreeOn P β f := e ▸ (Lay.Agree.comap ..).on P

variable [Extra] [Sockets]

namespace LStgX

variable {Q : QCtx} {rev : Prop} {Z : Q.par.ι → Reach} {H N e g : Q.par.ι → ℕ} {S : Q.par.ι → ℕ∞}
  {A B K A₀ B₀ : Q.all.ι → Type}
  {α : ∀ j, Lay (A j)} {β : ∀ j, Lay (B j)} {γ : ∀ j, Lay (K j)} {α₀ : ∀ j, Lay (A₀ j)} {β₀ : ∀ j, Lay (B₀ j)}
  {P : ∀ j, A j → Prop} {P' : ∀ j, B j → Prop} {R : ∀ j, K j → Prop} {P₀ : ∀ j, A₀ j → Prop} {P₀' : ∀ j, B₀ j → Prop}
  {C : ∀ j, Staged (A j) (B j)} {C₀ : ∀ j, Staged (A₀ j) (B₀ j)}

omit [Extra] [Sockets] in
/-- The places of the images are those of the basis states themselves. -/
private theorem along_seats {X X' Γ : Type} {A₀ A : X → Type} {α₀ : ∀ k, Lay (A₀ k)} {α : ∀ k, Lay (A k)} {P₀ P T}
    {d : ∀ k, A₀ k → A k} {ψ : X' → X} {τ : X' → Γ} (inj : ∀ k, (d k).Injective)
    (agree : ∀ k, (α₀ k).AgreeOn (P₀ k) (α k) (d k)) (occ : ∀ k a, P k a ↔ ∃ a₀, P₀ k a₀ ∧ d k a₀ = a) :
    Layout.Along (fun k => d (ψ k)) ((Lay.seats α₀ P₀ T).places ψ τ) ((Lay.seats α P T).places ψ τ) := by
  refine ⟨fun k x => ?_, fun k x off => congrArg (Option.map _)
    (ite_eq_right fun o => off (((occ _ x).1 o).imp fun _ => And.right))⟩
  have same : P _ (d (ψ k) x) ↔ P₀ _ x := by simp [occ, (inj _).eq_iff]
  by_cases o : P₀ _ x <;> simp [Seats.places, Lay.seated, same, o, (agree _).seat_eq _]

/-- The circuit on larger registers, of which only the images of the basis states occur. -/
theorem along (h : LStgX Q rev Z H N S e α₀ P₀ β₀ P₀' C₀) {d : ∀ j, A₀ j → A j} {d' : ∀ j, B₀ j → B j}
    (hC : ∀ j, Along (d j) (d' j) (C₀ j) (C j))
    (hα : ∀ j, (α₀ j).AgreeOn (P₀ j) (α j) (d j) ∧ (α j).w ≤ e (Q.π j) ∧ (α j).InjOn (P j))
    (hβ : ∀ j, (β₀ j).AgreeOn (P₀' j) (β j) (d' j) ∧ (β j).w ≤ e (Q.π j) ∧ (β j).InjOn (P' j))
    (occ : ∀ j a, P j a ↔ ∃ a₀, P₀ j a₀ ∧ d j a₀ = a) (occ' : ∀ j b, P' j b ↔ ∃ b₀, P₀' j b₀ ∧ d' j b₀ = b) :
    LStgX Q rev Z H N S e α P β P' C := by
  refine h.imp h.win fun i _ _ I => ?_
  have src (j : Q.Over i) : (α j).w ≤ e i := (hα j).2.1.trans_eq (congrArg e j.2)
  have tgt (j : Q.Over i) : (β j).w ≤ e i := (hβ j).2.1.trans_eq (congrArg e j.2)
  have g (j : Q.Over i) : (α j).g = (α₀ j).g := (hα j).1.g.symm
  have g' (j : Q.Over i) : (β j).g = (β₀ j).g := (hβ j).1.g.symm
  refine ⟨fun j => { g j ▸ g' j ▸ I.box j with src := src j, tgt := tgt j }, fun j => (hα j).2.2, fun j => (hβ j).2.2,
    fun φ _ hg _ _ ψ τ apart => (I.run φ _ (fun k => (g _).symm.trans (hg k)) _ _ ψ τ apart).along
        (Op.ops.ignores _ rev)
      (fun _ => hC _) (along_seats (fun k => (hC (φ k)).src) (fun _ => (hα _).1) fun _ => occ _)
      (along_seats (fun k => (hC (φ k)).tgt) (fun _ => (hβ _).1) fun _ => occ' _)⟩

/-- The second register lies on the trash, below the first, and is not touched. -/
theorem above (h : LStgX Q rev Z H N S e α P β P' C) (inj : ∀ j, (γ j).InjOn (R j))
    (hγ : ∀ j, (γ j).w = 0 ∧ (γ j).g = g (Q.π j)) :
    LStgX Q rev Z H N S e (fun j => ((γ j).prod (α j)).comap Prod.swap) (fun j x => P j x.1 ∧ R j x.2)
      (fun j => ((γ j).prod (β j)).comap Prod.swap) (fun j x => P' j x.1 ∧ R j x.2) fun j => onFst fun _ => C j := by
  have turn {A K : Type} {δ : Lay (K × A)} {R : K → Prop} {P : A → Prop} (h : δ.InjOn fun x => R x.1 ∧ P x.2) :
      (δ.comap Prod.swap).InjOn fun x => P x.1 ∧ R x.2 := fun x y e e' =>
    Subtype.ext (Prod.swap_injective (Subtype.mk.inj (h ⟨x.1.swap, x.2.symm⟩ ⟨y.1.swap, y.2.symm⟩ e e')))
  have below := h.under inj hγ
  refine below.along (d := fun _ => Prod.swap) (d' := fun _ => Prod.swap) (fun j => ?_)
    (fun j => ⟨.of_eq rfl, below.src_le j, turn (below.src_inj j)⟩)
    (fun j => ⟨.of_eq rfl, below.tgt_le j, turn (below.tgt_inj j)⟩)
    (fun _ x => ⟨fun o => ⟨x.swap, o.symm, rfl⟩, by rintro ⟨_, o, rfl⟩; exact o.symm⟩)
    fun _ x => ⟨fun o => ⟨x.swap, o.symm, rfl⟩, by rintro ⟨_, o, rfl⟩; exact o.symm⟩
  refine .seq (.map Prod.swap_injective Function.injective_id ?_ fun x _ => ⟨x.swap, rfl⟩)
    ((Along.refl _).seq (.map Function.injective_id Prod.swap_injective ?_ fun x _ => ⟨x, rfl⟩))
  all_goals exact fun _ => rfl

end LStgX

variable {Q : QCtx} {N W : Q.par.ι → ℕ} {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] {R₀ R : ∀ j, Trial (Y j)}

/-- The same trial on larger registers. -/
theorem CTrial.along (h : CTrial Q N W R₀) {d : ∀ j, (R₀ j).T → (R j).T}
    (hC : ∀ j, Along id (d j) (R₀ j).circuit (R j).circuit) (out : ∀ j t, (R j).out (d j t) = (R₀ j).out t)
    (kept : ∀ j t, (R j).kept (d j t) = (R₀ j).kept t) : CTrial Q N W R := by
  obtain ⟨small, out₀, γ₀, hγ, tidy, h⟩ := h
  have occ j t : (R j).amp t ≠ 0 ↔ ∃ t₀, (R₀ j).amp t₀ ≠ 0 ∧ d j t₀ = t := by
    refine ⟨fun ne => ?_, by rintro ⟨t, ne, rfl⟩; exact ((hC j).mat.eq t ()).trans_ne ne⟩
    obtain ⟨t, rfl⟩ : t ∈ Set.range (d j) := by_contra fun off => ne ((hC j).mat.out t () off)
    exact ⟨t, ((hC j).mat.eq t ()).symm.trans_ne ne, rfl⟩
  let γ j : Lay (R j).T :=
    ⟨0, (γ₀ j).g, fun _ _ _ => false, fun t => Function.extend (d j) (γ₀ j).trash (fun _ _ _ => false) t⟩
  have at_d j t : (γ j).trash (d j t) = (γ₀ j).trash t := by simp only [γ, (hC j).tgt.extend_apply]
  have inj j : (γ j).InjOn ((R j).amp · ≠ 0) := fun ⟨t, o⟩ ⟨t', o'⟩ _ e => by
    obtain ⟨t, o₀, rfl⟩ := (occ j t).1 o
    obtain ⟨t', o₁, rfl⟩ := (occ j t').1 o'
    cases (hγ j).2 ⟨t, o₀⟩ ⟨t', o₁⟩ (fun k hk => absurd ((hγ j).1 ▸ hk : k < 0) nofun)
      fun k hk => (congrFun (at_d j t) k).symm.trans ((e k hk).trans (congrFun (at_d j t') k))
    rfl
  have moved {K : Type} {f₀ : ∀ j, (R₀ j).T → K → Bool} {f} (h : Q.Kept R₀ f₀) (same : ∀ j t, f j (d j t) = f₀ j t) :
      Q.Kept R f := h.pull id fun j t o => by
    obtain ⟨t, o₀, rfl⟩ := (occ j t).1 o
    exact ⟨j, t, rfl, o₀, same j t, kept j t⟩
  refine ⟨small.mono fun j y ⟨t, o, e⟩ => ?_, moved out₀ fun j t => by rw [out], γ, fun j => ⟨rfl, inj j⟩,
    moved tidy fun j t => funext fun ⟨z, _, _⟩ => by cases z <;> simp [Lay.bits, γ, hγ, (hC j).tgt.extend_apply],
    h.imp fun two h => LStgX.along h hC
    (fun j => ⟨.of_eq rfl, Nat.zero_le _, LJob.src_inj h j⟩)
    (fun j => ⟨?_, one_le_two.trans (two _), (inj j).mark _⟩) (by simp) occ⟩
  · obtain ⟨t, o₀, rfl⟩ := (occ j t).1 o
    exact ⟨t, o₀, (out j t).symm.trans e⟩
  · have := (hγ j).1
    refine ⟨rfl, fun x k i => ?_, fun x k _ => ?_⟩
    · cases k <;> simp [Lay.mark, Lay.comap, Lay.prod, Lay.cell, γ, out, this]
    · exact (congrFun (at_d j x) _).symm

/-- A short circuit has every size and every polynomially computed space; it leaves its register, whose code begins
with the output. -/
private theorem CTrial.coded {c : ∀ j, (R j).T → BinaryTree} {P} (hQ : Q.Fine) (hW : Poly Q.par W)
    (h : QCoded Q (fun _ _ => nil) ⊤ c P fun j => (R j).circuit) (occ : ∀ j t, P j t → (R j).amp t ≠ 0)
    (ho : Poly (Q.coded c P) fun p => (R p.1).out p.2.1) :
    CTrial Q N W fun j => ((R j).leaving fun t => (c j t).bitAt).keeping := by
  classical
  obtain rfl : P = fun j t => (R j).amp t ≠ 0 := funext₂ fun j t => propext ⟨occ j t, h.occurs trivial⟩
  let T j := {t : Coded (c j) // (R j).amp t ≠ 0}
  have : ∀ j, Fintype (T j) := fun j => (h.tgt.finite j).fintype
  have : ∀ j, Enc.Injective (T j) := fun j => ⟨fun a a' e => Subtype.ext (h.tgt.inj j _ _ a.2 a'.2 e)⟩
  let bare (A : Type) : Lay A := ⟨0, 0, fun _ _ _ => false, fun _ _ _ => false⟩
  let γ j : Lay (R j).T := (bare _).shed (C := Coded (c j)) fun t => t
  have inj j : (γ j).InjOn ((R j).amp · ≠ 0) := fun a a' _ e =>
    Subtype.ext (h.tgt.inj j _ _ a.2 a'.2 (Lay.code_injective (e 0 one_pos)))
  have first : LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 2) _ _ _ _ _ :=
    (LStgX.small hQ h).widen (.const 2) fun _ => one_le_two
  have last := LOpX.remark (N := fun _ => 0) (S := fun _ => 0) (C := T) (c := fun _ t => t) (δ := fun _ => .unit)
    (d := fun _ _ => ()) (f := fun j t => (R j).out t.1) hQ h.tgt.small.reg
    (ho.feed (α := fun j => Coded (c j)) (f := fun j => (R j).out) Ctx.Le.refl.ext (Poly.var (α := T)).val fun p =>
      p.2.1.2)
    (fun _ => rfl) (.const 2) fun _ => le_rfl
  have blank : Lay.unit.AgreeOn ⊤ (.cell : Lay (Coded fun _ : Unit => nil)) id :=
    ⟨rfl, fun _ k _ => by cases k <;> simp [Lay.comap, Lay.unit, Lay.cell, enc, Lay.code_nil], nofun⟩
  have entered := first.before (α' := fun _ => .unit) (P₁ := ⊤) (LStgX.recast hQ (.const 2) (fun _ => blank)
    (fun _ => ⟨zero_le_two, fun _ _ _ _ => Subtype.ext rfl⟩) (fun j => ⟨one_le_two, first.src_inj j⟩)
      (fun _ _ => id) nofun)
  have same j (t : T j) : (Lay.cell : Lay (Coded (c j))).Same t.1 (.mark (fun t => t) (bare _)) t := by
    refine ⟨rfl, fun _ k _ => ?_, nofun⟩
    cases k <;> simp [Lay.mark, Lay.comap, Lay.prod, Lay.cell, bare]
    rfl
  have marked := entered.after (β' := fun j => .mark (R j).out (γ j)) (LJob.opened (LStgX.mapOn last
    (fun j => ⟨one_le_two, rfl, first.tgt_inj j⟩) (fun j => ⟨one_le_two, rfl, (inj j).mark _⟩)
    (fun j t o => ⟨o, ⟨t, o⟩, same j ⟨t, o⟩, rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩) nofun))
  have sized := LJob.cjob marked hW (.const 2) (fun _ => zero_le) fun _ => by omega
  exact ⟨(Small.image (α := fun j => Coded (c j)) (f := fun j => (R j).out) h.tgt.small ho).mono
      fun _ _ ⟨t, o, e⟩ => ⟨t, o, e.symm⟩, .left .refl, γ, fun j => ⟨rfl, inj j⟩,
    .right (Lay.Tidy.shed (C := fun j => Coded (c j)) (g := 0) (.empty fun _ => ⟨rfl, rfl⟩) .refl
      fun _ _ _ => ⟨rfl, rfl⟩), sized.absorb (.const 0) fun _ => zero_le⟩

/-- A short circuit on one register, which stays; the output is read off it. -/
theorem CTrial.ofShort {X : Q.all.ι → Type} [∀ j, Enc (X j)] {P : ∀ j, X j → Prop} {C : ∀ j, Staged Unit (X j)}
    {out : ∀ j, X j → Y j} (hQ : Q.Fine) (hW : Poly Q.par W) (h : QStg Q False ⊤ P C)
    (ho : Poly (Q.all.ext X fun j x => (C j).mat x () ≠ 0) fun p => out p.1 p.2.1) :
    CTrial Q N W fun j => ((Trial.born (C j) (out j)).leaving fun x : X j => (enc x).bitAt).keeping :=
  have ne j (x : X j) : (P j x ∧ ∃ a, True ∧ (C j).mat x a ≠ 0) → (C j).mat x () ≠ 0 := fun ⟨_, _, _, ne⟩ => ne
  coded (R := fun j => .born (C j) (out j)) (c := fun j (x : X j) => enc x) hQ hW h.settled ne
    (ho.extMono ne)

/-- The register is the output. -/
theorem CTrial.register {P : ∀ j, Y j → Prop} {C : ∀ j, Staged Unit (Y j)} (hQ : Q.Fine) (hW : Poly Q.par W)
    (h : QStg Q False ⊤ P C) : CTrial Q N W fun j => (Trial.born (C j) id).keeping :=
  (ofShort (out := fun _ => id) hQ hW h .var).widen (.both (.left .refl) (.left .refl))

end QL
