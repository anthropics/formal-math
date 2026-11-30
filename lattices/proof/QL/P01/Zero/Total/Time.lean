/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Zero.Given
public import QLStatement.P01.Text.Two.Total
import QL.Given.Programs.Clerk
import QL.Given.Programs.Clock

/-! # Corollary 9.9, the execution that is stopped after a total number of steps: time -/

public section

namespace QL

open Alg Crypto Common ProgramTable Machine

/-! ## Sampling instances are read off trees -/

/-- The instance of dimension `D` that is read off a tree. -/
private def instanceOf (D : ℕ) (v : BinaryTree) : SamplingInstance :=
  ⟨D, dec v.hd, dec v.tl.hd, dec v.tl.tl.hd, dec v.tl.tl.tl⟩

/-- The dimension is the number of rows of the Gram matrix. -/
private instance : Dec SamplingInstance := ⟨fun v => instanceOf v.hd.items.length v, fun ⟨D, b, S, c, e⟩ => by
  have rows : (enc b).items.length = D := by
    rw [show enc b = enc ((Enumeration.list : List (Fin D)).map fun i => (⟨i, b i⟩ : Σ _, Fin D → ℤ)) from rfl,
      BinaryTree.items_enc, List.length_map, List.length_map]
    exact Enumeration.card_fin D
  change instanceOf (enc b).items.length (enc (b, S, c, e)) = _
  rw [rows]
  simp [instanceOf]⟩

private theorem polyDec_instance {Γ : Ctx} : PolyDec Γ fun _ => SamplingInstance :=
  have tree : Poly (Γ.ext (fun _ => BinaryTree) fun _ _ => True) fun p => p.2.1 := .var
  have rows := PolyEnum.fin tree.val_hd.val_items.un_length
  .samplingInstance ((PolyDec.matrix rows rows .int).app tree.val_hd)
    ((PolyDec.matrix rows rows .rat).app tree.val_tl.val_hd) ((PolyDec.pi rows .rat).app tree.val_tl.val_tl.val_hd)
    (PolyDec.bool.app tree.val_tl.val_tl.val_tl)

private instance : Enc.Injective RunQuery := ⟨fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by
  simpa [List.map_inj_right] using
    Enc.Injective.inj (α := List UnaryNumber × List Crypto.Word × UnaryNumber × UnaryNumber) h⟩

private instance : InterfaceCode.Inj clockSig := ⟨Enc.Injective.inj (α := RunQuery)⟩

namespace Sampler

variable (e₀ : ℕ × ℕ) (e : ℕ)

/-- An execution takes no more steps than it is given. -/
private abbrev timely : AllowedAnswers Programs :=
  (AllowedAnswers.add (S := clockSig) (S' := clockSig) (fun q o => ∀ z ∈ o, z.2 ≤ q.T) fun q o =>
    ∀ z ∈ o, z.2 ≤ q.T).add ⊤

/-- `X` is read off an output of `𝒜₀`. -/
private abbrev Spelt (R : ℕ) (k : GramKey) (X : GramAux k) : Prop := ∃ χ : AuxWord e₀ R k, X = χ.mat

/-- The answers of the programs and of the store. -/
private abbrev storing (R : ℕ) : AllowedAnswers Storing := timely.add (memAns (Spelt e₀ R))

private theorem small_clock :
    Small (@Ctx.of clockSig.Query ⟨InterfaceCode.q⟩) clockSig.Answer fun q o => ∀ z ∈ o, z.2 ≤ q.T :=
  have hq : Poly (Ctx.of RunQuery) fun q => (q.ps.map UnaryNumber.mk, q.input, UnaryNumber.mk q.T,
      UnaryNumber.mk q.m) := ⟨.inp, .sz⟩
  have steps : PolyU (Ctx.of RunQuery) fun q => q.T := hq.snd.snd.fst
  have width : PolyU (Ctx.of RunQuery) fun q => q.m := hq.snd.snd.snd
  ((Small.bitVec width.bd).prod (.nat_le steps.toPoly)).option.mono fun _ _ le z e => ⟨trivial, le z e⟩

private theorem small_coin : Small (@Ctx.of coinSig.Query ⟨InterfaceCode.q⟩) coinSig.Answer ⊤ :=
  have count : PolyU (@Ctx.of coinSig.Query ⟨InterfaceCode.q⟩) fun n => n := ⟨.inp, .sz⟩
  (Small.pi (.fin count) .all_bool).mono fun _ _ _ _ => trivial

/-- Short answers to two kinds of queries. -/
private theorem small_add {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] {ans : AllowedAnswers S}
    {ans' : AllowedAnswers S'} (h : Small (@Ctx.of S.Query ⟨InterfaceCode.q⟩) S.Answer ans)
    (h' : Small (@Ctx.of S'.Query ⟨InterfaceCode.q⟩) S'.Answer ans') :
    Small (@Ctx.of (S ⊞ S').Query ⟨InterfaceCode.q⟩) (S ⊞ S').Answer (ans.add ans') := by
  let _ : Enc S.Query := ⟨InterfaceCode.q⟩
  let _ : Enc S'.Query := ⟨InterfaceCode.q⟩
  let Γ := @Ctx.of (S ⊞ S').Query ⟨InterfaceCode.q⟩
  obtain ⟨_, bound, short⟩ := h.via (Δ := Γ.ext (fun _ => S.Query) fun q y => q = .inl y) (·.2.1) .var
  obtain ⟨_, bound', short'⟩ := h'.via (Δ := Γ.ext (fun _ => S'.Query) fun q y => q = .inr y) (·.2.1) .var
  obtain ⟨_, bound, le⟩ := bound.of_ext (.of_le .sz (by rintro _ y rfl; exact Nat.le_add_left ..))
  obtain ⟨_, bound', le'⟩ := bound'.of_ext (.of_le .sz (by rintro _ y rfl; exact Nat.le_add_left ..))
  refine .of_le (bound.max bound') ?_
  rintro (q | q) a ok
  exacts [le_max_of_le_left ((short ⟨_, q, rfl⟩ a ok).trans (le _ q rfl)),
    le_max_of_le_right ((short' ⟨_, q, rfl⟩ a ok).trans (le' _ q rfl))]

private theorem small_timely : Small (@Ctx.of Programs.Query ⟨InterfaceCode.q⟩) Programs.Answer timely :=
  small_add (small_add small_clock small_clock) small_coin

section
variable {Γ : Ctx} {R left : Γ.ι → ℕ} (hR : PolyU Γ R) (hleft : PolyU Γ left)
include hleft

/-- The execution is given the steps that are left. -/
private theorem poly_within {q : Γ.ι → RunQuery} (hq : Poly Γ q) : Poly Γ fun i => { q i with T := left i } :=
  have parts :
      Poly Γ fun i => ((q i).ps.map UnaryNumber.mk, (q i).input, UnaryNumber.mk (q i).T, UnaryNumber.mk (q i).m) := hq
  (parts.fst.mk (parts.snd.fst.mk (Poly.mk hleft parts.snd.snd.snd))).of_enc fun _ => rfl

include hR

private theorem brisk_recall {k : Γ.ι → GramKey} (hk : Poly Γ k) :
    Brisk Γ (fun i => storing e₀ (R i)) fun i => recall e₀ (R i) (k i) (left i) := by
  have run := poly_within hleft (poly_prepRun e₀ hk hR)
  let execute i : Alg Storing (Option (GramAux (k i) × ℕ)) :=
    (ask (S := Storing) (.inl (.inl (.inl { prepRun e₀ (R i) (k i) with T := left i })))).andThen
      fun r : AuxWord e₀ (R i) (k i) × ℕ => (ask (S := Storing) (.inr (.inr ⟨k i, r.1.mat⟩))).bind fun _ =>
        .pure (some (r.1.mat, r.2))
  have executed : Brisk Γ (fun i => storing e₀ (R i)) execute := by
    refine .andThen (.ask ((PolyT.const _).cons ((PolyT.const _).cons ((PolyT.const _).cons run)))
      (small_clock.via _ run.leafCount)) (.share (poly_auxMat e₀ hk.weaken hR.weaken Poly.var.fst) fun X => ?_)
    exact .bind (.ask ((PolyT.const _).cons ((PolyT.const _).cons (PolyT.cons hk.weaken.weaken X))) .unit)
      (.pure (.some (.mk X.weaken Poly.var.weaken.weaken.snd)))
  have fresh : Brisk Γ (fun i => storing e₀ (R i)) fun i =>
      if auxWords e₀ (R i) (k i) < R i then execute i else .pure none :=
    .ite ((un_auxWords e₀ hk hR).toPoly.nat_lt hR.toPoly) executed.weakenSub (.pure .none)
  exact .bind (.ask ((PolyT.const _).cons ((PolyT.const _).cons hk)) (small_auxMat e₀ hk.leafCount hR.bd).option)
    (.option_elim .var fresh.weaken.weakenSub (.pure (.some (.mk .var (.const 0)))))

private theorem brisk_storedWithin {I : Γ.ι → SamplingInstance} (hI : Poly Γ I) :
    Brisk Γ (fun i => storing e₀ (R i)) fun i => storedWithin e₀ e (R i) (I i) (left i) := by
  refine .andThen (brisk_recall e₀ hR hleft hI.instance_key) (.bind (.step _ Poly.var.fst) ?_)
  refine .andThen (.ask ((PolyT.const _).cons ((PolyT.const _).cons ((PolyT.const _).cons ?run)))
    (small_clock.via _ (Poly.leafCount ?run))) (.bind (.step _ (poly_drawRow e hI.weaken⁺ Poly.var.fst))
      (.pure (.some (.mk .var (Poly.var.weaken.weaken.weaken.snd.nat_add Poly.var.weaken.snd)))))
  exact poly_within (.of_bd (hleft.toPoly.weaken.weaken.nat_sub Poly.var.weaken.snd)
    (hleft.bd.weaken.weaken.of_le fun _ => Nat.sub_le ..)) (poly_drawRun e₀ e hI.weaken⁺ Poly.var.weaken.fst hR.weaken⁺)

end

variable {R left : ℕ}

/-- What is stored is read off an output of `𝒜₀`; `𝒜₀` keeps to the steps that are left. -/
private theorem abides_recall (k : GramKey) :
    (recall e₀ R k left).Abides (storing e₀ R) (memOk ⊤ (Spelt e₀ R)) (∀ X ∈ ·, X.2 ≤ left) := by
  refine .ask trivial ?_
  rintro (_ | X) -
  · dsimp only [Option.elim]
    split
    · refine .ask trivial ?_
      rintro (_ | r) within
      · exact .pure nofun
      · exact .ask ⟨r.1, rfl⟩ fun _ _ => .pure (by rintro _ ⟨⟩; exact within r rfl)
    · exact .pure nofun
  · exact .pure (by rintro _ ⟨⟩; exact Nat.zero_le _)

private theorem asks_storedWithin (I : SamplingInstance) :
    (storedWithin e₀ e R I left).Asks (storing e₀ R) (memOk ⊤ (Spelt e₀ R)) := by
  refine .bind (abides_recall e₀ _).asks ?_
  rintro (_ | X) -
  · exact .pure
  · exact .step_bind (.bind (.ask trivial) (by rintro (_ | _) -; exacts [.pure, .step_bind .pure]))

/-- `𝒜₀` and `𝒜₁` together keep to the steps that are left. -/
private theorem sure_storedWithin (I : SamplingInstance) :
    (storedWithin e₀ e R I left).Sure (storing e₀ R) (∀ a ∈ ·, a.2 ≤ left) := by
  rintro _ ⟨_ | X, recalled, drawn⟩ _ rfl
  · cases drawn
  obtain ⟨_, -, _ | y, within, last⟩ := drawn
  · cases last
  obtain ⟨_, -, ⟨⟩⟩ := last
  have first : X.2 ≤ left := (abides_recall e₀ _).sure _ recalled X rfl
  have second : y.2 ≤ left - X.2 := within y rfl
  exact (Nat.add_le_add_left second _).trans_eq (Nat.add_sub_of_le first)

variable {e₀ e} {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} {R N : Γ.ι → ℕ}
  {F : Prog (Adjoin (Adjoin Empty)) Empty} (hF : F.Classical) (hx : Poly Γ x) (hR : PolyU Γ R) (hN : PolyU Γ N)
include hF hx hR hN

/-- The steps that are counted are carried out in polynomial time. -/
private theorem brisk_counted : Brisk Γ (fun i => storing e₀ (R i)) fun i =>
    Letter.served (O := sampSig.Answer) (storedWithin e₀ e (R i)) (R i) F (x i) (N i) :=
  have count : PolyU (Γ.all fun _ => UnaryNumber) fun p => p.2.1.n := .var
  Letter.brisk_served polyDec_instance
    (.ask (S := fun _ => Storing) (q := fun p : (Γ.all fun _ => UnaryNumber).ι => .inl (.inr p.2.1.n))
      ((PolyT.const _).cons ((PolyT.const _).cons count)) (small_coin.via _ count.leafCount))
    (brisk_storedWithin e₀ e hR.weaken (.of_bd Poly.var.snd (hN.bd.weaken.of_le fun p => p.2.2)) Poly.var.fst)
    hF hx hR hN fun _ I _ => sure_storedWithin e₀ e I

/-- Proof of 9.9, end of the first paragraph: the accesses to the stored outputs, which are not counted, take a number
of steps that is polynomial in `β` and in the number of steps that are counted. -/
private theorem brisk_total : Brisk Γ (fun _ => timely) fun i => total e₀ e (R i) F (x i) (N i) :=
  have counted := brisk_counted (e₀ := e₀) (e := e) hF hx hR hN
  have ⟨_, bound, short⟩ := counted.asks
  (counted.hosted_memHost (ok := ⊤)
    (fun _ => Letter.asks_served (fun _ => .ask trivial) fun I _ => asks_storedWithin e₀ e I) bound
    (fun i q asked _ => short i q asked) small_timely).bind (.pure (.option_bind .var (.fst .var)))

/-- One program carries out the execution of `F` with the oracle of (Sampler), in time polynomial in the number of steps
after which it is stopped. -/
theorem prompt_total {A₀ A₁ t₀ t₁ u} (h₀ : Runner A₀ t₀) (h₁ : Runner A₁ t₁) (hu : Coins u) :
    Long.Prompt Γ fun i => (total e₀ e (R i) F (x i) (N i)).subst (either (either t₀ t₁) u) :=
  have brisk := brisk_total (e₀ := e₀) (e := e) hF hx hR hN
  have ⟨_, bound, events⟩ := brisk.events
  ((h₀.served.add h₁.served).add hu.served).subst (ans₀ := timely) (fun _ _ _ => id) (fun _ => brisk.feas) bound events
    (.const 1) fun _ => by rintro ((_ | _) | _) - <;> exact ⟨trivial, by simp, by simp⟩

end Sampler

end QL
