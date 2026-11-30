/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Memory.Keeper.Wider
public import QL.Run.Long.Rules.Basic
import QL.Run.Long.Rules.Texts
public import QL.Text.Alg.Memory.Keeper.Beside
public import QL.Text.Alg.Records.Shown

/-! # Long data: the same calls under other names -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Keeper

/-- The call `q` of `S` is the call `name` of `S'`, whose code is `F` of that of `q`. -/
structure Renamed {S S' : Interface} [InterfaceCode S] [SigBig S] [InterfaceCode S'] [SigBig S']
    (F : BinaryTree → BinaryTree) (ans : AllowedAnswers S) (ans' : AllowedAnswers S') (q : S.Query) (name : S'.Query)
    (read : S'.Answer name → S.Answer q) : Prop where
  size : (InterfaceCode.q name).size ≤ (InterfaceCode.q q).size + 2
  code : F (InterfaceCode.q q) = InterfaceCode.q name := by rfl
  long : SigBig.q name = SigBig.q q := by rfl
  answer a : enc (read a) = enc a ∧ SigBig.a q (read a) = SigBig.a name a := by exact fun _ => ⟨rfl, rfl⟩
  allowed a : ans' name a → ans q (read a) := by exact fun _ h => h

variable {Γ : Ctx} {S D D₀ : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] [∀ i, InterfaceCode (D i)]
  [∀ i, SigBig (D i)] [∀ i, InterfaceCode (D₀ i)] [∀ i, SigBig (D₀ i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ansD : ∀ i, AllowedAnswers (D i)} {ans₀ : ∀ i, AllowedAnswers (D₀ i)}
  {t : ∀ i, Alg (S i ⊞ D i) (β i)} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞}

/-- The texts `h` make the calls under their new names. -/
theorem Big.rename {t : ∀ i, Alg (S i) (β i)} {h : ∀ i, ∀ q : (S i).Query, Alg (D i) ((S i).Answer q)}
    (ht : Big Γ V M ans t) (F : BinaryTree → BinaryTree) (hF : ConstTime F)
    (name : ∀ i, (S i).Query → (D i).Query) (read : ∀ i q, (D i).Answer (name i q) → (S i).Answer q)
    (renamed : ∀ i q, Renamed F (ans i) (ansD i) q (name i q) (read i q))
    (calls : ∀ i q ω (_ : Marking (ω → ℝ≥0∞)) (E : FnT (D i) ω) x f,
      (h i q).wp E x f = E (name i q) fun a => f (read i q a) := by rintro _ (_ | _) _ _ _ _ _ <;> rfl) :
    Big Γ V M ansD fun i => (t i).subst (h i) := by
  obtain ⟨w, A, hA, run⟩ := ht.run
  obtain ⟨_, hK, asks⟩ := ht.asks
  have sure i q : ((ask (name i q)).bind fun a => .pure (read i q a)).Sure (ansD i) (ans i q) :=
    fun _ ⟨a, o, e⟩ => e ▸ (renamed i q).allowed a o
  have marked := Stk.mark (Γ := Γ.frame V) hF run (fun p => sure p.1) (fun _ _ => trivial)
    fun p q _ _ _ _ _ answers x n k τ μ room le => by
      rw [(renamed p.1 q).code] at room ⊢
      have answered := answers (name p.1 q) n k τ μ room ((renamed p.1 q).long ▸ le)
      simp only [← ((renamed p.1 q).answer _).1, ← ((renamed p.1 q).answer _).2, (renamed p.1 q).long] at answered
      exact add_le_add_right answered x
  refine (Big.mk ⟨w, A, hA, marked⟩ (ht.pays.imp fun i _ pays ω _ E x y f μ hE => ?_)
    (ht.fitAll.imp fun i _ => Sure.subst (sure i)) ⟨_, hK.add (.const 2),
      fun i => .subst (sure i) (asks i) fun q fits => .bind (.ask ?_) fun _ _ => .pure⟩).same
    fun i x ω _ E f μ _ => ?_
  · have good : Fn.Good (fun q (g : (S i).Answer q → ω → ℝ≥0∞) => E (name i q) fun a => g (read i q a)) (ans i) :=
      ⟨fun q f g c e => hE.le _ _ _ c fun a o => e _ ((renamed i q).allowed a o)⟩
    rw [wp_subst, wp_subst]
    refine le_of_eq_of_le ?_ (pays ω _ _ x y f μ good)
    exact congrArg (fun F : FnT _ ω => wp F y (t i) _ μ) (funext fun q => by
      unfold FnT.byLength; rw [← (renamed i q).long]; rfl)
  · exact ⟨(renamed i q).size.trans (Nat.add_le_add_right fits.1 2),
      (renamed i q).long ▸ fits.2.trans (scale_mono le_self_add _)⟩
  · rw [wp_subst, wp_subst]
    exact congrArg (fun F : FnT _ ω => wp F x (t i) f μ) (funext₂ fun q g => (calls i q ω _ E x g).symm)

theorem Big.inl {t : ∀ i, Alg (S i) (β i)} {ans : ∀ i, AllowedAnswers (S i ⊞ D i)}
    (h : Big Γ V M (fun i q => ans i (.inl q)) t) : Big Γ V M ans fun i => (t i).inl :=
  h.rename (nil ⫶ ·) (by build) (fun _ => .inl) (fun _ _ a => a)
    (fun _ _ => { size := Nat.le_succ_of_le (add_comm ..).le }) fun _ _ _ _ _ _ _ => rfl

theorem Big.inr {t : ∀ i, Alg (S i) (β i)} {ans : ∀ i, AllowedAnswers (D i ⊞ S i)}
    (h : Big Γ V M (fun i q => ans i (.inr q)) t) : Big Γ V M ans fun i => (t i).inr :=
  h.rename ((nil ⫶ nil) ⫶ ·) (by build) (fun _ => .inr) (fun _ _ a => a) (fun _ _ => { size := (add_comm ..).le })
    fun _ _ _ _ _ _ _ => rfl

theorem Big.wider (h : Big Γ V M (fun i => (ans i).add (ansD i)) t) :
    Big Γ V M (fun i => ((ans i).add (ans₀ i)).add (ansD i)) fun i => (t i).subst (wider _ (D₀ i) _) :=
  h.rename (D := fun i => (S i ⊞ D₀ i) ⊞ D i) (fun v => if v.hd = nil then nil ⫶ v else v) (by build)
    (fun _ => Sum.map .inl fun q => q) (fun | _, .inl _ => fun a => a | _, .inr _ => fun a => a) fun
    | _, .inl _ => { size := Nat.le_succ_of_le (add_comm ..).le }
    | _, .inr _ => { size := le_self_add }

end QL
