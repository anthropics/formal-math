/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Rules.Values
import QL.Run.Long.Rules.Trees

/-! # The rules that all judgments on long data share

`long_rules J` states what follows from those of the rules `le`, `cond`, `share`, `given`, `vars`, `pick`
that `J` has. -/

public section

namespace QL

open QL.BinaryTree Alg

namespace Local.Long

/-- A judgment on objects `t j : X (φ j)`, given the long objects `V j` and the time `T j`. -/
abbrev Judgment {Λ : Type} (X : Λ → Sort*) :=
  ∀ (Δ : Ctx) (φ : Δ.ι → Λ) (V : Δ.ι → List BinaryTree) (T : Δ.ι → ℕ), (∀ j, X (φ j)) → Prop

section
variable {Λ : Type} (M : Λ → ℕ∞) {X : Λ → Sort*} (J : Judgment X)

/-- The judgment passes to situations that are computed. -/
abbrev Le : Prop := ∀ ⦃Δ φ V T t⦄, J Δ φ V T t → ∀ ⦃Θ : Ctx⦄ ⦃ψ⦄, Θ.Le Δ ψ →
  J Θ (fun j => φ (ψ j)) (fun j => V (ψ j)) (fun j => T (ψ j)) fun j => t (ψ j)

/-- Two cases that a test on short data tells apart are treated separately. -/
abbrev Cond : Prop := ∀ ⦃Δ φ V T t⦄ ⦃R R' : Δ.ι → Prop⦄ ⦃c⦄, Computes Δ c → TellsApart c R R' →
  J (Δ.sub R) (fun p => φ p.1) (fun p => V p.1) (fun p => T p.1) (fun p => t p.1) →
  J (Δ.sub R') (fun p => φ p.1) (fun p => V p.1) (fun p => T p.1) (fun p => t p.1) → J Δ φ V T t

/-- A long object is computed and stored. -/
abbrev Share : Prop := ∀ ⦃Δ φ V T t⦄ ⦃α : Δ.ι → Type⦄ [∀ j, Enc (α j)] ⦃a : ∀ j, α j⦄,
  Lng Δ V T (fun j => M (φ j)) a → J Δ φ (fun j => enc (a j) :: V j) T t → J Δ φ V T t

/-- A short object is computed from long ones and handed to the small machine. -/
abbrev Given : Prop := ∀ ⦃Δ φ V T t⦄ ⦃α : Δ.ι → Type⦄ [∀ j, Enc (α j)] ⦃a : ∀ j, α j⦄,
  Lng Δ V T (fun j => M (φ j)) a → PBd Δ (fun j => leafCount (a j)) →
  (Poly (Δ.ext α fun j x => x = a j) (fun p => a p.1) →
    J (Δ.ext α fun j x => x = a j) (fun p => φ p.1) (fun p => V p.1) (fun p => T p.1) fun p => t p.1) → J Δ φ V T t

/-- Some of the newest long objects are used, in another order. -/
abbrev Vars : Prop := ∀ ⦃Δ φ V V' T t⦄ (ix : List ℕ) (n : ℕ), J Δ φ V T t →
  (∀ i, V i = ix.map ((V' i).getD · .nil) ++ (V' i).drop n) → (∀ i, n ≤ (V' i).length) →
  (ix.Nodup ∧ ∀ j ∈ ix, j < n) → J Δ φ V' T t

/-- Some of the long objects are used, in another order. -/
abbrev Pick : Prop := ∀ ⦃Δ φ V V' T t⦄ (ix : List ℕ), ix.Nodup → J Δ φ V T t →
  (∀ i, List.Forall₂ (fun j v => (V' i)[j]? = some v) ix (V i)) → J Δ φ V' T t

end

variable {Γ : Ctx} {M : Γ.ι → ℕ∞} {X : Γ.ι → Sort*} {J : Judgment X} (hle : Le J) (hcond : Cond J)
  (hshare : Share M J) (hgiven : Given M J) (hvars : Vars J) (hpick : Pick J)
  {V V' : Γ.ι → List BinaryTree} {T : Γ.ι → ℕ} {t t' : ∀ i, X i} {α γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
  {P : ∀ i, α i → Prop} {R R' : Γ.ι → Prop} {a : ∀ i, α i} {v : Γ.ι → BinaryTree}

theorem cast {Δ φ V T t t'} (h : J Δ φ V T t) (e : ∀ j, t j = t' j) : J Δ φ V T t' := funext e ▸ h

theorem congrV (h : J Γ (fun i => i) V T t) (e : ∀ i, V i = V' i) : J Γ (fun i => i) V' T t := funext e ▸ h

section
include hpick

@[inherit_doc Big.pick]
theorem pick (ix : List ℕ) (nodup : ix.Nodup) (h : J Γ (fun i => i) V T t)
    (e : ∀ i, List.Forall₂ (fun j v => (V' i)[j]? = some v) ix (V i)) : J Γ (fun i => i) V' T t := hpick ix nodup h e

/-- Only the newest long object is used. -/
theorem only (h : J Γ (fun i => i) (fun i => [v i]) T t) : J Γ (fun i => i) (fun i => v i :: V i) T t :=
  hpick [0] (by simp) h fun _ => .cons rfl .nil

end

section
include hvars

/-- The newest long object is not used. -/
theorem skip {Δ φ V T t} {v : Δ.ι → BinaryTree} (h : J Δ φ V T t) : J Δ φ (fun j => v j :: V j) T t :=
  hvars [] 1 h (fun _ => rfl) (fun _ => Nat.le_add_left ..) (by decide)

@[inherit_doc skip]
theorem tail (h : J Γ (fun i => i) V T t) : J Γ (fun i => i) (fun i => v i :: V i) T t := skip hvars h

end

include hshare in
/-- A long object is stored, and may be read in the time `T`. -/
theorem once (ha : Lng Γ V T M a)
    (h : Lng Γ (fun i => enc (a i) :: V i) T M a → J Γ (fun i => i) (fun i => enc (a i) :: V i) T t) :
    J Γ (fun i => i) V T t := hshare ha (h (.var ha.size ha.sizeM))

section
include hgiven

@[inherit_doc Given]
theorem load {f : ∀ i, α i → X i} (ha : Lng Γ V T M a) (small : PBd Γ fun i => leafCount (a i))
    (hf : J (Γ.ext α fun i x => x = a i) (fun p => p.1) (fun p => V p.1) (fun p => T p.1) fun p => f p.1 p.2.1) :
    J Γ (fun i => i) V T fun i => f i (a i) := hgiven ha small fun _ => cast hf fun p => congrArg (f p.1) p.2.2

end

include hle

include hvars in
theorem weakenHid (h : J Γ (fun i => i) V T t) :
    J (Γ.hid α P) (fun p => p.1) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) fun p => t p.1 :=
  skip hvars (hle h Ctx.Le.refl.ext)

include hshare hvars in
/-- The case `R` of a case distinction on `x`, in which an object with `P` is found in the right subtree. -/
theorem branch {x : ∀ i, γ i} (h : Lng Γ V T M x) {f : ∀ i, α i → X i}
    (hf : J (Γ.hid α P) (fun p => p.1) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1) fun p => f p.1 p.2.1.val)
    (e : ∀ i, R i → ∃ a, P i a ∧ (enc (x i)).tl = enc a ∧ f i a = t i) :
    J (Γ.sub R) (fun p => p.1) (fun p => enc (x p.1) :: V p.1) (fun p => T p.1) fun p => t p.1 := by
  choose part holds found result using e
  have subtree := ((Lng.var (V := V) h.size h.sizeM).le Ctx.Le.refl.sub).toVal.val_tl.of_enc
    fun p : (Γ.sub R).ι => found p.1 p.2
  have body := cast (hle hf (Ctx.Le.refl.sub.hide _ fun p => holds p.1 p.2)) fun p => result p.1 p.2
  exact hshare subtree (hvars [0] 2 body (fun _ => rfl) (fun _ => Nat.le_add_left ..) (by decide))

include hcond hgiven

/-- Two cases that a test on long data tells apart are treated separately. -/
theorem cases (h : Lng Γ V T M R) (e : ∀ i, ¬R i → R' i)
    (ht : J (Γ.sub R) (fun p => p.1) (fun p => V p.1) (fun p => T p.1) fun p => t p.1)
    (ht' : J (Γ.sub R') (fun p => p.1) (fun p => V p.1) (fun p => T p.1) fun p => t p.1) : J Γ (fun i => i) V T t := by
  classical
  refine hgiven h .leafCount_prop fun test => hcond (R := fun p => R p.1) (R' := fun p => R' p.1) test.1 (fun p => ?_)
    (hle ht (Ctx.Le.refl.ext.sub.toSub fun p => p.2)) (hle ht' (Ctx.Le.refl.ext.sub.toSub fun p => p.2))
  rw [enc_prop]
  by_cases holds : R p.1 <;> simp [holds, e]

theorem dite [∀ i, Decidable (R i)] {f : ∀ i, R i → X i} {g : ∀ i, ¬R i → X i} (h : Lng Γ V T M R)
    (hf : J (Γ.sub R) (fun p => p.1) (fun p => V p.1) (fun p => T p.1) fun p => f p.1 p.2)
    (hg : J (Γ.sub fun i => ¬R i) (fun p => p.1) (fun p => V p.1) (fun p => T p.1) fun p => g p.1 p.2) :
    J Γ (fun i => i) V T fun i => _root_.dite (R i) (f i) (g i) :=
  cases hle hcond hgiven h (fun _ => id) (cast hf fun p => (dite_eq_left p.2).symm)
    (cast hg fun p => (dite_eq_right p.2).symm)

theorem ite [∀ i, Decidable (R i)] (h : Lng Γ V T M R)
    (ht : J (Γ.sub R) (fun p => p.1) (fun p => V p.1) (fun p => T p.1) fun p => t p.1)
    (ht' : J (Γ.sub fun i => ¬R i) (fun p => p.1) (fun p => V p.1) (fun p => T p.1) fun p => t' p.1) :
    J Γ (fun i => i) V T fun i => if R i then t i else t' i := dite hle hcond hgiven h ht ht'

include hshare hvars

theorem sumSplit {x : ∀ i, α i ⊕ γ i} {F : ∀ i, α i ⊕ γ i → X i} (h : Lng Γ V T M x)
    (hf : J (Γ.hid α fun i a => x i = .inl a) (fun p => p.1) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1)
      fun p => F p.1 (.inl p.2.1.val))
    (hg : J (Γ.hid γ fun i b => x i = .inr b) (fun p => p.1) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1)
      fun p => F p.1 (.inr p.2.1.val)) : J Γ (fun i => i) V T fun i => F i (x i) := by
  refine once hshare h fun hx => cases hle hcond hgiven (R' := fun i => (x i).isRight) hx.toVal.val_hd.val_eq_nil
    (fun i => ?_)
    (branch hle hshare hvars (t := fun i => F i (x i)) (f := fun i a => F i (.inl a)) h hf fun i => ?_)
    (branch hle hshare hvars (t := fun i => F i (x i)) (f := fun i a => F i (.inr a)) h hg fun i => ?_)
  all_goals cases x i <;> simp

theorem optionSplit {x : ∀ i, Option (α i)} {F : ∀ i, Option (α i) → X i} (h : Lng Γ V T M x)
    (hn : J (Γ.sub fun i => x i = .none) (fun p => p.1) (fun p => V p.1) (fun p => T p.1) fun p => F p.1 .none)
    (hf : J (Γ.hid α fun i a => x i = .some a) (fun p => p.1) (fun p => enc p.2.1.val :: V p.1) (fun p => T p.1)
      fun p => F p.1 (.some p.2.1.val)) : J Γ (fun i => i) V T fun i => F i (x i) := by
  have empty i : (enc (x i)).hd = .nil → x i = .none := by cases x i <;> simp
  have inside := Ctx.Le.refl.sub.toSub (Δ := Γ.sub fun i => (enc (x i)).hd = .nil) (R := fun i => x i = .none)
    fun p => empty p.1 p.2
  have absent := cast (hle hn inside) fun p => congrArg (F p.1) (empty p.1 p.2).symm
  refine once hshare h fun hx => cases hle hcond hgiven (R' := fun i => (x i).isSome) hx.toVal.val_hd.val_eq_nil
    (fun i => ?_) (skip hvars absent)
    (branch hle hshare hvars (t := fun i => F i (x i)) (f := fun i a => F i (.some a)) h hf fun i => ?_)
  all_goals cases x i <;> simp

end Local.Long

end QL

public meta section

open Lean Elab QL.Local in
/-- `long_rules J` declares the rules on long objects that follow from those that `J` has; `from K` is as in
`local_rules`. The rules for tests on long data end in `Long`, except those of `Lng`. -/
elab "long_rules " js:ident+ parent:(group(" from " ident))? : command => Command.liftTermElabM do
  let parents ← parent.toList.mapM fun p => realizeGlobalConstNoOverloadWithInfo p.raw[1]
  for j in js do
    let j ← realizeGlobalConstNoOverloadWithInfo j
    for r in ["congr", "weaken", "weakenSub"] do discard (declare j parents `QL.Local r)
    for r in ["congrV", "pick", "only", "tail", "once", "given", "load", "feedHid", "weakenHid", "cases", "branch"] do
      discard (declare j parents `QL.Local.Long r)
    let suffix := if j == ``QL.Lng then "" else "Long"
    for r in ["dite", "ite", "sumSplit", "optionSplit"] do discard (declare j parents `QL.Local.Long r (r ++ suffix))
