/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Rules.Attr
public import QL.Poly.Rules.Parts

/-! # The rules that all judgments share

A judgment that passes to computed situations (`J.le`) and allows a test (`J.cond`) has the rules of this file; the
command `local_rules J` states them for `J`. -/

public section

namespace QL.Local

/-- A judgment on objects `t j : T (φ j)`, one for each situation `j`. -/
abbrev Judgment {Λ : Type} (T : Λ → Sort*) := ∀ (Δ : Ctx) (φ : Δ.ι → Λ), (∀ j, T (φ j)) → Prop

/-- The judgment passes to situations that are computed. -/
abbrev Le {Λ : Type} {T : Λ → Sort*} (J : Judgment T) : Prop :=
  ∀ ⦃Δ φ t⦄, J Δ φ t → ∀ ⦃Θ : Ctx⦄ ⦃ψ⦄, Θ.Le Δ ψ → J Θ (fun j => φ (ψ j)) fun j => t (ψ j)

/-- Two cases that a computed test tells apart are treated separately. -/
abbrev Cond {Λ : Type} {T : Λ → Sort*} (J : Judgment T) : Prop :=
  ∀ ⦃Δ φ t⦄ ⦃R R' : Δ.ι → Prop⦄ ⦃c⦄, Computes Δ c → TellsApart c R R' →
    J (Δ.sub R) (fun p => φ p.1) (fun p => t p.1) → J (Δ.sub R') (fun p => φ p.1) (fun p => t p.1) → J Δ φ t

theorem cast {Λ : Type} {T : Λ → Sort*} {J : Judgment T} {Δ φ t t'} (h : J Δ φ t) (e : ∀ j, t j = t' j) :
    J Δ φ t' := funext e ▸ h

theorem Le.along {Λ Λ' : Type} {T : Λ → Sort*} {J : Judgment T} (hle : Le J) (π : Λ' → Λ) :
    Le (T := fun p => T (π p)) fun Δ φ => J Δ fun j => π (φ j) := fun _ _ _ h => hle h

theorem Cond.along {Λ Λ' : Type} {T : Λ → Sort*} {J : Judgment T} (hcond : Cond J) (π : Λ' → Λ) :
    Cond (T := fun p => T (π p)) fun Δ φ => J Δ fun j => π (φ j) :=
  fun _ _ _ _ _ _ hc hR h h' => hcond hc hR h h'

theorem «at» {Γ Δ : Ctx} {α : Δ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} {T : (Δ.ext α P).ι → Sort*}
    {J : Judgment T} (hle : Le J) {t : ∀ p, T p} (ht : J (Δ.ext α P) (fun p => p) t) {π} (hπ : Γ.Le Δ π)
    {a : ∀ i, α (π i)} (ha : Poly Γ a) (hP : ∀ i, P (π i) (a i)) :
    J Γ (fun i => ⟨π i, a i, hP i⟩) fun i => t ⟨π i, a i, hP i⟩ := hle ht (hπ.cut ha hP)

/-- More is known of the newest object. -/
theorem extMono {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P P' : ∀ i, α i → Prop} {T : (Γ.ext α P).ι → Sort*}
    {J : Judgment T} (hle : Le J) {t : ∀ p, T p} (ht : J (Γ.ext α P) (fun p => p) t) (e : ∀ i a, P' i a → P i a) :
    J (Γ.ext α P') (fun p => ⟨p.1, p.2.1, e _ _ p.2.2⟩) fun p => t ⟨p.1, p.2.1, e _ _ p.2.2⟩ := hle ht (.extMono e)

variable {Γ : Ctx} {T : Γ.ι → Sort*} {J : Judgment T} (hle : Le J) (hcond : Cond J) {t t' : ∀ i, T i}
  {α γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] {P : ∀ i, α i → Prop} {R : Γ.ι → Prop}

theorem congr (h : J Γ (fun i => i) t) (e : ∀ i, t i = t' i) : J Γ (fun i => i) t' := cast h e

/-- The newest object is the value `a`, which is read there. -/
theorem at_value {a : ∀ i, α i} {f : ∀ i, α i → T i} (h : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
    J (Γ.ext α fun i x => x = a i) (fun p => p.1) fun p => f p.1 (a p.1)) :
    J (Γ.ext α fun i x => x = a i) (fun p => p.1) fun p => f p.1 p.2.1 :=
  cast (h (Poly.var.congr fun p => p.2.2)) fun p => congrArg _ p.2.2.symm

theorem of_retract (ρ : Γ.ι → Γ.ι) (e : ∀ i, ρ i = i) (h : J Γ ρ fun i => t (ρ i)) : J Γ (fun i => i) t := by
  obtain rfl : ρ = fun i => i := funext e
  exact h

include hle

theorem weaken (h : J Γ (fun i => i) t) : J (Γ.ext α P) (fun p => p.1) fun p => t p.1 := hle h Ctx.Le.refl.ext

theorem weakenSub (h : J Γ (fun i => i) t) : J (Γ.sub R) (fun p => p.1) fun p => t p.1 := hle h Ctx.Le.refl.sub

theorem cut {a : ∀ i, α i} {t : ∀ p : (Γ.ext α P).ι, T p.1} (ht : J (Γ.ext α P) (fun p => p.1) t) (ha : Poly Γ a)
    (h : ∀ i, P i (a i)) : J Γ (fun i => i) fun i => t ⟨i, a i, h i⟩ := (hle ht (Ctx.Le.refl.cut ha h) :)

theorem feed {f : ∀ i, α i → T i} (hf : J (Γ.ext α P) (fun p => p.1) fun p => f p.1 p.2.1) {Δ : Ctx} {φ : Δ.ι → Γ.ι}
    (hφ : Δ.Le Γ φ) {x : ∀ j, α (φ j)} (hx : Poly Δ x) (h : ∀ j, P (φ j) (x j)) : J Δ φ fun j => f (φ j) (x j) :=
  hle hf (hφ.cut hx h)

theorem feedSub (ht : J (Γ.sub R) (fun p => p.1) fun p => t p.1) {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ)
    (h : ∀ j, R (φ j)) : J Δ φ fun j => t (φ j) := hle ht (hφ.toSub h)

theorem feed₂ {P : ∀ i, α i × γ i → Prop} {f : ∀ i, α i → γ i → T i}
    (hf : J (Γ.ext (fun i => α i × γ i) P) (fun p => p.1) fun p => f p.1 p.2.1.1 p.2.1.2) {Δ : Ctx} {φ : Δ.ι → Γ.ι}
    (hφ : Δ.Le Γ φ) {x : ∀ j, α (φ j)} {y : ∀ j, γ (φ j)} (hx : Poly Δ x) (hy : Poly Δ y)
    (h : ∀ j, P (φ j) (x j, y j)) : J Δ φ fun j => f (φ j) (x j) (y j) := hle hf (hφ.cut (hx.mk hy) h)

theorem let_ {a : ∀ i, α i} {f : ∀ i, α i → T i} (ha : Poly Γ a)
    (ht : J (Γ.ext α fun i x => x = a i) (fun p => p.1) fun p => f p.1 p.2.1) : J Γ (fun i => i) fun i => f i (a i) :=
  feed hle ht .refl ha fun _ => rfl

/-- An object that is used several times is computed once. -/
theorem share {a : ∀ i, α i} (ha : Poly Γ a) (ht : Poly (Γ.ext α fun i x => x = a i) (fun p => a p.1) →
    J (Γ.ext α fun i x => x = a i) (fun p => p.1) fun p => t p.1) : J Γ (fun i => i) t :=
  let_ hle (f := fun i _ => t i) ha (ht (Poly.var.congr fun p => p.2.2))

/-- The situations of `Γ` are those of `Δ`, written differently. -/
theorem of_cover {Δ : Ctx} {ψ : Δ.ι → Γ.ι} (hψ : ψ.Surjective) {v : Γ.ι → BinaryTree} (hv : Computes Γ v)
    (e : ∀ j, v (ψ j) = Δ.inp j) (parts : ∀ j, List.Forall₂ (· ≤ ·) (Δ.parts.vars j) (Γ.parts.vars (ψ j)))
    (h : J Δ ψ fun j => t (ψ j)) :
    J Γ (fun i => i) t := by
  have section_ (i) : ψ (Function.surjInv hψ i) = i := Function.surjInv_eq hψ i
  have input : v = fun i => Δ.inp (Function.surjInv hψ i) := funext fun i => by rw [← e, section_]
  have back : Γ.Le Δ (Function.surjInv hψ) :=
    .of_parts (input ▸ hv) fun i => by simpa only [section_] using parts (Function.surjInv hψ i)
  exact of_retract _ section_ (hle h back)

/-- An object `a` with `P` is found at `v`. -/
theorem foundAt {f : ∀ i, α i → T i} (hf : J (Γ.ext α P) (fun p => p.1) fun p => f p.1 p.2.1) {Δ : Ctx} {φ : Δ.ι → Γ.ι}
    (hφ : Δ.Le Γ φ) {v : Δ.ι → BinaryTree} (hv : PolyT Δ v)
    {u} (h : ∀ j, ∃ a, P (φ j) a ∧ enc a = v j ∧ f (φ j) a = u j) :
    J Δ φ u := by
  choose a ha e e' using h
  exact cast (feed hle hf hφ (x := a) (hv.congr fun j => (e j).symm) ha) e'

theorem branch {v : Γ.ι → BinaryTree} (hv : PolyT Γ v) {f : ∀ i, α i → T i}
    (hf : J (Γ.ext α P) (fun p => p.1) fun p => f p.1 p.2.1) (h : ∀ i, R i → ∃ a, P i a ∧ enc a = v i ∧ f i a = t i) :
    J (Γ.sub R) (fun p => p.1) fun p => t p.1 :=
  foundAt hle hf Ctx.Le.refl.sub (hv.le Ctx.Le.refl.sub) fun p => h p.1 p.2

include hcond in
open Classical in
/-- One family of objects takes the place of two that a computed test tells apart. -/
theorem glue {R' : Γ.ι → Prop} {c : Γ.ι → BinaryTree} (hc : Computes Γ c)
    (hR : TellsApart c R R') {t : ∀ p : (Γ.sub R).ι, T p.1} {t' : ∀ p : (Γ.sub R').ι, T p.1}
    (h : J (Γ.sub R) (fun p => p.1) t) (h' : J (Γ.sub R') (fun p => p.1) t') :
    ∃ s, J Γ (fun i => i) s ∧ ∀ i, (∃ r, t ⟨i, r⟩ = s i) ∨ ∃ r, t' ⟨i, r⟩ = s i := by
  refine ⟨fun i => if e : c i = .nil then t' ⟨i, hR.leaf e⟩ else t ⟨i, hR.node e⟩,
    hcond hc (.self c) ?_ ?_, fun i => ?_⟩
  · exact cast (hle h (Ctx.Le.refl.sub.toSub fun p => hR.node p.2)) fun p => by rw [dite_eq_right p.2]
  · exact cast (hle h' (Ctx.Le.refl.sub.toSub fun p => hR.leaf p.2)) fun p => by rw [dite_eq_left p.2]
  · by_cases e : c i = .nil
    exacts [.inr ⟨hR.leaf e, by simp [e]⟩, .inl ⟨hR.node e, by simp [e]⟩]

section
omit hle
include hcond

theorem dite [∀ i, Decidable (R i)] {f : ∀ i, R i → T i} {g : ∀ i, ¬R i → T i} (h : Poly Γ R)
    (hf : J (Γ.sub R) (fun p => p.1) fun p => f p.1 p.2)
    (hg : J (Γ.sub fun i => ¬R i) (fun p => p.1) fun p => g p.1 p.2) :
    J Γ (fun i => i) fun i => _root_.dite (R i) (f i) (g i) :=
  hcond (R := R) (R' := fun i => ¬R i) h.1 (fun i => by rw [enc_prop]; by_cases R i <;> simp [*])
    (cast hf fun p => (dite_eq_left p.2).symm) (cast hg fun p => (dite_eq_right p.2).symm)

theorem ite [∀ i, Decidable (R i)] (h : Poly Γ R) (ht : J (Γ.sub R) (fun p => p.1) fun p => t p.1)
    (ht' : J (Γ.sub fun i => ¬R i) (fun p => p.1) fun p => t' p.1) :
    J Γ (fun i => i) fun i => if R i then t i else t' i := dite hcond h ht ht'

theorem boolSplit {x : Γ.ι → Bool} {F : ∀ i, Bool → T i} (h : Poly Γ x)
    (hf : J (Γ.sub fun i => x i = true) (fun p => p.1) fun p => F p.1 true)
    (hg : J (Γ.sub fun i => ¬x i = true) (fun p => p.1) fun p => F p.1 false) : J Γ (fun i => i) fun i => F i (x i) :=
  cast (ite hcond (t := fun i => F i true) (t' := fun i => F i false) h.eq_true hf hg) fun i => by cases x i <;> rfl

theorem cond_bool {c : Γ.ι → Bool} (h : Poly Γ c) (ht : J (Γ.sub fun i => c i = true) (fun p => p.1) fun p => t p.1)
    (ht' : J (Γ.sub fun i => ¬c i = true) (fun p => p.1) fun p => t' p.1) :
    J Γ (fun i => i) fun i => bif c i then t i else t' i :=
  boolSplit hcond (F := fun i b => bif b then t i else t' i) h ht ht'

end

include hcond

/-- The object `x` is computed once, and it is tested whether the part `k` of its code is empty. -/
theorem split {x : ∀ i, α i} (h : Poly Γ x) (k : BinaryTree → BinaryTree)
    (hk : ∀ {Δ v}, Computes Δ v → Computes Δ fun j => k (v j))
    (ht : ∀ {Δ φ}, Δ.Le Γ φ → Poly Δ (fun j => x (φ j)) → (∀ j, k (enc (x (φ j))) ≠ .nil) → J Δ φ fun j => t (φ j))
    (ht' : ∀ {Δ φ}, Δ.Le Γ φ → Poly Δ (fun j => x (φ j)) → (∀ j, k (enc (x (φ j))) = .nil) → J Δ φ fun j => t (φ j)) :
    J Γ (fun i => i) t := by
  refine share hle h fun hx => ?_
  exact hcond (hk hx.1) (.self _) (ht Ctx.Le.refl.ext⁺ hx.weakenSub (·.2)) (ht' Ctx.Le.refl.ext⁺ hx.weakenSub (·.2))

theorem sumSplit {x : ∀ i, α i ⊕ γ i} {F : ∀ i, α i ⊕ γ i → T i} (h : Poly Γ x)
    (hf : J (Γ.ext α fun i a => x i = .inl a) (fun p => p.1) fun p => F p.1 (.inl p.2.1))
    (hg : J (Γ.ext γ fun i b => x i = .inr b) (fun p => p.1) fun p => F p.1 (.inr p.2.1)) :
    J Γ (fun i => i) fun i => F i (x i) := by
  have right i : (enc (x i)).hd ≠ .nil → ∃ b, x i = .inr b ∧ enc b = (enc (x i)).tl ∧ F i (.inr b) = F i (x i) := by
    cases x i <;> simp
  have left i : (enc (x i)).hd = .nil → ∃ a, x i = .inl a ∧ enc a = (enc (x i)).tl ∧ F i (.inl a) = F i (x i) := by
    cases x i <;> simp
  refine split hle hcond h .hd .hd (fun hφ hx e => ?_) fun hφ hx e => ?_
  · exact foundAt hle (f := fun i b => F i (.inr b)) hg hφ hx.tl fun j => right _ (e j)
  · exact foundAt hle (f := fun i a => F i (.inl a)) hf hφ hx.tl fun j => left _ (e j)

theorem optionSplit {x : ∀ i, Option (α i)} {F : ∀ i, Option (α i) → T i} (h : Poly Γ x)
    (hn : J (Γ.sub fun i => x i = .none) (fun p => p.1) fun p => F p.1 .none)
    (hf : J (Γ.ext α fun i a => x i = .some a) (fun p => p.1) fun p => F p.1 (.some p.2.1)) :
    J Γ (fun i => i) fun i => F i (x i) := by
  have full i : (enc (x i)).hd ≠ .nil → ∃ a, x i = .some a ∧ enc a = (enc (x i)).tl ∧ F i (.some a) = F i (x i) := by
    cases x i <;> simp
  have empty i : (enc (x i)).hd = .nil → x i = .none := by cases x i <;> simp
  refine split hle hcond h .hd .hd (fun hφ hx e => ?_) fun hφ _ e => ?_
  · exact foundAt hle (f := fun i a => F i (.some a)) hf hφ hx.tl fun j => full _ (e j)
  · exact cast (feedSub hle (t := (F · .none)) hn hφ fun j => empty _ (e j)) fun j => by rw [empty _ (e j)]

theorem listSplit {x : ∀ i, List (α i)} {F : ∀ i, List (α i) → T i} (h : Poly Γ x)
    (hn : J (Γ.sub fun i => x i = []) (fun p => p.1) fun p => F p.1 [])
    (hf : J (Γ.ext (fun i => α i × List (α i)) fun i a => x i = a.1 :: a.2) (fun p => p.1)
      fun p => F p.1 (p.2.1.1 :: p.2.1.2)) : J Γ (fun i => i) fun i => F i (x i) := by
  have full i : enc (x i) ≠ .nil →
      ∃ a : α i × List (α i), x i = a.1 :: a.2 ∧ enc a = enc (x i) ∧ F i (a.1 :: a.2) = F i (x i) := by
    cases x i with
    | nil => simp
    | cons a l => exact fun _ => ⟨(a, l), rfl, rfl, rfl⟩
  have empty i : enc (x i) = .nil → x i = [] := by cases x i <;> simp
  refine split hle hcond h id id (fun hφ hx e => ?_) fun hφ _ e => ?_
  · exact foundAt hle (f := fun i (a : _ × _) => F i (a.1 :: a.2)) hf hφ hx fun j => full _ (e j)
  · exact cast (feedSub hle (t := (F · [])) hn hφ fun j => empty _ (e j)) fun j => by rw [empty _ (e j)]

theorem sumCases {x : ∀ i, α i ⊕ γ i} {f : ∀ i, α i → T i} {g : ∀ i, γ i → T i} (h : Poly Γ x)
    (hf : J (Γ.ext α fun i a => x i = .inl a) (fun p => p.1) fun p => f p.1 p.2.1)
    (hg : J (Γ.ext γ fun i b => x i = .inr b) (fun p => p.1) fun p => g p.1 p.2.1) :
    J Γ (fun i => i) fun i => (x i).casesOn (motive := fun _ => T i) (f i) (g i) :=
  sumSplit hle hcond (F := fun i y => y.casesOn (motive := fun _ => T i) (f i) (g i)) h hf hg

theorem optionCases {x : ∀ i, Option (α i)} {f : ∀ i, α i → T i} (h : Poly Γ x)
    (hn : J (Γ.sub fun i => x i = .none) (fun p => p.1) fun p => t p.1)
    (hf : J (Γ.ext α fun i a => x i = .some a) (fun p => p.1) fun p => f p.1 p.2.1) :
    J Γ (fun i => i) fun i => (x i).casesOn (motive := fun _ => T i) (t i) (f i) :=
  optionSplit hle hcond (F := fun i y => y.casesOn (motive := fun _ => T i) (t i) (f i)) h hn hf

theorem listCases {x : ∀ i, List (α i)} {f : ∀ i, α i → List (α i) → T i} (h : Poly Γ x)
    (hn : J (Γ.sub fun i => x i = []) (fun p => p.1) fun p => t p.1)
    (hf : J (Γ.ext (fun i => α i × List (α i)) fun i a => x i = a.1 :: a.2) (fun p => p.1)
      fun p => f p.1 p.2.1.1 p.2.1.2) : J Γ (fun i => i) fun i => (x i).casesOn (motive := fun _ => T i) (t i) (f i) :=
  listSplit hle hcond (F := fun i y => y.casesOn (motive := fun _ => T i) (t i) (f i)) h hn hf

theorem sum_elim {x : ∀ i, α i ⊕ γ i} {f : ∀ i, α i → T i} {g : ∀ i, γ i → T i} (h : Poly Γ x)
    (hf : J (Γ.ext α fun i a => x i = .inl a) (fun p => p.1) fun p => f p.1 p.2.1)
    (hg : J (Γ.ext γ fun i b => x i = .inr b) (fun p => p.1) fun p => g p.1 p.2.1) :
    J Γ (fun i => i) fun i => Sum.elim (f i) (g i) (x i) :=
  sumSplit hle hcond (F := fun i => Sum.elim (f i) (g i)) h hf hg

theorem option_elim {o : ∀ i, Option (α i)} {f : ∀ i, α i → T i} (h : Poly Γ o)
    (hn : J (Γ.sub fun i => o i = .none) (fun p => p.1) fun p => t p.1)
    (hf : J (Γ.ext α fun i a => o i = .some a) (fun p => p.1) fun p => f p.1 p.2.1) :
    J Γ (fun i => i) fun i => (o i).elim (t i) (f i) :=
  optionSplit hle hcond (F := fun i o => o.elim (t i) (f i)) h hn hf

/-! ## The two basic rules, for a judgment that is an instance of another one -/

omit hcond in
theorem Inherited.le (h : J Γ (fun i => i) t) {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) : J Δ φ fun j => t (φ j) :=
  hle h hφ

omit hle in
theorem Inherited.cond {R' : Γ.ι → Prop} {c : Γ.ι → BinaryTree} (hc : Computes Γ c)
    (hR : TellsApart c R R') (h : J (Γ.sub R) (fun p => p.1) fun p => t p.1)
    (h' : J (Γ.sub R') (fun p => p.1) fun p => t p.1) : J Γ (fun i => i) t := hcond hc hR h h'

attribute [local_rule] congr at_value of_retract weaken weakenSub cut feed feedSub feed₂ «at» extMono let_ share
  of_cover glue branch boolSplit sumSplit optionSplit listSplit

attribute [local_rule poly] dite ite cond_bool sumCases optionCases listCases sum_elim option_elim

end QL.Local
