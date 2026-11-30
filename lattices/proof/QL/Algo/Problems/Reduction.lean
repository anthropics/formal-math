/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
public import QL.Algo.Problems.DetClose
public import QL.Algo.Problems.Log
public import QL.Given.Programs.Stopped
public import QL.Algo.Lattice.Basis.Solve

/-! # Probabilistic reductions between search problems and their composition -/

public section

namespace QL.Common

open Alg

/-- `r` reduces `A` to `B`. On the inputs in `okA` it takes polynomial time and asks in `okB`, whatever the answers
(read up to `bd`) are. With a solver for `B` (probability `p`, states of a type in `Ω`) it solves `A` with
probability `q`. -/
structure Reduction (Γ : Ctx) {I J V W : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (J i)] [∀ i, Enc (V i)]
    [∀ i, Enc (W i)] (A : ∀ i, Search (I i) fun _ => V i) (B : ∀ i, Search (J i) fun _ => W i) (bd : ∀ i, J i → ℕ)
    (r : ∀ i, I i → Alg (Ask (J i) fun _ => W i) (Option (V i))) (okA : ∀ i, I i → Prop := fun i => (A i).IsInstance)
    (okB : ∀ i, J i → Prop := fun i => (B i).IsInstance) (Ω : Type → Prop := ⊤) (p q : Γ.ι → ℝ := fun _ => 2 / 3) :
    Prop where
  brisk : Brisk (Γ.ext I okA) (fun z => askAns (bd z.1)) fun z => r z.1 z.2.1
  asks : ∀ i x, okA i x → ∀ ans, (r i x).Asks ans (Sum.elim ⊤ (okB i))
  wins : ∀ i x, (A i).IsInstance x → Rarely (r i x) (RandomFunction.clip (bd i) '' {𝒪 | 𝒪.Solves (B i) (p i)})
    (fun o => ¬∃ y ∈ o, (A i).IsSolution x y) (1 - q i) Ω
  valid : ∀ i x, (A i).IsInstance x → okA i x := by exact fun _ _ => id

namespace Reduction

variable {Γ : Ctx} {I I' J K V V' W X : Γ.ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (I' i)] [∀ i, Enc (J i)] [∀ i, Enc (K i)]
  [∀ i, Enc (V i)] [∀ i, Enc (V' i)] [∀ i, Enc (W i)] [∀ i, Enc (X i)] {A : ∀ i, Search (I i) fun _ => V i}
  {A' : ∀ i, Search (I' i) fun _ => V' i} {B : ∀ i, Search (J i) fun _ => W i} {C : ∀ i, Search (K i) fun _ => X i}
  {bd : ∀ i, J i → ℕ} {bd' : ∀ i, K i → ℕ} {r : ∀ i, I i → Alg (Ask (J i) fun _ => W i) (Option (V i))}
  {s : ∀ i, J i → Alg (Ask (K i) fun _ => X i) (Option (W i))} {okA : ∀ i, I i → Prop} {okB : ∀ i, J i → Prop}
  {okC : ∀ i, K i → Prop} {Ω : Type → Prop} {p p' q : Γ.ι → ℝ}

theorem call (hr : Reduction Γ A B bd r okA okB Ω p q) {Δ : Ctx} {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) {x : ∀ j, I (φ j)}
    (hx : Poly Δ x) (ok : ∀ j, okA (φ j) (x j)) : Brisk Δ (fun j => askAns (bd (φ j))) fun j => r (φ j) (x j) :=
  hr.brisk.le (hφ.cut hx ok)

theorem fast [∀ i, Dec (W i)] (h : Reduction Γ A B bd r okA okB Ω p q) (read : Readable Γ (fun i _ => W i) bd okB)
    {x : ∀ i, I i} (hx : Poly Γ x) (ok : ∀ i, okA i (x i)) : Fast Γ bd fun i => r i (x i) :=
  .of_brisk (h.call .refl hx ok) read fun i y asked => h.asks i _ (ok i) _ (.inr y) asked

/-- With a stateless solver. -/
theorem prob (hr : Reduction Γ A B bd r okA okB Ω p q) (i) (𝒪 : RandomFunction (J i) fun _ => W i)
    (h : 𝒪.Solves (B i) (p i)) (x) (hx : (A i).IsInstance x) (one : Ω Unit := by first | trivial | infer_instance) :
    ((r i x).prob (askLaws (bd i) 𝒪.spec) fun o => ¬∃ y ∈ o, (A i).IsSolution x y) ≤ .ofReal (1 - q i) :=
  askLaws_spec_eq_add (bd := bd i) 𝒪 ▸ (hr.wins i x hx).prob ⟨𝒪, h, rfl⟩ one

/-- Composition. -/
theorem comp (hr : Reduction Γ A B bd r okA okB Ω p q) (hs : Reduction Γ B C bd' s okB okC Ω p' p)
    (bound : PolyU (Γ.ext J okB) fun z => bd z.1 z.2.1) (hp : ∀ i, p i ≤ 1 := by exact fun _ => by norm_num) :
    Reduction Γ A C bd' (fun i x => (r i x).via (bd i) (s i)) okA okC Ω p' q where
  brisk :=
    have asked : ((Γ.ext I okA).ext _ fun z y => (r z.1 z.2.1).Asked (askAns (bd z.1)) (.inr y)).Le (Γ.ext J okB)
        fun z => ⟨z.1.1, z.2.1, hr.asks _ _ z.1.2.2 _ (.inr z.2.1) z.2.2⟩ := Ctx.Le.refl.ext.ext.cut .var _
    hr.brisk.via_ask quick_ask (bound.le asked) (hs.brisk.le asked)
  asks i x hx ans := Asks.via asks_toss fun y asked => hs.asks i y (hr.asks i x hx _ (.inr y) asked) ans
  wins i x hx := by
    obtain ⟨_, _, events⟩ := hs.brisk.events
    exact (hr.wins i x hx).via (hp i) (hr.asks i x (hr.valid i x hx) _) (fun y hy => ⟨_, events ⟨i, y, hy⟩⟩)
      fun y hy => ⟨hs.valid i y hy, hs.wins i y hy⟩
  valid := hr.valid

/-! ## Time and queries on instances only -/

/-- No oracle is needed. -/
theorem pure {f : ∀ i, I i → V i} (hf : Poly (Γ.ext I fun i => (A i).IsInstance) fun p => f p.1 p.2.1)
    (sol : ∀ i x, (A i).IsInstance x → (A i).IsSolution x (f i x)) :
    Reduction Γ A B bd fun i x => .pure (some (f i x)) where
  brisk := .pure hf.some
  asks _ _ _ _ := .pure
  wins i x hx := .pure fun e => e ⟨_, rfl, sol i x hx⟩

/-- A case distinction on the parameters. -/
theorem ite {T : Γ.ι → Prop} [∀ i, Decidable (T i)] (hT : Poly Γ T)
    {r' : ∀ i, I i → Alg (Ask (J i) fun _ => W i) (Option (V i))}
    (h : Reduction (Γ.sub T) (fun p => A p.1) (fun p => B p.1) (fun p => bd p.1) fun p => r p.1)
    (h' : Reduction (Γ.sub fun i => ¬T i) (fun p => A p.1) (fun p => B p.1) (fun p => bd p.1) fun p => r' p.1) :
    Reduction Γ A B bd fun i x => if T i then r i x else r' i x where
  brisk := .ite hT.weaken (h.call (Ctx.Le.refl.ext.sub.toSub fun p => p.2) Poly.var.weakenSub fun p => p.1.2.2)
    (h'.call (Ctx.Le.refl.ext.sub.toSub fun p => p.2) Poly.var.weakenSub fun p => p.1.2.2)
  asks i x hx ans := by
    split
    · exact h.asks ⟨i, ‹_›⟩ x hx ans
    · exact h'.asks ⟨i, ‹_›⟩ x hx ans
  wins i x hx := by
    split
    · exact h.wins ⟨i, ‹_›⟩ x hx
    · exact h'.wins ⟨i, ‹_›⟩ x hx

/-- The instance is mapped by `f`, the solution by `h`. -/
theorem post (hr : Reduction Γ A B bd r) {f : ∀ i, I' i → I i} {h : ∀ i, I' i → V i → Option (V' i)}
    (hf : Poly (Γ.ext I' fun i => (A' i).IsInstance) fun p => f p.1 p.2.1)
    (hh : Poly ((Γ.ext I' fun i => (A' i).IsInstance).all fun p => V p.1) fun p => h p.1.1 p.1.2.1 p.2.1)
    (inst : ∀ i x, (A' i).IsInstance x → (A i).IsInstance (f i x))
    (sol : ∀ i x y, (A' i).IsInstance x → (A i).IsSolution (f i x) y → ∃ z ∈ h i x y, (A' i).IsSolution x z) :
    Reduction Γ A' B bd fun i x => (r i (f i x)).bind fun o => .pure (o.bind (h i x)) where
  brisk := (hr.call Ctx.Le.refl.ext hf fun p => inst _ _ p.2.2).bind
    (.pure (.option_bind .var (hh.le Ctx.Le.refl.ext.all)))
  asks i x hx ans := (hr.asks i _ (inst i x hx) ans).bind fun _ _ => .pure
  wins i x hx := by
    refine (hr.wins i _ (inst i x hx)).map fun _ => mt ?_
    rintro ⟨y, rfl, hy⟩
    exact sol i x y hx hy

/-- The same; the solution is recorded. -/
theorem select (hr : Reduction Γ A B bd r) {l : List ℕ} {f : ∀ i, I' i → I i} {h : ∀ i, I' i → V i → Option (V' i)}
    (hf : Poly (Γ.ext I' fun i => (A' i).IsInstance) fun p => f p.1 p.2.1)
    (hh : Poly ((Γ.ext I' fun i => (A' i).IsInstance).all fun p => V p.1) fun p => h p.1.1 p.1.2.1 p.2.1)
    (inst : ∀ i x, (A' i).IsInstance x → (A i).IsInstance (f i x))
    (sol : ∀ i x y, (A' i).IsInstance x → (A i).IsSolution (f i x) y → ∃ z ∈ h i x y, (A' i).IsSolution x z) :
    Reduction Γ A' B bd fun i x => (r i (f i x)).bind fun o => .step l (o.bind (h i x)) where
  brisk := (hr.call Ctx.Le.refl.ext hf fun p => inst _ _ p.2.2).bind
    (.step _ (.option_bind .var (hh.le Ctx.Le.refl.ext.all)))
  asks i x hx ans := (hr.asks i _ (inst i x hx) ans).bind fun _ _ => .step
  wins := (hr.post hf hh inst sol).wins

/-- An easier problem, a better solver. -/
theorem mono {A' : ∀ i, Search (I i) fun _ => V i} {B' : ∀ i, Search (J i) fun _ => W i}
    (hr : Reduction Γ A B bd r) (hA : ∀ i, (A' i).Sub (A i)) (hB : ∀ i, (B i).Sub (B' i)) :
    Reduction Γ A' B' bd r where
  brisk := hr.call Ctx.Le.refl.ext .var fun p => (hA _ _ p.2.2).1
  asks i x hx ans := (hr.asks i x (hA i x hx).1 ans).mono fun | .inl _, _ => trivial | .inr q, h => (hB i q h).1
  wins i x hx := (hr.wins i x (hA i x hx).1).mono (Set.image_mono fun _ h => RandomFunction.Solves.of_sub h (hB i))
    fun _ => mt fun ⟨y, hy, s⟩ => ⟨y, hy, (hA i x hx).2 y s⟩

/-- An easier problem. -/
theorem of_sub {A' : ∀ i, Search (I i) fun _ => V i} (hr : Reduction Γ A B bd r) (hA : ∀ i, (A' i).Sub (A i)) :
    Reduction Γ A' B bd r :=
  hr.mono hA fun _ => .refl _

end Reduction

end QL.Common
