/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Syntax
import Crypto.Util.ByRecursor

/-! # Renaming oracles, substituting code for calls -/

namespace Crypto.Asm

namespace Code

variable {Ω Ξ Ω' Ξ' : Type} {r : Role}

/-- What is put for a name: another name, or code for its calls. -/
public abbrev Replacement (Ω Ξ : Type) : Type 1 := Ω ⊕ (AOp → Code Ω Ξ)

by_recursor
/-- The code with `σ o` for the name `o` and `g o` for the coherent name `o`. Code cannot be handed on: a guest that
was handed such a name is not answered. -/
@[expose] public def subst (σ : Ω → Replacement Ω' Ξ') (g : Ξ → Ξ') : {r : Role} → Code Ω Ξ r → Code Ω' Ξ' r
  | _, .skip => .skip
  | _, .atom u => .atom u
  | _, .call o b => (σ o).elim .call id b
  | _, .qcall o b => .qcall (g o) b
  | _, .gate G bs => .gate G bs
  | _, .measure d b => .measure d b
  | _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr b =>
      .host wid emb A (fun o => (h o).subst σ g) (fun o => (hq o).subst σ g) fr b
  | _, .seq c₁ c₂ => .seq (c₁.subst σ g) (c₂.subst σ g)
  | _, .ite t c₁ c₂ => .ite t (c₁.subst σ g) (c₂.subst σ g)
  | _, .loop t c t' => .loop t (c.subst σ g) t'
  | _, .code c => .code (c.subst σ g)
  | _, .same o => (σ o).elim .same fun _ => .code .skip
  | _, .qsame o => .qsame (g o)

/-- The code with its oracle names renamed. -/
@[expose] public def mapNames (f : Ω → Ω') (g : Ξ → Ξ') : Code Ω Ξ r → Code Ω' Ξ' r := subst (fun o => .inl (f o)) g

/-- Code without oracle names, as code over any names. -/
public abbrev lift (c : Code Empty Empty) : Code Ω Ξ := c.mapNames nofun nofun

@[simp] public theorem size_mapNames (f : Ω → Ω') (g : Ξ → Ξ') (c : Code Ω Ξ r) : (c.mapNames f g).size = c.size := by
  induction c <;> simp_all [mapNames, subst, size]

@[simp] public theorem length_mapNames (f : Ω → Ω') (g : Ξ → Ξ') (c : Code Ω Ξ r) :
    (c.mapNames f g).length = c.length := by
  induction c <;> simp_all [mapNames, subst, length]

public theorem subst_subst {Ω'' Ξ'' : Type} (σ : Ω → Replacement Ω' Ξ') (g : Ξ → Ξ') (σ' : Ω' → Replacement Ω'' Ξ'')
    (g' : Ξ' → Ξ'') (c : Code Ω Ξ r) : (c.subst σ g).subst σ' g' =
      c.subst (fun o => (σ o).elim σ' fun k => .inr fun b => (k b).subst σ' g') (g' ∘ g) := by
  induction c
  case call o _ | same o => rw [subst, subst]; cases σ o <;> rfl
  all_goals simp [subst, *]

@[simp] public theorem mapNames_id (c : Code Ω Ξ r) : c.mapNames id id = c := by
  induction c <;> simp_all [mapNames, subst]

@[simp] public theorem subst_lift (σ : Ω → Replacement Ω' Ξ') (g : Ξ → Ξ') (c : Code Empty Empty) :
    (c.lift).subst σ g = c.lift :=
  (subst_subst ..).trans (congrArg₂ (c.subst · ·) (funext nofun) (funext nofun))

@[simp] public theorem avoids_mapNames {q : Prop} {n b : Ω' → Prop} (f : Ω → Ω') (g : Ξ → Ξ') {c : Code Ω Ξ r} :
    (c.mapNames f g).Avoids q n b ↔ c.Avoids q (n ∘ f) (b ∘ f) := by
  induction c generalizing q <;> simp_all [mapNames, subst]

public theorem Avoids.mapNames {q : Prop} {n b : Ω' → Prop} (f : Ω → Ω') (g : Ξ → Ξ') {c : Code Ω Ξ}
    (h : c.Avoids q (n ∘ f) (b ∘ f)) : (c.mapNames f g).Avoids q n b :=
  (avoids_mapNames f g).2 h

public theorem Classical.mapNames (f : Ω → Ω') (g : Ξ → Ξ') {c : Code Ω Ξ} (h : c.Classical) :
    (c.mapNames f g).Classical :=
  (avoids_mapNames f g).2 h

@[simp high] public theorem avoids_lift {q : Prop} {n b : Ω → Prop} {c : Code Empty Empty} :
    (c.lift : Code Ω Ξ).Avoids q n b ↔ c.Avoids q ⊥ :=
  (avoids_mapNames ..).trans (by rw [Subsingleton.elim (n ∘ _) ⊥, Subsingleton.elim (b ∘ _) ⊥])

@[simp] public theorem avoids_of_isEmpty [IsEmpty Ω] (c : Code Ω Ξ r) (n : Ω → Prop) {b} : c.Avoids False n b :=
  c.avoids_bot.mono id isEmptyElim isEmptyElim

end Code

/-! ## A program plugged in at a marker -/

/-- What surrounds a hosted program: the widths and the bindings of its names, and its frame. -/
public structure Site (Ω Ξ Ω' Ξ' : Type) : Type 1 where
  wid : Ω' → AOp × AOp
  emb : Ξ' → Ω'
  h : Ω' → Code Ω Ξ (.binding false)
  hq : Ξ' → Code Ω Ξ (.binding true)
  frame : Frame

variable {Ω Ξ Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] (s : Site Ω Ξ Ω' Ξ')

/-- Run `A` at the site, on the input at `b`. -/
public abbrev Site.run (A : Prog Ω' Ξ') (b : AOp) : Code Ω Ξ := .host s.wid s.emb A s.h s.hq s.frame b

/-- The body with `A` run wherever it calls the marker. -/
@[expose] public def Code.plug {r : Role} (body : Code (Ω ⊕ Fin 1) Ξ r) (A : Prog Ω' Ξ') : Code Ω Ξ r :=
  body.subst (Sum.map id fun _ => s.run A) id

@[simp] public theorem Code.plug_skip (A : Prog Ω' Ξ') : Code.skip.plug s A = .skip := rfl

@[simp] public theorem Code.plug_seq (c₁ c₂ : Code (Ω ⊕ Fin 1) Ξ) (A : Prog Ω' Ξ') :
    (c₁.seq c₂).plug s A = (c₁.plug s A).seq (c₂.plug s A) := rfl

@[simp] public theorem Code.plug_marker (j : Fin 1) (b : AOp) (A : Prog Ω' Ξ') :
    (Code.call (.inr j) b).plug s A = s.run A b := rfl

@[simp] public theorem Code.plug_lift (c : Code Empty Empty) (A : Prog Ω' Ξ') : c.lift.plug s A = c.lift :=
  subst_lift ..

@[simp] public theorem Code.plug_mapNames (c : Code Ω Ξ) (A : Prog Ω' Ξ') : (c.mapNames .inl id).plug s A = c :=
  (subst_subst ..).trans c.mapNames_id

end Crypto.Asm
