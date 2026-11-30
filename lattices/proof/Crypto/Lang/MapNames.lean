/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Ops
import Crypto.Util.ByRecursor
import Crypto.Lang.Laws
public import Crypto.Lang.Tactic

/-! # Renaming the oracles of a statement -/

namespace Crypto.Lang

open ITree Crypto.Comp

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {R W : Ctx} {Q : List Shape}
  (φ : Θ.Hom Θ')

/-- The same code asking `φ o` where it asked `o`. -/
@[expose] public def Prim.mapNames (P : Prim Θ R W Q) : Prim Θ' R W Q where
  code E := (P.code E).mapNames φ.call φ.qcall
  den := P.den.map fun d r w => Comp.mapNames φ (d r w)
  cost E A p := P.cost E A (φ.prices p)
  calls p := P.calls (φ.prices p)
  stack := P.stack
  hosted := P.hosted
  ancillas := P.ancillas
  realizes E A p wd C r w h := by
    rw [Erased.map_out, place, ← mapNames_rename]; exact (P.realizes E A _ wd C r w h).mapNames φ
  behaves r w := by rw [Erased.map_out]; exact (P.behaves r w).mapNames φ
  avoids E := .mapNames _ _ (P.avoids E)
  work := P.work
  peak := P.peak
  cost_le E A _ := P.cost_le E A _

namespace Stmt

by_recursor
/-- The statement asking `φ o` where it asked `o`. -/
@[expose] public def mapNames : {R W : Ctx} → {Q : List Shape} → Stmt Θ R W Q → Stmt Θ' R W Q
  | _, _, _, skip => skip
  | _, _, _, seq s t => seq s.mapNames t.mapNames
  | _, _, _, set p e => set p e
  | _, _, _, ite c s t => ite c s.mapNames t.mapNames
  | _, _, _, narrow z s t => narrow z s.mapNames t.mapNames
  | _, _, _, letR e s => letR e s.mapNames
  | _, _, _, letW e s => letW e s.mapNames
  | _, _, _, invoke σ h s => invoke σ h s.mapNames
  | _, _, _, each c σ h s stop => each c σ h s.mapNames stop
  | _, _, _, call o p ha hb za zb =>
    call (φ.call o) p (φ.inW_eq o ▸ ha) (φ.outW_eq o ▸ hb) (za.cast (φ.inW_eq o)) (zb.cast (φ.outW_eq o))
  | _, _, _, gate g q h => gate g q h
  | _, _, _, qcall o q h pos => qcall (φ.qcall o) q (φ.block_eq o ▸ h) pos
  | _, _, _, measure p q => measure p q
  | _, _, _, fresh s z pos h t => fresh s z pos h t.mapNames
  | _, _, _, prim P => prim (P.mapNames φ)
termination_by structural _ _ _ s => s

variable (S : Stmt Θ R W Q)

@[simp, den] public theorem den_mapNames (r : R.Val) (w : W.Val) :
    ⟦S.mapNames φ⟧ r w = Comp.mapNames φ (⟦S⟧ r w) := by
  have run {R W R' W' Q Q'} (σ : Actuals R W Q R' W' Q') (d : R'.Val → W'.Val → Comp Θ W'.Val) (r w₀ w) :
      σ.run (fun r w => Comp.mapNames φ (d r w)) r w₀ w = Comp.mapNames φ (σ.run d r w₀ w) := by
    simp only [Actuals.run, mapNames_map, mapNames_rename]
  induction S with
  | seq s t ih ih' => simp only [mapNames, den_seq, mapNames_bind, ih, funext (ih' r)]
  | ite c s t ih ih' => simp only [mapNames, den_ite, ih, ih', apply_ite (Comp.mapNames φ)]
  | narrow z s t ih ih' => simp only [mapNames, den_narrow, ih, ih', apply_dite (Comp.mapNames φ)]
  | letR e s ih => exact ih ..
  | letW e s ih => simp only [mapNames, den_letW, ih, mapNames_map]
  | invoke σ _ s ih => rw [mapNames, den_invoke, funext₂ ih, run, den_invoke]
  | each c σ _ s stop ih =>
    cases stop <;> simp only [mapNames, den_each, den_eachUntil, funext₂ ih, run, mapNames_forM, mapNames_forUntil]
  | call o p => simp only [mapNames, den_call, Comp.mapNames, wordsOfBits_cast, cast_bitsOfWords]
  | fresh s _ _ _ t ih =>
    simp only [mapNames, den_fresh, withFresh, ih, mapNames_bind, mapNames_rename, mapNames_alloc, mapNames_free,
      mapNames_done]
  | prim P => simp only [mapNames, den_prim, Prim.mapNames, Erased.map_out]
  | _ => rfl

@[simp, static] public theorem calls_mapNames (p : Prices Ω' Ξ') : (S.mapNames φ).calls p = S.calls (φ.prices p) := by
  induction S <;> simp only [mapNames, calls, *] <;> rfl

theorem measures_mapNames : (S.mapNames φ).stack = S.stack ∧ (S.mapNames φ).hosted = S.hosted ∧
    (S.mapNames φ).peak = S.peak ∧ (S.mapNames φ).ancillas = S.ancillas := by
  induction S <;> simp only [mapNames, stack, hosted, peak, ancillas, Prim.mapNames, and_self, *]

@[simp, static] public theorem stack_mapNames : (S.mapNames φ).stack = S.stack := (S.measures_mapNames φ).1

@[simp, static] public theorem peak_mapNames : (S.mapNames φ).peak = S.peak := (S.measures_mapNames φ).2.2.1

@[simp, static] public theorem ancillas_mapNames : (S.mapNames φ).ancillas = S.ancillas :=
  (S.measures_mapNames φ).2.2.2

@[simp] public theorem work_mapNames : (S.mapNames φ).work = S.work := by
  induction S with
  | qcall o => simp [mapNames, work, φ.a_eq, φ.b_eq]
  | prim => rfl
  | _ => simp only [mapNames, work, *]

@[simp, static] public theorem ops_mapNames : (S.mapNames φ).ops = S.ops := congrArg Asm.Work.ops (S.work_mapNames φ)

public theorem code_mapNames (E : Env) : (S.mapNames φ).code E = (S.code E).mapNames φ.call φ.qcall := by
  have block (b : Asm.Block) (c : Asm.Code Ω Ξ) :
      (b.andThen c).mapNames φ.call φ.qcall = b.andThen (c.mapNames φ.call φ.qcall) := b.subst_andThen ..
  have store {R W k} (e : Exp R W k) (E E' f a) :
      (e.store E E' f a : Asm.Code Ω Ξ).mapNames φ.call φ.qcall = e.store E E' f a := by
    unfold Exp.store; split <;> simp only [Slots.loop, Slots.loopUntil, block] <;>
      simp [Asm.Guard.ite, Asm.Guard.const, Asm.Code.mapNames, Asm.Code.subst]
  have guard (g : Asm.Guard) (c d : Asm.Code Ω Ξ) : (g.ite c d).mapNames φ.call φ.qcall =
      g.ite (c.mapNames φ.call φ.qcall) (d.mapNames φ.call φ.qcall) := by
    obtain ⟨_, t, pos⟩ := g
    cases pos <;> simp only [Asm.Guard.ite, block, Bool.false_eq_true, ↓reduceIte] <;> [cases d; cases c] <;>
      cases t <;> rfl
  unfold Asm.Code.mapNames at *
  induction S generalizing E <;> (try cases ‹Option _›) <;>
    simp [mapNames, code, Exp.declare, Slots.rounds, Slots.loop, Slots.loopUntil, freshCode, Asm.Code.alloc,
      Prim.mapNames, Asm.Code.subst, Asm.Code.mapNames, *]

@[code_rule] public theorem mapNames.code_congr {Θ₁ : QSig Ω Ξ} {Θ₁' : QSig Ω' Ξ'} {φ₁ : Θ₁.Hom Θ₁'} {R₁ W₁ Q₁}
    {T : Stmt Θ₁ R₁ W₁ Q₁} (h : S.code = T.code) (call : φ.call = φ₁.call) (qcall : φ.qcall = φ₁.qcall) :
    (S.mapNames φ).code = (T.mapNames φ₁).code := by
  funext E; rw [code_mapNames, code_mapNames, h, call, qcall]

end Stmt

end Crypto.Lang
