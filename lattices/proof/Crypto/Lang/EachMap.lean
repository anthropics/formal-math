/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Laws
public meta import Crypto.Lang.Tactic
public import Crypto.Util.Foldl

/-! # Loops with independent rounds are maps -/

namespace Crypto.Lang

variable {Ω Ξ : Type} {Θ : QSig Ω Ξ} {R W R' W' : Ctx} {Q Q' : List Shape} {n : ℕ} {r : R.Val} {w : W.Val} {k : Kind}

attribute [side] PlaceArg.whole PlaceArg.fix PlaceArg.cur Walk.whole Walk.kind

/-- It is a cursor. -/
@[expose, simp, side] public def Walk.IsCursor {k₀ : Kind} : {k : Kind} → Walk R W n k₀ k → Prop
  | _, fix _ => False
  | _, cur .. => True

/-- The writable cells the argument ranges over in all rounds, if any. -/
@[expose, simp, side] public def ReadArg.range (r : R.Val) (w : W.Val) : {k : Kind} → ReadArg R W n k → Option Span
  | _, fix p => p.span r w
  | _, inW a => some (a.whole.span r w)
  | _, inR _ | _, index .. => none

/-- Write the values `x i` of all rounds to the vector under the cursor. -/
@[expose, simp, den] public def PlaceArg.scatter (r : R.Val) (w₀ w : W.Val) :
    {k : Kind} → WriteArg R W n k → (Fin n → k.Val) → W.Val
  | _, ⟨_, .fix _⟩, _ => w
  | _, ⟨v, .cur up p _⟩, x => (Place.mk v p).put r w₀ w fun j => x (dir up j)

/-- Write the values `x i` of all rounds to the vectors under the cursors. -/
@[expose, simp, den] public def Args.scatter (r : R.Val) (w₀ : W.Val) :
    {Γ : Ctx} → Args (WriteArg R W n) Γ → (Fin n → Γ.Val) → W.Val → W.Val
  | _, nil, _, w => w
  | _, cons a σ, x, w => σ.scatter r w₀ (fun i => (x i).2) (a.scatter r w₀ w fun i => (x i).1)

/-- The loop writes through cursors only, to vectors apart from each other and from its reads. -/
@[expose, simp, side] public def LoopArgs.Independent (σ : LoopArgs R W Q n R' W' Q') (r : R.Val) (w : W.Val) : Prop :=
  (∀ c ∈ σ.w.toList (·.walk.IsCursor), c) ∧ (σ.w.toList (·.whole.span r w)).Pairwise Span.Apart ∧
    ∀ a ∈ σ.r.toList (ReadArg.range r w), ∀ b ∈ σ.w.toList (·.whole.span r w), ∀ a' ∈ a, a'.Apart b

@[simp] public theorem dir_dir (up : Bool) (i : Fin n) : dir up (dir up i) = i := by cases up <;> simp

theorem PlaceArg.range_has (a : WriteArg R W n k) {t : Fin n} {i j : ℕ} (h : ((a.at t).span r w).Has i j) :
    (a.whole.span r w).Has i j := by
  obtain ⟨v, _ | @⟨s, up, p, z⟩⟩ := a
  · exact h
  · have := elem_end_le (dir up t).2 s.size
    simp [Span.Has, -dir] at h ⊢
    omega

theorem PlaceArg.round_eq (a : WriteArg R W n k) (ha : a.walk.IsCursor) {t t' : Fin n} {i j : ℕ}
    (h : ((a.at t).span r w).Has i j) (h' : ((a.at t').span r w).Has i j) : t = t' := by
  obtain ⟨v, _ | @⟨s, up, p, z⟩⟩ := a
  · cases ha
  simp [Span.Has, -dir] at h h'
  rw [← dir_dir up t, ← dir_dir up t']
  congr 1
  rcases lt_trichotomy (dir up t) (dir up t') with e | e | e
  · have := elem_end_le (Fin.lt_def.1 e) s.size; omega
  · exact e
  · have := elem_end_le (Fin.lt_def.1 e) s.size; omega

theorem PlaceArg.exists_round (a : WriteArg R W n k) (ha : a.walk.IsCursor) {i j : ℕ}
    (h : (a.whole.span r w).Has i j) : ∃ t, ((a.at t).span r w).Has i j := by
  obtain ⟨v, _ | @⟨s, up, p, z⟩⟩ := a
  · cases ha
  simp [Span.Has] at h
  have hs : 0 < s.size := Nat.pos_of_mul_pos_left (a := n) (by omega)
  have := Nat.div_add_mod' (j - p.offset r w) s.size
  have := Nat.mod_lt (j - p.offset r w) hs
  refine ⟨dir up ⟨(j - p.offset r w) / s.size, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)⟩, ?_⟩
  simp [Span.Has, -dir]
  omega

theorem ReadArg.get_congr (a : ReadArg R W n k) (t : Fin n) {y y' : W.Val}
    (h : ∀ i, ∀ j < W.sizeAt i, (∃ b ∈ a.range r w, b.Has i j) → Ctx.flat y i j = Ctx.flat y' i j) :
    (a.at t).get r w y = (a.at t).get r w y' := by
  cases a with
  | fix p => cases p <;> first | rfl | exact Place.get_congr _ fun _ _ hj has => h _ _ hj ⟨_, rfl, has⟩
  | inW a => exact Place.get_congr _ fun _ _ hj has => h _ _ hj ⟨_, rfl, a.range_has has⟩
  | _ => rfl

theorem Args.flat_scatter_outside (σ : Args (WriteArg R W n) W') (x : Fin n → W'.Val) (y : W.Val) {i j : ℕ}
    (hj : j < W.sizeAt i) (h : ∀ k (v : Var W' k), ¬((σ.get v).whole.span r w).Has i j) :
    Ctx.flat (σ.scatter r w x y) i j = Ctx.flat y i j := by
  induction σ generalizing y with
  | nil => rfl
  | cons a σ ih =>
    rw [scatter, ih _ _ fun k v => h k (.s v)]
    obtain ⟨v, _ | ⟨up, p, z⟩⟩ := a
    exacts [rfl, ((Place.mk v p).flat_put _ _ hj).trans (ite_eq_right (h _ .z))]

theorem Args.get_scatter (σ : Args (WriteArg R W n) W') (hc : ∀ c ∈ σ.toList (·.walk.IsCursor), c)
    (h : (σ.toList (·.whole.span r w)).Pairwise Span.Apart) (x : Fin n → W'.Val) (y : W.Val) (v : Var W' k)
    (t : Fin n) : ((σ.get v).at t).get r w (σ.scatter r w x y) = v.get (x t) := by
  induction σ generalizing y with
  | nil => cases v
  | cons a σ ih =>
    rw [toList, List.pairwise_cons] at h
    cases v with
    | s v => exact ih (fun c h => hc c (.tail _ h)) h.2 _ _ v
    | z =>
      refine ((a.at t).get_congr fun i j hj has => σ.flat_scatter_outside _ _ hj fun _ v hv => ?_).trans ?_
      · have ha := a.range_has has
        have := h.1 _ (σ.mem_toList.2 ⟨_, v, rfl⟩)
        simp only [Span.Apart, Span.Has] at this hv ha; omega
      · obtain ⟨v, _ | ⟨up, p, z⟩⟩ := a
        · exact (hc _ (.head _)).elim
        · exact (congrFun ((Place.mk v p).get_put y _) (dir up t)).trans (by rw [dir_dir]; rfl)

namespace LoopArgs.Independent

variable {σ : LoopArgs R W Q n R' W' Q'} (hσ : σ.Independent r w)
include hσ

theorem isCursor (v : Var W' k) : (σ.w.get v).walk.IsCursor := hσ.1 _ (σ.w.mem_toList.2 ⟨_, v, rfl⟩)

/-- A cell is written in one round only. -/
theorem round_eq {k' : Kind} {v : Var W' k} {v' : Var W' k'} {t t' : Fin n} {i j : ℕ}
    (h : (((σ.w.get v).at t).span r w).Has i j) (h' : (((σ.w.get v').at t').span r w).Has i j) : t = t' := by
  by_cases e : v.ix = v'.ix
  · obtain ⟨rfl, rfl⟩ := v.eq_of_ix_eq v' e; exact PlaceArg.round_eq _ (hσ.isCursor v) h h'
  · have := σ.w.pairwise_get (fun _ _ => Span.Apart.symm) hσ.2.1 v v' e
    have := PlaceArg.range_has _ h; have := PlaceArg.range_has _ h'
    simp only [Span.Apart, Span.Has] at *; omega

omit hσ in
variable (σ r w) in
/-- The rounds before `m` have written `X` to their cells and nothing else. -/
structure Written (X : Fin n → W'.Val) (m : ℕ) (y : W.Val) : Prop where
  inside : ∀ k (v : Var W' k) (t : Fin n), t < m → ((σ.w.get v).at t).get r w y = v.get (X t)
  outside : ∀ i, ∀ j < W.sizeAt i,
    (∀ k (v : Var W' k) (t : Fin n), t < m → ¬(((σ.w.get v).at t).span r w).Has i j) → Ctx.flat y i j = Ctx.flat w i j

variable {X : Fin n → W'.Val} {y : W.Val}

/-- Round `m` finds its arguments as they were before the loop. -/
theorem args_eq {m : Fin n} (h : Written r w σ X m y) :
    (σ.at m).r.val (Src.get r w y) = (σ.at m).r.val (Src.get r w w) ∧
      (σ.at m).w.val (Place.get r w y) = (σ.at m).w.val (Place.get r w w) := by
  have ext {Γ : Ctx} {x y : Γ.Val} (h : ∀ k (v : Var Γ k), v.get x = v.get y) : x = y :=
    Ctx.ext_flat fun i j hj => by obtain ⟨_, v, rfl, -⟩ := Ctx.exists_var hj; rw [← v.flat_get, h, v.flat_get]
  refine ⟨ext fun _ v => ?_, ext fun _ v => ?_⟩ <;> simp only [Args.get_val, at_r, at_w, Args.get_map]
  · refine ReadArg.get_congr _ _ fun i j hj ⟨b, hb, has⟩ => h.outside i j hj fun _ v' t _ h' => ?_
    have := hσ.2.2 _ (σ.r.mem_toList.2 ⟨_, v, rfl⟩) _ (σ.w.mem_toList.2 ⟨_, v', rfl⟩) b hb
    have := PlaceArg.range_has _ h'
    simp only [Span.Apart, Span.Has] at *; omega
  · exact Place.get_congr _ fun i j hj has => h.outside i j hj fun _ _ t ht h' =>
      absurd (hσ.round_eq has h' ▸ ht) (lt_irrefl _)

theorem written_succ {m : Fin n} (apart : (σ.at m).Apart r w) (h : Written r w σ X m y) :
    Written r w σ X (m + 1) ((σ.at m).w.put r w (X m) y) where
  inside _ v t ht := by
    obtain rfl | e := eq_or_ne t m
    · simpa only [at_w, Args.get_map] using (σ.at t).w.get_put apart.1 (X t) y v
    · refine (Place.get_congr _ fun i j hj has => Args.flat_put_outside _ _ _ hj fun _ v' h' =>
        e (hσ.round_eq (v' := v') has ?_)).trans (h.inside _ v t (by have := Fin.val_ne_of_ne e; omega))
      simpa only [at_w, Args.get_map] using h'
  outside i j hj free := by
    rw [Args.flat_put_outside _ _ _ hj fun k v => by
      simpa only [at_w, Args.get_map] using free k v m (Nat.lt_succ_self _)]
    exact h.outside i j hj fun k v t ht => free k v t (Nat.lt_succ_of_lt ht)

theorem eq_scatter (h : Written r w σ X n y) : y = σ.w.scatter r w X w := by
  refine Ctx.ext_flat fun i j hj => ?_
  by_cases e : ∃ k, ∃ v : Var W' k, ((σ.w.get v).whole.span r w).Has i j
  · obtain ⟨_, v, e⟩ := e
    obtain ⟨t, rfl, lo, hi⟩ := PlaceArg.exists_round _ (hσ.isCursor v) e
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le lo
    have hj := Nat.lt_of_add_lt_add_left hi
    exact (Place.flat_get _ _ hj).symm.trans <| (congrArg (Kind.flat _ · j)
      ((h.inside _ v t t.2).trans (σ.w.get_scatter hσ.1 hσ.2.1 X w v t).symm)).trans (Place.flat_get _ _ hj)
  · rw [σ.w.flat_scatter_outside _ _ hj fun k v h => e ⟨k, v, h⟩]
    exact h.outside i j hj fun k v t _ h => e ⟨k, v, PlaceArg.range_has _ h⟩

end LoopArgs.Independent

/-- The value itself, written `()` for a size. -/
@[expose, den] public def Kind.canon : (k : Kind) → k.Val → k.Val
  | data _, x | idx _, x => x
  | nat _, _ => ()

/-- A value of a context, written out as a tuple. -/
@[expose, den] public def Ctx.tuple : (Γ : Ctx) → Γ.Val → Γ.Val
  | [], _ => ()
  | k :: Γ, x => (k.canon x.1, tuple Γ x.2)

public theorem Ctx.tuple_eq (Γ : Ctx) (x : Γ.Val) : Γ.tuple x = x := by
  induction Γ with
  | nil => rfl
  | cons k _ ih => exact Prod.ext (by cases k <;> rfl) (ih _)

/-- Independent rounds without effects all act on the state before the loop. -/
public theorem Stmt.den_each_map (c : Sz R W n) (σ : LoopArgs R W Q n R' W' Q') (h) (s : Stmt Θ R' W' Q')
    {g : R'.Val → W'.Val → W'.Val} (hs : ∀ r w, ⟦s⟧ (R'.tuple r) (W'.tuple w) = .done (g r w))
    (hσ : σ.Independent r w) : ⟦each c σ h s⟧ r w = .done (σ.w.scatter r w
      (fun t => g ((σ.at t).r.val (Src.get r w w)) ((σ.at t).w.val (Place.get r w w))) w) := by
  simp only [Ctx.tuple_eq] at hs
  simp only [den_each, Actuals.run, hs, Comp.rename_done, ITree.map_done, forM_done]
  refine congrArg _ (hσ.eq_scatter (foldl_inv (LoopArgs.Independent.Written r w σ _) ⟨by simp, by simp⟩
    fun m y written => ?_))
  rw [(hσ.args_eq written).1, (hσ.args_eq written).2]
  exact hσ.written_succ (h r w m) written

public section

open Lean Meta Simp in
/-- Evaluates a loop as a map if its body evaluates to a value and its rounds are independent. -/
simproc_decl eachMap (Stmt.den _ _ _) := fun e => do
  unless e.isAppOfArity ``Stmt.den 9 do return .continue
  let s := e.appFn!.appFn!.appArg!
  let some name := s.getAppFn.constName? | return .continue
  let s ← if (← Simp.getSimpTheorems).isDeclToUnfold name then
    (·.getD s) <$> unfoldDefinition? s (ignoreTransparency := true) else pure s
  let_expr Stmt.each _ _ _ _ _ _ _ _ wires _ _ σ _ body stop := s | return .continue
  -- A loop that is left early, on wires, with a call in its text or with an accumulator is not a map.
  if stop.isAppOf ``some || wires.isAppOf ``List.cons || (body.find? (·.isAppOf ``Stmt.call)).isSome then
    return .continue
  let accumulates := match_expr σ with
    | LoopArgs.mk _ _ _ _ _ _ _ _ written _ => (written.find? (·.isAppOf ``Walk.fix)).isSome
    | _ => false
  if accumulates then return .continue
  let thm ← mkConstWithFreshMVarLevels ``Stmt.den_each_map
  let (xs, _, eq) ← forallMetaTelescope (← inferType thm)
  let some (_, lhs, rhs) := eq.eq? | return .continue
  unless ← withDefault (isDefEq lhs e) do return .continue
  let hσ := xs.back!
  let hs := xs[xs.size - 2]!
  let g := xs[xs.size - 3]!
  let tac := Elab.Tactic.withoutRecover (Elab.Tactic.evalTactic (← `(tactic| side_condition)))
  try discard (Elab.Tactic.run hσ.mvarId! tac).run' catch _ => return .continue
  let some (val, pf) ← forallTelescope (← instantiateMVars (← inferType hs)) fun ys body => do
      let res ← simp body.appFn!.appArg!
      unless res.expr.isAppOfArity ``ITree.done 3 do return none
      return some (← mkLambdaFVars ys res.expr.appArg!, ← mkLambdaFVars ys (← res.getProof' body.appFn!.appArg!))
    | return .continue
  unless name == ``Stmt.each do recordSimpTheorem (.decl name)
  g.mvarId!.assign val
  hs.mvarId!.assign pf
  return .visit { expr := (← instantiateMVars rhs).headBeta, proof? := ← instantiateMVars (mkAppN thm xs) }

end

end Crypto.Lang
