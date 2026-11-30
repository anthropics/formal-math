/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Basic
import Crypto.Util.ByRecursor
public import Crypto.Lang.Tactic

/-! # Rearranging the wires of a circuit

`C.subst σ` acts as the call of `C` on the wires `σ`, but is `C` itself with its wires replaced, so that nested
rearrangements leave one call at each leaf. `part` and `split` are calls: they compute an address once. -/

namespace Crypto.Lang

variable {Ω Ξ κ : Type} {Θ : QSig Ω Ξ} {R W : Ctx} {Q Q' Γ : List Shape} {s t a b : Shape} {n : ℕ}

/-! ## Variables as arguments -/

by_recursor
/-- The variables `σ` as read arguments. -/
@[expose, simp, den] public def Args.srcs : {Γ : Ctx} → Args (Var R) Γ → Args (Src R W) Γ
  | _, nil => nil
  | _, cons v σ => cons (.r (.var v)) σ.srcs

by_recursor
/-- The wires of the variables `σ`. -/
@[expose, simp, den] public def Args.wires : {Q' : List Shape} → Args (Var Q) Q' → Args (Wires R W Q) Q'
  | _, nil => nil
  | _, cons v σ => cons (.var v) σ.wires

/-- The classical variables passed on unchanged. -/
@[expose] public def Args.same (R : Ctx) : Args (Src R W) R := srcs (vars R)

/-! ## One more variable -/

/-- The same wires under one more variable. -/
public abbrev Wires.up (p : Wires R W Q s) : Wires R W (a :: Q) s := ⟨p.v.s, p.path⟩

section Up
variable (σ : Args (Wires R W Q) Q') {r : R.Val} {w : W.Val}

/-- The same wires under one more variable. -/
public abbrev Args.up : Args (Wires R W (a :: Q)) Q' := σ.map Wires.up

@[simp, den] public theorem Args.getBits_up (x : Basis (a :: Q)) : σ.up.getBits r w x = σ.getBits r w x.2 := by
  induction σ <;> simp [*]

@[simp, den] public theorem Args.putBits_up (x : Basis (a :: Q)) (y : Basis Q') :
    σ.up.putBits r w x y = (x.1, σ.putBits r w x.2 y) := by
  induction σ generalizing x <;> simp [*]

public theorem Args.spans_up : (σ.up (a := a)).toList (Wires.span r w) =
    (σ.toList (Wires.span r w)).map fun x => ⟨x.root + 1, x.lo, x.len⟩ := by
  induction σ <;> simp [*]

/-- Distinct wires stay distinct beside parts `l` of a new variable. -/
public theorem Args.Distinct.up {l : List Span} (h : σ.Distinct r w) (hl : l.Pairwise Span.Apart)
    (root : ∀ x ∈ l, x.root = 0) : (l ++ (σ.up (a := a)).toList (Wires.span r w)).Pairwise Span.Apart := by
  rw [spans_up, List.pairwise_append, List.pairwise_map]
  exact ⟨hl, h.imp (by simp), fun x hx y hy => .inl (by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; simp [root x hx])⟩

public theorem Args.Distinct.cons_up (h : σ.Distinct r w) : (cons (.var .z) (σ.up (a := a))).Distinct r w :=
  h.up (l := [_]) _ (by simp) (by simp)

theorem Args.wires_map_s (σ : Args (Var Q) Q') : (wires (σ.map .s) : Args (Wires R W (a :: Q)) Q') = σ.wires.up := by
  induction σ <;> simp [*]

end Up

/-! ## Variables passed on -/

namespace Args

theorem val_srcs {Γ : Ctx} (σ : Args (Var R) Γ) (r : R.Val) (w₀ w : W.Val) :
    σ.srcs.val (Src.get r w₀ w) = σ.val (·.get r) := by
  induction σ <;> simp [*]

theorem val_map_s {Γ : Ctx} {k : Kind} (σ : Args (Var R) Γ) (r : Ctx.Val (k :: R)) :
    (σ.map (B := Var (k :: R)) .s).val (·.get r) = σ.val (·.get r.2) := by
  induction σ <;> simp [*]

@[simp, den] public theorem val_same (r : R.Val) (w₀ w : W.Val) : (same R).val (Src.get r w₀ w) = r := by
  rw [same, val_srcs]; clear w₀ w
  induction R with
  | nil => rfl
  | cons k R ih => exact Prod.ext rfl ((val_map_s ..).trans (ih _))

variable {r : R.Val} {w : W.Val}

@[simp, den] public theorem getBits_map_s (σ : Args (Var Q) Q') (x : Basis (s :: Q)) :
    (wires (σ.map .s)).getBits r w x = (wires σ).getBits r w x.2 := by
  rw [wires_map_s, getBits_up]

@[simp, den] public theorem putBits_map_s (σ : Args (Var Q) Q') (x : Basis (s :: Q)) (y : Basis Q') :
    (wires (σ.map .s)).putBits r w x y = (x.1, (wires σ).putBits r w x.2 y) := by
  rw [wires_map_s, putBits_up]

@[simp, den] public theorem getBits_vars (x : Basis Q) : (wires (vars Q)).getBits r w x = x := by
  induction Q with
  | nil => rfl
  | cons s Q ih => exact Prod.ext rfl ((getBits_map_s ..).trans (ih _))

@[simp, den] public theorem putBits_vars (x y : Basis Q) : (wires (vars Q)).putBits r w x y = y := by
  induction Q with
  | nil => rfl
  | cons s Q ih => exact (putBits_map_s ..).trans (Prod.ext rfl (ih ..))

end Args

@[simp, den] public theorem Args.putBits_getBits (σ : Args (Wires R W Q) Q') (r w) (q : Basis Q) :
    σ.putBits r w q (σ.getBits r w q) = q := by
  induction σ <;> simp [*]

/-! ## Distinct wires -/

theorem Args.root_wires (σ : Args (Var Q) Q') (r : R.Val) (w : W.Val) :
    (σ.wires.toList (Wires.span r w)).map Span.root = σ.toList Var.ix := by
  induction σ <;> simp [*]

/-- Distinct variables have distinct wires. -/
public theorem Args.distinct_wires {σ : Args (Var Q) Q'} (h : (σ.toList Var.ix).Nodup) (r : R.Val) (w : W.Val) :
    σ.wires.Distinct r w :=
  (List.pairwise_map.1 (σ.root_wires r w ▸ h :)).imp .inl

@[simp] public theorem Args.toList_ix_map_s {Γ Γ' : List κ} {k : κ} (σ : Args (Var Γ) Γ') :
    (σ.map (B := Var (k :: Γ)) .s).toList Var.ix = (σ.toList Var.ix).map (· + 1) := by
  induction σ <;> simp [*]

@[simp] public theorem Args.toList_ix_vars (Γ : List κ) : (vars Γ).toList Var.ix = .range Γ.length := by
  induction Γ <;> simp [vars, List.range_succ_eq_map, *]

public theorem Args.nodup_tail {Γ : List κ} {k : κ} : ((tail k Γ).toList Var.ix).Nodup := by
  simpa using List.nodup_range.map (add_left_injective 1)

public theorem Args.Distinct.apart {R' : Ctx} {ρ : Args (Src R []) R'} {σ : Args (Wires R [] Q) Q'} {r w}
    (h : σ.Distinct r w) : (Actuals.mk ρ .nil σ).Apart r w :=
  ⟨.nil, h, by simp⟩

/-- Parts of the first variable are distinct from the other variables. -/
public theorem Args.distinct_tail {r : R.Val} {w : W.Val} {l : List Span} (h : l.Pairwise Span.Apart)
    (root : ∀ x ∈ l, x.root = 0) : (l ++ (tail s Q).wires.toList (Wires.span r w)).Pairwise Span.Apart :=
  wires_map_s (vars Q) ▸ Distinct.up _ (distinct_wires (by simp [List.nodup_range]) r w) h root

/-- The variables after the target and the garbage. -/
public abbrev Args.inputs (t G : Shape) (Q : List Shape) : Args (Wires R [] (t :: G :: Q)) Q := (vars Q).wires.up.up

/-- Wires within the target and the garbage are distinct from the other variables. -/
public theorem Args.distinct_inputs {G : Shape} {r w} {l : List Span} (h : l.Pairwise Span.Apart)
    (root : ∀ a ∈ l, a.root < 2) : (l ++ (inputs (R := R) t G Q).toList (Wires.span r w)).Pairwise Span.Apart := by
  refine List.pairwise_append.2 ⟨h, Distinct.up (l := []) _ (Distinct.up (l := []) _
    (distinct_wires (by simp [List.nodup_range]) r w) .nil nofun) .nil nofun, fun a ha b hb => ?_⟩
  obtain ⟨_, v, rfl⟩ := (mem_toList _).1 hb
  have := root a ha
  rw [get_map, get_map]
  exact .inl (by simp; omega)

/-- Proves that wires within the target and the garbage, followed by `Args.inputs`, are distinct. -/
scoped macro "distinct " l:term : term => `(fun r w => id (Args.distinct_inputs (l := $l)
  (by simp +zetaDelta [Nat.add_assoc]) (by simp +zetaDelta)))

/-! ## Substitution -/

section Subst
variable (σ : Args (Wires R W Γ) Q) {r : R.Val} {w : W.Val}

/-- The wires with the variable replaced by its entry of `σ`. -/
@[expose] public def Wires.subst (p : Wires R W Q s) : Wires R W Γ s :=
  ⟨(σ.get p.v).v, p.path.after (σ.get p.v).path⟩

by_recursor
/-- First `q`, then the walk. -/
@[expose] public def Walk.after {k₀ k₁ : Kind} (q : Path R W k₁ k₀) : {k : Kind} → Walk R W n k₀ k → Walk R W n k₁ k
  | _, fix p => fix (p.after q)
  | _, cur up p z => cur up (p.after q) z

@[expose, inherit_doc Wires.subst] public def WireArg.subst (a : WireArg R W Q n s) : WireArg R W Γ n s :=
  ⟨(σ.get a.v).v, a.walk.after (σ.get a.v).path⟩

theorem Args.map_at_subst (τ : Args (WireArg R W Q n) Q') (i : Fin n) :
    (τ.map (WireArg.subst σ)).map (WireArg.at i) = (τ.map (WireArg.at i)).map (Wires.subst σ) := by
  induction τ with
  | nil => rfl
  | cons a _ ih => obtain ⟨_, _ | _⟩ := a <;> exact congrArg _ ih

theorem Wires.first_subst (p : Wires R W Q s) :
    (p.subst σ).first r w = (σ.get p.v).first r w + p.path.offset r w := by
  rw [subst, first, first, Path.offset_after, Nat.add_assoc]

theorem Wires.get_subst (p : Wires R W Q s) (x : Basis Γ) : (p.subst σ).get r w x = p.get r w (σ.getBits r w x) :=
  (p.path.get_after ..).trans (congrArg _ (σ.get_val (Wires.get r w x) p.v).symm)

theorem Args.getBits_subst (τ : Args (Wires R W Q) Q') (x : Basis Γ) :
    (τ.map (Wires.subst σ)).getBits r w x = τ.getBits r w (σ.getBits r w x) := by
  induction τ <;> simp [Wires.get_subst, *]

variable {σ} (h : σ.Distinct r w)
include h

theorem Wires.apart_subst {p : Wires R W Q s} {p' : Wires R W Q t} (e : (p.span r w).Apart (p'.span r w)) :
    ((p.subst σ).span r w).Apart ((p'.subst σ).span r w) := by
  have := p.offset_add_le (r := r) (w := w); have := p'.offset_add_le (r := r) (w := w)
  simp only [apart_iff, first_subst]
  simp only [Span.Apart] at e
  obtain ⟨u, _⟩ := p; obtain ⟨u', _⟩ := p'
  by_cases e' : u.ix = u'.ix
  · obtain ⟨rfl, rfl⟩ := u.eq_of_ix_eq u' e'; simp at *; omega
  · have := apart_iff.1 (σ.pairwise_get (fun _ _ => Span.Apart.symm) h u u' e'); simp at *; omega

public theorem Args.Distinct.subst {τ : Args (Wires R W Q) Q'} (e : τ.Distinct r w) :
    (τ.map (Wires.subst σ)).Distinct r w := by
  induction τ with
  | nil => exact .nil
  | cons p τ ih =>
    refine .cons (fun x hx => ?_) (ih (List.pairwise_cons.1 e).2)
    obtain ⟨_, v, rfl⟩ := (mem_toList _).1 hx
    rw [get_map]
    exact Wires.apart_subst h ((List.pairwise_cons.1 e).1 _ (τ.mem_toList.2 ⟨_, v, rfl⟩))

public theorem Wires.injective_subst {ι : Type} {q : ι → Wires R W Q .one}
    (e : Function.Injective fun j => (q j).first r w) :
    Function.Injective fun j => ((q j).subst σ).first r w := fun i j e' => by_contra fun ne => by
  have := apart_iff.1 (apart_subst h (p := q i) (p' := q j) (apart_iff.2 (by have := e.ne ne; simp at *; omega)))
  simp at *; omega

theorem Var.putBits_setBits (v : Var Q s) (x : Basis Γ) (y : s.Val Bool) :
    σ.putBits r w x (v.set (σ.getBits r w x) y) = (σ.get v).put r w x y := by
  induction σ generalizing x with
  | nil => cases v
  | cons p σ ih =>
    cases v with
    | s v => simpa using ih (List.pairwise_cons.1 h).2 v x
    | z =>
      have : σ.getBits r w (p.put r w x y) = σ.getBits r w x := Basis.ext fun j hj => by
        rw [σ.bit_getBits _ hj, σ.bit_getBits _ hj]
        rw [p.bit_put, ite_eq_right fun e => ?_]
        have := h.window_inj (i := σ.window r w j - p.first r w) (j := _ + j) (by rw [numQubits]; omega)
          (Nat.add_lt_add_left hj _) (by rw [Args.window, Args.window, ite_eq_left (by omega)]; simp; omega)
        omega
      simp [← this]

theorem Wires.put_subst (p : Wires R W Q s) (x : Basis Γ) (y : s.Val Bool) :
    (p.subst σ).put r w x y = σ.putBits r w x (p.put r w (σ.getBits r w x) y) := by
  rw [subst, put, put, Path.put_after, p.v.putBits_setBits h, σ.get_val]; rfl

theorem Args.putBits_subst (τ : Args (Wires R W Q) Q') (x : Basis Γ) (y : Basis Q') :
    (τ.map (Wires.subst σ)).putBits r w x y = σ.putBits r w x (τ.putBits r w (σ.getBits r w x) y) := by
  have get (x y) : σ.getBits r w (σ.putBits r w x y) = y := h.lens.get_put x y
  have put (x y y') : σ.putBits r w (σ.putBits r w x y) y' = σ.putBits r w x y' := h.lens.put_put x y y'
  induction τ generalizing x with
  | nil => simp
  | cons p τ ih => simp only [map, putBits, ih, Wires.put_subst h, get, put]

end Subst

namespace Circ

by_recursor
/-- The circuit on the wires `σ`. -/
@[expose] public def subst : {R : Ctx} → {Q : List Shape} → Circ Θ R Q → (σ : Args (Wires R [] Γ) Q) →
    (∀ r w, σ.Distinct r w) → Circ Θ R Γ
  | _, _, skip, _, _ => skip
  | _, _, seq C D, σ, h => seq (C.subst σ h) (D.subst σ h)
  | _, _, gate g q inj, σ, h => gate g (fun j => (q j).subst σ) fun r w => Wires.injective_subst (h r w) (inj r w)
  | _, _, qcall o q e pos, σ, _ => qcall o (q.subst σ) e pos
  | _, _, ite c C D, σ, h => ite c (C.subst σ h) (D.subst σ h)
  | _, _, invoke τ a C, σ, h => invoke ⟨τ.r, τ.w, τ.q.map (Wires.subst σ)⟩
      (fun r w => ⟨(a r w).1, (h r w).subst (a r w).2.1, (a r w).2.2⟩) C
  | _, _, each c τ a C, σ, h => each c ⟨τ.r, τ.w, τ.q.map (WireArg.subst σ)⟩
      (fun r w i => ⟨(a r w i).1, by
        rw [LoopArgs.at_q, Args.map_at_subst]; exact (h r w).subst (a r w i).2.1, (a r w i).2.2⟩) C
  | _, _, letR e C, σ, h => invoke ⟨.same _, .nil, σ⟩ (fun r w => (h r w).apart) (letR e C)
  | _, _, anc s z pos ne C, σ, h => invoke ⟨.same _, .nil, σ⟩ (fun r w => (h r w).apart) (anc s z pos ne C)
termination_by structural _ _ C => C

section
variable (C : Circ Θ R Q) (σ : Args (Wires R [] Γ) Q) (h : ∀ r w, σ.Distinct r w)

@[simp] public theorem permutes_subst (a : Bool) : (C.subst σ h).permutes a = C.permutes a := by
  induction C <;> simp [subst, *]

@[simp, den] public theorem perm_subst (F : Θ.QOracle) (r : R.Val) (x : Basis Γ) :
    (C.subst σ h).perm F r x = σ.putBits r .nil x (C.perm F r (σ.getBits r .nil x)) := by
  have get (x y) : σ.getBits r .nil (σ.putBits r .nil x y) = y := (h r ()).lens.get_put x y
  have put (x y y') : σ.putBits r .nil (σ.putBits r .nil x y) y' = σ.putBits r .nil x y' := (h r ()).lens.put_put x y y'
  have same (x) := σ.putBits_getBits r .nil x
  induction C generalizing x with
  | skip => exact (same x).symm
  | seq _ _ ih ih' => simp only [subst, perm_seq, ih σ h r _ get put same, ih' σ h r _ get put same, get, put]
  | gate g =>
    cases g <;> simp only [subst, perm, Gate.perm, Wires.lens, Wires.get_subst, Wires.put_subst (h r ()), same]
  | qcall => simp only [subst, perm_qcall, Wires.get_subst, Wires.put_subst (h r ())]
  | ite _ _ _ ih ih' => simp only [subst, perm_ite, ih σ h r _ get put same, ih' σ h r _ get put same]; split <;> rfl
  | invoke => simp only [subst, perm_invoke, Actuals.perm, Args.getBits_subst, Args.putBits_subst (h r ())]
  | each c τ a C =>
    have loop {n} (f : Basis _ → Fin n → Basis _) : Fin.foldl n (fun x i => σ.putBits r .nil x
        (f (σ.getBits r .nil x) i)) x = σ.putBits r .nil x (Fin.foldl n f (σ.getBits r .nil x)) := by
      induction n with
      | zero => exact (same x).symm
      | succ n ih => simp only [Fin.foldl_succ_last, ih fun x i => f x i.castSucc, get, put]
    simp only [subst, perm_each, ← loop, Actuals.perm, LoopArgs.at_q, Args.map_at_subst, Args.getBits_subst,
      Args.putBits_subst (h r ())]
    rfl
  | letR | anc => simp only [subst, perm_invoke, Actuals.perm, Actuals.read, Args.val_same]

end

/-! ## Common rearrangements -/

/-- The circuit on the variables `σ`. -/
@[expose] public def on (σ : Args (Var Q) Q') (C : Circ Θ R Q')
    (h : (σ.toList Var.ix).Nodup := by simp [List.nodup_range, List.nodup_map_iff]) : Circ Θ R Q :=
  C.subst σ.wires (Args.distinct_wires h)

/-- The circuit beside one more variable. -/
@[expose] public def up (C : Circ Θ R Q) : Circ Θ R (a :: Q) :=
  C.on (.tail a Q) Args.nodup_tail

/-- The first two variables exchanged. -/
@[expose] public def swap (C : Circ Θ R (a :: b :: Q)) : Circ Θ R (b :: a :: Q) :=
  C.on (.cons (.s .z) (.cons .z (((Args.vars Q).map .s).map .s))) <| by
    simpa using (List.nodup_range.map (add_left_injective 1)).map (add_left_injective 1)

/-- The first variable replaced by a part of it. -/
@[expose] public def part (st : Step R [] s a) (C : Circ Θ R (a :: Q)) : Circ Θ R (s :: Q) :=
  invoke ⟨.same R, .nil, .cons (.sub (.var .z) st) (Args.tail s Q).wires⟩
    (fun r w => Args.Distinct.apart (Args.distinct_tail (l := [_]) (by simp) (by simp))) C

/-- The first two variables as the components of a pair. -/
@[expose] public def split (z : Sz R [] a.size) (C : Circ Θ R (a :: b :: Q)) : Circ Θ R (.prod a b :: Q) :=
  invoke ⟨.same R, .nil, .cons (.sub (.var .z) .fst) (.cons (.sub (.var .z) (.snd z))
    (Args.tail _ Q).wires)⟩ (fun r w => Args.Distinct.apart (Args.distinct_tail (l := [_, _]) (by simp) (by simp))) C

/-- The circuit with an idle second variable. -/
@[expose] public def skip₁ (C : Circ Θ R (a :: Q)) : Circ Θ R (a :: b :: Q) :=
  C.subst (.cons (.var .z) (.inputs ..)) (distinct [_])

/-- The circuit on the first variable and the wires `p`. -/
@[expose] public def onWires₁ (p : Wires R [] Q t) (C : Circ Θ R [a, t]) : Circ Θ R (a :: Q) :=
  C.subst (.cons (.var .z) (.cons p.up .nil)) fun _ _ => by simp [Args.Distinct]

/-- The circuit on the same wires, with the classical arguments `ρ`. -/
@[expose] public def call {R' : Ctx} (C : Circ Θ R' Q) (ρ : Args (Src R []) R') : Circ Θ R Q :=
  invoke ⟨ρ, .nil, (Args.vars Q).wires⟩
    (fun r w => (Args.distinct_wires (by simp [List.nodup_range]) r w).apart) C

/-- A circuit that reads one size, given `z`. -/
@[expose] public def sized (z : Sz R [] n) (C : Circ Θ [.nat n] Q) : Circ Θ R Q :=
  letR (.nat z) (C.call (.cons (.r (.var .z)) .nil))

variable (F : Θ.QOracle) (r : R.Val)

@[simp, den] public theorem perm_on (σ : Args (Var Q) Q') (C : Circ Θ R Q') (h) (q : Basis Q) : (on σ C h).perm F r q =
    σ.wires.putBits r .nil q (C.perm F r (σ.wires.getBits r .nil q)) := perm_subst ..

@[simp, den] public theorem perm_up (C : Circ Θ R Q) (q : Basis (a :: Q)) :
    C.up.perm F r q = (q.1, C.perm F r q.2) := by
  simp [up]

@[simp, den] public theorem perm_swap (C : Circ Θ R (a :: b :: Q)) (q : Basis (b :: a :: Q)) :
    C.swap.perm F r q = let y := C.perm F r (q.2.1, q.1, q.2.2); (y.2.1, y.1, y.2.2) := by
  simp [swap]

@[simp, den] public theorem perm_part (st : Step R [] s a) (C : Circ Θ R (a :: Q)) (q : Basis (s :: Q)) :
    (part st C).perm F r q = let y := C.perm F r (st.get r .nil q.1, q.2); (st.put r .nil q.1 y.1, y.2) := by
  simp [part, Actuals.read, -Step.get, -Step.put]

@[simp, den] public theorem perm_split (z : Sz R [] a.size) (C : Circ Θ R (a :: b :: Q)) (q : Basis (.prod a b :: Q)) :
    (split z C).perm F r q = let y := C.perm F r (q.1.1, q.1.2, q.2); ((y.1, y.2.1), y.2.2) := by
  simp [split, Actuals.read]

@[simp, den] public theorem perm_skip₁ (C : Circ Θ R (a :: Q)) (q : Basis (a :: b :: Q)) :
    C.skip₁.perm F r q = let y := C.perm F r (q.1, q.2.2); (y.1, q.2.1, y.2) := by
  simp [skip₁]

@[simp, den] public theorem perm_onWires₁ (p : Wires R [] Q t) (C : Circ Θ R [a, t]) (q : Basis (a :: Q)) :
    (onWires₁ p C).perm F r q =
      let y := C.perm F r (q.1, p.get r .nil q.2, ()); (y.1, p.put r .nil q.2 y.2.1) := by
  simp [onWires₁]

@[simp, den] public theorem perm_call {R' : Ctx} (C : Circ Θ R' Q) (ρ : Args (Src R []) R') (q : Basis Q) :
    (C.call ρ).perm F r q = C.perm F (ρ.val (Src.get r .nil .nil)) q := by
  simp [call, Actuals.read]

@[simp, den] public theorem perm_sized (z : Sz R [] n) (C : Circ Θ [.nat n] Q) (q : Basis Q) :
    (sized z C).perm F r q = C.perm F ((), ()) q := by
  simp [sized]

end Circ

end Crypto.Lang
