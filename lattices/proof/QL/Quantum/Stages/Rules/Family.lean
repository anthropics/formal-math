/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.Hom
public import QL.Quantum.Registers.Tape

/-! # Compilation on lists of operations: parts of a family, moves of registers, gates on other wires -/

public section

namespace QL

open Staged

variable {G Λ ι Γ X : Type} {O : Acts G Λ ι} {rev : Prop} {A B : X → Type}

theorem Compiles.places {P : Type*} {Λ : Type} {H : Hardware P Λ} {p} {C : ∀ x, Staged (A x) (B x)}
    {lay lay₁ : Layout Λ A} {lay' lay₁' : Layout Λ B} (h : Compiles H p C lay lay') (e : ∀ a, lay a = lay₁ a)
    (e' : ∀ b, lay' b = lay₁' b) : Compiles H p C lay₁ lay₁' := funext e ▸ funext e' ▸ h

/-- A map over the members of a family is injective if it is so for each member. -/
private theorem injective_over {S Z W : X → Type} (f : ∀ x, S x → Z x → W x)
    (inj : ∀ x s z s' z', f x s z = f x s' z' → s = s' ∧ z = z') :
    Function.Injective fun a : Σ y : Σ x, S x, Z y.1 => (⟨a.1.1, f _ a.1.2 a.2⟩ : Σ x, W x) := by
  rintro ⟨⟨x, s⟩, z⟩ ⟨⟨_, _⟩, _⟩ e
  obtain ⟨rfl, e⟩ := Sigma.mk.inj e
  obtain ⟨rfl, rfl⟩ := inj _ _ _ _ _ (eq_of_heq e)
  rfl

section Each

variable {n : ℕ} {C : ∀ x, ℕ → Staged (A x) (B x)} {D : ℕ → List G}
  {M : (Σ x, List (B x) × List (A x)) → Option (Γ × Λ)} (apart : Apart M)
  (round : ∀ i < n, Compiles (O.hardware Γ rev) (D i)
    (fun y : Σ x, {q : List (B x) × List (A x) // q.1.length = i ∧ i + 1 + q.2.length = n} => C y.1 i)
    (fun a => M ⟨a.1.1, a.1.2.1.1, a.2 :: a.1.2.1.2⟩) fun b => M ⟨b.1.1, b.1.2.1.1 ++ [b.2], b.1.2.1.2⟩)
include apart round

private theorem each_from (r m : ℕ) (hn : m + r = n) : Compiles (O.hardware Γ rev) ((List.range' m r).flatMap D)
    (fun y : Σ x, {d : List (B x) // d.length = m} => each r fun i => C y.1 (m + i))
    (fun a => M ⟨a.1.1, a.1.2, .ofFn a.2⟩) fun b => M ⟨b.1.1, b.1.2 ++ .ofFn b.2, []⟩ := by
  induction r generalizing m with
  | zero =>
    refine .relabel (fun _ => ⟨_, fun _ => nofun, fun _ => Subsingleton.elim .., fun _ => Subsingleton.elim ..⟩)
      (apart.comp ?_) fun _ _ => by simp
    rintro ⟨⟨x, d, _⟩, a⟩ ⟨⟨_, _, _⟩, a'⟩ ⟨⟩
    rw [Subsingleton.elim a a']
  | succ r ih =>
    let S x := {d : List (B x) // d.length = m}
    let Y := Σ x, S x
    let L₀ : Layout _ fun y : Y => A y.1 × (Fin r → A y.1) := fun a => M ⟨a.1.1, a.1.2, a.2.1 :: .ofFn a.2.2⟩
    let L₁ : Layout _ fun y : Y => B y.1 × (Fin r → A y.1) := fun a => M ⟨a.1.1, a.1.2 ++ [a.2.1], .ofFn a.2.2⟩
    let L₂ : Layout _ fun y : Y => B y.1 × (Fin r → B y.1) := fun a => M ⟨a.1.1, a.1.2 ++ a.2.1 :: .ofFn a.2.2, []⟩
    have a₀ : Apart L₀ := apart.comp (injective_over (S := S) (Z := fun x => A x × (Fin r → A x))
      (fun _ d a => (d.1, a.1 :: List.ofFn a.2)) fun _ _ _ _ _ e => by
        simpa [S, List.ofFn_inj, Subtype.ext_iff, Prod.ext_iff] using e)
    have a₁ : Apart L₁ := apart.comp (injective_over (S := S) (Z := fun x => B x × (Fin r → A x))
      (fun _ d a => (d.1 ++ [a.1], List.ofFn a.2)) fun _ _ _ _ _ e => by
        simpa [S, List.ofFn_inj, Subtype.ext_iff, Prod.ext_iff, and_assoc] using e)
    have a₂ : Apart L₂ := apart.comp (injective_over (S := S) (Z := fun x => B x × (Fin r → B x))
      (fun _ d a => (d.1 ++ a.1 :: .ofFn a.2, [])) fun _ d _ d' _ e => by
        simpa [S, List.ofFn_inj, Subtype.ext_iff, Prod.ext_iff] using
          List.append_inj (Prod.mk.inj e).1 (d.2.trans d'.2.symm))
    have first : Compiles (O.hardware Γ rev) (D m) (fun y : Y => onFst fun _ => C y.1 m) L₀ L₁ :=
      .onFst ((round m (by omega)).pull (φ := fun y : Σ y : Y, Fin r → A y.1 =>
        ⟨y.1.1, (y.1.2, .ofFn y.2), y.1.2.2, by simp; omega⟩)
          (injective_over (S := S) (Z := fun x => Fin r → A x)
            (W := fun x => {q : List (B x) × List (A x) // q.1.length = m ∧ m + 1 + q.2.length = n})
            (fun _ d u => ⟨(d.1, .ofFn u), d.2, by simp; omega⟩) fun _ _ _ _ _ e =>
              by simpa [S, List.ofFn_inj, Subtype.ext_iff] using e)) a₀ a₁
    have rest : Compiles (O.hardware Γ rev) ((List.range' (m + 1) r).flatMap D)
        (fun y : Y => onSnd fun _ => each r fun i => C y.1 (m + 1 + i)) L₁ L₂ := by
      refine .onSnd ?_ a₁ a₂
      simpa [L₂] using (ih (m + 1) (by omega)).pull (φ := fun y : Σ y : Y, B y.1 =>
        ⟨y.1.1, y.1.2 ++ [y.2], by simp [y.1.2.2]⟩)
        (injective_over (S := S) (Z := B) (W := fun x => {d : List (B x) // d.length = m + 1})
          (fun _ d b => ⟨d.1 ++ [b], by simp [d.2]⟩) fun _ _ _ _ _ e => by simpa [S, Subtype.ext_iff] using e)
    have split := Compiles.relabel (O := O) (rev := rev) (fun y : Y => (Fin.consEquiv fun _ => A y.1).symm)
      (lay := fun a => M ⟨a.1.1, a.1.2, .ofFn a.2⟩) (lay' := L₀) (apart.comp
        (injective_over (S := S) (Z := fun x => Fin (r + 1) → A x) (fun _ d u => (d.1, List.ofFn u))
          fun _ _ _ _ _ e => by simpa [S, List.ofFn_inj, Subtype.ext_iff, -List.ofFn_succ] using e))
      fun _ _ => congrArg M (by rw [List.ofFn_succ]; rfl)
    have join := Compiles.relabel (O := O) (rev := rev) (fun y : Y => Fin.consEquiv fun _ => B y.1) (lay := L₂)
      (lay' := fun b => M ⟨b.1.1, b.1.2 ++ .ofFn b.2, []⟩) a₂ fun _ _ => by simp [L₂, Fin.consEquiv]
    have tail (y : Y) : (Fin.tail fun i : Fin (r + 1) => C y.1 (m + i)) = fun i : Fin r => C y.1 (m + 1 + i) :=
      funext fun i => congrArg (C y.1) (by simp; omega)
    simpa only [each, tensor, tail, List.range'_succ, List.flatMap_cons, Acts.hardware, List.nil_append,
      List.append_nil, Fin.val_zero, Nat.add_zero] using! split.seq ((first.seq rest).seq join)

/-- The members of a row are treated one after the other; `M ⟨x, d, r⟩` is the place when those in `d` are done. -/
theorem Compiles.each : Compiles (O.hardware Γ rev) ((List.range n).flatMap D) (fun x => each n fun i => C x i)
    (fun a => M ⟨a.1, [], .ofFn a.2⟩) fun b => M ⟨b.1, .ofFn b.2, []⟩ := by
  simpa [List.range_eq_range'] using (each_from apart round n 0 (Nat.zero_add n)).pull
    (φ := fun x => ⟨x, [], rfl⟩) fun _ _ e => congrArg Sigma.fst e

end Each

/-! ## Gates -/

theorem Lined.keeps_id [Lined ι] : Keeps (id : ι → ι) := .of fun _ _ _ h => h

theorem Lined.keeps_tapes (ρ : ℕ → ℕ) : Keeps (Wire.tapes ρ) := .of fun _ _ _ step => ⟨congrArg ρ step.1, step.2⟩

theorem Circ.adj_on {κ : Type} (D : Circ ι) (e : ι → κ) : (D.on e).adj = D.adj.on e := by
  simp only [Circ.on, Circ.adj, ← List.map_reverse, List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun g _ => by cases g <;> rfl

theorem Gate.probed_map {κ : Type} (e : ι → κ) (γ : Gate ι) : (γ.map e).probed = γ.probed.map e := by
  rcases γ with _ | _ | ⟨_, _, _, _ | _⟩ | _ <;> rfl

variable [Extra] [Lined ι] {κ Γ' : Type} [Lined κ] {D : Circ ι} {defers : Prop} {kept : ι → Prop}

@[simp] theorem Gate.adj_ops [DecidableEq ι] {defers kept watch} (D : Circ ι) :
    (Gate.ops ι defers kept watch).adj D = D.adj := rfl

theorem Circ.act_adj_adj [DecidableEq ι] (D : Circ ι) : D.adj.adj.act = D.act := by
  simp only [← Gate.run_ops (defers := True) (kept := ⊥) (watch := true)]
  refine Acts.run_adj_adj (fun g ψ => ?_) D
  cases g with
  | t i =>
    have wf : Circ.WF [Gate.t i] := Circ.wf_cons.2 ⟨trivial, Circ.wf_nil⟩
    rw [Gate.run_ops]
    exact (congrArg _ (wf.act_adj_act ψ).symm).trans (wf.adj.act_adj_act (Circ.act [.t i] ψ))
  | ext _ b => cases b <;> rfl
  | _ => rfl

/-- It is forgotten which wires are controls. -/
theorem Compiles.unwatch [DecidableEq ι] {C : ∀ x, Staged (A x) (B x)} {lay : Layout (Ops.Place Γ ι) A} {lay'}
    (h : Compiles ((Gate.ops ι defers kept).hardware Γ False) D C lay lay') :
    Compiles ((Gate.ops ι defers kept false).hardware Γ False) D C lay lay' :=
  h.same ⟨.same, fun _ _ _ _ => by simp; rfl, nofun, fun _ _ => List.forall_mem_singleton.2, nofun,
    fun _ _ marks => .inl (by simpa using! marks), id, nofun⟩

/-- A place among more wires: the tag says what the other wires hold. -/
@[expose] noncomputable def Ops.Place.among (e : ι → κ) (out : Γ' → κ → Bool) (tag : Γ' → Γ) (y : Ops.Place Γ' ι) :
    Ops.Place Γ κ := (tag y.1, Function.extend e y.2 (out y.1))

variable [DecidableEq ι] [DecidableEq κ] {e : ι → κ} (he : e.Injective) {out : Γ' → κ → Bool} {tag : Γ' → Γ}
  (apart : ∀ θ θ', (∀ w ∉ Set.range e, out θ w = out θ' w) → tag θ = tag θ' → θ = θ')
include he

/-- Gates on other wires. -/
theorem Gate.moved {c : ℕ} (keeps : Lined.Keeps e c) {watch defers'} {kept' : κ → Prop}
    (marks : ∀ w, kept' (e w) ↔ kept w) (lax : defers → defers') :
    (Gate.ops ι defers kept watch).Moved (Gate.ops κ defers' kept' watch) (·.map e) e :=
  have plain γ (plain : (Gate.ops ι defers kept watch).plain γ) : (Gate.ops κ defers' kept' watch).plain (γ.map e) :=
    fun w hw => by
    obtain ⟨w, read, rfl⟩ := List.mem_map.1 (γ.probed_map e ▸ hw)
    exact mt (marks w).1 (plain w read)
  have inv (γ : Gate ι) : (γ.map e).inv = γ.inv.map (·.map e) := by cases γ <;> rfl
  { inj := he
    rows _ row := Lined.Straight.map row keeps
    act γ := Circ.act_on_push he [γ]
    inv γ := ⟨congrArg _ (inv γ), fun all _ hg => List.forall_mem_map.2 (fun g hg => plain g (all g hg)) _ (inv γ ▸ hg)⟩
    plain
    observes := by
      rintro _ _ ⟨l, ws, rfl, plain, ne, marked, rfl⟩
      exact ⟨_, ws.map e, List.map_append, List.forall_mem_map.2 fun γ hγ => by
        rw [Gate.probed_map, plain γ hγ, List.map_nil], by simpa, by simpa [marks],
        funext fun _ => List.getElem?_map.symm⟩
    defers := lax
    writes := by
      cases watch <;> rintro _ ⟨⟩
      exact ⟨_, rfl, fun γ w hit => (List.mem_map_of_injective he).1 (γ.targets_map e ▸ hit)⟩ }

include apart

/-- The gates on other wires. -/
theorem Compiles.on {C : ∀ x, Staged (A x) (B x)} {lay : Layout (Ops.Place Γ' ι) A} {lay' watch}
    (h : Compiles ((Gate.ops ι defers kept watch).hardware Γ' rev) D C lay lay') {c : ℕ} (keeps : Lined.Keeps e c)
    (defers' := defers) (kept' : κ → Prop := ⊥) (marks : ∀ w, kept' (e w) ↔ kept w := by exact fun _ => .rfl)
    (lax : defers → defers' := by first | exact id | exact fun _ => trivial) :
    Compiles ((Gate.ops κ defers' kept' watch).hardware Γ rev) (D.on e) C
      (fun a => (lay a).map (Ops.Place.among e out tag)) fun b => (lay' b).map (Ops.Place.among e out tag) := by
  rw [Circ.on, List.map_eq_flatMap]
  exact h.hom (Gate.moved he keeps marks lax).hom (fun _ _ => trivial) out tag fun θ θ' same =>
    apart θ θ' (eq_of_extend_eq (congrFun same fun _ => false))

end QL
