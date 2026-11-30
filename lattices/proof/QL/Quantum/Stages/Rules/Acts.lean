/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Rules.Basic
public import QLStatement.Base.Tie.Circuit.Computed
import QL.Comb.Fun

/-! # Rules for lists of operations -/

public section

namespace QL

open Matrix Staged Function

namespace Acts

variable {G G' Λ Λ' ι ι' Θ Θ' X X' : Type} {O : Acts G Λ ι} {O' : Acts G' Λ' ι'} {rev : Prop} {l : List G}
  {A B : X → Type} {C : ∀ x, Staged (A x) (B x)}
  {U : ∀ x, Matrix (B x) (A x) ℂ} {lay : Layout (Θ × Λ) A} {lay' : Layout (Θ × Λ) B} {strict : Prop}

private theorem Applies.pull (h : O.Applies l U lay lay' strict) {φ : X' → X} (hφ : φ.Injective) :
    O.Applies l (fun x => U (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) (fun b => lay' ⟨φ b.1, b.2⟩) strict :=
  ⟨h.apart.comp (sigma_injective hφ), fun _ => h.run _, fun s _ => h.plain s _⟩

theorem Applies.strictly [O.Plain] (h : O.Applies l U lay lay' strict) : O.Applies l U lay lay' := .intro h.apart h.run

/-- A part of the family. -/
theorem _root_.QL.Compiles.pull (h : Compiles (O.hardware Θ rev) l C lay lay') {φ : X' → X} (hφ : φ.Injective) :
    Compiles (O.hardware Θ rev) l (fun x => C (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) fun b => lay' ⟨φ b.1, b.2⟩ :=
  h.part (H := O.hardware Θ rev) (fun inj h => ⟨h.1.pull inj, fun r => (h.2 r).pull inj⟩)
    (fun inj ⟨e, apart, r, path, row, sep, h⟩ => ⟨e, apart.comp inj, r, path, row, sep, fun _ => h _⟩)
    (fun inj le ⟨e, apart, h⟩ => ⟨e, apart.comp inj, h.comp le⟩) hφ
    (.inr fun inj => .imp (fun h => ⟨h.1, h.2.1.pull inj, fun r => (h.2.2 r).pull inj⟩)
      fun ⟨forward, idle, r, row, read⟩ => ⟨forward, idle.pull inj, r, row, fun _ => read _⟩)
    fun h c hc => (h c hc).comap (fun _ => id) fun _ y hy => ⟨_, y, hy, rfl, rfl⟩

private theorem apart_repeated {lay : Layout (Unit × Λ) A} (h : Apart lay) {φ : X' → X} {τ : X' → Θ}
    (inj : Injective fun x => (φ x, τ x)) :
    Apart fun a : Σ x, A (φ x) => (lay ⟨φ a.1, a.2⟩).map fun y => (τ a.1, y.2) := by
  rintro ⟨x, a⟩ ⟨x', a'⟩ _ e e'
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨y', hy', same⟩ := Option.map_eq_some_iff.1 e'
  obtain ⟨tags, bits⟩ := Prod.mk.inj same
  have eq := h _ _ y hy (hy'.trans (congrArg some (Prod.ext rfl bits)))
  obtain rfl := inj (Prod.ext (congrArg Sigma.fst eq) tags.symm)
  exact congrArg _ (eq_of_heq (Sigma.mk.inj eq).2)

private theorem Applies.repeated {lay : Layout (Unit × Λ) A} {lay' : Layout (Unit × Λ) B}
    (h : O.Applies l U lay lay' strict) {φ : X' → X} {τ : X' → Θ} (inj : Injective fun x => (φ x, τ x)) :
    O.Applies l (fun x => U (φ x)) (fun a => (lay ⟨φ a.1, a.2⟩).map fun y => (τ a.1, y.2))
      (fun b => (lay' ⟨φ b.1, b.2⟩).map fun y => (τ b.1, y.2)) strict := by
  refine ⟨apart_repeated h.apart inj, fun x a _ hy => ?_, fun s a occ => h.plain s _ (by simpa using occ)⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨F, z, supp, places, act⟩ := h.run _ a y hy'
  exact ⟨F, z, supp, fun b hb => by rw [places b hb]; rfl, act⟩

/-- Members of the family are repeated under different tags. -/
theorem _root_.QL.Compiles.repeated {lay : Layout (Unit × Λ) A} {lay' : Layout (Unit × Λ) B}
    (h : Compiles (O.hardware Unit rev) l C lay lay') {φ : X' → X} {τ : X' → Θ} (inj : Injective fun x => (φ x, τ x)) :
    Compiles (O.hardware Θ rev) l (fun x => C (φ x)) (fun a => (lay ⟨φ a.1, a.2⟩).map fun y => (τ a.1, y.2))
      fun b => (lay' ⟨φ b.1, b.2⟩).map fun y => (τ b.1, y.2) := by
  induction h generalizing X' with
  | step h => exact .step ⟨h.1.repeated inj, fun r => (h.2 r).repeated inj⟩
  | measured h =>
    refine .measured (h.imp (fun h => ⟨h.1, h.2.1.repeated inj, fun r => (h.2.2 r).repeated inj⟩)
      fun ⟨forth, idle, r, row, read⟩ => ⟨forth, idle.repeated inj, r, row, fun a _ hy => ?_⟩)
    obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    exact read _ y hy'
  | holds h =>
    obtain ⟨e, sep, r, path, row, once, h⟩ := h
    refine .holds ⟨e, apart_repeated sep inj, r, path, row, once, fun a _ hy => ?_⟩
    obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    exact h _ y hy'
  | @only _ _ A _ alike lay h =>
    obtain ⟨e, sep, h⟩ := h
    have part := h.comp (f := fun a : Σ x, A (φ x) => ⟨φ a.1, a.2⟩) (alike' := Sigma.Lex ⊥ fun x => alike (φ x)) <| by
      rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨u, u', near⟩)
      exact .right u u' near
    have seen := part.view (bit' := (O.bit ·.2)) (rest' := fun y y' => O.rest y.2 y'.2) (V := fun y z => z.2 = y.2)
      (lay' := fun a : Σ x, A (φ x) => (lay ⟨φ a.1, a.2⟩).map fun y => (τ a.1, y.2))
      (fun _ _ hz => by obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hz; exact ⟨y, hy, rfl⟩)
      (fun i => .inl ⟨i, fun _ _ eq => eq ▸ rfl⟩) fun _ _ _ _ eq eq' near => eq ▸ eq' ▸ near.2
    refine .only ⟨e, apart_repeated sep inj, seen.only, fun a a' near y hy y' hy' =>
      ⟨?_, seen.rest a a' near y hy y' hy'⟩⟩
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hy'
    obtain ⟨x, _, _, rfl, rfl, -⟩ := lex_bot_iff.1 near
    rfl
  | seq _ _ ih ih' => exact (ih inj).seq (ih' inj)
  | @ctl _ _ K _ _ _ _ _ _ ih =>
    refine .ctl (ih (φ := fun y : Σ x, K (φ x) => ⟨φ y.1, y.2⟩) (τ := fun y => τ y.1) ?_)
    rintro ⟨x, k⟩ ⟨x', k'⟩ e
    obtain rfl := inj (Prod.ext (congrArg Sigma.fst (Prod.mk.inj e).1) (Prod.mk.inj e).2)
    exact congrArg _ (eq_of_heq (Sigma.mk.inj (Prod.mk.inj e).1).2)
  | named _ ih => exact .named (ih inj)
  | guarded _ src tgt ih =>
    refine .guarded (ih inj) (fun c hc => (src c hc).comap (fun _ => id) fun _ _ hy => ?_)
      fun c hc => (tgt c hc).comap (fun _ => id) fun _ _ hy => ?_
    all_goals
      obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
      exact ⟨_, y, hy', rfl, rfl⟩
  | settled may _ h h' e ih =>
    exact .settled may (ih inj) (fun a => (h ⟨φ a.1, a.2⟩).imp (congrArg _) (by simp [·]))
      (fun b => (h' ⟨φ b.1, b.2⟩).imp (congrArg _) (by simp [·])) (by simpa using fun x => e (φ x))
  | before h _ ih => exact .before ⟨h.1.repeated inj, fun r => (h.2 r).repeated inj⟩ (ih inj)
  | after _ h ih => exact .after (ih inj) ⟨h.1.repeated inj, fun r => (h.2 r).repeated inj⟩
  | @occurring p X X₀ A B C lay lay' ψ hψ _ h h' ih =>
    have part := ih (X' := {x // φ x ∈ Set.range ψ}) (φ := fun x => x.2.choose) (τ := fun x => τ x) fun x x' e =>
      Subtype.ext (inj (Prod.ext (x.2.choose_spec.symm.trans
        ((congrArg ψ (Prod.mk.inj e).1).trans x'.2.choose_spec)) (Prod.mk.inj e).2))
    have same {f g : {x // φ x ∈ Set.range ψ} → X} (e : f = g) (c : Compiles (O.hardware Θ rev) p (fun y => C (f y))
        (fun a => (lay ⟨f a.1, a.2⟩).map fun y => (τ a.1, y.2)) fun b =>
          (lay' ⟨f b.1, b.2⟩).map fun y => (τ b.1, y.2)) :
        Compiles (O.hardware Θ rev) p (fun y => C (g y)) (fun a => (lay ⟨g a.1, a.2⟩).map fun y => (τ a.1, y.2))
          fun b => (lay' ⟨g b.1, b.2⟩).map fun y => (τ b.1, y.2) := e ▸ c
    exact .occurring Subtype.val Subtype.val_injective (same (funext fun x => x.2.choose_spec) part)
      (fun a ha => by rw [h ⟨φ a.1, a.2⟩ fun m => ha ⟨⟨_, m⟩, rfl⟩]; rfl)
      fun b hb => by rw [h' ⟨φ b.1, b.2⟩ fun m => hb ⟨⟨_, m⟩, rfl⟩]; rfl

/-- The bits `v a` lie on the wires `e 0`, `e 1`, … -/
theorem holds_firstOf {n : ℕ} {v : ∀ x, A x → Fin n → Bool} {e : Fin n → ι} (he : e.Injective)
    (row : O.row (Lined.firstOf e)) (apart : Apart lay) (lies : ∀ a, ∀ y ∈ lay a, ∀ k, O.bit y.2 (e k) = v a.1 a.2 k) :
    Compiles (O.hardware Θ rev) [] (fun x => holds fun a => enc (List.ofFn (v x a))) lay lay :=
  .holds ⟨rfl, apart, _, _, .firstOf row, Lined.apart_firstOf he, fun a y hy => Lined.readOff_firstOf (lies a y hy)⟩

/-- The inverses are not needed. -/
theorem _root_.QL.Compiles.forget {rev' : Prop} (h : Compiles (O.hardware Θ rev') l C lay lay') (imp : rev → rev') :
    Compiles (O.hardware Θ rev) l C lay lay' :=
  h.replace (H' := O.hardware Θ rev) (f := id) (see := id) (ok := ⊤) trivial (fun _ _ _ => ⟨trivial, trivial⟩)
    (fun _ _ => rfl) (fun _ h => ⟨h.1, fun r => h.2 (imp r)⟩) id id (mt imp)
    (.inr fun _ h => .measured (h.imp (fun h => ⟨h.1, h.2.1, fun r => h.2.2 (imp r)⟩) (.imp_left (mt imp))))

/-- Operations among which there is no measurement. -/
@[expose, reducible] def lax (act : G → (Λ → ℂ) →ₗ[ℂ] Λ → ℂ) (inv : G → List G) (bit : Λ → ι → Bool)
    (row : (ℕ → Option ι) → Prop) (rest : Λ → Λ → Prop := ⊤) : Acts G Λ ι := { act, inv, bit, row, rest }

section
variable {l' : List G} {C : X → Type} {lay'' : Layout (Θ × Λ) C}

open Classical in
/-- A list that takes basis states to basis states. -/
theorem Applies.map {f : ∀ x, A x → B x} {U : ∀ x, Matrix (B x) (A x) ℂ}
    (hU : ∀ x a b, (lay ⟨x, a⟩).isSome → U x b a = if b = f x a then 1 else 0) (apart : Apart lay')
    (run : ∀ x a, ∀ y ∈ lay ⟨x, a⟩, ∃ z, lay' ⟨x, f x a⟩ = some (y.1, z) ∧ O.run l (Amp.ket y.2) = Amp.ket z)
    (plain : strict → ∀ a, (lay a).isSome → ∀ g ∈ l, O.plain g := by unmeasured) : O.Applies l U lay lay' strict :=
  ⟨apart, fun x a y hy =>
    have ⟨z, e, h⟩ := run x a y hy
    have hU b := hU x a b (Option.isSome_of_mem hy)
    ⟨{f x a}, fun _ => z, fun b hb => by simpa [hU] using hb, by simpa, by simpa [hU]⟩, plain⟩

open Classical in
/-- A list `l'` that undoes it takes them back. -/
theorem Applies.unmap {f : ∀ x, A x → B x} {U : ∀ x, Matrix (B x) (A x) ℂ}
    (hU : ∀ x a b, U x b a = if b = f x a then 1 else 0) (apart : Apart lay)
    (run : ∀ x a, ∀ y ∈ lay ⟨x, a⟩, ∃ z, lay' ⟨x, f x a⟩ = some (y.1, z) ∧ O.run l (Amp.ket y.2) = Amp.ket z)
    (undo : ∀ ψ, O.run l' (O.run l ψ) = ψ)
    (onto : ∀ x b, (lay' ⟨x, b⟩).isSome → ∃ a, (lay ⟨x, a⟩).isSome ∧ ∀ a', f x a' = b ↔ a' = a)
    (plain : strict → ∀ b, (lay' b).isSome → ∀ g ∈ l', O.plain g := by unmeasured) :
    O.Applies l' (fun x => (U x)ᴴ) lay' lay strict := by
  refine ⟨apart, fun x b z hz => ?_, plain⟩
  obtain ⟨a, ha, only⟩ := onto x b (Option.isSome_of_mem hz)
  obtain rfl := (only a).2 rfl
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 ha
  obtain ⟨z', e, forth⟩ := run x a y hy
  obtain rfl : z = (y.1, z') := Option.some.inj (hz.symm.trans e)
  refine ⟨{a}, fun _ => y.2, fun a' ne => ?_, by simpa, by simp [← forth, undo, hU]⟩
  simpa [hU, eq_comm (a := f x a), only] using ne

/-- A list that takes the basis states to other places. -/
theorem Applies.move {lay' : Layout (Θ × Λ) A} {_ : ∀ x, DecidableEq (A x)} (apart : Apart lay')
    (run : ∀ x a, ∀ y ∈ lay ⟨x, a⟩, ∃ z, lay' ⟨x, a⟩ = some (y.1, z) ∧ O.run l (Amp.ket y.2) = Amp.ket z)
    (plain : strict → ∀ a, (lay a).isSome → ∀ g ∈ l, O.plain g := by unmeasured) :
    O.Applies l (fun _ => 1) lay lay' strict :=
  .map (f := fun _ => id) (fun _ _ _ _ => by simp [one_apply]) apart run plain

/-- A list that does nothing. -/
theorem Applies.idle {_ : ∀ x, DecidableEq (A x)} (apart : Apart lay)
    (still : ∀ ψ, O.run l ψ = ψ := by exact fun _ => rfl)
    (plain : strict → ∀ a, (lay a).isSome → ∀ g ∈ l, O.plain g := by unmeasured) :
    O.Applies l (fun _ => 1) lay lay strict := .move apart (fun _ _ y hy => ⟨y.2, hy, still _⟩) plain

theorem Spreads.congr {U U' : ∀ x, Matrix (B x) (A x) ℂ} (h : Spreads (O.run l) U lay lay')
    (e : ∀ x a b, (lay ⟨x, a⟩).isSome → U' x b a = U x b a) : Spreads (O.run l) U' lay lay' := fun x a y hy => by
  simpa only [e x a _ (Option.isSome_of_mem hy)] using h x a y hy

private theorem Spreads.append {U : ∀ x, Matrix (B x) (A x) ℂ} {V : ∀ x, Matrix (C x) (B x) ℂ}
    (h : Spreads (O.run l) U lay lay') (h' : Spreads (O.run l') V lay' lay'') :
    Spreads (O.run (l ++ l')) (fun x => .of fun c a => ∑ᶠ b, V x c b * U x b a) lay lay'' := by
  classical
  intro x a y hy
  obtain ⟨F, z, supp, mem, run⟩ := h x a y hy
  choose F' z' supp' mem' run' using fun b : F => h' x b _ (mem b b.2)
  have sum c : ∑ᶠ b, V x c b * U x b a = ∑ b : F, V x c b * U x b a :=
    (finsum_eq_sum_of_support_subset _ fun b hb => supp b (right_ne_zero_of_mul hb)).trans (Finset.sum_coe_sort ..).symm
  refine ⟨Finset.univ.biUnion F', fun c => ((lay'' ⟨x, c⟩).map (·.2)).getD y.2, fun c hc => ?_,
    fun c hc => ?_, ?_⟩
  · obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum c).symm.trans_ne hc)
    exact Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, supp' b c (left_ne_zero_of_mul hb)⟩
  · obtain ⟨b, -, hb⟩ := Finset.mem_biUnion.1 hc
    simp [mem' b c hb]
  · simp only [run_append, run, of_apply, sum, Finset.sum_smul]
    rw [← Finset.sum_coe_sort, map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, run', Finset.smul_sum]
    refine (Finset.sum_congr rfl fun c hc => by simp [mem' b c hc, smul_smul, mul_comm]).trans
      (Finset.sum_subset (Finset.subset_biUnion_of_mem F' (Finset.mem_univ b)) fun c _ hc => ?_)
    rw [not_not.1 (mt (supp' b c) hc), zero_mul, zero_smul]

theorem Applies.append {U : ∀ x, Matrix (B x) (A x) ℂ} {V : ∀ x, Matrix (C x) (B x) ℂ}
    (h : O.Applies l U lay lay' strict) (h' : O.Applies l' V lay' lay'' strict)
    (alive : strict → ∀ x a, ∃ b, U x b a ≠ 0 := by exact False.elim) :
    O.Applies (l ++ l') (fun x => .of fun c a => ∑ᶠ b, V x c b * U x b a) lay lay'' strict := by
  refine ⟨h'.apart, Spreads.append h.run h'.run, fun s ⟨x, a⟩ occ => List.forall_mem_append.2 ⟨h.plain s _ occ, ?_⟩⟩
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 occ
  obtain ⟨_, _, supp, mem, -⟩ := h.run x a y hy
  obtain ⟨b, ne⟩ := alive s x a
  exact h'.plain s _ (Option.isSome_of_mem (mem b (supp b ne)))

open Classical in
private theorem Spreads.ctl {K : X → Type} {A B : ∀ x, K x → Type} {U : ∀ x k, Matrix (B x k) (A x k) ℂ}
    {lay : Layout (Θ × Λ) fun x => Σ k, A x k} {lay' : Layout (Θ × Λ) fun x => Σ k, B x k}
    (h : Spreads (O.run l) (fun y : Σ x, K x => U y.1 y.2) (fun a => lay ⟨a.1.1, a.1.2, a.2⟩) fun b =>
      lay' ⟨b.1.1, b.1.2, b.2⟩) :
    Spreads (O.run l) (fun x => blockDiagonal' (U x)) lay lay' := by
  rintro x ⟨k, a⟩ y hy
  obtain ⟨F, z, supp, mem, run⟩ := h ⟨x, k⟩ a y hy
  refine ⟨F.map (.sigmaMk k), fun b => ((lay' ⟨x, b⟩).map (·.2)).getD y.2, fun ⟨k', b⟩ hb => ?_,
    fun b hb => ?_, ?_⟩
  · obtain rfl : k' = k := by_contra fun ne => hb (blockDiagonal'_apply_ne _ _ _ ne)
    exact Finset.mem_map_of_mem _ (supp b (by simpa using hb))
  · obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
    simp [show lay' ⟨x, k, b⟩ = _ from mem b hb']
  · rw [run, Finset.sum_map]
    exact Finset.sum_congr rfl fun b hb => by simp [show lay' ⟨x, k, b⟩ = _ from mem b hb]

private theorem Spreads.occurring {φ : X' → X} {L : (Λ → ℂ) →ₗ[ℂ] Λ → ℂ}
    (h : Spreads L (fun x => U (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) fun b => lay' ⟨φ b.1, b.2⟩)
    (src : ∀ a, a.1 ∉ Set.range φ → lay a = none) : Spreads L U lay lay' := fun x a y hy => by
  obtain ⟨u, rfl⟩ : x ∈ Set.range φ := by_contra fun off => by simp [src ⟨x, a⟩ off] at hy
  exact h u a y hy

theorem plain_adj (h : ∀ g ∈ l, O.plain g) : ∀ g ∈ O.adj l, O.plain g := fun g hg =>
  have ⟨g₀, mem, hg⟩ := List.mem_flatMap.1 hg
  O.plain_inv g₀ (h g₀ (List.mem_reverse.1 mem)) g hg

/-- The inverse list carries out the inverse circuit. -/
theorem _root_.QL.Compiles.adj {C : ∀ x, Staged (A x) (B x)} (twice : ∀ l, O.run (O.adj (O.adj l)) = O.run l)
    (h : Compiles (O.hardware Θ True) l C lay lay') :
    Compiles (O.hardware Θ True) (O.adj l) (fun x => (C x).adj) lay' lay := by
  have back {l X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
      (h : (O.hardware Θ True).applies l U lay lay') :
        (O.hardware Θ True).applies (O.adj l) (fun x => (U x)ᴴ) lay' lay :=
    ⟨h.2 trivial, fun _ => ⟨h.1.apart, by simpa [twice] using h.1.run,
      fun s a occ => plain_adj (plain_adj (h.1.plain s a occ))⟩⟩
  have spared {l A} {v : A → BinaryTree} {lay} (h : (O.hardware Θ True).guards l v lay) :
      (O.hardware Θ True).guards (O.adj l) v lay := fun c hc => (h c hc).comap (fun w off g hg writes =>
    have ⟨g₀, mem, hg⟩ := List.mem_flatMap.1 hg
    off g₀ (List.mem_reverse.1 mem) (O.writes_inv c hc g₀ g hg w writes)) fun a y hy => ⟨a, y, hy, rfl, rfl⟩
  induction h with
  | step h => exact .step (back h)
  | holds h => obtain ⟨rfl, h⟩ := h; exact .holds ⟨rfl, h⟩
  | only h => obtain ⟨rfl, h⟩ := h; exact .only ⟨rfl, h⟩
  | measured h =>
    exact .measured (.inl (h.elim (.imp_right fun h => by simpa [hardware] using back h) (·.1 trivial |>.elim)))
  | seq _ _ ih ih' => exact O.adj_append .. ▸ ih'.seq ih
  | ctl _ ih => exact .ctl ih
  | named _ ih => exact .named ih
  | guarded _ src tgt ih => exact .guarded ih (spared tgt) (spared src)
  | settled may => exact (may trivial).elim
  | before h _ ih => exact O.adj_append .. ▸ ih.after (by simpa using back h)
  | after _ h ih => exact O.adj_append .. ▸ .before (by simpa using back h) ih
  | occurring φ inj _ h h' ih => exact .occurring φ inj ih h' h

private theorem Spreads.part {U : ∀ x, Matrix (B x) (A x) ℂ} (h : Spreads (O.run l) U lay lay') {part part'}
    (src : ∀ a, part a = lay a ∨ part a = none) (tgt : ∀ b, part' b = lay' b ∨ part' b = none)
    (e : Layout.Onward U part part') : Spreads (O.run l) U part part' := by
  intro x a y hy
  obtain ⟨F, z, supp, mem, run⟩ := h x a y ((src _).resolve_right (Option.ne_none_iff_exists'.2 ⟨y, hy⟩) ▸ hy)
  refine ⟨F.filter (U x · a ≠ 0), z, fun b hb => by simp [hb, supp b hb], fun b hb => ?_,
    run.trans (Finset.sum_filter_of_ne fun b _ ne => left_ne_zero_of_smul ne).symm⟩
  have occurs := e x a b (Finset.mem_filter.1 hb).2 (Option.isSome_of_mem hy)
  exact ((tgt _).resolve_right fun n => by simp [n] at occurs).trans (mem b (Finset.mem_filter.1 hb).1)

open Classical in
/-- On any hardware of lists of these operations the segments together spread the amplitudes as the operator of the
circuit does; the place `y` is the basis state `see y`. -/
theorem Spreads.of_compiles {P : Type} {H : Hardware (List G) P} (see : P → Θ × Λ) (append : H.append = (· ++ ·))
    (name : ∀ n l, H.name n l = l)
    (applies : ∀ {l X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}, H.applies l U lay lay' →
      Spreads (O.run l) U (fun a => (lay a).map see) fun b => (lay' b).map see)
    (measures : ∀ {l X} {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay lay'}, H.measures l v lay lay' →
      Spreads (O.run l) (fun _ => 1) (fun a => (lay a).map see) fun b => (lay' b).map see)
    (shows : ∀ {l A v} {lay : A → Option P}, H.shows l v lay → l = [])
    (leaves : ∀ {l A v alike} {lay : A → Option P}, H.leaves l v alike lay → l = [])
    {D : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles H l D lay lay') :
    Spreads (O.run l) (fun x => (D x).mat) (fun a => (lay a).map see) fun b => (lay' b).map see := by
  have idle {X : Type} {A : X → Type} {lay : Layout (Θ × Λ) A} : Spreads (O.run []) (fun _ => 1) lay lay :=
    fun _ a y hy =>
    ⟨{a}, fun _ => y.2, fun b hb => by_contra fun off => hb (one_apply_ne (by simpa using off)), by simpa, by simp⟩
  induction h with
  | step h => exact applies h
  | measured h => exact measures h
  | holds h => exact shows h ▸ idle
  | only h => exact leaves h ▸ idle
  | seq _ _ ih ih' => exact append ▸ ih.append ih'
  | ctl _ ih => exact ih.ctl
  | named _ ih => exact (name ..).symm ▸ ih
  | guarded _ _ _ ih => exact ih
  | settled _ _ h h' e ih =>
    exact ih.part (fun a => (h a).imp (congrArg _) (congrArg _)) (fun b => (h' b).imp (congrArg _) (congrArg _))
      (by simpa [Layout.Onward] using e)
  | before h _ ih => exact append ▸ ((applies h).append ih).congr fun _ a _ _ =>
      ((finsum_eq_single _ a fun _ ne => by simp [one_apply_ne ne]).trans (by simp)).symm
  | after _ h ih => exact append ▸ (ih.append (applies h)).congr fun _ _ b _ =>
      ((finsum_eq_single _ b fun _ ne => by simp [one_apply_ne ne.symm]).trans (by simp)).symm
  | occurring φ _ _ src _ ih => exact ih.occurring fun a off => congrArg _ (src a off)

private theorem apart_of_compiles {D : ∀ x, Staged (A x) (B x)} (h : Compiles (O.hardware Θ rev) l D lay lay') :
    Apart lay' := by
  induction h with
  | step h | after _ h => exact h.1.apart
  | holds h | only h => exact h.2.1
  | measured h => exact h.elim (·.2.1.apart) (·.2.1.apart)
  | seq _ _ _ ih | named _ ih | guarded _ _ _ ih | before _ _ ih => exact ih
  | ctl _ ih => exact ih.ctl
  | settled _ _ _ tgt _ ih => exact fun b b' z e e' => ih b b' z (by grind) (by grind)
  | occurring φ _ _ _ tgt ih => exact ih.occurring tgt

theorem fuse_forward {D : ∀ x, Staged (A x) (B x)} (h : Compiles (O.hardware Θ rev) l D lay lay') :
    O.Applies l (fun x => (D x).mat) lay lay' False := by
  refine ⟨apart_of_compiles h, ?_, nofun⟩
  simpa only [Option.map_id_apply] using Spreads.of_compiles (O := O) id rfl (fun _ _ => rfl)
    (fun h => by simpa only [Option.map_id_apply] using h.1.run)
    (fun h => by simpa only [Option.map_id_apply] using h.elim (·.2.1.run) (·.2.1.run)) And.left And.left h

/-- The segments together apply the operator of the circuit. -/
theorem _root_.QL.Compiles.fuse [O.Plain] (twice : ∀ l, O.run (O.adj (O.adj l)) = O.run l) {D : ∀ x, Staged (A x) (B x)}
    (h : Compiles (O.hardware Θ rev) l D lay lay') : (O.hardware Θ rev).applies l (fun x => (D x).mat) lay lay' :=
  have back r := fuse_forward ((h.forget fun _ => r).adj twice)
  ⟨.intro (fuse_forward h).apart (fuse_forward h).run, fun r => .intro (back r).apart (by simpa using (back r).run)⟩

end

/-- The registers are given other names; no operation is needed. -/
theorem _root_.QL.Compiles.relabel (e : ∀ x, A x ≃ B x) (apart : Apart lay) (h : ∀ x a, lay' ⟨x, e x a⟩ = lay ⟨x, a⟩) :
    Compiles (O.hardware Θ rev) [] (fun x => map (e x)) lay lay' := by
  classical
  have h' x b : lay ⟨x, (e x).symm b⟩ = lay' ⟨x, b⟩ := by rw [← h, Equiv.apply_symm_apply]
  have apart' : Apart lay' := fun ⟨x, b⟩ ⟨x', b'⟩ z hb hb' => by
    obtain ⟨rfl, eq⟩ := Sigma.mk.inj (apart _ _ z ((h' ..).trans hb) ((h' ..).trans hb'))
    rw [(e x).symm.injective (eq_of_heq eq)]
  refine .step ⟨.map (f := fun x => e x) (fun _ _ _ _ => rfl) apart' fun x a y hy => ⟨y.2, (h x a).trans hy, rfl⟩,
    fun _ => .map (f := fun x => (e x).symm) (fun _ _ _ _ => ?_) apart fun x b y hy => ⟨y.2, (h' x b).trans hy, rfl⟩⟩
  simp [Equiv.eq_symm_apply, eq_comm (b := e _ _)]

/-- The circuit between two changes of names. -/
theorem _root_.QL.Compiles.renamed {A₀ B₀ : X → Type} {lay₀ : Layout (Θ × Λ) A₀} {lay₁ : Layout (Θ × Λ) B₀}
    (e : ∀ x, A₀ x ≃ A x) (e' : ∀ x, B x ≃ B₀ x) (apart : Apart lay₀) (apart' : Apart lay₁)
    (h : Compiles (O.hardware Θ rev) l C (fun u => lay₀ ⟨u.1, (e u.1).symm u.2⟩) fun u => lay₁ ⟨u.1, e' u.1 u.2⟩) :
    Compiles (O.hardware Θ rev) l (fun x => map (e x) ⨾ C x ⨾ map (e' x)) lay₀ lay₁ := by
  have inj : Injective fun u : Σ x, B x => (⟨u.1, e' u.1 u.2⟩ : Σ x, B₀ x) := (Equiv.sigmaCongrRight e').injective
  have whole := (Compiles.relabel (O := O) e apart fun x u => by rw [Equiv.symm_apply_apply]).seq
    (h.seq (.relabel e' (fun _ _ _ p q => inj (apart' _ _ _ p q)) fun _ _ => rfl))
  simpa [hardware] using whole

theorem _root_.QL.Compiles.onSnd {K : X → Type} {C : ∀ x, K x → Staged (A x) (B x)}
    {lay : Layout (Θ × Λ) fun x => K x × A x} {lay' : Layout (Θ × Λ) fun x => K x × B x}
    (h : Compiles (O.hardware Θ rev) l (fun y : Σ x, K x => C y.1 y.2) (fun a => lay ⟨a.1.1, a.1.2, a.2⟩)
      fun b => lay' ⟨b.1.1, b.1.2, b.2⟩) (apart : Apart lay) (apart' : Apart lay') :
    Compiles (O.hardware Θ rev) l (fun x => onSnd (C x)) lay lay' :=
  .renamed (fun _ => (Equiv.sigmaEquivProd ..).symm) (fun _ => Equiv.sigmaEquivProd ..) apart apart' (.ctl h)

theorem _root_.QL.Compiles.controlled {K : X → Type} [∀ x, Enc (K x)] {C : ∀ x, K x → Staged (A x) (B x)}
    {lay : Layout (Θ × Λ) fun x => K x × A x} {lay' : Layout (Θ × Λ) fun x => K x × B x}
    (h : Compiles (O.hardware Θ rev) l (fun y : Σ x, K x => C y.1 y.2) (fun a => lay ⟨a.1.1, a.1.2, a.2⟩)
      fun b => lay' ⟨b.1.1, b.1.2, b.2⟩) (apart : Apart lay) (apart' : Apart lay')
    (held : (O.hardware Θ rev).guards l (fun a => enc a.2.1) lay)
    (held' : (O.hardware Θ rev).guards l (fun b => enc b.2.1) lay') :
    Compiles (O.hardware Θ rev) l (fun x => controlled (C x)) lay lay' :=
  .renamed (fun _ => (Equiv.sigmaEquivProd ..).symm) (fun _ => Equiv.sigmaEquivProd ..) apart apart' (.guarded (.ctl h)
    (fun c hc => (held c hc).comap (fun _ => id) fun _ y hy => ⟨_, y, hy, rfl, rfl⟩)
    fun c hc => (held' c hc).comap (fun _ => id) fun _ y hy => ⟨_, y, hy, rfl, rfl⟩)

theorem _root_.QL.Compiles.onFst {K : X → Type} {C : ∀ x, K x → Staged (A x) (B x)}
    {lay : Layout (Θ × Λ) fun x => A x × K x} {lay' : Layout (Θ × Λ) fun x => B x × K x}
    (h : Compiles (O.hardware Θ rev) l (fun y : Σ x, K x => C y.1 y.2) (fun a => lay ⟨a.1.1, a.2, a.1.2⟩)
      fun b => lay' ⟨b.1.1, b.2, b.1.2⟩) (apart : Apart lay) (apart' : Apart lay') :
    Compiles (O.hardware Θ rev) l (fun x => onFst (C x)) lay lay' :=
  .renamed (fun _ => (Equiv.prodComm ..).trans (Equiv.sigmaEquivProd ..).symm)
    (fun _ => (Equiv.sigmaEquivProd ..).trans (.prodComm ..)) apart apart' (.ctl h)

/-! ## Amplitudes carried along an injection; one hardware seen inside another -/

/-- In a sum of distinct basis states, each one has its own coefficient. -/
theorem _root_.QL.Amp.sum_ket_apply {Λ B : Type} {F : Finset B} {c : B → ℂ} {z : B → Λ} (inj : Set.InjOn z F) {b}
    (hb : b ∈ F) : (∑ b ∈ F, c b • Amp.ket (z b)) (z b) = c b := by
  rw [Finset.sum_apply, Finset.sum_eq_single_of_mem b hb fun b' hb' ne => ?_]
  · simp [Amp.ket]
  · simp [Amp.ket, (mt (inj hb hb') ne.symm :)]

open scoped ENNReal in
/-- The weights of a combination of distinct basis states. -/
theorem _root_.QL.Amp.tsum_sum_ket {Λ B : Type} {F : Finset B} {c : B → ℂ} {z : B → Λ} (inj : Set.InjOn z F)
    (supp : ∀ b, c b ≠ 0 → b ∈ F) {f : Λ → ℝ≥0∞} {g : B → ℝ≥0∞} (same : ∀ b ∈ F, f (z b) = g b) :
    ∑' y, .ofReal (‖(∑ b ∈ F, c b • Amp.ket (z b)) y‖ ^ 2) * f y = ∑' b, .ofReal (‖c b‖ ^ 2) * g b := by
  classical
  rw [tsum_eq_sum (s := F.image z) fun y hy => ?_, Finset.sum_image inj, tsum_eq_sum (s := F) fun b hb => ?_]
  · exact Finset.sum_congr rfl fun b hb => by rw [Amp.sum_ket_apply inj hb, same b hb]
  · simp [not_not.1 (mt (supp b) hb)]
  · rw [Finset.sum_apply, Finset.sum_eq_zero fun b hb => ?_]
    · simp
    · simp [Amp.ket, show y ≠ z b from fun e => hy (e ▸ Finset.mem_image_of_mem z hb)]

/-- The amplitudes are moved along `v`; the other basis states get the amplitude zero. -/
noncomputable abbrev push (v : Λ → Λ') : (Λ → ℂ) →ₗ[ℂ] Λ' → ℂ := ExtendByZero.linearMap ℂ v

@[simp] theorem push_id (ψ : Λ → ℂ) : push id ψ = ψ := extend_id ..

theorem push_ket {v : Λ → Λ'} (hv : v.Injective) (y : Λ) : push v (Amp.ket y) = Amp.ket (v y) := by
  classical
  funext z
  by_cases hz : ∃ x, v x = z
  · obtain ⟨x, rfl⟩ := hz
    simp [Amp.ket, hv.extend_apply, Pi.single_apply, hv.eq_iff]
  · simp [Amp.ket, extend_apply' _ _ _ hz, Pi.single_eq_of_ne fun e => hz ⟨y, Eq.symm e⟩]

theorem push_eq_mulVec [Fintype Λ] [DecidableEq Λ'] {v : Λ → Λ'} (hv : v.Injective) (ψ : Λ → ℂ) :
    push v ψ = Crypto.funMatrix v *ᵥ ψ := funext fun z => by
  by_cases hz : ∃ y, v y = z
  · obtain ⟨y, rfl⟩ := hz
    rw [Crypto.funMatrix_mulVec_apply hv]
    exact hv.extend_apply ..
  · rw [Crypto.funMatrix_mulVec_of_ne fun y e => hz ⟨y, e.symm⟩]
    exact extend_apply' _ _ _ hz

/-- `L'` acts as `L` on the part `part z` of a basis state `z`, which `fill u z` replaces by `u`. -/
theorem map_push {L : (Λ → ℂ) →ₗ[ℂ] Λ → ℂ} {L' : (Λ' → ℂ) →ₗ[ℂ] Λ' → ℂ} {part : Λ' → Λ} {fill : Λ → Λ' → Λ'}
    (read : ∀ u z, part (fill u z) = u) (same : ∀ z, fill (part z) z = z)
    (twice : ∀ u u' z, fill u (fill u' z) = fill u z) (act : ∀ ψ u z, L' ψ (fill u z) = L (fun v => ψ (fill v z)) u)
    (y ψ) : L' (push (fill · y) ψ) = push (fill · y) (L ψ) := funext fun z => by
  have inj : Injective (fill · y) := fun u v e => (read u y).symm.trans ((congrArg part e).trans (read v y))
  by_cases hz : ∃ u, fill u y = z
  · obtain ⟨u, rfl⟩ := hz
    simp only [act, ExtendByZero.linearMap_apply, inj.extend_apply]
  · have zero : (fun v => push (fill · y) ψ (fill v z)) = 0 := funext fun v => extend_apply' _ _ _ fun ⟨u, e⟩ =>
      hz ⟨part z, by rw [← twice _ u, e, twice, same]⟩
    rw [← same z, act, zero, map_zero, same]
    exact (extend_apply' _ (fun _ => (0 : ℂ)) _ hz).symm

open Classical in
/-- A combination of distinct basis states that is moved along `v` is a combination of the states `v y`. -/
theorem exists_of_push_eq_sum [Nonempty Λ] {v : Λ → Λ'} (hv : v.Injective) {ψ : Λ → ℂ} {B : Type} {F : Finset B}
    {c : B → ℂ} {z : B → Λ'} (inj : Set.InjOn z F) (sum : push v ψ = ∑ b ∈ F, c b • Amp.ket (z b)) :
    ∃ w : B → Λ, (∀ b ∈ F.filter (c · ≠ 0), v (w b) = z b) ∧ ψ = ∑ b ∈ F.filter (c · ≠ 0), c b • Amp.ket (w b) := by
  have inside b (hb : b ∈ F.filter (c · ≠ 0)) : ∃ w, v w = z b := by_contra fun off => by
    obtain ⟨mem, ne⟩ := Finset.mem_filter.1 hb
    exact ne (((congrFun sum _).trans (Amp.sum_ket_apply inj mem)).symm.trans (extend_apply' _ _ _ off))
  choose! w hw using inside
  refine ⟨w, hw, funext fun y => ?_⟩
  rw [← hv.extend_apply ψ 0, ← ExtendByZero.linearMap_apply ℂ, sum,
    ← Finset.sum_filter_of_ne (p := (c · ≠ 0)) fun b _ ne => left_ne_zero_of_smul ne, Finset.sum_apply,
    Finset.sum_apply]
  exact Finset.sum_congr rfl fun b hb => by simp [← hw b hb, Amp.ket, Pi.single_apply, hv.eq_iff]

/-- What holds for each operation holds for the list. -/
theorem run_flatMap {ok : G → Prop} {f : G → List G'} {J : (Λ → ℂ) → Λ' → ℂ}
    (act : ∀ g, ok g → ∀ ψ, O'.run (f g) (J ψ) = J (O.act g ψ)) (hl : ∀ g ∈ l, ok g) (ψ) :
    O'.run (l.flatMap f) (J ψ) = J (O.run l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [List.flatMap_cons, run_append, act g (hl g (.head _)), ih fun g hg => hl g (.tail _ hg), run_cons]

/-- The inverse of the inverse list does what the list does, if this holds for each operation. -/
theorem run_adj_adj (one : ∀ g ψ, O.run (O.adj (O.inv g)) ψ = O.act g ψ) (l : List G) :
    O.run (O.adj (O.adj l)) = O.run l := LinearMap.ext fun ψ => by
  rw [show O.adj (O.adj l) = l.flatMap fun g => O.adj (O.inv g) by simp [adj, List.reverse_flatMap, List.flatMap_assoc]]
  exact run_flatMap (ok := ⊤) (J := id) (fun g _ => one g) (fun _ _ => trivial) ψ

/-- Beside `θ` the basis state `y` is seen as `view θ y`, and the wire `i` is the wire `wire i`. -/
structure Sees {R : Type} (O : Acts G Λ ι) (O' : Acts G' Λ' ι') (view : R → Λ → Λ') (wire : ι → ι') : Prop where
  inj : ∀ θ θ' y y', view θ y = view θ' y' → view θ = view θ' ∧ y = y'
  wires : wire.Injective
  bit : ∀ θ y i, O'.bit (view θ y) (wire i) = O.bit y i
  rows : ∀ r, O.row r → O'.row fun n => (r n).map wire
  other : ∀ θ, ∀ j ∉ Set.range wire, ∀ y y', O.rest y y' → O'.bit (view θ y) j = O'.bit (view θ y') j
  rest : ∀ θ y y', O.rest y y' → O'.rest (view θ y) (view θ y')

/-- The old tag says what lies beside; it is determined by this and the new tag. -/
abbrev Tells {R : Type} (view : R → Λ → Λ') (out : Θ → R) (tag : Θ → Θ') : Prop :=
  ∀ θ θ', view (out θ) = view (out θ') → tag θ = tag θ' → θ = θ'

namespace Sees

/-- Nothing lies beside. -/
theorem fixed {v : Λ → Λ'} {wire : ι → ι'} (inj : v.Injective) (wires : wire.Injective)
    (bit : ∀ y i, O'.bit (v y) (wire i) = O.bit y i) (rows : ∀ r, O.row r → O'.row fun n => (r n).map wire)
    (other : ∀ j ∉ Set.range wire, ∀ y y', O.rest y y' → O'.bit (v y) j = O'.bit (v y') j)
    (rest : ∀ y y', O.rest y y' → O'.rest (v y) (v y')) : Sees O O' (fun _ : Unit => v) wire :=
  ⟨fun _ _ _ _ e => ⟨rfl, inj e⟩, wires, fun _ => bit, rows, fun _ => other, fun _ => rest⟩

/-- The same basis states and wires. -/
theorem same {O' : Acts G' Λ ι} (bit : O'.bit = O.bit := by rfl) (row : O'.row = O.row := by rfl)
    (rest : O'.rest = O.rest := by rfl) : Sees O O' (fun _ : Unit => id) id :=
  fixed injective_id injective_id (by simp [bit]) (by simp [row]) (fun j off => (off ⟨j, rfl⟩).elim) (by simp [rest])

variable {R : Type} {view : R → Λ → Λ'} {wire : ι → ι'} (S : Sees O O' view wire) {out : Θ → R} {tag : Θ → Θ'}
  {rev' : Prop}
include S

theorem elim_map (θ y) (w : Option ι) : (w.map wire).elim false (O'.bit (view θ y)) = w.elim false (O.bit y) := by
  cases w <;> simp [S.bit]

theorem reads {A : Type} {v : A → BinaryTree} {lay good good'} (h : O.Reads good v lay)
    (le : ∀ w, good w → good' (wire w)) :
    O'.Reads good' v fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2) := by
  obtain ⟨r, path, row, once, wires, h⟩ := h
  refine ⟨fun i => (r i).map wire, path, row.map (S.rows r row.1), once.map S.wires, fun i _ hw => ?_, fun a _ hy => ?_⟩
  · obtain ⟨w, hw', rfl⟩ := Option.map_eq_some_iff.1 hw
    exact le w (wires i w hw')
  · obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
    exact (h a y hy').congr fun i => S.elim_map ..

/-- If `l'` writes on the wire `wire w`, then `l` writes on `w`. -/
theorem guards {l' : List G'} {A : Type} {v : A → BinaryTree} {lay} (h : (O.hardware Θ rev).guards l v lay)
    (writes : ∀ c' ∈ O'.writes, ∃ c ∈ O.writes, ∀ g' ∈ l', ∀ w, c' g' (wire w) → ∃ g ∈ l, c g w) :
    (O'.hardware Θ' rev').guards l' v fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2) := fun c' hc' =>
  have ⟨c, hc, back⟩ := writes c' hc'
  S.reads (h c hc) fun w off g' hg' hit => have ⟨g, hg, hit⟩ := back g' hg' w hit; off g hg hit

theorem spells {r} {v : ∀ x, A x → BinaryTree} (h : RowSpells (O.bit ·.2) r v lay) :
    RowSpells (O'.bit ·.2) (fun n => (r n).map wire) v
      fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2) := by
  intro a _ hy i
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact (S.elim_map ..).trans (h a y hy' i)

variable (tells : Tells view out tag)
include tells

theorem injective : Injective fun y : Θ × Λ => (tag y.1, view (out y.1) y.2) := fun _ _ e =>
  have ⟨beside, same⟩ := S.inj _ _ _ _ (congrArg Prod.snd e)
  Prod.ext (tells _ _ beside (congrArg Prod.fst e)) same

theorem applies {l' : List G'} (h : O.Applies l U lay lay' strict)
    (run : ∀ θ ψ, O'.run l' (push (view θ) ψ) = push (view θ) (O.run l ψ))
    (plain : (∀ g ∈ l, O.plain g) → ∀ g ∈ l', O'.plain g) {strict' : Prop}
    (le : strict' → strict ∨ O'.Plain := by exact .inl) :
    O'.Applies l' U (fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2))
      (fun b => (lay' b).map fun y => (tag y.1, view (out y.1) y.2)) strict' := by
  refine ⟨h.apart.map (S.injective tells), fun x a _ hy => ?_, fun s a occ => (le s).elim
    (fun s => plain (h.plain s a (by simpa using occ))) fun all g _ => all.plain g⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  obtain ⟨F, z, supp, places, act⟩ := h.run x a y hy'
  have inj : (view (out y.1)).Injective := fun u u' e => (S.inj _ _ _ _ e).2
  refine ⟨F, fun b => view (out y.1) (z b), supp, fun b hb => by rw [places b hb]; rfl, ?_⟩
  simp only [← push_ket inj, run, act, map_sum, map_smul]

theorem shows {A : Type} {v : A → BinaryTree} {lay} (h : (O.hardware Θ rev).shows l v lay) :
    (O'.hardware Θ' rev').shows [] v fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2) := by
  obtain ⟨-, apart, r, path, row, once, h⟩ := h
  refine ⟨rfl, apart.map (S.injective tells), fun i => (r i).map wire, path, row.map (S.rows r row.1),
    once.map S.wires, fun a _ hy => ?_⟩
  obtain ⟨y, hy', rfl⟩ := Option.map_eq_some_iff.1 hy
  exact (h a y hy').congr fun i => S.elim_map ..

theorem leaves {A : Type} {v} {alike : A → A → Prop} {lay} (h : (O.hardware Θ rev).leaves l v alike lay) :
    (O'.hardware Θ' rev').leaves [] v alike fun a => (lay a).map fun y => (tag y.1, view (out y.1) y.2) := by
  refine ⟨rfl, h.2.1.map (S.injective tells), h.2.2.map_wires wire (fun _ => S.bit _ _) ?_ ?_⟩
  · rintro j off ⟨θ, y⟩ ⟨_, y'⟩ ⟨⟨⟩, near⟩
    exact S.other _ j off y y' near
  · rintro ⟨θ, y⟩ ⟨_, y'⟩ ⟨⟨⟩, near⟩
    exact ⟨rfl, S.rest _ y y' near⟩

end Sees

/-! ## The part of the hardware that a list uses -/

/-- The place in the smaller hardware, if there is one. -/
@[expose] noncomputable def within (v : Λ → Λ') (y : Θ × Λ') : Option (Θ × Λ) := (partialInv v y.2).map (y.1, ·)

section
variable {m : G → G'} {v : Λ → Λ'} {lay : Layout (Θ × Λ') A} {lay' : Layout (Θ × Λ') B} (hv : v.Injective)
  (act : ∀ g ψ, O'.act (m g) (push v ψ) = push v (O.act g ψ))
include hv

theorem bind_within {u : Option (Θ × Λ')} {y} : u.bind (within v) = some y ↔ u = some (y.1, v y.2) := by
  cases u <;> simp [within, hv.isPartialInv _ _, Prod.ext_iff, and_comm, eq_comm]

private theorem apart_within {A : Type} {lay : A → Option (Θ × Λ')} (h : Apart lay) :
    Apart fun a => (lay a).bind (within v) := fun _ _ _ p q => h _ _ _ ((bind_within hv).1 p) ((bind_within hv).1 q)

include act

private theorem applies_within (plain : ∀ g, O'.plain (m g) → O.plain g) (h : O'.Applies (l.map m) U lay lay' strict) :
    O.Applies l U (fun a => (lay a).bind (within v)) (fun b => (lay' b).bind (within v)) strict := by
  have run (l : List G) ψ : O'.run (l.map m) (push v ψ) = push v (O.run l ψ) :=
    List.map_eq_flatMap ▸ run_flatMap (ok := ⊤) (f := fun g => [m g]) (fun g _ => act g) (fun _ _ => trivial) ψ
  refine ⟨apart_within hv h.apart, fun x a u hu => ?_, fun s a occ g hg =>
    plain g (h.plain s a (Option.isSome_of_isSome_bind occ) _ (List.mem_map_of_mem hg))⟩
  obtain ⟨F, z, supp, places, sum⟩ := h.run x a _ ((bind_within hv).1 hu)
  rw [← push_ket hv, run] at sum
  have : Nonempty Λ := ⟨u.2⟩
  obtain ⟨w, inside, sum⟩ := exists_of_push_eq_sum hv (h.apart.injOn places) sum
  exact ⟨_, w, fun b hb => by simp [hb, supp b hb],
    fun b hb => (bind_within hv).2 (inside b hb ▸ places b (Finset.mem_filter.1 hb).1), sum⟩

/-- The list uses the basis states `v y` only; the wires outside `wire` are blank. -/
theorem restrict {wire : ι → ι'} (hw : wire.Injective)
    (bit : ∀ y i, O'.bit (v y) (wire i) = O.bit y i) (blank : ∀ y, ∀ w ∉ Set.range wire, O'.bit (v y) w = false)
    (rows : ∀ r, O'.row r → O.row fun n => (r n).bind (partialInv wire))
    (rest : ∀ y y', O'.rest (v y) (v y') → O.rest y y') (h : Compiles (O'.hardware Θ False) (l.map m) C lay lay')
    (plain : ∀ g, O'.plain (m g) → O.plain g := by exact fun _ _ => trivial)
    (defers : O'.defers → O.defers := by exact id)
    (observes : ∀ l r, O'.observes (l.map m) r → ∃ r', O.observes l r' ∧ r = fun n => (r' n).map wire := by
      exact fun _ _ => False.elim)
    (writes : ∀ c ∈ O.writes, ∃ c' ∈ O'.writes, ∀ g w, c g w → c' (m g) (wire w) := by nofun) :
    Compiles (O.hardware Θ False) l C (fun a => (lay a).bind (within v)) fun b => (lay' b).bind (within v) := by
  have reads {A : Type} {value : A → BinaryTree} {lay good good'} (h : O'.Reads (Θ := Θ) good' value lay)
      (le : ∀ w, good' (wire w) → good w) : O.Reads good value fun a => (lay a).bind (within v) := by
    obtain ⟨r, path, straight, row, wires, h⟩ := h
    refine ⟨fun n => (r n).bind (partialInv wire), path, straight.bind (rows r straight.1), fun n n' i hi hi' => ?_,
      fun n i hi => ?_, fun a u hu => ?_⟩
    · simp only [Option.bind_eq_some_iff, hw.isPartialInv _ _, exists_eq_right'] at hi hi'
      exact row _ _ _ hi hi'
    · simp only [Option.mem_def, Option.bind_eq_some_iff, hw.isPartialInv _ _, exists_eq_right'] at hi
      exact le i (wires n _ hi)
    · refine (h a _ ((bind_within hv).1 hu)).congr fun n => ?_
      dsimp only
      obtain _ | w := r n
      · rfl
      by_cases mem : w ∈ Set.range wire
      · obtain ⟨i, rfl⟩ := mem
        simp [partialInv_left hw, bit]
      · simp [partialInv, blank _ w mem, show ¬∃ i, wire i = w from mem]
  refine h.divide (H := O'.hardware Θ False) (H' := O.hardware Θ False) (next := fun _ _ => ())
    (see := fun _ => (·.bind (within v))) (R := fun _ l' l => l.map m = l') (fun _ _ _ => rfl) id onward
    (fun _ _ _ => rfl) (fun _ _ _ _ r => ⟨_, rfl, r⟩) (fun _ _ _ _ => List.map_eq_append_iff.1)
    (by rintro _ _ l _ _ _ _ _ _ rfl h; exact ⟨applies_within hv act plain h.1, nofun⟩) ?_ ?_ (s := ()) rfl (.inr ?_)
    (guards := ?_)
  · rintro _ _ l _ value lay same ⟨rfl, sep, r, path, straight, row, h⟩
    obtain ⟨r, path, straight, row, -, h⟩ :=
      reads (good := ⊤) (good' := ⊤) ⟨r, path, straight, row, fun _ _ _ => trivial, h⟩ fun _ => id
    exact ⟨rfl, List.map_eq_nil_iff.1 same, apart_within hv sep, r, path, straight, row, h⟩
  · rintro _ _ l _ value alike lay same ⟨rfl, sep, h⟩
    refine ⟨rfl, List.map_eq_nil_iff.1 same, apart_within hv sep, h.view (V := fun y u => y = (u.1, v u.2))
      (fun _ _ hu => ⟨_, (bind_within hv).1 hu, rfl⟩) (fun i => .inl ⟨wire i, ?_⟩) ?_⟩
    · rintro _ u rfl
      exact (bit u.2 i).symm
    · rintro _ _ u u' rfl rfl near
      exact near.imp_right (rest _ _)
  · rintro _ _ l _ _ value lay lay' rfl (⟨lax, idle, -⟩ | ⟨forth, idle, _, row, read⟩)
    · exact .inl ⟨defers lax, applies_within hv act plain idle, nofun⟩
    obtain ⟨r, marked, rfl⟩ := observes l _ row
    refine .inr ⟨forth, applies_within hv act plain idle, r, marked, fun a u hu i => ?_⟩
    rw [← read a _ ((bind_within hv).1 hu) i]
    dsimp only
    cases r i <;> simp [bit]
  · rintro _ _ l _ value lay rfl h
    refine and_self_iff.2 fun c hc => ?_
    obtain ⟨c', hc', forth⟩ := writes c hc
    exact reads (h c' hc') fun w off g hg hit => off _ (List.mem_map_of_mem hg) (forth g w hit)

end

/-! ## Gates on some of the wires -/

theorem _root_.Function.Injective.extend_twice {κ α : Type} {e : ι → κ} (he : e.Injective) (u u' : ι → α) (y : κ → α) :
    extend e u (extend e u' y) = extend e u y :=
  he.extend_eq (fun _ => he.extend_apply ..) fun k hk => by simp [extend_apply' _ _ _ (not_exists.2 hk)]

/-- A circuit on some of the wires, the others holding `y`. -/
theorem _root_.QL.Circ.act_on_push [Extra] {κ : Type} [DecidableEq ι] [DecidableEq κ] {e : ι → κ} (he : e.Injective)
    (D : Circ ι) (y ψ) : (D.on e).act (push (extend e · y) ψ) = push (extend e · y) (D.act ψ) :=
  map_push (part := (· ∘ e)) (fill := extend e) (extend_comp he) (extend_comp_self e) he.extend_twice
    (Circ.act_on_extend he) y ψ

/-- A list acts as its operations do, one after the other. -/
theorem run_eq_foldl (O : Acts G Λ ι) (l : List G) (ψ) : O.run l ψ = l.foldl (fun ψ g => O.act g ψ) ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih => exact ih _

end Acts

end QL
