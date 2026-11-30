/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Registers.Lined
public import QL.Quantum.Ops.Act

/-! # Compilation of staged circuits: general rules, and the hardware of lists of operations -/

public section

namespace QL

open Matrix

universe u v

variable {P : Type u} {P' : Type v} {Λ Λ' : Type} {H : Hardware P Λ} {H' : Hardware P' Λ'}

/-! ## What is left on the qubits -/

section
variable {A A' ι ι' : Type} {bit : Λ → ι → Bool} {bit' : Λ' → ι' → Bool} {rest : Λ → Λ → Prop} {rest' : Λ' → Λ' → Prop}
  {v : A → List Bool × ℕ → Bool} {alike : A → A → Prop} {lay : A → Option Λ} {lay' : A → Option Λ'}

/-- As `Only`; the places of basis states that are alike also agree in what does not lie on the wires. -/
structure Sole (bit : Λ → ι → Bool) (rest : Λ → Λ → Prop) (v : A → List Bool × ℕ → Bool) (alike : A → A → Prop)
    (lay : A → Option Λ) : Prop where
  only : Only bit v alike lay
  rest : ∀ a a', alike a a' → ∀ y ∈ lay a, ∀ y' ∈ lay a', rest y y'

theorem Only.sole (h : Only bit v alike lay) : Sole bit ⊤ v alike lay := ⟨h, fun _ _ _ _ _ _ _ => trivial⟩

/-- Other names for some of the basis states. -/
theorem Sole.comap (h : Sole bit rest v alike lay) {v' : A' → List Bool × ℕ → Bool} {alike' : A' → A' → Prop}
    {lay₁ : A' → Option Λ} {R : A' → A → Prop} (mem : ∀ a, ∀ y ∈ lay₁ a, ∃ b, R a b ∧ v b = v' a ∧ y ∈ lay b)
    (le : ∀ a a' b b', R a b → R a' b' → alike' a a' → alike b b') : Sole bit rest v' alike' lay₁ := by
  have pair {T : Λ → Λ → Prop} (old : ∀ b b', alike b b' → ∀ y ∈ lay b, ∀ y' ∈ lay b', T y y') (a a')
      (near : alike' a a') (y) (hy : y ∈ lay₁ a) (y') (hy' : y' ∈ lay₁ a') : T y y' :=
    have ⟨b, r, _, place⟩ := mem a y hy
    have ⟨b', r', _, place'⟩ := mem a' y' hy'
    old b b' (le _ _ _ _ r r' near) y place y' place'
  refine ⟨fun i => (h.only i).imp (.imp fun p held a y hy => ?_) pair, pair h.rest⟩
  obtain ⟨b, -, eq, place⟩ := mem a y hy
  exact eq ▸ held b y place

theorem Sole.comp (h : Sole bit rest v alike lay) {f : A' → A} {alike' : A' → A' → Prop}
    (le : ∀ a a', alike' a a' → alike (f a) (f a')) : Sole bit rest (fun a => v (f a)) alike' fun a => lay (f a) :=
  h.comap (R := fun a b => f a = b) (fun _ _ hy => ⟨_, rfl, rfl, hy⟩) fun _ _ _ _ e e' near => e ▸ e' ▸ le _ _ near

/-- The place `y` is seen as `z` if `V y z`: a wire is one of the old wires, or it depends on the rest only. -/
theorem Sole.view (h : Sole bit rest v alike lay) {V : Λ → Λ' → Prop} (mem : ∀ a, ∀ z ∈ lay' a, ∃ y ∈ lay a, V y z)
    (wires : ∀ j, (∃ i, ∀ y z, V y z → bit' z j = bit y i) ∨
      ∀ y y' z z', V y z → V y' z' → rest y y' → bit' z j = bit' z' j)
    (rests : ∀ y y' z z', V y z → V y' z' → rest y y' → rest' z z') : Sole bit' rest' v alike lay' := by
  have pair {T : Λ' → Λ' → Prop} (seen : ∀ y y' z z', V y z → V y' z' → rest y y' → T z z') (a a')
      (near : alike a a') (z) (hz : z ∈ lay' a) (z') (hz' : z' ∈ lay' a') : T z z' :=
    have ⟨y, hy, r⟩ := mem a z hz
    have ⟨y', hy', r'⟩ := mem a' z' hz'
    seen _ _ _ _ r r' (h.rest a a' near y hy y' hy')
  refine ⟨fun j => ?_, pair rests⟩
  obtain ⟨i, same⟩ | other := wires j
  · refine (h.only i).imp (.imp fun p held a z hz => ?_) fun const a a' near z hz z' hz' => ?_ <;>
      obtain ⟨y, hy, r⟩ := mem a z hz
    · exact (same y z r).trans (held a y hy)
    · obtain ⟨y', hy', r'⟩ := mem a' z' hz'
      rw [same _ _ r, same _ _ r', const a a' near y hy y' hy']
  · exact .inr (pair other)

theorem Sole.map (h : Sole bit rest v alike lay) {view : Λ → Λ'}
    (wires : ∀ j, (∃ i, ∀ y, bit' (view y) j = bit y i) ∨ ∀ y y', rest y y' → bit' (view y) j = bit' (view y') j)
    (rests : ∀ y y', rest y y' → rest' (view y) (view y')) : Sole bit' rest' v alike fun a => (lay a).map view :=
  h.view (V := fun y z => view y = z) (fun _ _ => Option.map_eq_some_iff.1)
    (fun j => (wires j).imp (.imp fun _ same _ _ e => e ▸ same _) fun other _ _ _ _ e e' => e ▸ e' ▸ other _ _)
    fun _ _ _ _ e e' => e ▸ e' ▸ rests _ _

/-- The wire `i` is now the wire `e i`. -/
theorem Sole.map_wires (h : Sole bit rest v alike lay) {view : Λ → Λ'} (e : ι → ι')
    (same : ∀ y i, bit' (view y) (e i) = bit y i)
    (other : ∀ j ∉ Set.range e, ∀ y y', rest y y' → bit' (view y) j = bit' (view y') j)
    (rests : ∀ y y', rest y y' → rest' (view y) (view y')) : Sole bit' rest' v alike fun a => (lay a).map view :=
  h.map (fun j => (em (j ∈ Set.range e)).imp (fun ⟨i, hi⟩ => ⟨i, fun y => hi ▸ same y i⟩) (other j)) rests

/-- The words `bits y`, whose qubit `i` is a wire or depends on the rest only. -/
theorem Sole.words {n : ℕ} (h : Sole bit rest v alike lay) {view : Λ → Λ'} {bits : Λ' → BitVec n}
    (wires : ∀ j : Fin n, (∃ i, ∀ y, (bits (view y))[j] = bit y i) ∨
      ∀ y y', rest y y' → (bits (view y))[j] = (bits (view y'))[j]) :
    Only (fun z => (bits z).getLsbD) v alike fun a => (lay a).map view := by
  refine (h.map (rest' := ⊤) (fun j => ?_) fun _ _ _ => trivial).only
  obtain low | high := lt_or_ge j n
  · simpa only [Fin.getElem_fin, BitVec.getLsbD_eq_getElem low] using wires ⟨j, low⟩
  · exact .inr fun _ _ _ => by simp only [BitVec.getLsbD_of_ge _ _ high]

theorem BinaryTree.subtree_append (t : BinaryTree) (p q : List Bool) :
    t.subtree (p ++ q) = (t.subtree p).subtree q := by
  induction p generalizing t with
  | nil => rfl
  | cons b p ih => cases b <;> exact ih _

/-- The value at `i` is a part of the table of a function. -/
theorem BinaryTree.exists_path {ι : Type} {β : ι → Type} [Enumeration ι] [Enc ι] [∀ i, Enc (β i)] (i : ι) :
    ∃ path, ∀ f : ∀ i, β i, (enc f).subtree path = enc (f i) := by
  suffices ∀ l : List ι, i ∈ l → ∃ path, ∀ f : ∀ i, β i,
      (enc (l.map fun i => (⟨i, f i⟩ : Σ i, β i))).subtree path = enc (f i) from this _ (Enumeration.complete i)
  intro l mem
  induction mem with
  | head => exact ⟨[false, true], fun _ => rfl⟩
  | tail _ _ ih => exact have ⟨path, h⟩ := ih; ⟨true :: path, h⟩

/-- Each of countably many wires has a name among the numbers of bits. -/
theorem exists_names (ι : Type) [Countable ι] : ∃ name : List Bool × ℕ → Option ι, ∀ i, ∃ p, name p = some i :=
  have ⟨f, inj⟩ := Countable.exists_injective_nat ι
  ⟨fun p => Function.partialInv f p.2, fun i => ⟨([], f i), Function.partialInv_left inj i⟩⟩

/-- Members of a family that are alike belong to one index. -/
theorem lex_bot_iff {X : Type} {A : X → Type} {alike : ∀ x, A x → A x → Prop} {a a' : Σ x, A x} :
    Sigma.Lex ⊥ alike a a' ↔ ∃ x u u', a = ⟨x, u⟩ ∧ a' = ⟨x, u'⟩ ∧ alike x u u' :=
  ⟨fun | .right u u' h => ⟨_, u, u', rfl, rfl, h⟩ | .left _ _ h => h.elim,
    by rintro ⟨x, u, u', rfl, rfl, h⟩; exact .right u u' h⟩

end

/-! ## Measurements that are deferred -/

open Classical in
/-- A segment that stands for a measurement does nothing. -/
class Hardware.Idles (H : Hardware P Λ) : Prop where
  idle : ∀ {p X} {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay lay'}, H.measures p v lay lay' →
    H.applies p (fun _ => 1) lay lay'

open Classical in
/-- A segment that does nothing may stand for a measurement. -/
class Hardware.Defers (H : Hardware P Λ) : Prop where
  defer : ∀ {p X} {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay lay'}, H.applies p (fun _ => 1) lay lay' →
    H.measures p v lay lay'

section
variable {G K W : Type} {n : ℕ} [DecidableEq Λ] {run : G → (Λ → ℂ) → Λ → ℂ} {bits : Λ → BitVec n} {T} [Fintype W]
  [DecidableEq W]

instance : (Hardware.inOrder run bits T).Idles := ⟨id⟩
instance : (Hardware.inOrder run bits T).Defers := ⟨id⟩
instance : (unitaries K W).Idles := ⟨id⟩
instance : (unitaries K W).Defers := ⟨id⟩

end

/-- Both defer their measurements, or `T` says how a measurement passes from one to the other. -/
abbrev Hardware.DeferOr (H : Hardware P Λ) (H' : Hardware P' Λ') (T : Prop) : Prop := H.Idles ∧ H'.Defers ∨ T

/-- The measurements are deferred. -/
macro "deferred" : tactic => `(tactic| (refine .inl ⟨?_, ?_⟩ <;> first | infer_instance | exact ⟨id⟩))

/-- The hardware does not see which qubits are controls, or it is the same hardware. -/
macro "unguarded" : tactic => `(tactic| first
  | (intros; exact ⟨trivial, trivial⟩) | (intros; exact ⟨nofun, nofun⟩) | (intros; exact trivial)
  | (intros; assumption) | (intros; exact nofun) | (intros; contradiction))

/-! ## From one hardware to another -/

/-- What a basis state that occurs is mapped to occurs. -/
@[expose]
def Layout.Onward {Λ X : Type} {A B : X → Type} (U : ∀ x, Matrix (B x) (A x) ℂ) (lay : Layout Λ A) (lay' : Layout Λ B) :
    Prop := ∀ x a b, U x b a ≠ 0 → (lay ⟨x, a⟩).isSome → (lay' ⟨x, b⟩).isSome

open Classical in
/-- This holds of every segment that applies an operator or measures. -/
structure Hardware.Onward (H : Hardware P Λ) : Prop where
  applies : ∀ {p X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}, H.applies p U lay lay' →
    Layout.Onward U lay lay'
  measures : ∀ {p X} {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay lay'}, H.measures p v lay lay' →
    Layout.Onward (fun _ => 1) lay lay'

theorem Hardware.onward_inOrder {G : Type} {n : ℕ} [DecidableEq Λ] {run : G → (Λ → ℂ) → Λ → ℂ} {bits : Λ → BitVec n}
    {T} : (inOrder run bits T).Onward :=
  have step {l X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
      (h : (inOrder run bits T).applies l U lay lay') : Layout.Onward U lay lay' := fun x a b ne occurs =>
    have ⟨_, hy⟩ := Option.isSome_iff_exists.1 occurs
    have ⟨_, _, supp, places, _⟩ := h.2 x a _ hy
    Option.isSome_of_eq_some (places b (supp b ne))
  ⟨step, step⟩

namespace Compiles

open Classical in
theorem onward (step : H.Onward) {p X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay'}
    (h : Compiles H p C lay lay') : Layout.Onward (fun x => (C x).mat) lay lay' := by
  induction h with
  | step h => exact step.applies h
  | measured h => exact step.measures h
  | holds | only => exact fun x a b ne => by obtain rfl : b = a := by_contra fun e => ne (one_apply_ne e); exact id
  | seq _ _ ih ih' =>
    intro x a c ne ha
    obtain ⟨b, hb⟩ : ∃ b, _ := by_contra fun e => ne (finsum_eq_zero_of_forall_eq_zero (not_not.1 <| not_exists.1 e ·))
    exact ih' x b c (left_ne_zero_of_mul hb) (ih x a b (right_ne_zero_of_mul hb) ha)
  | ctl _ ih =>
    rintro x ⟨k, a⟩ ⟨k', b⟩ ne
    obtain rfl : k' = k := by_contra fun e => ne (blockDiagonal'_apply_ne _ _ _ e)
    exact ih ⟨x, k'⟩ a b fun zero => ne ((blockDiagonal'_apply_eq ..).trans zero)
  | named _ ih | guarded _ _ _ ih => exact ih
  | settled _ _ _ _ h => exact h
  | before h _ ih => exact fun x a b ne ha => ih x a b ne (step.applies h x a a (by simp) ha)
  | after _ h ih => exact fun x a b ne ha => step.applies h x b b (by simp) (ih x a b ne ha)
  | occurring φ _ _ h _ ih =>
    intro x a b ne ha
    obtain ⟨x, rfl⟩ : x ∈ Set.range φ := by_contra fun e => by simp [h ⟨x, a⟩ e] at ha
    exact ih x a b ne ha

/-- The places are seen through `see` before the circuit and through `see'` after it; `none` is seen as `none`. -/
private theorem settled_seen {see see' : Option Λ → Option Λ'} (blank : see none = none) (blank' : see' none = none)
    (seen : (∀ y, (see' (some y)).isSome) ∨ H'.Onward) {p X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)}
    {lay part : Layout Λ A} {lay' part' : Layout Λ B} (may : H'.settles)
    (h : Compiles H' p C (fun a => see (lay a)) fun b => see' (lay' b)) (src : ∀ a, part a = lay a ∨ part a = none)
    (tgt : ∀ b, part' b = lay' b ∨ part' b = none) (reached : Layout.Onward (fun x => (C x).mat) part part') :
    Compiles H' p (fun x => Staged.settled (C x)) (fun a => see (part a)) fun b => see' (part' b) := by
  refine .settled may h (fun a => (src a).imp (congrArg see) (by simp [·, blank]))
    (fun b => (tgt b).imp (congrArg see') (by simp [·, blank'])) fun x a b ne occurs => ?_
  have present : part ⟨x, a⟩ ≠ none := fun e => by simp [e, blank] at occurs
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (reached x a b ne (Option.isSome_iff_ne_none.2 present))
  obtain total | step := seen
  · exact hy ▸ total y
  · rw [(tgt ⟨x, b⟩).resolve_right (by simp [hy])]
    exact h.onward step x a b ne ((src ⟨x, a⟩).resolve_right present ▸ occurs)

/-- From one hardware to another. A segment `p` that starts in the situation `s` ends in `next p s` and stands for a
segment `p'` with `R s p p'`; a place `l` is seen as `see s l`. -/
theorem cut {σ : Type} {next : P → σ → σ} {R : σ → P → P' → Prop} {see : σ → Option Λ → Option Λ'} {ok : σ → P → Prop}
    (next_append : ∀ p q s, next (H.append p q) s = next q (next p s))
    (ok_append : ∀ p q s, ok s (H.append p q) → ok s p ∧ ok (next p s) q)
    (append : ∀ s p q p' q', R s p p' → R (next p s) q q' → R s (H.append p q) (H'.append p' q'))
    (name : ∀ s n p p', R s p p' → R s (H.name n p) (H'.name n p'))
    (seen : (∀ s y, (see s (some y)).isSome) ∨ H'.Onward)
    (applies : ∀ s p {X : Type} {A B : X → Type} (U : ∀ x, Matrix (B x) (A x) ℂ) lay lay', ok s p →
      H.applies p U lay lay' → ∃ p', R s p p' ∧
        H'.applies p' U (fun a => see s (lay a)) fun b => see (next p s) (lay' b))
    (shows : ∀ s p {A : Type} (v : A → BinaryTree) lay, ok s p → H.shows p v lay →
      next p s = s ∧ ∃ p', R s p p' ∧ H'.shows p' v fun a => see s (lay a))
    (leaves : ∀ s p {A : Type} v (alike : A → A → Prop) lay, ok s p → H.leaves p v alike lay →
      next p s = s ∧ ∃ p', R s p p' ∧ H'.leaves p' v alike fun a => see s (lay a))
    {p X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles H p C lay lay') (s : σ)
    (hs : ok s p) (settles : H.settles → H'.settles := by exact id)
    (measures : H.DeferOr H' (∀ s p {X : Type} {A : X → Type} (v : ∀ x, A x → BinaryTree) lay lay', ok s p →
      H.measures p v lay lay' → ∃ p', R s p p' ∧ Compiles H' p' (fun x => .measured (v x))
        (fun a => see s (lay a)) fun b => see (next p s) (lay' b)) := by deferred)
    (unnamed : ∀ s n p, next (H.name n p) s = next p s ∧ (ok s (H.name n p) → ok s p) := by
      exact fun _ _ _ => ⟨rfl, id⟩)
    (blank : ∀ s, see s none = none := by exact fun _ => rfl)
    (guards : ∀ s p p' {A : Type} (v : A → BinaryTree) lay, ok s p → R s p p' → H.guards p v lay →
      (H'.guards p' v fun a => see s (lay a)) ∧ H'.guards p' v fun a => see (next p s) (lay a) := by unguarded) :
    ∃ p', R s p p' ∧ Compiles H' p' C (fun a => see s (lay a)) fun b => see (next p s) (lay' b) := by
  induction h generalizing s with
  | step h => exact (applies s _ _ _ _ hs h).imp fun _ h => ⟨h.1, .step h.2⟩
  | holds h =>
    obtain ⟨e, p', r, h⟩ := shows s _ _ _ hs h
    exact ⟨p', r, e.symm ▸ .holds h⟩
  | only h =>
    obtain ⟨e, p', r, h⟩ := leaves s _ _ _ _ hs h
    exact ⟨p', r, e.symm ▸ .only h⟩
  | measured h =>
    obtain ⟨⟨idle⟩, ⟨defer⟩⟩ | measures := measures
    · exact (applies s _ _ _ _ hs (idle h)).imp fun _ h => ⟨h.1, .measured (defer h.2)⟩
    · exact measures s _ _ _ _ hs h
  | seq _ _ ih ih' =>
    obtain ⟨_, r, h⟩ := ih s (ok_append _ _ _ hs).1
    obtain ⟨_, r', h'⟩ := ih' _ (ok_append _ _ _ hs).2
    exact ⟨_, append _ _ _ _ _ r r', next_append .. ▸ h.seq h'⟩
  | ctl _ ih => exact (ih s hs).imp fun _ h => ⟨h.1, .ctl h.2⟩
  | named _ ih =>
    obtain ⟨_, r, h⟩ := ih s ((unnamed ..).2 hs)
    exact ⟨_, name _ _ _ _ r, (unnamed ..).1.symm ▸ .named h⟩
  | guarded _ src tgt ih =>
    exact (ih s hs).imp fun _ c => ⟨c.1, c.2.guarded (guards _ _ _ _ _ hs c.1 src).1 (guards _ _ _ _ _ hs c.1 tgt).2⟩
  | settled may _ src tgt reached ih =>
    exact (ih s hs).imp fun _ c =>
      ⟨c.1, c.2.settled_seen (blank _) (blank _) (seen.imp_left (· _)) (settles may) src tgt reached⟩
  | before h _ ih =>
    obtain ⟨_, r, h⟩ := applies s _ _ _ _ (ok_append _ _ _ hs).1 h
    obtain ⟨_, r', h'⟩ := ih _ (ok_append _ _ _ hs).2
    exact ⟨_, append _ _ _ _ _ r r', next_append .. ▸ .before h h'⟩
  | after _ h ih =>
    obtain ⟨_, r, h₁⟩ := ih s (ok_append _ _ _ hs).1
    obtain ⟨_, r', h'⟩ := applies _ _ _ _ _ (ok_append _ _ _ hs).2 h
    exact ⟨_, append _ _ _ _ _ r r', next_append .. ▸ .after h₁ h'⟩
  | occurring φ inj _ h h' ih =>
    exact (ih s hs).imp fun _ c =>
      ⟨c.1, .occurring φ inj c.2 (fun a ha => h a ha ▸ blank _) fun b hb => h' b hb ▸ blank _⟩

/-- The same if the situation plays no part, every basis state is seen, and `f p` stands for `p`. -/
theorem replace {f : P → P'} {see : Option Λ → Option Λ'} {ok : P → Prop} {p X} {A B : X → Type}
    {C : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles H p C lay lay') (hp : ok p)
    (ok_append : ∀ p q, ok (H.append p q) → ok p ∧ ok q) (append : ∀ p q, f (H.append p q) = H'.append (f p) (f q))
    (applies : ∀ {p X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}, ok p → H.applies p U lay lay' →
      H'.applies (f p) U (fun a => see (lay a)) fun b => see (lay' b))
    (shows : ∀ {p A} {v : A → BinaryTree} {lay}, H.shows p v lay → H'.shows (f p) v fun a => see (lay a))
    (leaves : ∀ {p A v} {alike : A → A → Prop} {lay}, H.leaves p v alike lay →
      H'.leaves (f p) v alike fun a => see (lay a))
    (settles : H.settles → H'.settles := by exact id)
    (measures : H.DeferOr H' (∀ {p X} {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay lay'},
      ok p → H.measures p v lay lay' →
      Compiles H' (f p) (fun x => .measured (v x)) (fun a => see (lay a)) fun b => see (lay' b)) := by deferred)
    (name : ∀ n p, f (H.name n p) = H'.name n (f p) ∧ (ok (H.name n p) → ok p) := by exact fun _ _ => ⟨rfl, id⟩)
    (seen : see none = none ∧ ∀ y, (see (some y)).isSome := by exact ⟨rfl, fun _ => rfl⟩)
    (guards : ∀ {p A} {v : A → BinaryTree} {lay}, ok p → H.guards p v lay → H'.guards (f p) v fun a => see (lay a) := by
      unguarded) :
    Compiles H' (f p) C (fun a => see (lay a)) fun b => see (lay' b) :=
  have ⟨_, same, c⟩ := h.cut (next := fun _ _ => ()) (R := fun _ p p' => p' = f p) (see := fun _ => see)
    (ok := fun _ => ok) (fun _ _ _ => rfl) (fun p q _ => ok_append p q)
    (by rintro _ _ _ _ _ rfl rfl; exact (append ..).symm) (by rintro _ _ _ _ rfl; exact (name ..).1.symm)
    (.inl fun _ => seen.2) (fun _ _ _ _ _ _ _ _ hp h => ⟨_, rfl, applies hp h⟩)
    (fun _ _ _ _ _ _ h => ⟨rfl, _, rfl, shows h⟩) (fun _ _ _ _ _ _ _ h => ⟨rfl, _, rfl, leaves h⟩) () hp settles
    (measures.imp_right fun measures _ _ _ _ _ _ _ hp h => ⟨_, rfl, measures hp h⟩)
    (fun _ n p => ⟨rfl, (name n p).2⟩) (fun _ => seen.1)
    (by rintro _ _ _ _ _ _ hp rfl h; exact ⟨guards hp h, guards hp h⟩)
  same ▸ c

/-- As `cut`, but the segment `p'` that stands for `p` is given, and falls into parts as `p` does. -/
theorem divide {σ : Type} {next : P → σ → σ} {R : σ → P → P' → Prop} {see : σ → Option Λ → Option Λ'}
    (next_append : ∀ p q s, next (H.append p q) s = next q (next p s))
    (settles : H.settles → H'.settles) (onward : H'.Onward)
    (next_name : ∀ k p s, next (H.name k p) s = next p s)
    (name : ∀ s k p r, R s (H.name k p) r → ∃ p', r = H'.name k p' ∧ R s p p')
    (split : ∀ s p q r, R s (H.append p q) r → ∃ p' q', r = H'.append p' q' ∧ R s p p' ∧ R (next p s) q q')
    (applies : ∀ s p p' {X : Type} {A B : X → Type} (U : ∀ x, Matrix (B x) (A x) ℂ) lay lay', R s p p' →
      H.applies p U lay lay' → H'.applies p' U (fun a => see s (lay a)) fun b => see (next p s) (lay' b))
    (shows : ∀ s p p' {A : Type} (v : A → BinaryTree) lay, R s p p' → H.shows p v lay →
      next p s = s ∧ H'.shows p' v fun a => see s (lay a))
    (leaves : ∀ s p p' {A : Type} v (alike : A → A → Prop) lay, R s p p' → H.leaves p v alike lay →
      next p s = s ∧ H'.leaves p' v alike fun a => see s (lay a))
    {p X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles H p C lay lay') {s p'}
    (r : R s p p')
    (measures : H.DeferOr H' (∀ s p p' {X : Type} {A : X → Type} (v : ∀ x, A x → BinaryTree) lay lay', R s p p' →
      H.measures p v lay lay' → H'.measures p' v (fun a => see s (lay a)) fun b => see (next p s) (lay' b)) := by
        deferred)
    (blank : ∀ s, see s none = none := by exact fun _ => rfl)
    (guards : ∀ s p p' {A : Type} (v : A → BinaryTree) lay, R s p p' → H.guards p v lay →
      (H'.guards p' v fun a => see s (lay a)) ∧ H'.guards p' v fun a => see (next p s) (lay a) := by unguarded) :
    Compiles H' p' C (fun a => see s (lay a)) fun b => see (next p s) (lay' b) := by
  induction h generalizing s p' with
  | step h => exact .step (applies _ _ _ _ _ _ r h)
  | holds h => exact (shows _ _ _ _ _ r h).1.symm ▸ .holds (shows _ _ _ _ _ r h).2
  | only h => exact (leaves _ _ _ _ _ _ r h).1.symm ▸ .only (leaves _ _ _ _ _ _ r h).2
  | measured h =>
    exact .measured (measures.elim (fun ⟨⟨idle⟩, ⟨defer⟩⟩ => defer (applies _ _ _ _ _ _ r (idle h)))
      (· _ _ _ _ _ _ r h))
  | seq _ _ ih ih' =>
    obtain ⟨_, _, rfl, r₁, r₂⟩ := split _ _ _ _ r
    exact next_append .. ▸ (ih r₁).seq (ih' r₂)
  | ctl _ ih => exact .ctl (ih r)
  | named _ ih =>
    obtain ⟨_, rfl, r'⟩ := name _ _ _ _ r
    rw [next_name]
    exact .named (ih r')
  | guarded _ src tgt ih => exact (ih r).guarded (guards _ _ _ _ _ r src).1 (guards _ _ _ _ _ r tgt).2
  | settled may _ src tgt reached ih =>
    exact (ih r).settled_seen (blank _) (blank _) (.inr onward) (settles may) src tgt reached
  | before h _ ih =>
    obtain ⟨_, _, rfl, r₁, r₂⟩ := split _ _ _ _ r
    exact next_append .. ▸ .before (applies _ _ _ _ _ _ r₁ h) (ih r₂)
  | after _ h ih =>
    obtain ⟨_, _, rfl, r₁, r₂⟩ := split _ _ _ _ r
    exact next_append .. ▸ .after (ih r₁) (applies _ _ _ _ _ _ r₂ h)
  | occurring φ inj _ h h' ih =>
    exact .occurring φ inj (ih r) (fun a ha => h a ha ▸ blank _) fun b hb => h' b hb ▸ blank _

end Compiles

section
variable {X X' : Type} {A B : X → Type}

/-- Operators are applied only where some basis state occurs. -/
@[expose] def Hardware.alive (H : Hardware P Λ) : Hardware P Λ :=
  { H with applies p _ _ _ U lay lay' := (∃ a, (lay a).isSome) ∧ H.applies p U lay lay' }

/-- If a basis state occurs at the start, one occurs at the start of each segment. -/
theorem Compiles.alive {H : Hardware P Λ} {ok : P → Prop} (ok_append : ∀ p q, ok (H.append p q) → ok p ∧ ok q)
    (ok_name : ∀ n p, ok (H.name n p) → ok p)
    (onward : ∀ p {X : Type} {A B : X → Type} (C : ∀ x, Staged (A x) (B x)) lay lay', ok p → Compiles H p C lay lay' →
      (∃ a, (lay a).isSome) → ∃ b, (lay' b).isSome) {p X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay'}
    (h : Compiles H p C lay lay') (hp : ok p) (occurs : ∃ a, (lay a).isSome) : Compiles H.alive p C lay lay' := by
  induction h with
  | step h => exact .step ⟨occurs, h⟩
  | holds h => exact .holds h
  | only h => exact .only h
  | measured h => exact .measured h
  | seq c _ ih ih' =>
    exact (ih (ok_append _ _ hp).1 occurs).seq (ih' (ok_append _ _ hp).2 (onward _ _ _ _ (ok_append _ _ hp).1 c occurs))
  | ctl _ ih => exact have ⟨⟨x, k, a⟩, occ⟩ := occurs; .ctl (ih hp ⟨⟨⟨x, k⟩, a⟩, occ⟩)
  | named _ ih => exact .named (ih (ok_name _ _ hp) occurs)
  | guarded _ src tgt ih => exact .guarded (ih hp occurs) src tgt
  | settled may _ h h' e ih =>
    exact .settled may (ih hp (occurs.imp fun a occ => (h a).elim (· ▸ occ) fun n => nomatch n ▸ occ)) h h' e
  | before h _ ih =>
    exact .before ⟨occurs, h⟩ (ih (ok_append _ _ hp).2 (onward _ _ _ _ (ok_append _ _ hp).1 (.step h) occurs))
  | after c h ih => exact .after (ih (ok_append _ _ hp).1 occurs) ⟨onward _ _ _ _ (ok_append _ _ hp).1 c occurs, h⟩
  | occurring φ inj _ h h' ih =>
    obtain ⟨⟨x, a⟩, occ⟩ := occurs
    obtain ⟨x, rfl⟩ : x ∈ Set.range φ := by_contra fun e => by simp [h ⟨x, a⟩ e] at occ
    exact .occurring φ inj (ih hp ⟨⟨x, a⟩, occ⟩) h h'

theorem sigma_injective {φ : X' → X} (hφ : φ.Injective) :
    Function.Injective fun a : Σ x, A (φ x) => (⟨φ a.1, a.2⟩ : Σ x, A x) :=
  hφ.sigma_map fun _ => Function.injective_id

/-- A part of the family. -/
theorem Compiles.part {P : Type*} {Λ : Type} {H : Hardware P Λ}
    (applies : ∀ {p X X'} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'} {φ : X' → X}, φ.Injective →
      H.applies p U lay lay' → H.applies p (fun x => U (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) fun b => lay' ⟨φ b.1, b.2⟩)
    (shows : ∀ {p} {A A' : Type} {v : A → BinaryTree} {lay} {f : A' → A}, f.Injective → H.shows p v lay →
      H.shows p (fun a => v (f a)) fun a => lay (f a))
    (leaves : ∀ {p} {A A' : Type} {v alike alike' lay} {f : A' → A}, f.Injective →
      (∀ a a', alike' a a' → alike (f a) (f a')) → H.leaves p v alike lay →
        H.leaves p (fun a => v (f a)) alike' fun a => lay (f a))
    {p} {C : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles H p C lay lay') {φ : X' → X} (hφ : φ.Injective)
    (measures : H.DeferOr H (∀ {p X X'} {A : X → Type} {v : ∀ x, A x → BinaryTree} {lay lay'} {φ : X' → X},
      φ.Injective → H.measures p v lay lay' → H.measures p (fun x => v (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) fun b =>
        lay' ⟨φ b.1, b.2⟩) :=
        by deferred)
    (guards : ∀ {p} {A A' : Type} {v : A → BinaryTree} {lay} {f : A' → A}, H.guards p v lay →
      H.guards p (fun a => v (f a)) fun a => lay (f a) := by unguarded) :
    Compiles H p (fun x => C (φ x)) (fun a => lay ⟨φ a.1, a.2⟩) fun b => lay' ⟨φ b.1, b.2⟩ := by
  induction h generalizing X' with
  | step h => exact .step (applies hφ h)
  | holds h => exact .holds (shows (sigma_injective hφ) h)
  | only h =>
    refine .only (leaves (sigma_injective hφ) ?_ h)
    rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨u, u', near⟩)
    exact .right u u' near
  | measured h => exact .measured (measures.elim (fun ⟨⟨idle⟩, ⟨defer⟩⟩ => defer (applies hφ (idle h))) (· hφ h))
  | seq _ _ ih ih' => exact (ih hφ).seq (ih' hφ)
  | ctl _ ih => exact .ctl (ih (sigma_injective hφ))
  | named _ ih => exact .named (ih hφ)
  | guarded _ src tgt ih =>
    exact .guarded (ih hφ) (guards (f := Sigma.map φ fun _ => id) src :) (guards (f := Sigma.map φ fun _ => id) tgt :)
  | settled may _ part part' reached ih =>
    exact .settled may (ih hφ) (fun _ => part _) (fun _ => part' _) fun _ => reached _
  | before h _ ih => exact .before (applies hφ h) (ih hφ)
  | after _ h ih => exact .after (ih hφ) (applies hφ h)
  | @occurring p X X₀ A B C lay lay' ψ hψ _ h h' ih =>
    let Y := Σ x, {x₀ // ψ x₀ = φ x}
    have inj : Function.Injective fun y : Y => y.2.1 := by
      rintro ⟨x, x₀, e⟩ ⟨x', x₀', e'⟩ ⟨⟩
      obtain rfl := hφ (e.symm.trans e')
      rfl
    have same {f g : Y → X} (e : f = g) (c : Compiles H p (fun y => C (f y))
        (fun a => lay ⟨f a.1, a.2⟩) fun b => lay' ⟨f b.1, b.2⟩) : Compiles H p (fun y => C (g y))
        (fun a => lay ⟨g a.1, a.2⟩) fun b => lay' ⟨g b.1, b.2⟩ := e ▸ c
    have fst : Function.Injective (Sigma.fst : Y → _) := by
      rintro ⟨x, x₀, e⟩ ⟨_, x₀', e'⟩ ⟨⟩
      rw [Subtype.ext (hψ (e.trans e'.symm) : x₀ = x₀') (a1 := ⟨x₀, e⟩) (a2 := ⟨x₀', e'⟩)]
    exact .occurring _ fst (same (funext fun y => y.2.2) (ih inj))
      (fun a ha => h _ fun ⟨x₀, e⟩ => ha ⟨⟨_, x₀, e⟩, rfl⟩) fun b hb => h' _ fun ⟨x₀, e⟩ => hb ⟨⟨_, x₀, e⟩, rfl⟩

end

/-! ## The operator of a staged circuit -/

namespace Staged

variable {A B C K : Type}

@[simp] theorem mat_step (U : Matrix B A ℂ) : (step U).mat = U := rfl
@[simp] theorem mat_named (n) (D : Staged A B) : (named n D).mat = D.mat := rfl
@[simp] theorem mat_settled (D : Staged A B) : (settled D).mat = D.mat := rfl
@[simp] theorem mat_holds [DecidableEq A] (v : A → BinaryTree) : (holds v).mat = 1 := by rw [mat]; congr!
@[simp] theorem mat_only [DecidableEq A] (v) (alike : A → A → Prop) : (only v alike).mat = 1 := by rw [mat]; congr!
@[simp] theorem mat_measured [DecidableEq A] (v : A → BinaryTree) : (measured v).mat = 1 := by rw [mat]; congr!
@[simp] theorem mat_clean [DecidableEq A] (v : A → BinaryTree) : (clean v).mat = 1 := mat_only ..
@[simp] theorem mat_seq [Fintype B] (D : Staged A B) (E : Staged B C) : (D ⨾ E).mat = E.mat * D.mat := by
  ext; simp [mat, finsum_eq_sum_of_fintype, mul_apply]
@[simp] theorem mat_ctl [DecidableEq K] {A B : K → Type} (D : ∀ k, Staged (A k) (B k)) :
    (ctl D).mat = blockDiagonal' fun k => (D k).mat := by rw [mat]; congr!
@[simp] theorem mat_map [DecidableEq B] (f : A → B) : (map f).mat = Crypto.funMatrix f := by
  ext; simp [map, Crypto.funMatrix_apply]

@[simp] theorem mat_adj (D : Staged A B) : D.adj.mat = D.matᴴ := by
  classical
  induction D with
  | step | named | guarded | settled => first | rfl | assumption
  | holds | only | measured => exact conjTranspose_one.symm
  | seq D E ih ih' =>
    ext a c
    simpa [adj, mat, ih, ih', mul_comm] using ((starAddEquiv (R := ℂ)).map_finsum fun b => E.mat c b * D.mat b a).symm
  | ctl D ih => simp [adj, ih, blockDiagonal'_conjTranspose]

/-- One step, or a value that is held. -/
@[expose] def Single : {A B : Type} → Staged A B → Prop
  | _, _, step _ | _, _, holds _ => True
  | _, _, _ => False

/-- There is no measurement. -/
@[expose, simp] def Quiet : {A B : Type} → Staged A B → Prop
  | _, _, step _ | _, _, holds _ | _, _, only .. => True
  | _, _, measured _ => False
  | _, _, seq C D => C.Quiet ∧ D.Quiet
  | _, _, ctl C => ∀ k, (C k).Quiet
  | _, _, named _ C | _, _, guarded _ _ C | _, _, settled C => C.Quiet

end Staged

/-- Only empty families are measured. -/
@[expose] def Hardware.mute (H : Hardware P Λ) : Hardware P Λ :=
  { H with measures p X _ v lay lay' := IsEmpty X ∧ H.measures p v lay lay' }

theorem Compiles.quiet {p X} {A B : X → Type} {C : ∀ x, Staged (A x) (B x)} {lay lay'} (h : Compiles H p C lay lay')
    (quiet : ∀ x, (C x).Quiet) : Compiles H.mute p C lay lay' := by
  induction h with
  | step h => exact .step h
  | holds h => exact .holds h
  | only h => exact .only h
  | measured h => exact .measured ⟨⟨quiet⟩, h⟩
  | seq _ _ ih ih' => exact (ih (quiet · |>.1)).seq (ih' (quiet · |>.2))
  | ctl _ ih => exact .ctl (ih fun y => quiet y.1 y.2)
  | named _ ih => exact .named (ih quiet)
  | guarded _ src tgt ih => exact .guarded (ih quiet) src tgt
  | settled may _ h h' e ih => exact .settled may (ih quiet) h h' e
  | before h _ ih => exact .before h (ih quiet)
  | after _ h ih => exact .after (ih quiet) h
  | occurring φ inj _ h h' ih => exact .occurring φ inj (ih fun x => quiet (φ x)) h h'

/-! ## Lists of operations -/

/-- Operations `G` on the span of the basis states `Λ`; `bit` says what the wires `ι` hold. -/
structure Acts (G Λ ι : Type) : Type where
  act : G → (Λ → ℂ) →ₗ[ℂ] Λ → ℂ
  inv : G → List G
  bit : Λ → ι → Bool := by exact id
  /-- the rows of wires from which values may be read -/
  row : (ℕ → Option ι) → Prop
  /-- the basis states agree in what does not lie on the wires -/
  rest : Λ → Λ → Prop := ⊤
  /-- the operation is not a measurement -/
  plain : G → Prop := ⊤
  plain_inv : ∀ g, plain g → ∀ g' ∈ inv g, plain g' := by exact fun _ _ _ _ => trivial
  /-- the list measures this row of wires -/
  observes : List G → (ℕ → Option ι) → Prop := ⊥
  /-- a list that does nothing may stand for a measurement -/
  defers : Prop := True
  /-- the wires on which an operation acts otherwise than as on controls, if this is watched -/
  writes : Option (G → ι → Prop) := none
  writes_inv : ∀ c ∈ writes, ∀ g, ∀ g' ∈ inv g, ∀ w, c g' w → c g w := by nofun

/-- Operations on wires: all bits are visible. -/
abbrev Ops (G ι : Type) : Type := Acts G (ι → Bool) ι

/-- A basis state: a tag that stands for what lies on other wires, and the bits. -/
abbrev Ops.Place (Γ ι : Type) : Type := Γ × (ι → Bool)

/-- In every basis state that occurs, the wires of the row `r` spell `v x a`; `bit y` is what they hold. -/
@[expose] def RowSpells {Λ ι X : Type} {A : X → Type} (bit : Λ → ι → Bool) (r : ℕ → Option ι)
    (v : ∀ x, A x → BinaryTree) (lay : Layout Λ A) : Prop :=
  ∀ a, ∀ y ∈ lay a, ∀ i, (r i).elim false (bit y) = (v a.1 a.2).prefixCode.getD i false

/-- Different basis states lie at different places. -/
@[expose] def Apart {A Λ : Type} (lay : A → Option Λ) : Prop := ∀ a a' y, lay a = some y → lay a' = some y → a = a'

theorem Apart.map {A Λ Λ' : Type} {lay : A → Option Λ} (h : Apart lay) {v : Λ → Λ'} (hv : v.Injective) :
    Apart fun a => (lay a).map v := fun a a' z ha ha' => by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨u', hu', same⟩ := Option.map_eq_some_iff.1 ha'
  exact h _ _ _ hu (hv same ▸ hu')

theorem Apart.comp {A B Λ : Type} {lay : A → Option Λ} (h : Apart lay) {f : B → A} (hf : f.Injective) :
    Apart fun b => lay (f b) := fun _ _ _ e e' => hf (h _ _ _ e e')

/-- The basis states that occur are among the `e a₀`, and lie where the `a₀` lie. -/
theorem Apart.along {A₀ A Λ : Type} {e : A₀ → A} {lay₀ lay} (h : Apart lay₀)
    (mem : ∀ a (l : Λ), lay a = some l → ∃ a₀, e a₀ = a ∧ lay₀ a₀ = some l) : Apart lay := fun a a' y ha ha' => by
  obtain ⟨a, rfl, at₀⟩ := mem a y ha
  obtain ⟨a', rfl, at₀'⟩ := mem a' y ha'
  rw [h _ _ y at₀ at₀']

theorem Apart.ctl {X Λ : Type} {K : X → Type} {A : ∀ x, K x → Type} {lay : Layout Λ fun x => Σ k, A x k}
    (h : Apart fun a : Σ y : Σ x, K x, A y.1 y.2 => lay ⟨a.1.1, a.1.2, a.2⟩) : Apart lay :=
  h.along (e := fun a => ⟨a.1.1, a.1.2, a.2⟩) fun ⟨x, k, a⟩ _ e => ⟨⟨⟨x, k⟩, a⟩, rfl, e⟩

theorem Apart.occurring {X X' Λ : Type} {A : X → Type} {lay : Layout Λ A} {φ : X' → X}
    (h : Apart fun a : Σ x, A (φ x) => lay ⟨φ a.1, a.2⟩) (off : ∀ a, a.1 ∉ Set.range φ → lay a = none) : Apart lay :=
  h.along (e := fun a => ⟨φ a.1, a.2⟩) fun ⟨x, a⟩ _ e => by
    obtain ⟨u, rfl⟩ : x ∈ Set.range φ := by_contra fun n => by simp [off ⟨x, a⟩ n] at e
    exact ⟨⟨u, a⟩, rfl, e⟩

open Classical in
/-- Operations that take the place of `a` to the place of `f a`. -/
theorem Hardware.applies_inOrder {G Λ X : Type} {n : ℕ} [DecidableEq Λ] {run : G → (Λ → ℂ) → Λ → ℂ}
    {bits : Λ → BitVec n} {T l} {A B : X → Type} {f : ∀ x, A x → B x} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
    (hU : ∀ x a b, (lay ⟨x, a⟩).isSome → U x b a = if b = f x a then 1 else 0) (apart : Apart lay')
    (moves : ∀ x a, ∀ y ∈ lay ⟨x, a⟩, ∃ z, lay' ⟨x, f x a⟩ = some z ∧
      l.foldl (fun ψ g => run g ψ) (Pi.single y 1) = Pi.single z 1) : (inOrder run bits T).applies l U lay lay' :=
  ⟨apart, fun x a y hy =>
    have ⟨z, e, moved⟩ := moves x a y hy
    have one b := hU x a b (Option.isSome_of_mem hy)
    ⟨{f x a}, fun _ => z, fun b hb => by simpa [one] using hb, by simpa using e, by simp [moved, one]⟩⟩

theorem Apart.injOn {X Θ Λ : Type} {B : X → Type} {lay : Layout (Θ × Λ) B} (h : Apart lay) {x θ} {F : Finset (B x)}
    {z : B x → Λ} (places : ∀ b ∈ F, lay ⟨x, b⟩ = some (θ, z b)) : Set.InjOn z F := fun b hb b' hb' same =>
  sigma_mk_injective (h _ _ _ (places b hb) (same ▸ places b' hb'))

/-- Values may be read from the row `r`; a list of `n` bits is read from a row that ends after `n` places. -/
@[expose] def RowFor {ι : Type} (row : (ℕ → Option ι) → Prop) (r : ℕ → Option ι) (way : Option ℕ) : Prop :=
  row r ∧ ∀ n, way = some n → ∀ i, n ≤ i → r i = none

namespace RowFor

variable {ι κ : Type} {row : (ℕ → Option ι) → Prop} {row' : (ℕ → Option κ) → Prop} {r way}

theorem bind (h : RowFor row r way) {f : ι → Option κ} (allowed : row' fun i => (r i).bind f) :
    RowFor row' (fun i => (r i).bind f) way := ⟨allowed, fun n raw i le => by simp [h.2 n raw i le]⟩

theorem map (h : RowFor row r way) {f : ι → κ} (allowed : row' fun i => (r i).map f) :
    RowFor row' (fun i => (r i).map f) way := ⟨allowed, fun n raw i le => by simp [h.2 n raw i le]⟩

theorem firstOf {n : ℕ} {e : Fin n → ι} (h : row (Lined.firstOf e)) : RowFor row (Lined.firstOf e) (some n) :=
  ⟨h, by rintro _ ⟨⟩ i le; exact dite_eq_right le.not_gt⟩

end RowFor

theorem Lined.apart_firstOf {ι : Type} {n : ℕ} {e : Fin n → ι} (he : e.Injective) : Apart (firstOf e) := by
  intro i j _ hi hj
  obtain ⟨_, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 hi
  obtain ⟨_, same⟩ := Option.dite_none_right_eq_some.1 hj
  exact congrArg Fin.val (he (Option.some.inj same)).symm

namespace Acts

variable {G Λ ι Θ : Type} (O : Acts G Λ ι)

/-- The action of a list, the first operation first. -/
@[expose] noncomputable def run (l : List G) : (Λ → ℂ) →ₗ[ℂ] Λ → ℂ := l.foldr (fun g L => L ∘ₗ O.act g) .id

/-- The inverse of a list. -/
@[expose] def adj (l : List G) : List G := l.reverse.flatMap O.inv

/-- `L` maps the place of `a` to the combination of the places of the `b` with the coefficients `U x b a`. -/
abbrev Spreads (L : (Λ → ℂ) →ₗ[ℂ] Λ → ℂ) {X : Type} {A B : X → Type} (U : ∀ x, Matrix (B x) (A x) ℂ)
    (lay : Layout (Θ × Λ) A) (lay' : Layout (Θ × Λ) B) : Prop :=
  ∀ x a, ∀ y ∈ lay ⟨x, a⟩, ∃ (F : Finset (B x)) (z : B x → Λ), (∀ b, U x b a ≠ 0 → b ∈ F) ∧
    (∀ b ∈ F, lay' ⟨x, b⟩ = some (y.1, z b)) ∧ L (Amp.ket y.2) = ∑ b ∈ F, U x b a • Amp.ket (z b)

/-- The list applies `U x`, and if `strict` holds, it contains no measurement; the tag stands for what lies
elsewhere. -/
structure Applies (l : List G) {X : Type} {A B : X → Type} (U : ∀ x, Matrix (B x) (A x) ℂ) (lay : Layout (Θ × Λ) A)
    (lay' : Layout (Θ × Λ) B) (strict : Prop := True) : Prop where
  apart : Apart lay'
  run : Spreads (O.run l) U lay lay'
  plain : strict → ∀ a, (lay a).isSome → ∀ g ∈ l, O.plain g

/-- `v` is read off a row of wires with `good`. -/
@[expose] def Reads (good : ι → Prop) {A : Type} (v : A → BinaryTree) (lay : A → Option (Θ × Λ)) : Prop :=
  ∃ r way, RowFor O.row r way ∧ Apart r ∧ (∀ i, ∀ w ∈ r i, good w) ∧
    ∀ a, ∀ y ∈ lay a, (v a).ReadOff (fun i => (r i).elim false (O.bit y.2)) way

variable (Θ) in
open Classical in
/-- The hardware; if `rev` holds, the inverse list applies the inverse operators. -/
@[expose] def hardware (rev : Prop) : Hardware (List G) (Θ × Λ) where
  append := (· ++ ·)
  name _ l := l
  settles := ¬rev
  applies l _ _ _ U lay lay' := O.Applies l U lay lay' ∧ (rev → O.Applies (O.adj l) (fun x => (U x)ᴴ) lay' lay)
  shows l _ v lay := l = [] ∧ Apart lay ∧ ∃ r way, RowFor O.row r way ∧ Apart r ∧
    ∀ a, ∀ y ∈ lay a, (v a).ReadOff (fun i => (r i).elim false (O.bit y.2)) way
  leaves l _ v alike lay := l = [] ∧ Apart lay ∧
    Sole (O.bit ·.2) (fun y y' => y.1 = y'.1 ∧ O.rest y.2 y'.2) v alike lay
  measures l _ _ v lay lay' :=
    O.defers ∧ O.Applies l (fun _ => 1) lay lay' ∧ (rev → O.Applies (O.adj l) (fun _ => 1ᴴ) lay' lay) ∨
      ¬rev ∧ O.Applies l (fun _ => 1) lay lay' False ∧ ∃ r, O.observes l r ∧ RowSpells (O.bit ·.2) r v lay'
  guards l _ v lay := ∀ c ∈ O.writes, O.Reads (fun w => ∀ g ∈ l, ¬c g w) v lay

variable {O} in
/-- Other names for some of the basis states, other tags, and fewer demands on the wires. -/
theorem Reads.comap {Θ' A A' : Type} {good good' : ι → Prop} {v : A → BinaryTree} {v' : A' → BinaryTree} {lay}
    {lay' : A' → Option (Θ' × Λ)} (h : O.Reads (Θ := Θ) good v lay) (le : ∀ w, good w → good' w)
    (mem : ∀ a, ∀ y ∈ lay' a, ∃ b, ∃ z ∈ lay b, v b = v' a ∧ z.2 = y.2) : O.Reads good' v' lay' :=
  have ⟨r, way, row, once, wires, read⟩ := h
  ⟨r, way, row, once, fun i w hw => le w (wires i w hw), fun a y hy =>
    have ⟨b, z, hz, same, bits⟩ := mem a y hy; same ▸ bits ▸ read b z hz⟩

/-- No operation is a measurement. -/
class Plain : Prop where
  plain : ∀ g, O.plain g

/-- Measurements are deferred. -/
class Defers : Prop where
  defers : O.defers

variable {O} in
theorem Applies.intro [O.Plain] {l X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay' strict}
    (apart : Apart lay') (run : Spreads (O.run l) U lay lay') : O.Applies (Θ := Θ) l U lay lay' strict :=
  ⟨apart, run, fun _ _ _ g _ => Plain.plain g⟩

instance [O.Plain] {rev} : (O.hardware Θ rev).Idles :=
  ⟨fun h => h.elim (·.2) fun h => ⟨.intro h.2.1.apart h.2.1.run, (h.1 · |>.elim)⟩⟩

instance [O.Defers] {rev} : (O.hardware Θ rev).Defers := ⟨fun h => .inl ⟨Defers.defers, h⟩⟩

@[simp] theorem run_nil : O.run [] = .id := rfl

theorem run_cons (g : G) (l : List G) (ψ) : O.run (g :: l) ψ = O.run l (O.act g ψ) := rfl

theorem run_append (l l' : List G) (ψ) : O.run (l ++ l') ψ = O.run l' (O.run l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih => exact ih _

theorem adj_append (l l' : List G) : O.adj (l ++ l') = O.adj l' ++ O.adj l := by simp [adj]

/-- The inverse list undoes the list if the inverse of each operation undoes it. -/
theorem run_adj_run {l : List G} (h : ∀ g ∈ l, ∀ ψ, O.run (O.inv g) (O.act g ψ) = ψ) (ψ) :
    O.run (O.adj l) (O.run l ψ) = ψ := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [← List.singleton_append, adj_append, run_append, run_append, ih fun g hg => h g (.tail _ hg)]
    simpa [adj, run_cons] using h g (.head _) ψ

theorem onward {O : Acts G Λ ι} {rev : Prop} : (O.hardware Θ rev).Onward :=
  have step {l X} {A B : X → Type} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay' strict}
      (h : O.Applies (Θ := Θ) l U lay lay' strict) : Layout.Onward U lay lay' := fun x a b ne occurs =>
    have ⟨_, hy⟩ := Option.isSome_iff_exists.1 occurs
    have ⟨_, _, supp, places, _⟩ := h.run x a _ hy
    Option.isSome_of_eq_some (places b (supp b ne))
  ⟨fun h => step h.1, fun h => h.elim (step ·.2.1) (step ·.2.1)⟩

end Acts

/-- The list contains no measurement: there is none among the operations, or it is empty, or this is not asked for. -/
macro "unmeasured" : tactic => `(tactic| first
  | exact fun _ _ _ _ _ => Acts.Plain.plain _ | exact False.elim | exact fun _ _ _ _ _ => trivial
  | exact fun _ _ _ => nofun)

/-- The gate that reads the wires `ws` and writes on none. -/
@[expose] def Gate.probe {ι : Type} (ws : List ι) : Gate ι := .xor .id 0 ws []

/-- The wires that a gate reads, if it writes on none. -/
@[expose] def Gate.probed {ι : Type} : Gate ι → List ι
  | xor _ _ ins [] => ins
  | _ => []

variable [Extra]

theorem Gate.act_probe {ι : Type} [DecidableEq ι] (ws : List ι) (ψ : Amp ι) : (probe ws).act ψ = ψ := funext fun y => by
  rw [probe, act_xor, show flip .id 0 ws [] y = y from funext fun _ => by simp [flip]]

theorem Gate.wf_probe {ι : Type} (ws : List ι) : (probe ws).WF := ⟨.nil, List.disjoint_nil_right _⟩

/-- Gates on the wires `ι`. A gate that reads wires with `kept` and writes on none marks their measurement. -/
@[expose] noncomputable def Gate.ops (ι : Type) [DecidableEq ι] [Lined ι] (defers : Prop := True)
    (kept : ι → Prop := ⊥) (watch : Bool := true) : Ops (Gate ι) ι where
  act := Gate.act
  inv := Gate.inv
  row := Lined.Straight
  plain γ := ∀ w ∈ γ.probed, ¬kept w
  plain_inv γ plain := by cases γ <;> simpa [Gate.inv]
  observes l r := ∃ l₀ ws, l = l₀ ++ [probe ws] ∧ (∀ γ ∈ l₀, γ.probed = []) ∧ ws ≠ [] ∧ (∀ w ∈ ws, kept w) ∧
    r = (ws[·]?)
  defers := defers
  writes := bif watch then some fun γ w => w ∈ γ.targets else none
  writes_inv := by
    cases watch <;> rintro _ ⟨⟩
    intro γ
    cases γ <;> simp [Gate.inv, Gate.targets]

@[simp] theorem Gate.bit_ops {ι : Type} [DecidableEq ι] [Lined ι] {defers kept watch} :
    (Gate.ops ι defers kept watch).bit = id := rfl

instance {ι : Type} [DecidableEq ι] [Lined ι] {defers watch} : (Gate.ops ι defers ⊥ watch).Plain :=
  ⟨fun _ _ _ => id⟩
instance {ι : Type} [DecidableEq ι] [Lined ι] {kept watch} : (Gate.ops ι True kept watch).Defers := ⟨trivial⟩

theorem Gate.run_ops {ι : Type} [DecidableEq ι] [Lined ι] {defers kept watch} (D : Circ ι) :
    (Gate.ops ι defers kept watch).run D = D.act := by
  induction D with
  | nil => rfl
  | cons g D ih => exact congrArg (· ∘ₗ g.act) ih

/-- The gates carry out the circuit `R` from `|0⟩`, and `out` reads its output off the bits; the machine does not
see which wires are controls. -/
@[expose] def Job.Runs {Y : Type} (J : Job) (out : List Bool → Y) (R : Trial Y) : Prop :=
  ∃ lay, Compiles ((Gate.ops (Fin J.w) (watch := false)).hardware Unit False) J.gates (fun _ : Unit => R.circuit)
    (fun _ => some ((), fun _ => false)) lay ∧ ∀ t, ∀ y ∈ lay ⟨(), t⟩, out (.ofFn y.2) = R.out t

end QL
