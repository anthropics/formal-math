/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Eff.Laws
import QL.Run.Party.Runs.Resume

/-! # A party is run once: between two messages something is kept -/

public section

namespace QL.Cryptography

open Process QL.BinaryTree

/-- On the tape `s.1`, after exchanges `s.2` (the latest first) with `ok i s`, the value `said i s` is computed and
`kept i s` is kept: at first from the tape, later from what was kept before and the latest answer. -/
structure Stepwise (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {γ σ : Γ.ι → Type} [∀ i, Enc (γ i)]
    [∀ i, Enc (σ i)]
    (ok : ∀ i, List Bool × History (S i) → Prop) (said : ∀ i, List Bool × History (S i) → γ i)
    (kept : ∀ i, List Bool × History (S i) → σ i) : Prop where
  short : PBd (Γ.ext _ ok) fun p => leafCount (said p.1 p.2.1, kept p.1 p.2.1)
  first : ∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → ∀ {r : Δ.ι → List Bool}, Poly Δ r → (∀ j, ok (φ j) (r j, [])) →
    Poly Δ fun j => (said (φ j) (r j, []), kept (φ j) (r j, []))
  later : ∀ {Δ : Ctx} {φ}, Δ.Le Γ φ → ∀ {r : Δ.ι → List Bool} {e : ∀ j, Σ q, (S (φ j)).Answer q}
    {l : ∀ j, History (S (φ j))}, (∀ j, ok (φ j) (r j, e j :: l j)) → Poly Δ (fun j => kept (φ j) (r j, l j)) →
    Poly Δ (fun j => (e j).2) → Poly Δ fun j => (said (φ j) (r j, e j :: l j), kept (φ j) (r j, e j :: l j))

namespace Stepwise

variable {Γ Δ : Ctx} {φ : Δ.ι → Γ.ι} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {γ σ : Γ.ι → Type}
  [∀ i, Enc (γ i)] [∀ i, Enc (σ i)] {ok ok' : ∀ i, List Bool × History (S i) → Prop}
  {said : ∀ i, List Bool × History (S i) → γ i} {kept : ∀ i, List Bool × History (S i) → σ i}

local_rules [le] Stepwise

theorem mono (h : Stepwise Γ ok said kept) (less : ∀ i s, ok' i s → ok i s) : Stepwise Γ ok' said kept :=
  ⟨h.short.le (Ctx.Le.extMono less),
    fun le _ hr hs => h.first le hr fun j => less _ _ (hs j), fun le _ _ _ hs => h.later le fun j => less _ _ (hs j)⟩

/-- The bound at exchanges that need not be computed. -/
theorem short_at (h : Stepwise Γ ok said kept) (le : Δ.Le Γ φ) {s : ∀ j, List Bool × History (S (φ j))}
    (hs : ∀ j, ok (φ j) (s j)) (size : PBd Δ fun j => leafCount (s j)) :
    PBd Δ fun j => leafCount (said (φ j) (s j), kept (φ j) (s j)) :=
  have ⟨_, hm, short⟩ := ((h.le le).mono (ok' := fun j y => y = s j) fun j _ e => e ▸ hs j).short.of_ext
    (.of_le size fun _ _ e => e ▸ le_rfl)
  hm.of_le fun j => short j _ rfl

/-- Another value is computed from what is said. -/
theorem map {δ : Γ.ι → Type} [∀ i, Enc (δ i)] {f : ∀ i, γ i → δ i} {told : ∀ i, List Bool × History (S i) → δ i}
    (h : Stepwise Γ ok said kept) (hf : Poly (Γ.all γ) fun p => f p.1 p.2.1)
    (e : ∀ i s, ok i s → f i (said i s) = told i s) : Stepwise Γ ok told kept := by
  have change {Δ : Ctx} {φ : Δ.ι → Γ.ι} (le : Δ.Le Γ φ) {s : ∀ j, List Bool × History (S (φ j))}
      (hs : ∀ j, ok (φ j) (s j)) (now : Poly Δ fun j => (said (φ j) (s j), kept (φ j) (s j))) :
      Poly Δ fun j => (told (φ j) (s j), kept (φ j) (s j)) :=
    ((hf.le (le.cut now.fst fun _ => trivial)).congr fun j => e _ _ (hs j)).mk now.snd
  refine ⟨?_, fun le _ hr hs => change le hs (h.first le hr hs),
    fun le _ _ _ hs before answer => change le hs (h.later le hs before answer)⟩
  obtain ⟨m, hm, value⟩ := (hf.le (Δ := (Γ.ext _ ok).ext _ fun p y => y = said p.1 p.2.1)
    Ctx.Le.refl.ext.all).leafCount.of_ext (.of_le h.short fun _ _ e => e ▸ Nat.le_add_right ..)
  exact (hm.add h.short).of_le fun p => e _ _ p.2.2 ▸ Nat.add_le_add (value p _ rfl) (Nat.le_add_left ..)

end Stepwise

/-- The configuration of the program `c` with the input `x` on the tape `r`, after the `answers`, the latest first. -/
private def saved (n : ℕ) (c x : BinaryTree) (r : List Bool) (answers : List BinaryTree) : Packed :=
  answers.foldr (resume n) (resume n x (stored (fresh c (enc r))))

private theorem fits_saved {n A : ℕ} {c x : BinaryTree} {r} {l : List BinaryTree} (short : ∀ a ∈ l, a.size ≤ A) :
    (saved n c x r l).Fits (2 * (fresh c (enc r)).size + growth n x.size + l.length * growth n A) := by
  induction l with
  | nil => exact (fits_resume fits_stored le_rfl).mono (Nat.le_add_right ..)
  | cons a l ih =>
    obtain ⟨last, earlier⟩ := List.forall_mem_cons.1 short
    exact (fits_resume (ih earlier) last).mono (by rw [List.length_cons, add_one_mul]; omega)

/-- The message after further exchanges `l`, the earliest first. -/
private theorem Rests.saying_foldl {S : Interface} [InterfaceCode S] {α : Type} [Enc α] {ans : AllowedAnswers S}
    {n m N : ℕ} {z : Packed} {t : Process S α} (h : Rests ans n z.val t) (fits : z.Fits N)
    (short : ∀ l y, t.Next ans l y → (enc y).prefixCode.length ≤ m) {l y} (next : t.Next ans l y) :
    saying m (l.foldl (fun z e => Cryptography.resume n (enc e.2) z) z) = enc y := by
  induction l generalizing t z N with
  | nil =>
    obtain ⟨_, _, rfl, said, -⟩ | ⟨_, rfl, said, -⟩ := h.resume fits (short [])
    · obtain ⟨-, rfl⟩ | ⟨_, _, -, ⟨⟩, -⟩ := next
      exact said
    · exact next.2 ▸ said
  | cons e l ih =>
    obtain ⟨_, _, rfl, -, rests⟩ | ⟨_, rfl, -⟩ := h.resume fits (short [])
    · obtain ⟨⟨⟩, -⟩ | ⟨a, _, ha, ⟨⟩, later⟩ := next
      exact ih (rests a ha) (fits_resume fits le_rfl) (fun _ _ o => short _ _ (.inr ⟨a, _, ha, rfl, o⟩)) later
    · cases next.1

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {β : Γ.ι → Type}
  [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Process (S i) (β i)}

/-- The messages of a party are short. -/
theorem Runs.small_next (h : Runs Γ ans t) :
    Small Γ (fun i => (S i).Query ⊕ β i) fun i y => ∃ r l, ((t i).tape r).Next (ans i) l y := by
  obtain ⟨_, -, fair⟩ := h.exists_fair
  obtain ⟨m, hm, outs⟩ := h.small
  obtain ⟨K, hK, asks⟩ := h.asks
  refine ⟨_, (hm.max hK).add (.const 2), ?_⟩
  rintro i (q | a) ⟨r, l, next⟩
  · have asked : (enc q).size ≤ K i := asks _ q (asked_iff_next.2 ⟨_, (fair i).next_tape next⟩)
    simp [leafCount]
    omega
  · have returned : leafCount a ≤ m i := outs _ a (out_iff_next.2 ⟨_, (fair i).next_tape next⟩)
    simp [leafCount] at returned ⊢
    omega

/-- The run on a tape is interrupted at each message, and its configuration is kept. The exchanges are those of an
interface `S'` whose answers are written as the answers that `t` gets. -/
theorem Runs.exists_stepwise (h : Runs Γ ans t) (input : PBd Γ fun i => (Γ.inp i).size) (unary : Γ.Unary)
    {ok : ∀ i, List Bool × History (S' i) → Prop} {said : ∀ i, List Bool × History (S' i) → (S i).Query ⊕ β i}
    (next : ∀ i s, ok i s → ∃ l : History (S i), (l.map fun e => enc e.2) = (s.2.map fun e => enc e.2) ∧
      ((t i).tape s.1).Next (ans i) l.reverse (said i s)) :
    ∃ kept : ∀ i, List Bool × History (S' i) → List (ℕ × ℕ) × ℕ, Stepwise Γ ok said kept := by
  obtain ⟨c, T, hT, plays⟩ := h.plays
  obtain ⟨M, hM, small⟩ := h.small_next
  obtain ⟨n, hn, le_n⟩ := unary _ hT
  obtain ⟨m, hm, le_m⟩ := unary _ ((PBd.const 2).mul hM)
  let kept i (s : List Bool × History (S' i)) := saved (n i) c (Γ.inp i) s.1 (s.2.map fun e => enc e.2)
  have fits i s : (kept i s).Fits _ := fits_saved (A := leafCount s.2)
    (List.forall_mem_map.2 fun e he => (Nat.le_add_left ..).trans (leafCount_le_of_mem he))
  have read {Δ : Ctx} {φ} (le : Δ.Le Γ φ) {s : ∀ j, List Bool × History (S' (φ j))} (hs : ∀ j, ok (φ j) (s j))
      (now : Poly Δ fun j => kept (φ j) (s j)) : Poly Δ fun j => (said (φ j) (s j), kept (φ j) (s j)) := by
    have digits := ((PBd.length now.fst).add (.const sayEx.ops.length)).lg
    refine .mk ((poly_saying_of_digits (.length now.fst) digits (hm.le le) now
      (fun _ => (fits ..).tight) fun _ => le_rfl).of_enc fun p => ?_) now
    obtain ⟨l, same, next⟩ := next _ _ (hs p)
    have short l y (o : ((t (φ p)).tape (s p).1).Next (ans _) l y) : (enc y).prefixCode.length ≤ m (φ p) := by
      have size : (enc y).size ≤ M _ := small _ y ⟨_, l, o⟩
      have := (enc y).length_prefixCode
      have := le_m (φ p)
      omega
    have said := ((plays _ nil).mono (le_n _)).rests_first.saying_foldl (fits_resume fits_stored le_rfl) short next
    rw [List.foldl_reverse, ← List.foldr_map (f := fun e : Σ q, _ => enc e.2), same] at said
    exact said
  have given : Poly Γ Γ.inp := ⟨.inp, input⟩
  refine ⟨kept, ?_, fun le _ hr hs => read le hs ?_, fun le r _ l hs before answer => read le hs ?_⟩
  · let Δ := Γ.ext _ ok
    have start : PolyT Δ fun p => fresh c (enc p.2.1.1) := PolyT.cons Poly.var.fst (.const _)
    have exchanges : Poly Δ fun p => p.2.1.2 := Poly.var.snd
    have grown {A : Δ.ι → ℕ} (hA : PBd Δ A) : PBd Δ fun p => growth (n p.1) (A p) :=
      ((((PBd.const 2).mul hA).add (.const 1)).add (.const _)).add (hn.bd.weaken.mul (.const _))
    obtain ⟨b, hb, le⟩ := Packed.small_fits ((((PBd.const 2).mul start.2).add (grown input.weaken)).add
      ((PBd.length exchanges).mul (grown exchanges.leafCount)))
    refine (hM.weaken.add hb).of_le fun p => Nat.add_le_add ?_ (le p _ (by simpa only [List.length_map] using fits ..))
    exact have ⟨_, _, next⟩ := next _ _ p.2.2; small _ _ ⟨_, _, next⟩
  · exact poly_resume le hn (given.le le) (poly_stored (PolyT.cons hr (.const _))) fun _ => fits_stored
  · exact poly_resume le hn answer before fun j => fits _ (r j, l j)

theorem Process.next_msg {S : Interface} {α : Type} {ans : AllowedAnswers S} {t : Process S α} {r l}
    (h : Consistent (t.msg r) l ∧ ∀ e ∈ l, ans e.1 e.2) : (t.tape r).Next ans l.reverse (t.msg r l) := by
  refine next_iff_top.2 ⟨?_, by simpa using h.2⟩
  simpa using (follows_msg t r).next (l := l.reverse) (by simpa using h.1)

end QL.Cryptography
