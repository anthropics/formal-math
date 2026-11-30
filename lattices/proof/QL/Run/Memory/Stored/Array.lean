/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Memory.Stored.Basic
public import QL.Run.Memory.Realized
import QL.Text.Alg.Memory.Array.Passes
import QL.Run.Memory.Passes
import QL.Run.Long.Rules.Shared

/-! # A subroutine with an array of its own -/

public section

open scoped ENNReal

namespace QL

open Alg Keeper

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T R w : Γ.ι → ℕ} {S D : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)]
  [∀ i, InterfaceCode (D i)] [∀ i, SigBig (D i)] {α β σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)}
  {a : ∀ i, α i}

attribute [local instance] Mem.encAnswer

/-- The structure that answers checks. -/
@[expose] def checker : Keeper checkSig Unit := fun _ s => ((), s)

/-- The check is passed. -/
abbrev passed : checkSig.Query → Unit → Prop := fun p _ => p

section
variable {S : Interface} {κ : Type} [Enc κ] {ok : κ → Prop} {w R : ℕ} {ans : AllowedAnswers S}

/-- The cell spells the content `o` of a cell of the array. -/
private def Spelt (ok : κ → Prop) (v : Option BinaryTree) (o : Option κ) : Prop := v = some (enc o) ∧ ∀ a ∈ o, ok a

open Classical in
private noncomputable def heldIn (ok : κ → Prop) (v : Option BinaryTree) : Option κ :=
  if h : ∃ o, Spelt ok v o then h.choose else none

private theorem spelt_held {v} (h : ∃ o, Spelt ok v o) : Spelt ok v (heldIn ok v) := by
  rw [heldIn, dite_eq_left h]
  exact h.choose_spec

/-- An access to the memory. -/
private abbrev access (q : ArrQ BinaryTree) (claim : (arrSig BinaryTree).Answer q → Prop) :
    Alg (S ⊞ cellSig) ((arrSig BinaryTree).Answer q) :=
  ask (S := S ⊞ cellSig) (.inr (.inl ⟨q, claim⟩))

/-- The operations on an array, and checks, on the shared memory. -/
private noncomputable def typed (ok : κ → Prop) :
    ∀ q : (arrSig κ ⊞ checkSig).Query, Alg (S ⊞ cellSig) ((arrSig κ ⊞ checkSig).Answer q)
  | .inl (.get i) => (access (.get i) fun v => ∃ o, Spelt ok v o).bind fun v => .pure (heldIn ok v)
  | .inl (.set i a) => access (.set i (enc (some a))) ⊤
  | .inr p => .claim p

/-- The first `R` cells are emptied. -/
private def clear (κ : Type) [Enc κ] (R : ℕ) : Alg (S ⊞ cellSig) Unit :=
  .each R fun i => access (.set i (enc (none : Option κ))) ⊤

/-- The first `R` cells of the memory hold the array. -/
private def Holds (ok : κ → Prop) (R : ℕ) (m : Arr BinaryTree) (s : Arr κ × Unit) : Prop :=
  ∀ i < R, Spelt ok (m i) (s.1 i)

private theorem carried_typed [Enc.Injective κ] (wide : ∀ a, ok a → leafCount a + 2 ≤ w) :
    (array.add checker).Carried (both (within ok R) passed) cells (Fits w R) (typed (S := S) ok) (Holds ok R) 1 := by
  rintro ((i | ⟨i, a⟩) | p) m s holds pre
  · have spelt := holds i pre
    have found : heldIn ok (m i) = s.1 i :=
      Enc.Injective.inj (Option.some.inj ((spelt_held ⟨_, spelt⟩).1.symm.trans spelt.1))
    have read : cells.Runs (Fits w R) (access (S := S) (.get i) fun v => ∃ o, Spelt ok v o) m (m i) m 1 :=
      .ask (δ := cells) (n := 0) ⟨pre, _, spelt⟩
    have run := read.map (g := heldIn ok)
    rw [found] at run
    exact ⟨m, run, holds⟩
  · refine ⟨_, .ask (δ := cells) (n := 0) ⟨⟨pre.1, (Nat.add_comm ..).trans_le (wide a pre.2)⟩, trivial⟩, fun j hj => ?_⟩
    obtain rfl | ne := eq_or_ne j i
    · simpa [Keeper.add, cells, array, Spelt] using pre.2
    · simpa [Keeper.add, cells, array, ne] using holds j hj
  · exact ⟨m, .ask (δ := cells) (n := 0) pre, holds⟩

private theorem runs_clear (wide : 2 ≤ w) (m : Arr BinaryTree) :
    ∃ m', cells.Runs (Fits w R) (clear (S := S) κ R) m () m'
    (R * 2 + 1) ∧ Holds ok R m' (fun _ => none, ()) := by
  refine ⟨_, .each (k := 1) (fun j i => if i < j then some (enc (none : Option κ)) else m i) fun j lt => ?_,
    fun i hi => ⟨ite_eq_left hi, nofun⟩⟩
  convert Keeper.Runs.ask (S := S) (δ := cells) (pre := Fits w R) (n := 0)
    (q := .inl ⟨.set j (enc (none : Option κ)), ⊤⟩) ⟨⟨lt, wide⟩, trivial⟩
  simp only [cells, array, Function.update_apply]
  grind

private theorem sure_typed (q) : (typed ok q).Sure (ans.add cellAns) ((arrAns ok).add checkAns q) := by
  rcases q with (_ | _) | _
  · rintro _ ⟨_, spelt, rfl⟩
    exact (spelt_held spelt).2
  exacts [fun _ _ => trivial, fun _ => id]

private theorem narrow_typed (wide : 2 ≤ w ∧ ∀ a, ok a → leafCount a + 2 ≤ w) (q) :
    (typed ok q).Asks (ans.add cellAns) (Sum.elim ⊤ (Narrow w)) := by
  rcases q with (_ | _) | _
  · refine (Asks.ask ?_).bind fun _ _ => .pure
    rintro _ ⟨_ | a, rfl, fine⟩ _ ⟨⟩
    exacts [wide.1, (Nat.add_comm ..).trans_le (wide.2 a (fine a rfl))]
  exacts [.ask fun _ _ => trivial, .ask trivial]

end

variable {κ : Γ.ι → Type} [∀ i, Enc (κ i)] {ok : ∀ i, κ i → Prop} {N : Γ.ι → ℕ}

omit [∀ i, SigBig (S i)] in
private theorem feas_write {pace : Pace} {n : Γ.ι → ℕ} {o : ∀ i, Option (κ i)} (hn : Poly Γ n) (ho : Poly Γ o) :
    Feas Γ (fun i => (ans i).add cellAns) fun i => access (.set (n i) (enc (o i))) ⊤ :=
  .ask ((Poly.const true).mk ((Poly.const ()).mk (hn.mk ((Poly.const true).mk ho)))) .unit

omit [∀ i, SigBig (S i)] in
private theorem feas_typed {pace : Pace} {q : ∀ i, ArrQ (κ i)} (small : Small Γ κ ok) (hq : Poly Γ q) :
    Feas Γ (β := fun i => (arrSig (κ i)).Answer (q i)) (fun i => (ans i).add cellAns) fun i =>
      typed (ok i) (.inl (q i)) := by
  refine .access (h := fun i q => typed (ok i) (.inl q)) hq (fun hn => ?_) fun hn hx => feas_write hn hx.some
  obtain ⟨_, hm, le⟩ := small.weakenSub
  have query := (Poly.const true).mk ((Poly.const ()).mk (hn.mk (Poly.none (α := fun _ => BinaryTree))))
  refine .bind (.ask (by exact query) (.of_le (hm.add (.const 4)) ?_)) (.pure ((PolyT.tl Poly.var).congr fun p => ?_))
  · rintro i _ ⟨_ | a, rfl, fine⟩
    · exact Nat.le_add_left ..
    · have := le i a (fine a rfl)
      change 2 + (2 + leafCount a) ≤ _
      omega
  · exact congrArg (fun v => (enc v).tl) (spelt_held p.2.2).1

/-- A text with checks and with an array of `N` cells, which is empty at the start. The text may rely on `ok` for what
it reads; that it writes objects with `ok` only and passes its checks has to hold in its runs. -/
theorem Stored.array [∀ i, Enc.Injective (κ i)] {t : ∀ i, Alg (S i ⊞ (arrSig (κ i) ⊞ checkSig)) (β i)}
    (small : Small Γ κ ok) (hN : Poly Γ N) (time : Fit Γ (fun i => T i) N) (room : ∀ i, N i ≤ R i)
    (paced : Paced Γ V T M (fun i => (ans i).add ((arrAns (ok i)).add checkAns)) t)
    (safe : ∀ i, (array.add checker).Safe (both (within (ok i) (N i)) passed) (ans i) (t i) (fun _ => none, ())) :
    Stored Γ V T M R ans fun i => (t i).keeping (array.add checker) (fun _ => none, ()) := by
  obtain ⟨w, hw, le⟩ := id small
  have wide i : 2 ≤ w i + 2 ∧ ∀ a, ok i a → leafCount a + 2 ≤ w i + 2 :=
    ⟨le_add_self, fun a h => Nat.add_le_add_right (le i a h) 2⟩
  have short i q : (typed (S := S i) (ok i) q).Asks ((ans i).add cellAns) SigBig.Small := by
    rcases q with (_ | _) | _
    exacts [(Asks.ask ⟨rfl, fun _ => rfl⟩).bind fun _ _ => .pure, .ask ⟨rfl, fun _ => rfl⟩, .ask ⟨rfl, fun _ => rfl⟩]
  have plain i q : (typed (S := S i) (ok i) q).Unmarked := by
    rcases q with (_ | _) | _
    exacts [⟨trivial, fun _ => trivial⟩, trivial, trivial]
  have cleared : Paced Γ V T M (fun i => (ans i).add cellAns) fun i => clear (κ i) (N i) :=
    .eachFeas hN (feas_write .var .none) (fun _ _ => .ask ⟨rfl, fun _ => rfl⟩) time
  have main : Paced Γ V T M (fun i => (ans i).add cellAns) fun i => (t i).subst (carry (typed (ok i))) := by
    refine paced.carry (asked := ⊤) (by rintro _ (_ | _) - <;> exact ⟨rfl, fun _ => rfl⟩) ⟨_,
      (hw.add (.const 2)).weaken, ?_⟩
      (fun _ q _ => sure_typed q) (fun _ _ _ => trivial)
      (.query_add (ans := fun i => (ans i).add cellAns) (h := fun i => typed (ok i)) (feas_typed small.weaken .var)
        .claim) fun i q _ => short i q
    rintro ⟨i, (_ | _) | _, _⟩ a h
    · cases a
      exacts [(wide i).1, (Nat.add_comm ..).trans_le ((wide i).2 _ (h _ rfl))]
    all_goals exact le_add_left one_le_two
  obtain ⟨_, events, rounds⟩ := paced.events
  refine (intro (hw.add (.const 2))
    (cleared.bindSmall (k := fun i _ => (t i).subst (carry (typed (ok i)))) .unit main.weaken)
    (fun i ω mark E f m μ hE => ?_) (fun i => ?_) (fun i a o => ?_) (fun i => .trans ?_ (rounds i)) events).mono
      .refl .refl room
  · obtain ⟨m', run, holds⟩ := runs_clear (S := S i) (ok := ok i) (R := N i) (wide i).1 m
    have carried := (carried_typed (wide i).2).wp_keeping_le (x := 0) (m := mark) (plain i) (safe i) holds hE f μ
    rw [mul_zero, E.price_zero] at carried
    have unmarked : (clear (S := S i) (κ i) (N i)).Unmarked := by simp [clear, Alg.each, Unmarked]
    exact (congrFun (unmarked.wp_eq _) _).trans_le ((run.wp_le hE.top _ μ).trans (by rwa [mul_zero, zero_add]))
  · refine .bind ?_ fun _ _ => .subst_asked (sure_carry fun q _ => sure_typed q) ?_
    · unfold clear Alg.each
      refine .forEach (fun _ _ => True) trivial (fun _ _ _ _ _ _ _ _ => trivial) fun _ _ _ _ _ _ => ?_
      exact .ask fun _ _ => trivial
    · rintro (q | q) -
      exacts [.ask trivial, narrow_typed (wide i) q]
  · obtain ⟨m', run, holds⟩ := runs_clear (S := S i) (ok := ok i) (R := N i) (wide i).1 fun _ => none
    obtain ⟨r, kept, rfl⟩ := ((carried_typed (wide i).2).mimics (plain i) (safe i) holds).out.2 o
    exact ⟨(), run.out fun _ _ => Fits.ans,
      ((carried_typed (wide i).2).safe (safe i) holds).out (fun _ _ => Fits.ans) kept⟩
  · refine (safe i).events (I := fun s => ∀ j, ∀ a ∈ s.1 j, ok i a) ?_ nofun
    rintro (q | q) s p inv
    exacts [ArrQ.Within.keeps p inv, ⟨p, inv⟩]

omit [∀ i, SigBig (S i)] in
/-- The answers of a structure that lies in an array are as expected. -/
theorem Realized.keeps {δ : ∀ i, Keeper (D i) (σ i)} {s pre asked given}
    (r : Realized Γ ans δ s pre asked given N) {i q} (known : asked i q) (x) (p : pre i q x)
    (inv : ∃ m, r.rel i m x ∧ ∀ j, ∀ a ∈ m j, r.ok i a) :
    given i q (δ i q x).1 ∧ ∃ m, r.rel i m (δ i q x).2 ∧ ∀ j, ∀ a ∈ m j, r.ok i a :=
  have ⟨m, rel, fine⟩ := inv
  have ⟨m', run, rel'⟩ := r.carried i q m x rel p
  have ⟨out, fine'⟩ := run.out_of_inv (ans := ans i) (fun _ _ => ArrQ.Within.keeps) fine
  ⟨(r.abides i q known).sure _ out, m', rel', fine'⟩

/-- A text with checks over a structure that lies in an array. -/
theorem Realized.stored {δ : ∀ i, Keeper (D i) (σ i)} {s pre asked given} (r : Realized Γ ans δ s pre asked given N)
    {t : ∀ i, Alg (S i ⊞ (D i ⊞ checkSig)) (β i)} (time : Fit Γ (fun i => T i) N) (room : ∀ i, N i ≤ R i)
    (paced : Paced Γ V T M (fun i => (ans i).add ((given i).add checkAns)) t)
    (asks : ∀ i q, (t i).Asked ((ans i).add ((given i).add checkAns)) (.inr (.inl q)) → asked i q)
    (known : ∀ i q x, pre i q x → asked i q)
    (safe : ∀ i, ((δ i).add checker).Safe (both (pre i) passed) (ans i) (t i) (s i, ())) :
    Stored Γ V T M R ans fun i => (t i).keeping ((δ i).add checker) (s i, ()) := by
  let ops i := Keeper.pair (r.ops i) fun p : checkSig.Query => ask (S := S i ⊞ checkSig) (.inr p)
  have carried i := ((r.carried i).mono (fun _ _ => id) (le_max_left _ 1)).add
    ((Carried.refl (δ := checker) (pre := passed)).mono (fun _ _ => id) (le_max_right ..))
  have plain i q : (ops i q).Unmarked := by
    cases q
    exacts [(r.plain i _).subst (unmarked_carry fun _ => trivial), trivial]
  obtain ⟨_, events, rounds⟩ := paced.events
  have fewer i := (safe i).events (ans' := (given i).add checkAns)
    (I := fun x => ∃ m, r.rel i m x.1 ∧ ∀ j, ∀ a ∈ m j, r.ok i a)
    (by rintro (q | q) x p inv; exacts [r.keeps (known i q _ p) _ p inv, ⟨p, inv⟩]) ⟨_, r.start i, nofun⟩
  refine (Stored.array r.cells r.size time room ?_ fun i =>
    ((carried i).safe (s₀ := (fun _ => none, ())) (safe i) ⟨r.start i, rfl⟩).mono fun
      | .inl _, _, h => ArrQ.Within.mono h (fun _ => id) (r.fewer i)
      | .inr _, _, h => h).mimic
    (fun i => (carried i).mimics (plain i) (safe i) ⟨r.start i, rfl⟩) (fun i => (fewer i).trans (rounds i)) events
  obtain ⟨_, hm, answers⟩ := r.answers
  obtain ⟨_, hw, le⟩ := r.cells
  refine paced.carry (asked := fun i => Sum.elim (asked i) ⊤) ?short ⟨_, (hm.add (.const 1)).weaken, ?small⟩ ?sure
    (by rintro i (q | q) o; exacts [asks i q o, trivial])
      (.query_add (ans := fun i => (ans i).add ((arrAns (r.ok i)).add checkAns)) (h := ops) ?op ?check) ?brief
  case short => rintro i (q | q) -; exacts [r.short i q, ⟨rfl, fun _ => rfl⟩]
  case small => rintro ⟨i, q | q, o⟩ a h; exacts [le_add_right (answers i q a o h), Nat.le_add_left ..]
  case sure =>
    rintro i (q | q) o
    exacts [(r.abides i q o).sure.subst_asked (sure_carry fun _ _ _ => id), fun _ => id]
  case check => exact .ask ((Poly.const true).mk ((Poly.const true).mk (.const ()))) .unit
  case brief =>
    rintro i (q | q) o
    · refine .subst_asked (sure_carry fun _ _ _ => id) ?_
      rintro (c | c) o'
      exacts [((r.abides i q o).asks _ o').elim, .ask ⟨rfl, fun _ => rfl⟩]
    · exact .ask ⟨rfl, fun _ => rfl⟩
  case op =>
    refine r.brisk.carry (.ask ((PolyT.const _).cons ((PolyT.const .nil).cons Poly.var))
      ⟨_, (hw.add (.const 2)).weaken⁺, ?_⟩)
      ⟨_, .const 0, fun p _ _ => ((r.abides _ _ p.1.2.2).asks _ p.2.2).elim⟩ (fun _ _ _ _ => id) fun _ _ => trivial
    exact fun _ _ => leafCount_le_of_arrAns (le _)

end QL
