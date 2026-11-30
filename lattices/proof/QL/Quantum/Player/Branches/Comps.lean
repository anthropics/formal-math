/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Branches.Channel
public import QL.Quantum.Stages.Rules.Basic
public import QL.Machine.Events.Traces

/-! # Computations on qubits as segments; a run on new qubits is a run of a staged circuit -/

public section

namespace QL.Banks

open Crypto Crypto.Comp Crypto.Quantum Matrix ITree QAct Machine

variable {Θ : QSig Empty Empty} {F : Θ.QOracle} {α β γ J : Type} {n top w : ℕ}

/-! ## Paths -/

theorem along_append {t : Comp Θ α} {p a} (scope : ScopedFrom n top t) (path : t.Path p a) (p' : Trace Θ) :
    along top (p ++ p') = along top p ++ along n p' := by
  induction path generalizing top with
  | done => exact scope ▸ rfl
  | @ask e q k x p a _ ih =>
    cases e
    case gate => exact congrArg (_ :: ·) (ih scope.2.2)
    case measure => exact congrArg (_ :: ·) (ih (scope.2 x))
    case alloc => exact congrArg (_ :: ·) (ih scope)
    case free => exact congrArg (_ :: ·) (ih scope.2)
    case abort => exact x.elim
    all_goals exact Empty.elim ‹_›

theorem along_shift {t : Comp Θ α} {p a} (scope : ScopedFrom n top t) (path : t.Path p a) (base : ℕ) :
    along (base + top) (Trace.rename (base + ·) p) = (along top p).map (QAct.shift base) := by
  induction path generalizing top with
  | done => rfl
  | @ask e q k x p a _ ih =>
    cases e
    case gate => exact congrArg (_ :: ·) (ih scope.2.2)
    case measure => exact congrArg (_ :: ·) (ih (scope.2 x))
    case alloc => exact congrArg (_ :: ·) (Nat.add_assoc .. ▸ ih scope)
    case free => exact congrArg (_ :: ·) (Nat.add_sub_assoc (Nat.le_of_add_left_le scope.1) _ ▸ ih scope.2)
    case abort => exact x.elim
    all_goals exact Empty.elim ‹_›

theorem after_zero (l : List QAct) {K : QBank} (h : K.qs = 0) : (after K l).qs = 0 := by
  induction l generalizing K with
  | nil => exact h
  | cons a l ih => exact ih (K := QAct.apply K a) (by rw [apply_eq K.W K.qs, h, map_zero])

theorem branchesOf_bind {t t' : Comp Θ Unit} (scope : t.Scoped n) :
    branchesOf n (t.bind fun _ => t') ⊤ = Set.image2 (· ++ ·) (branchesOf n t ⊤) (branchesOf n t' ⊤) := by
  ext l
  constructor
  · rintro ⟨_, _, path, -, rfl⟩
    obtain ⟨p, _, p', first, second, rfl⟩ := path_bind.1 path
    exact ⟨_, ⟨p, _, first, trivial, rfl⟩, _, ⟨p', _, second, trivial, rfl⟩, (along_append scope first p').symm⟩
  · rintro ⟨_, ⟨p, _, first, -, rfl⟩, _, ⟨p', _, second, -, rfl⟩, rfl⟩
    exact ⟨_, _, path_bind.2 ⟨p, _, p', first, second, rfl⟩, trivial, (along_append scope first p').symm⟩

/-! ## Segments -/

section
variable {X : Type} {A B : X → Type}

open Classical in
/-- The map `Φ` on states applies `U x`. -/
@[expose] def Realizes (Φ : QState n → QState n) (U : ∀ x, Matrix (B x) (A x) ℂ) (lay : Layout (BitVec n × J) A)
    (lay' : Layout (BitVec n × J) B) : Prop :=
  (∀ b b' s, lay' b = some s → lay' b' = some s → b = b') ∧
    (∀ x a, (lay ⟨x, a⟩).isSome → {b | U x b a ≠ 0}.Finite ∧ ∀ b, U x b a ≠ 0 → (lay' ⟨x, b⟩).isSome) ∧
    ∀ x a s x' a' s', lay ⟨x, a⟩ = some s → lay ⟨x', a'⟩ = some s' →
      let after := ∑ᶠ (b) (b') (r ∈ lay' ⟨x, b⟩) (r' ∈ lay' ⟨x', b'⟩) (_ : r.2 = r'.2),
        single r.1 r'.1 (U x b a * star (U x' b' a'))
      if s.2 = s'.2 then Φ (single s.1 s'.1 1) = after else
        ∀ b b', ∀ r ∈ lay' ⟨x, b⟩, ∀ r' ∈ lay' ⟨x', b'⟩, U x b a ≠ 0 → U x' b' a' ≠ 0 → r.2 ≠ r'.2

open Classical in
/-- The operator `K i` keeps the basis states whose newly discarded part is `i`; `old` is what had been discarded
before. -/
theorem Realizes.of_kraus {ι : Type} [Fintype ι] {K : ι → Matrix (BitVec n) (BitVec n) ℂ}
    {U : ∀ x, Matrix (B x) (A x) ℂ} {lay : Layout (BitVec n × J) A} {lay' : Layout (BitVec n × J) B} (old : J → J)
    (new : J → ι) (both : ∀ j j', old j = old j' → new j = new j' → j = j') (apart : Apart lay')
    (run : ∀ x a, ∀ s ∈ lay ⟨x, a⟩, ∃ (G : Finset (B x)) (z : B x → BitVec n × J), (∀ b, U x b a ≠ 0 → b ∈ G) ∧
      (∀ b ∈ G, lay' ⟨x, b⟩ = some (z b) ∧ (U x b a ≠ 0 → old (z b).2 = s.2)) ∧
      ∀ i, K i *ᵥ Pi.single s.1 1 = ∑ b ∈ G with new (z b).2 = i, U x b a • Pi.single (z b).1 1) :
    Realizes (fun σ => ∑ i, K i * σ * (K i)ᴴ) U lay lay' := by
  refine ⟨apart, fun x a some => ?_, fun x a s x' a' s' hs hs' => ?_⟩
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 some
    obtain ⟨G, z, mem, placed, -⟩ := run x a s hs
    exact ⟨G.finite_toSet.subset mem, fun b hb => by simp [(placed b (mem b hb)).1]⟩
  obtain ⟨G, z, mem, placed, acts⟩ := run x a s hs
  obtain ⟨G', z', mem', placed', acts'⟩ := run x' a' s' hs'
  dsimp only
  split_ifs with same
  · have outer (u v : BitVec n) (c d : ℂ) :
        vecMulVec (c • Pi.single u 1) (star (d • Pi.single v (1 : ℂ))) = single u v (c * star d) := by
      ext
      simp [vecMulVec_apply, Pi.single_apply, single_apply, ite_and, eq_comm]
      split_ifs <;> simp
    have conj (i) : K i * single s.1 s'.1 1 * (K i)ᴴ =
        vecMulVec (K i *ᵥ Pi.single s.1 1) (star (K i *ᵥ Pi.single s'.1 1)) := by
      rw [star_mulVec, ← vecMulVec_mul, ← mul_vecMulVec, ← one_smul ℂ (Pi.single s.1 1),
        ← one_smul ℂ (Pi.single s'.1 1), outer, star_one, mul_one]
    have finsum_mem_eq (u : BitVec n × J) (f : BitVec n × J → QState n) : ∑ᶠ (r) (_ : u = r), f r = f u :=
      (finsum_eq_single _ u fun r ne => by simp [ne.symm]).trans (by simp)
    rw [finsum_eq_sum_of_support_subset (s := G) _ fun b hb => mem b fun e => hb (by simp [e])]
    have expand (H : Finset (B x)) (H' : Finset (B x')) (f : B x → Ket n) (g : B x' → Ket n) :
        vecMulVec (∑ b ∈ H, f b) (star (∑ b' ∈ H', g b')) = ∑ b ∈ H, ∑ b' ∈ H', vecMulVec (f b) (star (g b')) := by
      ext
      simp [vecMulVec_apply, Finset.sum_mul_sum, Matrix.sum_apply]
    simp only [conj, acts, acts', expand, outer]
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [finsum_eq_sum_of_support_subset (s := G') _ fun b' hb' => mem' b' fun e => hb' (by simp [e]),
      Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b' hb' => ?_
    simp only [(placed b hb).1, (placed' b' hb').1, Option.mem_def, Option.some.injEq, finsum_mem_eq]
    rw [finsum_eq_if]
    by_cases zero : U x b a = 0 ∨ U x' b' a' = 0
    · obtain zero | zero := zero <;> simp [zero]
    · rw [not_or] at zero
      refine if_congr ⟨fun e => both _ _ ?_ e.symm, fun e => by rw [e]⟩ rfl rfl
      rw [(placed b hb).2 zero.1, (placed' b' hb').2 zero.2, same]
  · rintro b b' r hr r' hr' hb hb' e
    obtain rfl := Option.some.inj ((placed b (mem b hb)).1.symm.trans hr)
    obtain rfl := Option.some.inj ((placed' b' (mem' b' hb')).1.symm.trans hr')
    exact same (by rw [← (placed b (mem b hb)).2 hb, e, (placed' b' (mem' b' hb')).2 hb'])

/-- Computations on `n` qubits, which act as instruments. -/
@[expose] def chains (F : Θ.QOracle) (n : ℕ) (J : Type) : Hardware (Comp Θ Unit) (BitVec n × J) where
  append t t' := t.bind fun _ => t'
  name _ t := t
  applies t _ _ _ U lay lay' :=
    t.Scoped n ∧ t.Total ∧ (branchesOf n t ⊤).Separate U lay lay' ∧
    ∃ (ι : Type) (_ : Fintype ι) (K : ι → Matrix (BitVec n) (BitVec n) ℂ),
    Comp.Acts n (close F t) K (fun _ => ()) ∧ Realizes (fun σ => ∑ i, K i * σ * (K i)ᴴ) U lay lay'
  shows t _ v lay := t = .done () ∧ (banks n J).shows {[]} v lay
  leaves t _ v alike lay := t = .done () ∧ (banks n J).leaves {[]} v alike lay

instance : (chains F n J).Idles := ⟨id⟩
instance : (chains F n J).Defers := ⟨id⟩
instance : (banks n J).Idles := ⟨id⟩
instance : (banks n J).Defers := ⟨id⟩

theorem applies_branches {t : Comp Θ Unit} {U : ∀ x, Matrix (B x) (A x) ℂ} {lay lay'}
    (h : (chains F n J).applies t U lay lay') : (banks n J).applies (branchesOf n t ⊤) U lay lay' := by
  obtain ⟨s, total, separate, _, _, K, acts, h⟩ := h
  have channel : (branchesOf n t ⊤).channel = fun σ => ∑ i, K i * σ * (K i)ᴴ :=
    funext fun σ => by simpa using channel_branchesOf acts s ⊤ σ
  exact ⟨on_branchesOf s ⊤, ⟨channel ▸ trace_kraus acts total, separate⟩, channel ▸ h⟩

theorem _root_.QL.Compiles.branches {t : Comp Θ Unit} {C : ∀ x, Staged (A x) (B x)} {lay lay'}
    (h : Compiles (chains F n J) t C lay lay') : t.Scoped n ∧ Compiles (banks n J) (branchesOf n t ⊤) C lay lay' := by
  have idle : Scoped n (.done () : Comp Θ Unit) ∧ {[]} = branchesOf n (.done () : Comp Θ Unit) ⊤ :=
    ⟨rfl, Set.ext fun _ => by simp [branchesOf, along]⟩
  have ⟨_, e, h⟩ := h.cut (H := chains F n J) (H' := banks n J) (next := fun _ _ => ()) (see := fun _ => id) (ok := ⊤)
    (R := fun _ t p => t.Scoped n ∧ p = branchesOf n t ⊤) (fun _ _ _ => rfl) (fun _ _ _ _ => ⟨trivial, trivial⟩)
    (by rintro _ t t' _ _ ⟨s, rfl⟩ ⟨s', rfl⟩; exact ⟨s.bind fun _ => s', (branchesOf_bind s).symm⟩)
    (fun _ _ _ _ => id) (.inl fun _ _ => rfl) (fun _ t _ _ _ U lay lay' _ h => ⟨_, ⟨h.1, rfl⟩, applies_branches h⟩)
    (by rintro _ _ _ v lay - ⟨rfl, h⟩; exact ⟨rfl, {[]}, idle, h⟩)
    (by rintro _ _ _ v alike lay - ⟨rfl, h⟩; exact ⟨rfl, {[]}, idle, h⟩) () trivial
  exact ⟨e.1, e.2 ▸ h⟩

end

/-! ## A computation goes along a chain of segments -/

/-- Wherever the `n` qubits lie, the path has the weight zero. -/
@[expose] def Void (n : ℕ) (p : Trace Θ) : Prop :=
  ∀ top ρ, IsPlacement n top ρ → ∀ σ : QState top, (after ⟨top, σ⟩ (along top (Trace.rename ρ p))).qs = 0

theorem void_of_acts {ι : Type} [Fintype ι] {t : Comp Θ α} {K : ι → Matrix (BitVec n) (BitVec n) ℂ} {a : ι → α}
    (h : Comp.Acts n (close F t) K a) (scope : t.Scoped n) {p b} (path : t.Path p b) (hb : ∀ i, a i = b → K i = 0) :
    Void n p := fun top ρ hρ σ => by
  have path' : (rename ρ t).Path (Trace.rename ρ p) b := path_rename.2 ⟨p, path, rfl⟩
  exact null_of_acts (close_rename F ρ t ▸ h.rename hρ) (scope.rename hρ) path'
    (fun i e => by ext; simp [hb i e, onWires_placement hρ, Lens.lift_apply]) σ

/-- Every path of `real` that occurs is a path of `chain` and has the result `r`. -/
structure Along (n : ℕ) (real : Comp Θ α) (chain : Comp Θ Unit) (r : α) : Prop where
  scope : real.Scoped n
  path : ∀ p a, real.Path p a → Void n p ∨ a = r ∧ chain.Path p ()

theorem Void.append {t : Comp Θ α} {p a} (h : Void n p) (scope : t.Scoped n) (path : t.Path p a) (p') :
    Void n (p ++ p') := fun top ρ hρ σ => by
  rw [Trace.rename_append, along_append (scope.rename hρ) (path_rename.2 ⟨p, path, rfl⟩), after, List.foldl_append]
  exact after_zero _ (h top ρ hρ σ)

theorem Void.prepend {t : Comp Θ α} {p a p'} (h : Void n p') (scope : t.Scoped n) (path : t.Path p a) :
    Void n (p ++ p') := fun top ρ hρ σ => by
  have path' : (rename ρ t).Path (Trace.rename ρ p) a := path_rename.2 ⟨p, path, rfl⟩
  have width : (List.foldl QAct.apply ⟨top, σ⟩ (along top _)).W = top :=
    width_after (K := ⟨top, σ⟩) (scope.rename hρ) path'
  rw [Trace.rename_append, along_append (scope.rename hρ) path', after, List.foldl_append]
  generalize List.foldl QAct.apply ⟨top, σ⟩ _ = K at *
  obtain ⟨W, τ⟩ := K
  obtain rfl : W = top := width
  exact h _ ρ hρ τ

namespace Along

variable {t : Comp Θ α} {c c' : Comp Θ Unit} {r : α}

theorem done (r : α) : Along n (.done r : Comp Θ α) (.done ()) r :=
  ⟨rfl, fun _ _ path => by cases path; exact .inr ⟨rfl, .done _⟩⟩

/-- An instrument whose result is always `r`. -/
theorem of_acts {ι : Type} [Fintype ι] {K : ι → Matrix (BitVec n) (BitVec n) ℂ}
    (h : Comp.Acts n (close F t) K fun _ => r) (scope : t.Scoped n) : Along n t (t.map fun _ => ()) r :=
  ⟨scope, fun _ a path => (eq_or_ne a r).symm.imp (fun ne => void_of_acts h scope path fun _ e => (ne e.symm).elim)
    fun e => ⟨e, path_map.2 ⟨a, path, rfl⟩⟩⟩

theorem bind {k : α → Comp Θ β} {r' : β} (h : Along n t c r) (h' : Along n (k r) c' r') (scope : ∀ a, (k a).Scoped n) :
    Along n (t.bind k) (c.bind fun _ => c') r' := by
  refine ⟨h.scope.bind scope, fun _ b path => ?_⟩
  obtain ⟨p, a, p', first, second, rfl⟩ := path_bind.1 path
  obtain void | ⟨rfl, along⟩ := h.path p a first
  · exact .inl (void.append h.scope first _)
  · exact (h'.path p' b second).imp (·.prepend h.scope first) fun e => ⟨e.1, path_bind.2 ⟨p, _, p', along, e.2, rfl⟩⟩

theorem map (h : Along n t c r) (f : α → β) : Along n (t.map f) c (f r) :=
  ⟨scopedFrom_map.2 h.scope, fun p _ path => have ⟨a, path, e⟩ := path_map.1 path
    (h.path p a path).imp_right fun ⟨e', along⟩ => ⟨e' ▸ e, along⟩⟩

end Along

/-! ## A run on new qubits -/

theorem words_eq {o : List Bool} {k : ℕ} (e : o.length = k) :
    toWords (BitVec.ofFnLE fun i : Fin o.length => o[i]) =
      toWords (BitVec.ofFnLE fun i : Fin k => o[i.1]'(e ▸ i.2)) := by
  subst e; rfl

variable {Ω : Type} {ar : Arity Ω Empty} {fair : Exchange ar.inLen ar.outLen → Prop}

/-- A computation without calls, among those with calls. -/
theorem path_mapNames {φ : Θ.Hom (Rec ar)} {t : Comp Θ α} {p a} (path : (mapNames φ t).Path p a) : ∃ p₀, t.Path p₀ a ∧
    (∀ top, eventsOf top p = (along top p₀).map .act) ∧ ∀ K, bankAfter K p = after K (along K.W p₀) := by
  induction t generalizing p with
  | done => cases path; exact ⟨[], .done _, fun _ => rfl, fun _ => rfl⟩
  | ask e q k ih =>
    cases e
    case call o | qcall o | idle o => exact o.elim
    case abort => exact (not_path_abort path).elim
    all_goals
      obtain ⟨x, p, rfl, rest⟩ := path_ask.1 path
      obtain ⟨p₀, inner, seen, bank⟩ := ih x rest
      refine ⟨_, ITree.Path.ask (S := Θ.effects) x inner, fun top => ?_, fun K => (bank _).trans ?_⟩
    any_goals exact congrArg (_ :: ·) (seen _)
    · rw [width_bankStep, along, after, after, List.foldl_cons, apply_gate]; rfl
    · rw [width_bankStep]; rfl
    all_goals rfl

/-- What occurs has a result of the instrument with an operator other than zero. -/
theorem exists_of_live {ι : Type} [Fintype ι] {t : Comp Θ α} {K : ι → Matrix (BitVec w) (BitVec w) ℂ} {a : ι → α}
    (h : Comp.Acts w (close F t) K a) (scope : t.Scoped w) (φ : Θ.Hom (Rec ar)) :
    Traced fair w (mapNames φ t) fun _ b => ∃ i, a i = b ∧ K i ≠ 0 := fun top ρ hρ _ _ p b path live => by
  obtain ⟨_, path, -, bank⟩ := path_mapNames (mapNames_rename φ ρ t ▸ path)
  obtain ⟨p₀, inner, rfl⟩ := path_rename.1 path
  by_contra! none
  exact live.possible fun σ => bank _ ▸ void_of_acts h scope inner none top ρ hρ σ

/-- `exists_of_live` if something follows, which is told the result. -/
theorem traced_bind_of_acts {ι : Type} [Fintype ι] {t : Comp Θ α} {K : ι → Matrix (BitVec w) (BitVec w) ℂ} {a : ι → α}
    (h : Comp.Acts w (close F t) K a) (scope : t.Scoped w) {φ : Θ.Hom (Rec ar)} {k : α → Comp (Rec ar) β}
    {X : List (Sight ar) → α → Prop}
    (shown : Traced fair w ((mapNames φ t).bind fun x => (k x).map (x, ·)) fun l c => X l c.1) :
    Traced fair w ((mapNames φ t).bind k) fun l c => ∃ i p, K i ≠ 0 ∧ (k (a i)).Path p c ∧ X l (a i) := by
  have possible := (exists_of_live (fair := fair) h scope φ).bind (k := fun x => (k x).map (x, ·)) (scope.mapNames φ)
    (Z := fun x _ c => c.1 = x ∧ ∃ p, (k x).Path p c.2) fun _ x _ _ ρ _ _ _ _ _ path _ => by
      obtain ⟨p, paired, -⟩ := path_rename.1 path
      obtain ⟨c, next, rfl⟩ := path_map.1 paired
      exact ⟨rfl, p, next⟩
  rw [show (mapNames φ t).bind k = ((mapNames φ t).bind fun x => (k x).map (x, ·)).map Prod.snd by simp]
  refine Traced.map fun top ρ hρ T hT p ⟨x, c⟩ path live => ?_
  obtain ⟨-, _, -, ⟨i, rfl, ne⟩, ⟨rfl, q, next⟩, -⟩ := possible top ρ hρ T hT p _ path live
  exact ⟨i, q, ne, next, shown top ρ hρ T hT p _ path live⟩

/-- A path on new qubits: they are taken, a path of `t` is followed on them, and they are given back. -/
theorem path_withQubits {t : Comp Θ α} (pos : 0 < n) (scope : t.Scoped n) {φ : Θ.Hom (Rec ar)} {ρ}
    (hρ : IsPlacement 0 top ρ) {p a} (path : (rename ρ (mapNames φ (withQubits n t))).Path p a) :
    ∃ p₀, t.Path p₀ a ∧ let l := along (top + n) (Trace.rename (top + ·) p₀)
      eventsOf top p = (fresh top n :: l ++ [QAct.free n]).map .act ∧
      ((∀ σ : QState top, (after ⟨top + n, σ.extend n⟩ l).qs = 0) → Null top p) := by
  obtain ⟨_, path, seen, bank⟩ := path_mapNames (mapNames_rename φ ρ _ ▸ path)
  obtain rfl : ρ = (top + ·) := funext fun x => by simpa using hρ.above x
  simp only [alloc, Comp.free, pos.ne', ite_false, ask_bind, done_bind, rename_ask, renameQuery, rename_bind,
    rename_done] at path
  simp only [path_ask, path_bind, path_done, path_rename] at path
  obtain ⟨⟨⟩, _, rfl, _, b, _, ⟨p₀, inner, rfl⟩, ⟨⟨⟩, _, rfl, rfl, rfl⟩, rfl⟩ := path
  have cut := along_append (scope.rename (isPlacement_above n top)) (path_rename.2 ⟨_, inner, rfl⟩) [⟨.free, n, ()⟩]
  refine ⟨p₀, inner, by rw [seen, QAct.along, cut]; rfl, fun zero σ => ?_⟩
  rw [bank, QAct.along, cut, after, List.foldl_cons, List.foldl_append]
  exact after_zero _ (zero σ)

/-- A path on new qubits that occurs goes along the chain and then along `last r`. -/
private theorem exists_block {real : Comp Θ α} {last : α → Comp Θ β} {chain r} (pos : 0 < n)
    (along : Along n real chain r) (scope : ∀ x, (last x).Scoped n) {φ : Θ.Hom (Rec ar)} {ρ}
    (hρ : IsPlacement 0 top ρ) {p b}
    (path : (rename ρ (mapNames φ (withQubits n (real.bind last)))).Path p b) (live : ¬Null top p) :
    ∃ l₁ ∈ branchesOf n chain ⊤, ∃ l₂ ∈ branchesOf n (last r) (· = b),
      eventsOf top p = (fresh 0 n :: l₁ ++ l₂ ++ [QAct.free n]).map fun a => .act (a.shift top) := by
  have inside : Scoped n (real.bind last) := along.scope.bind scope
  obtain ⟨_, whole, seen, null⟩ := path_withQubits pos inside hρ path
  obtain ⟨p₁, x, p₂, first, second, rfl⟩ := path_bind.1 whole
  obtain void | ⟨rfl, chained⟩ := along.path _ _ first
  · exact (live (null fun σ => void.append along.scope first p₂ _ _ (isPlacement_above n top) _)).elim
  refine ⟨_, ⟨_, _, chained, trivial, rfl⟩, _, ⟨_, _, second, rfl, rfl⟩, ?_⟩
  rw [seen, along_shift inside whole, along_append along.scope first]
  simp only [List.map_append, List.map_cons, List.map_map, List.cons_append]
  rfl

/-- An event of probability zero or one on a basis state does not see its interference with other basis states. -/
private theorem trace_of_certain {ι : Type} [Fintype ι] {K : ι → Matrix (BitVec n) (BitVec n) ℂ} {P : ι → Prop}
    [DecidablePred P] {c : Prop} [Decidable c] (all : ∀ σ : QState n, (∑ i, K i * σ * (K i)ᴴ).trace = σ.trace) {u}
    (h : ∑ i with P i, (K i * single u u 1 * (K i)ᴴ).trace = if c then 1 else 0) (v) :
    ∑ i with P i, (K i * single u v 1 * (K i)ᴴ).trace = if u = v ∧ c then 1 else 0 := by
  have entry (i v) : (K i * single u v 1 * (K i)ᴴ).trace = ∑ x, K i x u * star (K i x v) := by
    simp [trace, mul_apply, single_apply, ite_and]
  have null {Q : ι → Prop} [DecidablePred Q] (zero : ∑ i with Q i, (K i * single u u 1 * (K i)ᴴ).trace = 0) :
      ∑ i with Q i, (K i * single u v 1 * (K i)ᴴ).trace = 0 := by
    simp only [entry, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at zero
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _] at zero
    refine Finset.sum_eq_zero fun i hi => (entry i v).trans (Finset.sum_eq_zero fun x _ => ?_)
    rw [Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).1 (zero i hi) x
      (Finset.mem_univ x)), zero_mul]
  have split (v) :=
    (Finset.sum_filter_add_sum_filter_not .univ P _).trans ((trace_sum ..).symm.trans (all (single u v 1)))
  by_cases hc : c
  · have rest := split u
    rw [h, ite_eq_left hc, trace_single_eq_same, add_eq_left] at rest
    have whole := split v
    rw [null rest, add_zero] at whole
    rw [whole]
    obtain rfl | ne := eq_or_ne u v
    exacts [by simp [hc], by simp [ne]]
  · simpa [hc] using null (h.trans (ite_eq_right hc))

open Classical in
/-- On `n` new qubits, `real` goes along segments that write the input and carry out the circuit, `last` measures, and
`record` records the word `bits` of which `read` gives the output. -/
theorem _root_.QL.InputTrial.traced {Y ι : Type} [Fintype ι] {R : InputTrial Y} {real : Comp Θ α} {last : α → Comp Θ β}
    {write chain r} {j : J} {start : R.X → BitVec n} {lay place step}
    {K : ι → Matrix (BitVec n) (BitVec n) ℂ} {a : ι → β} {m : ℕ}
    {bits : β → BitVec m} {read : BitVec m → Y} {record : β → Comp (Rec ar) γ} {word : γ → BitVec m} (pos : 0 < n)
    (along : Along n real (write.bind fun _ => chain) r) (holds : ∀ x, HoldsOnly place step (R.bits x) (start x))
    (written : (chains F n J).applies write (fun _ : Unit => (1 : Matrix Unit Unit ℂ)) (fun _ => some (0, j))
      fun _ => some (start R.input, j))
    (compiles : Compiles (chains F n J) chain (fun x => (R.R x).circuit) (fun s => some (start s.1, j)) lay)
    {plans : Set QAct.Plan} (planned : ∃ acts, (n, place, step, acts) ∈ plans ∧ branchesOf n chain ⊤ ⊆ .planned acts)
    (erased : R.ErasedBy (branchesOf n chain ⊤) start lay)
    (stays : R.Stays (fun s k => s.1.getLsbD (place + step * k)) lay)
    (scope : ∀ x, (last x).Scoped n) (total : (last r).Total)
    (clears : (last r).All fun p _ => Clears p) (all : (last r).All fun p _ => ∀ q < n, Reads q p)
    (measures : Comp.Acts n (close F (last r)) K a)
    (reads : ∀ y t, ∀ s ∈ lay ⟨R.input, t⟩, ∑ i with read (bits (a i)) = y, (K i * single s.1 s.1 1 * (K i)ᴴ).trace =
      if (R.R R.input).out t = y then 1 else 0)
    (records : ∀ b p c, (record b).Path p c →
      word c = bits b ∧ ∀ ρ top, eventsOf top (Trace.rename ρ p) = (toWords (bits b)).map .note)
    (φ : Θ.Hom (Rec ar)) :
    Traced fair 0 ((mapNames φ (withQubits n (real.bind last))).bind record) fun l c =>
      R.following plans read l (some (read (word c))) := by
  let runs (s : BitVec m) : Branches := {l | ∃ l₁ ∈ branchesOf n (write.bind fun _ => chain) ⊤,
    ∃ l₂ ∈ branchesOf n (last r) (bits · = s), l = .fresh 0 n :: l₁ ++ l₂ ++ [.free n]}
  have run : R.RunBy (fun y => ⋃ s ∈ read ⁻¹' {y}, runs s) plans := by
    refine ⟨n, J, j, _, _, start, _, _, lay, fun y => branchesOf n (last r) fun b => read (bits b) = y, holds,
      applies_branches written, compiles.branches.2, planned, ⟨erased, stays⟩,
      fun y => ⟨⟨on_branchesOf (scope r) _, ?_⟩, fun t _ s hs s' _ => ?_⟩, fun y l hl => ?_⟩
    · rintro _ ⟨p, _, path, -, rfl⟩
      exact ⟨(clears.path path).cleared n, fun q hq => (all.path path q hq).along n⟩
    · rw [channel_branchesOf measures (scope r), trace_sum]
      convert trace_of_certain (trace_kraus measures total) (reads y t s hs) s'.1
    · obtain ⟨s, hs, _, both, _, ⟨p, b, path, rfl, rfl⟩, rfl⟩ := Set.mem_iUnion₂.1 hl
      obtain ⟨l₀, h₀, l₁, h₁, rfl⟩ := branchesOf_bind written.1 ▸ both
      exact ⟨l₀, h₀, l₁, h₁, _, ⟨p, b, path, hs, rfl⟩, rfl⟩
  intro top ρ hρ T hT
  have block {p c}
      (path : (rename ρ ((mapNames φ (withQubits n (real.bind last))).bind record)).Path p c)
      (live : Live fair top p) :
      ∃ l ∈ runs (word c), eventsOf top p = l.map (fun a => .act (a.shift top)) ++ (toWords (word c)).map .note := by
    obtain ⟨p₁, b, _, first, second, rfl⟩ := path_bind.1 (rename_bind ρ .. ▸ path)
    obtain ⟨p₂, recorded, rfl⟩ := path_rename.1 second
    obtain ⟨l₁, h₁, _, ⟨q, _, inner, rfl, rfl⟩, seen⟩ := exists_block pos along scope hρ first live.left.possible
    obtain ⟨same, notes⟩ := records _ _ _ recorded
    exact ⟨_, ⟨l₁, h₁, _, ⟨q, _, inner, same.symm, rfl⟩, rfl⟩, by rw [eventsOf_append, seen, notes, same]⟩
  intro p c path live
  obtain ⟨l, hl, seen⟩ := block path live
  refine .inr ⟨_, ⟨top, runs, run, ⟨_, l, hl, rfl, by simpa using seen⟩, fun e he r hr => ?_⟩,
    fun _ e => (Option.some.inj e).symm⟩
  obtain ⟨p', b', path', live', begins⟩ := hT r (by
    generalize eventsOf top p = es at he
    cases es <;> simp [annotate] at he
    simpa [← he] using hr)
  obtain ⟨l', hl', seen'⟩ := block path' live'
  exact ⟨_, l', hl', (seen' ▸ begins :)⟩

end QL.Banks
