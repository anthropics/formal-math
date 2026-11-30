/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stages.Trial
public import QL.Quantum.Stages.Count

/-! # The operator of the unitary circuit that belongs to a circuit on fresh qubits -/

public section

namespace QL

open Crypto Matrix Staged

variable {K W X : Type} [Fintype W] [DecidableEq W] {A B C : X → Type}

/-- On the basis states that occur, `V k` has the entries of `U x`. -/
structure HasEntries (V : K → Matrix W W ℂ) (U : ∀ x, Matrix (B x) (A x) ℂ) (lay : Layout (K × W) A)
    (lay' : Layout (K × W) B) : Prop where
  unitary : ∀ k, Ket.IsUnitary (V k)
  entry : ∀ {x a k w}, lay ⟨x, a⟩ = some (k, w) → ∀ b, U x b a ≠ 0 → ∃ v, lay' ⟨x, b⟩ = some (k, v) ∧ V k v w = U x b a
  onto : ∀ {x a k w}, lay ⟨x, a⟩ = some (k, w) → ∀ v, V k v w ≠ 0 → ∃ b, U x b a ≠ 0 ∧ lay' ⟨x, b⟩ = some (k, v)
  apart : ∀ {x a x' a' l l' b b' m}, lay ⟨x, a⟩ = some l → lay ⟨x', a'⟩ = some l' →
    (l = l' → (⟨x, a⟩ : Σ x, A x) = ⟨x', a'⟩) → U x b a ≠ 0 → U x' b' a' ≠ 0 → lay' ⟨x, b⟩ = some m →
    lay' ⟨x', b'⟩ = some m → (⟨x, b⟩ : Σ x, B x) = ⟨x', b'⟩

variable {V V' : K → Matrix W W ℂ} {U : ∀ x, Matrix (B x) (A x) ℂ} {U' : ∀ x, Matrix (C x) (B x) ℂ}
  {lay : Layout (K × W) A} {lay' : Layout (K × W) B} {lay'' : Layout (K × W) C}

private theorem HasEntries.of_applies {p} (h : (unitaries K W).applies p U lay lay') :
    HasEntries (fun k => (p k).mat) U lay lay' := by
  obtain ⟨V, rfl, un, apart, h⟩ := h
  refine ⟨un, fun e b ne => ?_, fun e v ne => ?_, fun _ _ _ _ _ => apart _ _ _⟩
  · exact ((h _ _ _ _ e).1 b ne).imp fun v e' => ⟨e', (h _ _ _ _ e).2.1 b v e'⟩
  · exact ((h _ _ _ _ e).2.2 v ne).imp fun b e' => ⟨(h _ _ _ _ e).2.1 b v e' ▸ ne, e'⟩

private theorem HasEntries.mul (h : HasEntries V U lay lay') (h' : HasEntries V' U' lay' lay'') :
    HasEntries (fun k => V' k * V k) (fun x => .of fun c a => ∑ᶠ b, U' x c b * U x b a) lay lay'' := by
  have through {x a c} (ne : ∑ᶠ b, U' x c b * U x b a ≠ 0) : ∃ b, U' x c b ≠ 0 ∧ U x b a ≠ 0 :=
    (not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero ne)).imp fun _ => mul_ne_zero_iff.1
  have key {x a k w b₀ c u} (e : lay ⟨x, a⟩ = some (k, w)) (first : U x b₀ a ≠ 0) (second : U' x c b₀ ≠ 0)
      (e'' : lay'' ⟨x, c⟩ = some (k, u)) : (V' k * V k) u w = ∑ᶠ b, U' x c b * U x b a := by
    have : Nonempty W := ⟨w⟩
    choose! z hz using fun b => (h.entry e b : _ → ∃ v, _)
    have once {b b'} (hb : U x b a ≠ 0) (hb' : U x b' a ≠ 0) (same : ((k, z b) : K × W) = (k, z b')) :=
      h.apart e e (fun _ => rfl) hb hb' (hz b hb).1 (same ▸ (hz b' hb').1)
    have bij : Set.BijOn z {b | U x b a ≠ 0} {v | V k v w ≠ 0} := ⟨fun b hb => (hz b hb).2.trans_ne hb,
      fun b hb b' hb' same => eq_of_heq (Sigma.mk.inj (once hb hb' (congrArg _ same))).2, fun v hv =>
        (h.onto e v hv).imp fun b hb => ⟨hb.1, (Prod.mk.inj (Option.some.inj ((hz b hb.1).1.symm.trans hb.2))).2⟩⟩
    rw [mul_apply, ← finsum_eq_sum_of_fintype, ← finsum_mem_univ, ← finsum_mem_univ fun b => U' x c b * _,
      finsum_mem_inter_support_eq' _ _ {v | V k v w ≠ 0} fun v hv => by simpa using right_ne_zero_of_mul hv,
      finsum_mem_inter_support_eq' _ .univ {b | U x b a ≠ 0} fun b hb => by simpa using right_ne_zero_of_mul hb]
    refine (finsum_mem_eq_of_bijOn z bij fun b hb => ?_).symm
    rw [(hz b hb).2]
    congr 1
    by_cases zero : U' x c b = 0
    · refine zero.trans (by_contra fun ne => ?_)
      obtain ⟨c', ne', e'⟩ := h'.onto (hz b hb).1 u (Ne.symm ne)
      cases h'.apart (hz b hb).1 (hz b₀ first).1 (once hb first) ne' second e' e''
      exact ne' zero
    · obtain ⟨_, e', eq⟩ := h'.entry (hz b hb).1 c zero
      cases e''.symm.trans e'
      exact eq.symm
  refine ⟨fun k => (h'.unitary k).mul (h.unitary k), fun e c ne => ?_, fun e u ne => ?_,
    fun e e' same ne ne' m m' => ?_⟩
  · obtain ⟨b, second, first⟩ := through ne
    obtain ⟨_, e', -⟩ := h.entry e b first
    exact (h'.entry e' c second).imp fun u e'' => ⟨e''.1, key e first second e''.1⟩
  · obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨b, first, e'⟩ := h.onto e v (right_ne_zero_of_mul hv)
    obtain ⟨c, second, e''⟩ := h'.onto e' u (left_ne_zero_of_mul hv)
    exact ⟨c, (key e first second e'').symm.trans_ne ne, e''⟩
  · obtain ⟨b, second, first⟩ := through ne
    obtain ⟨b', second', first'⟩ := through ne'
    obtain ⟨_, f, -⟩ := h.entry e b first
    obtain ⟨_, f', -⟩ := h.entry e' b' first'
    exact h'.apart f f' (fun eq => h.apart e e' same first first' f (eq ▸ f')) second second' m m'

private theorem HasEntries.ctl {T : X → Type} {A B : ∀ x, T x → Type} {D : ∀ x c, Staged (A x c) (B x c)}
    {lay : Layout (K × W) fun x => Σ c, A x c} {lay' : Layout (K × W) fun x => Σ c, B x c}
    (ih : HasEntries V (fun y : Σ x, T x => (D y.1 y.2).mat) (fun a => lay ⟨a.1.1, a.1.2, a.2⟩)
      fun b => lay' ⟨b.1.1, b.1.2, b.2⟩) : HasEntries V (fun x => (Staged.ctl (D x)).mat) lay lay' := by
  classical
  have same {x c c' a b} (ne : (Staged.ctl (D x)).mat ⟨c', b⟩ ⟨c, a⟩ ≠ 0) : c' = c :=
    by_contra fun off => ne (blockDiagonal'_apply_ne _ _ _ off)
  have block x c a b : (Staged.ctl (D x)).mat ⟨c, b⟩ ⟨c, a⟩ = (D x c).mat b a := blockDiagonal'_apply_eq ..
  refine ⟨ih.unitary, ?_, ?_, ?_⟩
  · rintro x ⟨c, a⟩ _ _ e ⟨c', b⟩ ne
    cases same ne
    exact block .. ▸ ih.entry (x := ⟨x, c⟩) e b (block .. ▸ ne)
  · rintro x ⟨c, a⟩ _ _ e v ne
    exact have ⟨b, ne, e'⟩ := ih.onto (x := ⟨x, c⟩) e v ne; ⟨⟨_, b⟩, (block ..).trans_ne ne, e'⟩
  · rintro x ⟨c, a⟩ x' ⟨c', a'⟩ _ _ ⟨d, b⟩ ⟨d', b'⟩ _ e e' eq ne ne' m m'
    cases same ne
    cases same ne'
    cases ih.apart (x := ⟨x, c⟩) (x' := ⟨x', c'⟩) e e' (fun h => by cases eq h; rfl) (block .. ▸ ne)
      (block .. ▸ ne') m m'
    rfl

private theorem Compiles.quiet_unitaries {p} {D : ∀ x, Staged (A x) (B x)}
    (h : Compiles (unitaries K W) p D lay lay') (k) : (p k).Quiet := by
  induction h with
  | step h | holds h | measured h => exact h.choose_spec.1 ▸ trivial
  | only h => exact h.choose_spec.choose_spec.1 ▸ trivial
  | seq _ _ ih ih' => exact ⟨ih, ih'⟩
  | ctl _ ih | named _ ih | guarded _ _ _ ih | settled _ _ _ _ _ ih | occurring _ _ _ _ _ ih => exact ih
  | before h _ ih => exact ⟨h.choose_spec.1 ▸ trivial, ih⟩
  | after _ h ih => exact ⟨ih, h.choose_spec.1 ▸ trivial⟩

open Classical in
/-- A compiled circuit has the entries of its stages. -/
theorem Compiles.extends {p} {D : ∀ x, Staged (A x) (B x)} (h : Compiles (unitaries K W) p D lay lay') :
    HasEntries (fun k => (p k).mat) (fun x => (D x).mat) lay lay' := by
  have idle {X : Type} {A : X → Type} {lay : Layout (K × W) A} : HasEntries (fun _ => 1) (fun _ => 1) lay lay := by
    have same {T : Type} [DecidableEq T] {a b : T} (ne : (1 : Matrix T T ℂ) b a ≠ 0) : b = a :=
      by_contra fun off => ne (one_apply_ne off)
    refine ⟨fun _ => .one, fun e b ne => ?_, fun e v ne => ?_, fun e e' eq ne ne' m m' => ?_⟩
    · cases same ne
      exact ⟨_, e, by simp⟩
    · exact ⟨_, by simp, same ne ▸ e⟩
    · cases same ne
      cases same ne'
      exact eq (Option.some.inj ((e.symm.trans m).trans (m'.symm.trans e')))
  induction h with
  | step h | measured h => exact .of_applies h
  | holds h => obtain ⟨g, rfl, -⟩ := h; simpa only [mat_holds] using idle
  | only h => obtain ⟨g, r, rfl, -⟩ := h; simpa only [mat_only] using idle
  | seq _ _ ih ih' =>
    convert ih.mul ih' using 2
    exacts [mat_seq .., rfl]
  | ctl _ ih => exact ih.ctl
  | named _ ih | guarded _ _ _ ih => exact ih
  | settled _ _ part part' reached ih =>
    have sub {a l} (e : _ = some l) := ((part a).resolve_right (by simp [e])).symm.trans e
    have sub' {b l} (e : _ = some l) := ((part' b).resolve_right (by simp [e])).symm.trans e
    have back {x a l b} (e : _ = some l) (ne) := (part' ⟨x, b⟩).resolve_right fun none => by
      simpa [none] using reached x a b ne (Option.isSome_of_eq_some e)
    exact ⟨ih.unitary, fun e b ne => back e ne ▸ ih.entry (sub e) b ne,
      fun e v ne => (ih.onto (sub e) v ne).imp fun b h => ⟨h.1, (back e h.1).trans h.2⟩,
      fun e e' eq ne ne' m m' => ih.apart (sub e) (sub e') eq ne ne' (sub' m) (sub' m')⟩
  | before h _ ih =>
    convert (HasEntries.of_applies h).mul ih using 2
    · simp only [unitaries, mat_seq]
    · ext c a
      exact ((finsum_eq_single _ a fun _ ne => by simp [one_apply_ne ne]).trans (by simp)).symm
  | after _ h ih =>
    convert ih.mul (.of_applies h) using 2
    · simp only [unitaries, mat_seq]
    · ext c a
      exact ((finsum_eq_single _ c fun _ ne => by simp [one_apply_ne ne.symm]).trans (by simp)).symm
  | @occurring _ _ _ _ _ _ lay _ φ inj _ h _ ih =>
    have occ {x a l} (e : lay ⟨x, a⟩ = some l) : x ∈ Set.range φ := by_contra fun off => by simp [h ⟨x, a⟩ off] at e
    refine ⟨ih.unitary, fun e => ?_, fun e => ?_, fun e e' eq ne ne' m m' => ?_⟩
    · obtain ⟨_, rfl⟩ := occ e
      exact ih.entry e
    · obtain ⟨_, rfl⟩ := occ e
      exact ih.onto e
    · obtain ⟨_, rfl⟩ := occ e
      obtain ⟨_, rfl⟩ := occ e'
      cases ih.apart e e' (fun same => sigma_injective inj (eq same)) ne ne' m m'
      rfl

theorem Purifies.quiet {Y : Type} {V : K → Staged W W} {z o} {R : K → Trial Y} (h : Purifies V z o R) (k) :
    (V k).Quiet := by
  obtain ⟨_, h, -⟩ := h
  generalize (fun k => (R k).circuit) = C, (fun a : Σ _ : K, Unit => some (a.1, z)) = lay at h
  exact h.quiet_unitaries k

/-- A basis state that occurs is followed by one that occurs. -/
private theorem HasEntries.goes_on (h : HasEntries V U lay lay') {x a k w} (e : lay ⟨x, a⟩ = some (k, w)) :
    ∃ b v, U x b a ≠ 0 ∧ lay' ⟨x, b⟩ = some (k, v) := by
  have length : ∑ v, star (V k v w) * V k v w ≠ 0 := (congrFun₂ (h.unitary k) w w).trans_ne (by simp)
  obtain ⟨v, -, entry⟩ := Finset.exists_ne_zero_of_sum_ne_zero length
  exact (h.onto e v (right_ne_zero_of_mul entry)).imp fun _ reached => ⟨v, reached⟩

private theorem Compiles.least_le {p} {D : ∀ x, Staged (A x) (B x)} (h : Compiles (unitaries K W) p D lay lay')
    {n x a k w} (e : lay ⟨x, a⟩ = some (k, w)) : (D x).least n ≤ (p k).least n := by
  induction h generalizing w with
  | step | holds | only | measured => exact zero_le
  | seq first _ ih ih' =>
    obtain ⟨_, _, -, e'⟩ := first.extends.goes_on e
    exact add_le_add (ih e) (ih' e')
  | ctl _ ih => exact (iInf_le _ a.1).trans (ih (x := ⟨x, a.1⟩) e)
  | named _ ih => exact add_le_add_right (ih e) _
  | guarded _ _ _ ih => exact ih e
  | settled _ _ part _ _ ih => exact ih (((part _).resolve_right (by simp [e])).symm.trans e)
  | before first _ ih =>
    obtain ⟨_, _, -, e'⟩ := (HasEntries.of_applies first).goes_on e
    exact (ih e').trans le_add_self
  | after _ _ ih => exact (ih e).trans le_self_add
  | occurring φ _ _ h _ ih =>
    obtain ⟨_, rfl⟩ : x ∈ Set.range φ := by_contra fun off => by simp [h ⟨x, a⟩ off] at e
    exact ih e

namespace Purifies

variable {Y : Type} {V : K → Staged W W} {z : W} {o : K → W → Y} {R : K → Trial Y} (h : Purifies V z o R)
include h

theorem isUnitary (k : K) : Ket.IsUnitary (V k).mat := h.choose_spec.1.extends.unitary k

/-- The unitary circuit contains the copies of a named circuit that all branches contain. -/
theorem least_le (k : K) (n : ℕ) : (R k).circuit.least n ≤ (V k).least n := h.choose_spec.1.least_le (a := ()) rfl

/-- The state `V k |z⟩` is the state of `R k`, its basis states lying at `f t`. -/
theorem exists_place (k : K) : ∃ f : (R k).T → W, Set.BijOn f {t | (R k).amp t ≠ 0} {w | (V k).mat w z ≠ 0} ∧
    ∀ t, (R k).amp t ≠ 0 → (V k).mat (f t) z = (R k).amp t ∧ o k (f t) = (R k).out t := by
  obtain ⟨lay, compiles, out⟩ := h
  have H := compiles.extends
  have : Nonempty W := ⟨z⟩
  choose! f hf using fun t => (H.entry (x := k) (a := ()) rfl t : _ → ∃ v, _)
  refine ⟨f, ⟨fun t ht => (hf t ht).2.trans_ne ht, fun t ht t' ht' same => ?_, fun w hw => ?_⟩,
    fun t ht => ⟨(hf t ht).2, out k t _ (hf t ht).1⟩⟩
  · exact eq_of_heq (Sigma.mk.inj (H.apart rfl rfl (fun _ => rfl) ht ht' (hf t ht).1 (same ▸ (hf t' ht').1))).2
  · exact (H.onto (x := k) (a := ()) rfl w hw).imp fun t ht =>
      ⟨ht.1, (Prod.mk.inj (Option.some.inj ((hf t ht.1).1.symm.trans ht.2))).2⟩

/-- The output has the same distribution. -/
theorem hasLaw (k : K) : (R k).HasLaw ((@Ket.born _ _ ⟨z⟩ ((V k).mat *ᵥ Ket.ket z)).map (o k)) := by
  obtain ⟨f, bij, same⟩ := h.exists_place k
  have : Nonempty W := ⟨z⟩
  have column : (V k).mat *ᵥ Ket.ket z = ((V k).mat · z) := by simp [Ket.ket, funext_iff]
  have one : Quantum.nsq ((V k).mat *ᵥ Ket.ket z) = 1 := by
    rw [Quantum.nsq_mulVec_of_isometry _ (h.isUnitary k), Ket.nsq_ket]
  rw [column] at one ⊢
  refine .of_tsum fun g =>
    ((Trial.HasLaw.born (C := step (.of fun w _ => (V k).mat w z)) one (o k)).tsum_mul g).trans ?_
  change ∑' w, .ofReal (‖(V k).mat w z‖ ^ 2) * g (o k w) = _
  have occurs (t : Function.support fun t => ENNReal.ofReal (‖(R k).amp t‖ ^ 2) * g ((R k).out t)) : (R k).amp t ≠ 0 :=
    fun zero => t.2 (by simp [zero])
  refine tsum_eq_tsum_of_ne_zero_bij (fun t => f t) (fun t t' e => Subtype.ext (bij.injOn (occurs t) (occurs t') e))
    (fun w hw => ?_) fun t => by rw [(same t (occurs t)).1, (same t (occurs t)).2]
  obtain ⟨t, ht, rfl⟩ := bij.surjOn (show (V k).mat w z ≠ 0 from fun zero => hw (by simp [zero]))
  exact ⟨⟨t, by rwa [Function.mem_support, ← (same t ht).1, ← (same t ht).2]⟩, rfl⟩

end Purifies

end QL
