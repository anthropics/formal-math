/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Run.Texts.Hosted
public import QLStatement.Base.Tie.Text.Recall
public import QL.Run.Short.Basic
public import QL.Text.Alg.Value.Det
public import QL.Text.Alg.Hosted.Budget

/-! # A memory that lasts from call to call -/

public section

open scoped ENNReal

namespace QL

open Alg

section
variable (K : Type) (V : K → Type) [Enc K] [∀ k, Enc (V k)]

@[instance_reducible] instance : InterfaceCode (getSig K V) := ⟨enc, fun k => inferInstanceAs (Enc (Option (V k)))⟩
@[instance_reducible] instance : InterfaceCode (putSig K V) := ⟨enc, fun _ => inferInstanceAs (Enc Unit)⟩

end

variable {K : Type} {V : K → Type} {S : Interface} {α : Type}

/-- A value that is recalled has the property `P`. -/
@[expose] def memAns (P : ∀ k, V k → Prop) : AllowedAnswers (memSig K V) :=
  AllowedAnswers.add (S := getSig K V) (fun k o => ∀ v, o = some v → P k v) ⊤

/-- The calls to `S` satisfy `ok`, and the values that are stored have the property `P`. -/
@[expose] def memOk (ok : S.Query → Prop) (P : ∀ k, V k → Prop) : (S ⊞ memSig K V).Query → Prop :=
  Sum.elim ok (Sum.elim ⊤ fun e : Σ k, V k => P e.1 e.2)

section
variable {ans : AllowedAnswers S} {P : ∀ k, V k → Prop} {k : K} {t : Alg S (V k)}

/-- The value is recalled, or it is computed by `t` and stored. -/
theorem abides_memoized {Q : (S ⊞ memSig K V).Query → Prop} (get : Q (.inr (.inl k)))
    (h : t.Abides ans (fun q => Q (.inl q)) (P k)) (put : ∀ v, P k v → Q (.inr (.inr ⟨k, v⟩))) :
    (memoized k t).Abides (ans.add (memAns P)) Q (P k) := by
  refine .ask get ?_
  rintro (_ | w) recalled
  exacts [h.inl.bind fun v hv => .ask (put v hv) fun _ _ => .pure hv, .pure (recalled w rfl)]

theorem good_mem {L : Laws S} (hL : ∀ q, ∀ μ ∈ L q, ∀ a, μ a ≠ 0 → ans q a) (p) :
    ((L.add (.on (memAns P))).fn p).Good (ans.add (memAns P)) :=
  Laws.good_of (S := S ⊞ memSig K V) (by rintro (q | q); exacts [hL q, fun _ h => h]) p

/-- PAPER. Proof of P01 Corollary 9.9: «every call makes one or two accesses» to the stored outputs. No output is
obtained without an access; and if an access costs one step and an execution of `t`, that is of `𝒜₀`, costs at most `T`,
the stored output is obtained at a cost of at most `2 + T`; `f` is the cost of what follows. -/
theorem accesses_once {L : Laws S} {M : Laws (memSig K V)} {good : V k → Prop} {p : (S ⊞ memSig K V).Query → ℝ≥0∞}
    {τ T x : ℝ≥0∞} {f : V k → ℝ≥0∞} (access : ∀ q, p (.inr q) = 1)
    (computed : t.Sure (fun q a => ∃ μ ∈ L q, μ a ≠ 0) good)
    (recalled : ∀ μ ∈ M (.inl k), ∀ v, μ (some v) ≠ 0 → good v)
    (cost : t.mean (fun q g => p (.inl q) + ⨆ μ ∈ L q, ∑' a, μ a * g a) τ 0 ≤ T) (rest : ∀ v, good v → f v ≤ x) :
    (∀ v, ¬(memoized k t).Out (fun q _ => Sum.isLeft q) v) ∧
      (memoized k t).mean (fun q g => p q + ⨆ μ ∈ L.add M q, ∑' a, μ a * g a) τ f ≤ 2 + T + x := by
  simp only [mean_eq_wp] at *
  refine ⟨fun _ ⟨_, first, _⟩ => Bool.false_ne_true first, ?_⟩
  refine le_trans (b := 1 + (1 + x + T)) ((Laws.fn_le_const (L := L.add M) (p := p) (q := .inr (.inl k)) ?_).trans_eq
    (by rw [access])) (le_of_eq (by ring))
  rintro (_ | w) ⟨μ, hμ, o⟩
  · refine (wp_le_add (t := t.inl) (g := 0) ((L.add M).good p) fun v o => ?_).trans
      (add_le_add_right ((wp_inl _).trans_le cost) _)
    exact (Laws.fn_le_const (L := L.add M) (p := p) (q := .inr (.inr ⟨k, v⟩))
      fun _ _ => rest v (computed v (out_inl.1 o))).trans_eq (by rw [access, Pi.zero_apply, add_zero])
  · exact (rest w (recalled μ hμ w o)).trans (le_add_right le_add_self)

end

section Stop
variable {L : Laws S} {T : ℕ} {τ x z : ℝ≥0∞}

/-- The step of a call pays for `x` and two rounds. -/
private theorem wp_memHost_paid (pay : x + (τ + τ) ≤ 1) (q : (S ⊞ memSig K V).Query) (s) {u f c}
    (le : ∀ r, u (some r) ≤ c + f (some r)) :
    x + (τ + (memHost q s).wp (L.fn 0) τ u) ≤ c + (memHost q s).wp (L.fn 1) 1 f := by
  have paid {y y' : ℝ≥0∞} (h : y ≤ c + y') : x + (τ + (τ + y)) ≤ c + (1 + y') :=
    calc _ = x + (τ + τ) + y := by ring
      _ ≤ 1 + (c + y') := add_le_add pay h
      _ = _ := add_left_comm ..
  obtain q | k | e := q
  · change _ ≤ c + L.fn 1 q fun a => f (some (a, s))
    have answer := (L.good 0).le q _ _ c fun a _ => le (a, s)
    rw [Laws.fn_eq L]
    exact (add_le_add_right (add_le_add_right le_add_self τ) x).trans (paid answer)
  all_goals
    simp only [memHost, wp_bind, wp_tick]
    exact paid (le _)

/-- Each call that is made uses up one of those that are left; `z` is the value of the stop. -/
private theorem wp_stopped (pay : x + (τ + τ) ≤ 1) (hz : z ≤ T * x + x)
    (v : Alg (S ⊞ memSig K V) α) {n} (hn : n ≤ T) (s) {g f} (stop : ∀ s, g (some (none, s)) ≤ z)
    (hg : ∀ a s, ∀ m ≤ T, g (some (some (a, m), s)) ≤ (T - m : ℕ) * x + f (some (a, s))) :
    ((v.hosted callsLeft n).hosted memHost s).wp (L.fn 0) τ g ≤
      (T - n : ℕ) * x + (v.hosted memHost s).wp (L.fn 1) 1 f := by
  have finite : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans pay)
  induction v generalizing n s with
  | pure a => exact hg a s n hn
  | note => exact hg () s n hn
  | ask q =>
    refine (wp_loop_le (fun p : Unit × _ => τ + ((ite (n = 0) (.pure none) _ : Alg _ _).hosted memHost p.2).wp _ τ g)
      (fun _ => le_rfl) ((), s)).trans ?_
    obtain rfl | pos := n.eq_zero_or_pos
    · have call := wp_memHost_paid (L := L) pay q s (u := 0) (f := f) (c := 0) fun _ => zero_le
      rw [zero_add] at call
      refine (add_le_add_right ((stop s).trans hz) τ).trans (le_trans ?_ (add_le_add_right call _))
      rw [add_left_comm τ, add_comm τ x, Nat.sub_zero]
      gcongr
      exact le_self_add
    · rw [ite_eq_right pos.ne']
      have call := wp_memHost_paid (L := L) pay q s (f := f) (c := (T - n : ℕ) * x + x)
        (u := fun o => g (o.map fun r => (some (r.1, n - 1), r.2))) fun r => (hg _ _ _ (by omega)).trans_eq (by
          rw [show T - (n - 1) = T - n + 1 by omega, Nat.cast_succ, add_one_mul])
      rw [add_right_comm, add_comm _ x, ENNReal.add_le_add_iff_left finite] at call
      refine le_trans (add_le_add_right (wp_mono (t := memHost q s) (L.good 0) ?_) τ) call
      rintro (_ | r) - <;> rfl
  | bind t k ih ih' => exact ih hn s stop fun a s m hm => ih' a hm s stop hg
  | loop b y ih =>
    let rest y s := ((loop b y).hosted memHost s).wp (L.fn 1) 1 f
    refine (wp_loop_le (fun p : (_ × ℕ) × _ => ⨅ _ : p.1.2 ≤ T, (T - p.1.2 : ℕ) * x + rest p.1.1 p.2)
      (fun p => le_iInf fun hp => ?_) ((y, n), s)).trans (iInf_le _ hn)
    refine le_trans ?_ (add_le_add_right (le_wp_loop (L.good 1) _ f (p.1.1, p.2)) _)
    rw [add_left_comm]
    refine add_le_add (le_add_self.trans (le_add_self.trans pay)) (ih p.1.1 hp p.2 stop ?_)
    rintro (y | a) s m hm
    exacts [iInf_le _ hm, hg a s m hm]

variable {v : Alg (S ⊞ memSig K V) α} {E : ℕ}

/-- The calls pay for the value of «failure» and for the rounds. -/
private theorem wp_remembering (few : (v.hosted memHost []).wp (L.fn 1) 1 0 ≤ E) (pay : x + (τ + τ) ≤ 1) {g}
    (stop : g none ≤ T * x + x) (zero : ∀ a, g (some a) = 0) : (remembering v T).wp (L.fn 0) τ g ≤ E := by
  refine le_trans (wp_stopped (f := 0) pay le_rfl v le_rfl [] (fun _ => stop) ?_) (by simpa using few)
  exact fun a _ _ _ => (zero a).trans_le zero_le

theorem Alg.prob_none {t : Alg S (Option α)} : t.prob L (· = none) = t.wp (L.fn 0) 0 (·.elim 1 fun _ => 0) :=
  congrArg (wp _ _ _) (funext fun o => by cases o <;> simp)

/-- PAPER. Proof of P01 Corollary 9.9, «More generally». The calls of `v`, accesses to the table included, are the steps
that are counted. If their expected number, even with the rounds of loops, is at most `E` and the execution is stopped
after `T ≥ 2 E` of them, the output is «failure» with probability at most `1/2`. -/
theorem remembering_le_half
    (few : (v.hosted memHost []).mean (fun q g => 1 + ⨆ μ ∈ L q, ∑' a, μ a * g a) 1 0 ≤ (E : ℝ≥0∞))
    (twice : 2 * E ≤ T) :
    (remembering v T).mean (fun q g => 0 + ⨆ μ ∈ L q, ∑' a, μ a * g a) 0 (·.elim 1 fun _ => 0) ≤ (1 / 2 : ℝ≥0∞) := by
  simp only [mean_eq_wp] at *
  exact prob_none.ge.trans (prob_le_half (count := (·.elim (T + 1) fun _ => 0))
    (wp_remembering few (x := 1) (τ := 0) (by simp) (by simp) (by simp)) twice (by rintro _ - rfl; rfl))

theorem prob_remembering_of_hosted (few : (v.hosted memHost []).wp (L.fn 1) 1 0 ≤ E) (twice : 2 * E ≤ T) :
    (remembering v T).prob L (· = none) ≤ 1 / 2 :=
  prob_none.trans_le (mean_eq_wp .. ▸ remembering_le_half (mean_eq_wp .. ▸ few) twice)

/-- The stopped execution terminates. -/
theorem rounds_remembering (few : (v.hosted memHost []).wp (L.fn 1) 1 0 ≤ E) :
    (remembering v T).wp (L.fn 0) 1 0 ≠ ⊤ := by
  have half := wp_remembering few (T := T) (x := 0) (τ := 2⁻¹) (g := 0) (by simp [ENNReal.inv_two_add_inv_two])
    zero_le fun _ => rfl
  have doubled := (wp_smul_le (c := 2)).trans (mul_le_mul_right half _)
  rw [smul_zero, smul_zero, ENNReal.mul_inv_cancel (by simp) (by simp)] at doubled
  exact ne_top_of_le_ne_top (by finiteness) doubled

end Stop

/-- The entries of the table are values with the property `P`. -/
@[expose] def Tabled (P : ∀ k, V k → Prop) (s : List (Σ k, V k)) : Prop := ∀ e ∈ s, P e.1 e.2

section
variable {ans : AllowedAnswers S} {P : ∀ k, V k → Prop} {t : Alg (S ⊞ memSig K V) α} {ok : S.Query → Prop}

theorem serves_memHost (h : t.Asks (ans.add (memAns P)) (memOk ok P)) :
    Alg.Serves (ans.add (memAns P)) t ans memHost (Tabled P) := by
  classical
  rintro (q | k | e) s o hs
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨⟩; exact ⟨ha, hs⟩
  · rintro _ ⟨_, -, rfl⟩ _ ⟨⟩; exact ⟨fun _ e => hs _ (List.of_mem_dlookup e), hs⟩
  · rintro _ ⟨_, -, rfl⟩ _ ⟨⟩
    exact ⟨trivial, List.forall_mem_cons.2 ⟨h _ o, hs⟩⟩

variable {B : ℕ} (h : t.Asks (ans.add (memAns P)) (memOk ok P))
include h

/-- The table answers with values that have the property `P`, in one step. -/
theorem wp_memHost_le {E' : Fn S} {E : Fn (S ⊞ memSig K V)} {τ g f} (good : E'.Good ans)
    (hE : E.Good ⊤) (calls : ∀ q u, E' q u ≤ E (.inl q) u)
    (memory : ∀ q u, (Laws.on (memAns P)).fn (fun _ => τ) q u ≤ E (.inr q) u)
    (hg : ∀ a s, g (some (a, s)) ≤ f a) : (t.hosted memHost []).wp E' τ g ≤ t.wp E τ f := by
  classical
  refine wp_hosted_le (serves_memHost h) (List.forall_mem_nil _) good hE (fun a s _ _ => hg a s) ?_
  rintro (q | k | e) s u - hs
  · exact calls q u
  · exact wp_tick_le.trans ((Laws.le_fn_on (S := memSig K V) (ans := memAns P) (q := .inl k)
      fun _ e => hs _ (List.of_mem_dlookup e)).trans (memory _ u))
  · exact wp_tick_le.trans ((Laws.le_fn_on (S := memSig K V) (ans := memAns P) (q := .inr e) (a := ())
      trivial).trans (memory _ u))

theorem sure_remembering :
    (remembering t B).Sure ans fun o => ∀ a, o = some a → t.Out (ans.add (memAns P)) a := by
  rintro _ ⟨_ | r, o, rfl⟩ a e
  · cases e
  · exact sure_budget _ (sure_hosted (serves_memHost (asks_budget h)) (List.forall_mem_nil _) _ o r rfl).1 a e

theorem asks_remembering : (remembering t B).Asks ans ok := by
  refine (asks_hosted (serves_memHost (asks_budget h)) (List.forall_mem_nil _) ?_).bind fun _ _ => .pure
  rintro (q | k | e) s o -
  exacts [.bind (.ask (asks_budget h _ o)) fun _ _ => .pure,
    .bind (fun _ o => (not_asked_tick o).elim) fun _ _ => .pure,
    .bind (fun _ o => (not_asked_tick o).elim) fun _ _ => .pure]

/-- If the run is stopped after twice the expected number of events, «failure» has probability at most `1/2`. -/
theorem prob_remembering {L : Laws S} (hL : ∀ q, ∀ μ ∈ L q, ∀ a, μ a ≠ 0 → ans q a) {E : ℕ}
    (hE : t.events (L.add (.on (memAns P))) ≤ E) (hB : 2 * E ≤ B) : (remembering t B).prob L (· = none) ≤ 1 / 2 :=
  prob_remembering_of_hosted ((wp_memHost_le h (Laws.good_of hL 1) (Laws.good_top ..) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) fun _ _ => le_rfl).trans hE) hB

end

variable [InterfaceCode S] [Enc K] [∀ k, Enc (V k)] {Γ : Ctx} {ans : AllowedAnswers S} {P : Γ.ι → ∀ k, V k → Prop}

theorem Feas.memoized {k : Γ.ι → K} {t : ∀ i, Alg S (V (k i))} (hk : Poly Γ k) (ht : Feas Γ (fun _ => ans) t)
    (hP : Small Γ (fun i => V (k i)) fun i => P i (k i)) :
    Feas Γ (fun i => ans.add (memAns (P i))) fun i => memoized (k i) (t i) := by
  refine .bind (.ask ((PolyT.const _).cons ((PolyT.const _).cons hk)) hP.option) (.optionCases .var ?_ (.pure .var))
  refine .bind (inl (ans := fun i => ans.add (memAns (P i))) ht).weaken⁺ (.bind (.ask ?_ ?_) (.pure Poly.var.weaken))
  · exact (PolyT.const _).cons ((PolyT.const _).cons (PolyT.cons hk.weaken⁺ Poly.var))
  · exact .unit

/-- The host is feasible for calls to the memory of at most `m` bits. -/
private theorem feas_memHost [Enc.Injective K] {m : Γ.ι → ℕ} (hm : PBd Γ m)
    (hA : Small (.of S.Query) S.Answer ans) :
    Feas ((Γ.ext (fun _ => List (Σ k, V k)) fun i => Tabled (P i)).query (fun _ => S ⊞ memSig K V)
      fun p q => q.isRight → (InterfaceCode.q q).size ≤ m p.1) (fun _ => ans) fun p => memHost p.2.1 p.1.2.1 := by
  let Δ := Γ.ext (fun _ => List (Σ k, V k)) fun i => Tabled (P i)
  let R (p : Δ.ι) (q : (S ⊞ memSig K V).Query) := q.isRight → (InterfaceCode.q q).size ≤ m p.1
  refine .query_cases (Γ := Δ) (S := fun _ => S) (S' := fun _ => memSig K V) (T := fun _ => S) (ans := fun _ => ans)
    (P := R) (h := fun (p : Δ.ι) q => memHost q p.2.1) ?_
    (.query_cases (Γ := Δ) (T := fun _ => S) (ans := fun _ => ans) (S := fun _ => getSig K V)
      (S' := fun _ => putSig K V)
      (P := fun p q => R p (.inr q)) (h := fun (p : Δ.ι) q => memHost (S := S) (.inr q) p.2.1) ?_ ?_)
  · exact .bind (.ask Poly.var (hA.via (Δ := Δ.query (fun _ => S) _) (fun p => p.2.1) .var))
      (.pure (.some (.mk .var Poly.var.weaken.weaken)))
  · have key : Poly (Δ.ext (fun _ => K) fun p k => R p (.inr (.inl k))) fun p => p.2.1 := Poly.var.resize
      (hm.weaken.weaken.of_le fun p => ((Nat.le_add_left ..).trans (Nat.le_add_left ..)).trans (p.2.2 rfl))
    classical
    exact Feas.tick.bind (.pure (.some (.mk (key.weaken.list_dlookup Poly.var.weaken.weaken) Poly.var.weaken.weaken)))
  · have entry : Poly (Δ.ext (fun _ => Σ k, V k) fun p e => R p (.inr (.inr e))) fun p => p.2.1 := Poly.var.resize
      (hm.weaken.weaken.of_le fun p => ((Nat.le_add_left ..).trans (Nat.le_add_left ..)).trans (p.2.2 rfl))
    exact Feas.tick.bind (.pure (.some (.mk .unit
      (.cons entry.weaken Poly.var.weaken.weaken))))

/-- The lookups in the table and the entries take polynomial time. -/
theorem Brisk.hosted_memHost {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc.Injective (α i)] [InterfaceCode.Inj S]
    [Enc.Injective K] [∀ k, Enc.Injective (V k)] {t : ∀ i, Alg (S ⊞ memSig K V) (α i)} {ok : S.Query → Prop}
    {m : Γ.ι → ℕ} (ht : Brisk Γ (fun i => ans.add (memAns (P i))) t)
    (h : ∀ i, (t i).Asks (ans.add (memAns (P i))) (memOk ok (P i))) (hm : PBd Γ m)
    (le : ∀ i, (t i).Asks (ans.add (memAns (P i))) fun q => q.isRight → (InterfaceCode.q q).size ≤ m i)
    (hA : Small (.of S.Query) S.Answer ans) :
    Brisk Γ (fun _ => ans) fun i => (t i).hosted memHost [] := by
  have host := (feas_memHost (V := V) (P := P) hm hA).le
    (Δ := (Γ.query (fun _ => S ⊞ memSig K V) fun i => (t i).Asked (ans.add (memAns (P i)))).ext
      (fun _ => List (Σ k, V k)) fun p => Tabled (P p.1))
    ((Ctx.Le.refl.ext.ext.cut .var fun p => p.2.2).cut Poly.var.weaken fun p => le _ _ p.1.2.2)
  refine ht.hosted (fun i => serves_memHost (h i)) (fun _ => List.forall_mem_nil _) .nil hm ?_ host
    (by rintro _ (_ | _ | _) _ <;> trivial) (.const 1) ?_
  · rintro i (q | k | e) s o -
    · rintro _ ⟨a, -, rfl⟩ _ ⟨⟩; exact Nat.le_add_right ..
    · rintro _ ⟨_, -, rfl⟩ _ ⟨⟩; exact Nat.le_add_right ..
    · rintro _ ⟨_, -, rfl⟩ _ ⟨⟩
      have short : 1 + 1 + (1 + 1 + ((enc e.1).size + (enc e.2).size)) ≤ m i := le i _ o rfl
      change (enc e.1).size + (enc e.2).size + leafCount s ≤ leafCount s + _
      omega
  · rintro i (q | k | e) s - -
    exacts [(events_ask ..).trans_eq Nat.cast_one.symm, wp_tick_le.trans_eq (by simp), wp_tick_le.trans_eq (by simp)]

theorem Feas.remembering {α : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc.Injective (α i)] [InterfaceCode.Inj S]
    [Enc.Injective K] [∀ k, Enc.Injective (V k)] {t : ∀ i, Alg (S ⊞ memSig K V) (α i)} {ok : S.Query → Prop}
    {B R m : Γ.ι → ℕ} (ht : Feas Γ (fun i => ans.add (memAns (P i))) t) (hB : PolyU Γ B)
    (hR : PBd Γ R) (spaced : ∀ i, Spaced (ans.add (memAns (P i))) ⊤ (R i) (t i))
    (h : ∀ i, (t i).Asks (ans.add (memAns (P i))) (memOk ok (P i))) (hm : PBd Γ m)
    (le : ∀ i, (t i).Asks (ans.add (memAns (P i))) fun q => q.isRight → (InterfaceCode.q q).size ≤ m i)
    (values : ∀ i k, (t i).Asked (ans.add (memAns (P i))) (.inr (.inl k)) → ∀ v, P i k v → leafCount v ≤ m i)
    (hA : Small (.of S.Query) S.Answer ans) :
    Brisk Γ (fun _ => ans) fun i => QL.remembering (t i) (2 * B i) := by
  have forward : Feas (Γ.query (fun _ => S ⊞ memSig K V) fun i => (t i).Asked (ans.add (memAns (P i))))
      (fun p => ans.add (memAns (P p.1))) fun p => .ask p.2.1 := by
    refine .query_add (Γ := Γ) (S := fun _ => S) (S' := fun _ => memSig K V)
      (ans := fun i => ans.add (memAns (P i))) (h := fun _ q => .ask q) ?_
      (.query_add (Γ := Γ) (S := fun _ => getSig K V) (S' := fun _ => putSig K V)
        (ans := fun i => ans.add (memAns (P i)))
        (h := fun _ q => .ask (S := S ⊞ memSig K V) (.inr q)) ?_ ?_)
    · exact .ask ((PolyT.const _).cons Poly.var) (hA.via (Δ := Γ.query (fun _ => S) _) (fun p => p.2.1) .var)
    · exact .ask ((PolyT.const _).cons ((PolyT.const _).cons Poly.var))
        (Small.option ⟨_, hm.weaken, fun p => values _ _ p.2.2⟩)
    · exact .ask ((PolyT.const _).cons ((PolyT.const _).cons Poly.var)) .unit
  have twice := (Poly.un_const 2).un_mul hB
  have more := twice.bd.add (.const 1)
  replace ht := ht.budget twice.toPoly forward (more.add (hR.mul (more.add (.const 1)))) fun i =>
    events_budget_le_add.trans ((add_le_add_right ((spaced i).rounds_budget _) _).trans
      (mod_cast Nat.add_le_add (Nat.le_succ _) (Nat.mul_le_mul_left _ (Nat.le_succ _))))
  exact (ht.hosted_memHost (fun i => asks_budget (h i)) hm (fun i => asks_budget (le i)) hA).bind
    (.pure (.option_bind .var (.fst .var)))

end QL
