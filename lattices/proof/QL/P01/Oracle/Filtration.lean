/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Text.Two.Dense
public import QL.P01.Oracle.GivenSolver
public import QL.Quantum.Stream.Term.Timed
import QL.Run.Short.Lists

/-! # The algorithm of Corollary 9.9 as an oracle: the canonical filtration, or "failure"

First the rules for oracles that quantum algorithms answer, then this oracle. -/

public section

namespace QL

open Alg
open scoped ENNReal

/-! ## Oracles that are answered by quantum algorithms which terminate in every execution -/

/-- On the queries in `ok` the quantum algorithms `h` return answers in `ans` with a law in `L`, in a number of steps
that is polynomial in the size of the query and in `cost`. -/
structure Serves {S : Interface} [InterfaceCode S] (ans : AllowedAnswers S) (L : Laws S) (ok : S.Query → Prop)
    (cost : S.Query → ℕ) (h : ∀ q, Alg runSig (S.Answer q)) : Prop where
  supp : ∀ q a, L.ans q a → ans q a
  sure : ∀ q, ok q → (h q).Sure runLaws.ans (ans q)
  event : ∀ q, (h q).Event
  law : ∀ q, ok q → ∀ f, (h q).wp (runLaws.fn 0) 0 f ≤ L.fn 0 q f
  prompt : ∀ (Γ : Ctx) (x : Γ.ι → S.Query), (∀ i, ok (x i)) → PolyT Γ (fun i => InterfaceCode.q (x i)) →
    PBd Γ (fun i => cost (x i)) → Long.Prompt Γ fun i => h (x i)

namespace Serves

variable {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] {ans : AllowedAnswers S} {L : Laws S}
  {ok : S.Query → Prop} {cost : S.Query → ℕ} {h : ∀ q, Alg runSig (S.Answer q)} (H : Serves ans L ok cost h)
include H

theorem add {ans' : AllowedAnswers S'} {L' : Laws S'} {ok' : S'.Query → Prop} {cost' : S'.Query → ℕ}
    {h' : ∀ q, Alg runSig (S'.Answer q)} (H' : Serves ans' L' ok' cost' h') :
    Serves (S := S ⊞ S') (ans.add ans') (L.add L') (Sum.elim ok ok') (Sum.elim cost cost') (either h h') := by
  refine ⟨Sum.rec H.supp H'.supp, Sum.rec H.sure H'.sure, Sum.rec H.event H'.event, Sum.rec H.law H'.law,
    fun Γ x hx px hB => ?_⟩
  have hl := H.prompt (Γ.query (fun _ => S) fun i q => .inl q = x i) (fun p => p.2.1)
    (fun p => (p.2.2 ▸ hx p.1 : Sum.elim ok ok' (.inl p.2.1))) (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q⟩) _)
    ((@PBd.weaken _ _ (fun _ => ⟨InterfaceCode.q⟩) _ _ hB).of_le fun p => by rw [← p.2.2]; rfl)
  have hr := H'.prompt (Γ.query (fun _ => S') fun i q => .inr q = x i) (fun p => p.2.1)
    (fun p => (p.2.2 ▸ hx p.1 : Sum.elim ok ok' (.inr p.2.1))) (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q⟩) _)
    ((@PBd.weaken _ _ (fun _ => ⟨InterfaceCode.q⟩) _ _ hB).of_le fun p => by rw [← p.2.2]; rfl)
  have short {T : Interface} [InterfaceCode T] {f : T.Query → (S ⊞ S').Query}
      (le : ∀ q, (InterfaceCode.q q).size ≤ (InterfaceCode.q (f q)).size) :
      Γ.Bdd fun i m => ∀ q, f q = x i → (InterfaceCode.q q).size ≤ m :=
    ⟨_, px.2, fun _ _ e => (le _).trans (e ▸ le_rfl)⟩
  have both := ServedIn.add (asked := fun i q => q = x i)
    (hl.servedIn (M := 1) (W := 1) (short fun _ => Nat.le_add_left ..))
    (hr.servedIn (M := 1) (W := 1) (short fun _ => Nat.le_add_left ..))
  exact (both.call px fun _ => rfl).mono (fun i => by cases x i <;> rfl) fun i => by cases x i <;> rfl

theorem sure_subst {α : Type} {t : Alg S α} (asks : t.Asks ans ok) {P : α → Prop} (ht : t.Sure ans P) :
    (t.subst h).Sure runLaws.ans P :=
  ht.subst_asked fun q o => H.sure q (asks q o)

theorem prob_subst {α : Type} {t : Alg S α} (asks : t.Asks ans ok) (P : α → Prop) :
    (t.subst h).prob runLaws P ≤ t.prob L P :=
  prob_subst_le fun q o => H.law q (asks q (o.mono H.supp))

/-- The number of steps, for algorithms that make at most `q₀` calls and rounds in every execution. -/
theorem prompt_subst {Γ : Ctx} {β : Γ.ι → Type} [∀ i, Enc (β i)] {t : ∀ i, Alg S (β i)} {B q₀ : Γ.ι → ℕ}
    (ht : Feas Γ (fun _ => ans) t) (asks : ∀ i, (t i).Asks ans fun q => ok q ∧ cost q ≤ B i) (hB : PBd Γ B)
    (hq : PBd Γ q₀) (count : ∀ i (T : ℕ), (t i).wp ((Laws.on ans).fn fun _ => T) 1 0 ≤ q₀ i * (T + 1 : ℕ)) :
    Long.Prompt Γ fun i => (t i).subst h := by
  have hf := H.prompt (Γ.query (fun _ => S) fun i x => (t i).Asked ans x) (fun p => p.2.1)
    (fun p => (asks _ _ p.2.2).1) (@Poly.var _ _ (fun _ => ⟨InterfaceCode.q⟩) _)
    ((@PBd.weaken _ _ (fun _ => ⟨InterfaceCode.q⟩) _ _ hB).of_le fun p => (asks _ _ p.2.2).2)
  have sure (i x) (o : (t i).Asked ans x) := H.sure x (asks i x o).1
  obtain ⟨E, hE, le⟩ := hf.events
  obtain ⟨T, hT, le'⟩ := PBd.of_ext hE ht.asks
  let _ : Enc S.Query := ⟨InterfaceCode.q⟩
  refine .of_parts (.brisk (ht.subst hf.feas sure fun _ => H.event) ⟨_, hq.mul (hT.add (.const 1)), fun i => ?_⟩) hf
    ht.asks fun i _ => .subst_asked (sure i)
  rw [events, wp_subst]
  refine le_trans (wp_mono_fn (Laws.good_of (L := .on ans) (fun _ _ h => h) _) le_rfl fun x o f => ?_)
    ((count i (T i)).trans_eq (Nat.cast_mul ..).symm)
  exact wp_le_on (T := fun _ => T i) (Laws.good_of (L := .on runLaws.ans) (fun _ _ h => h) 1) (sure i x o)
    ((le ⟨i, x, o⟩).trans (Nat.cast_le.2 (le' i x o))) f

end Serves

/-! ## The canonical filtration -/

/-- The answer is "failure" or the canonical filtration. -/
@[expose] def tryAns : AllowedAnswers trySig := fun x o => ∀ Y ∈ o, Y = filtrationOf x.q.G

/-- "Failure" has probability at most one half. -/
@[expose] def tryLaws : Laws trySig := fun x => {μ | (∀ o, μ o ≠ 0 → tryAns x o) ∧ μ none ≤ 1 / 2}

/-- Every output of `t` other than "failure" is `good`, and "failure" has probability at most one half. -/
structure NoError {β : Type} (t : Alg runSig (Option β)) (good : β → Prop) : Prop where
  sure : t.Sure runLaws.ans fun o => ∀ y ∈ o, good y
  fail : t.prob runLaws (· = none) ≤ 1 / 2

/-- `stop` computes the canonical filtration with zero error, in a number of steps polynomial in `β` and
`2^((k² lg 2n + k⁴)²)` in every execution, the rank one counting as two. -/
structure Stops (stop : ∀ x : FiltQuery, Alg runSig (trySig.Answer x)) : Prop where
  sure : ∀ x, x.Valid → 1 ≤ x.k → (stop x).Sure runLaws.ans (tryAns x)
  event : ∀ x, (stop x).Event
  fail : ∀ x, x.Valid → 1 ≤ x.k → (stop x).prob runLaws (· = none) ≤ 1 / 2
  prompt : ∀ (Γ : Ctx) (x : Γ.ι → FiltQuery), (∀ i, (x i).Valid ∧ 1 ≤ (x i).k) → Poly Γ x →
    PBd Γ (fun i => budget (x i).n (max (x i).k 2)) → Long.Prompt Γ fun i => stop (x i)

/-- A fair coin chooses between two correct answers, of which the first is not "failure". -/
private theorem mean_le_tryLaws {x : FiltQuery} (f : trySig.Answer x → ℝ≥0∞) (g : Bool → trySig.Answer x)
    (fair : ∀ b, tryAns x (g b)) (found : g true ≠ none) : 1 / 2 * (f (g true) + f (g false)) ≤ tryLaws.fn 0 x f := by
  refine le_trans (le_of_eq ?_) (Laws.le_fn (μ := (PMF.uniformOfFintype Bool).map g) ⟨fun o ho => ?_, ?_⟩)
  · rw [PMF.tsum_map_mul]
    simp [mul_add]
  · obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 ho
    exact fair b
  · simp only [PMF.map_apply, tsum_bool, found.symm, ite_false, add_zero]
    split <;> simp

theorem Stops.serves {stop : ∀ x : FiltQuery, Alg runSig (trySig.Answer x)} (h : Stops stop) :
    Serves tryAns tryLaws (fun x => x.Valid ∧ 1 ≤ x.k) (fun x => budget x.n (max x.k 2)) stop := by
  refine ⟨fun _ _ ⟨_, h, e⟩ => h.1 _ e, fun x hx => h.sure x hx.1 hx.2, h.event, fun x hx f => ?_, h.prompt⟩
  have out (o) (ho : (stop x).Out runLaws.ans o) : o = none ∨ o = some (filtrationOf x.q.G) := by
    have correct := h.sure x hx.1 hx.2 o ho
    cases o
    exacts [.inl rfl, .inr (congrArg _ (correct _ rfl))]
  generalize value : filtrationOf x.q.G = Y at out
  have halves (c : ℝ≥0∞) : 1 / 2 * (c + c) = c := by
    rw [← two_mul, ← mul_assoc, one_div, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
  rcases le_total (f none) (f (some Y)) with less | more
  · have always : f (some Y) ≤ tryLaws.fn 0 x f :=
      (halves _).ge.trans (mean_le_tryLaws f (fun _ => some Y) (by simp [tryAns, value]) nofun)
    refine (wp_le_const fun o ho => ?_).trans always
    obtain rfl | rfl := out o ho
    exacts [less, le_rfl]
  · obtain ⟨d, excess⟩ := exists_add_of_le more
    have tossed := mean_le_tryLaws f (cond · (some Y) none) (by simp [tryAns, value]) nofun
    refine (wp_le_prob (P := (· = none)) (x := d) (y := f (some Y)) ?_ fun o ho ne => ?_).trans (le_trans ?_ tossed)
    · rintro _ - rfl
      rw [excess, add_comm]
    · rw [(out o ho).resolve_left ne]
    rw [Bool.cond_true, Bool.cond_false, excess, ← add_assoc, mul_add, halves, add_comm]
    gcongr
    exact h.fail x hx.1 hx.2

section
variable {N : ℕ} {x : FiltQuery}

theorem out_tryFiltration {Y} (h : (tryFiltration N x).Out tryAns (some Y)) : Y = filtrationOf x.q.G :=
  out_tries h Y rfl

theorem tryFiltration_asks {ans ok} (h : ok x) : (tryFiltration N x).Asks ans ok := .tries (.ask (S := trySig) h)

theorem tryFiltration_prob : (tryFiltration N x).prob tryLaws (· = none) ≤ (1 / 2) ^ N :=
  prob_tries ((Laws.fn_le (L := tryLaws) (p := 0) (q := x) (x := 1 / 2) fun μ h => by
    rw [tsum_eq_single none (by simp +contextual)]
    simpa using h.2).trans_eq (zero_add _))

theorem tryFiltration_wp {L : Laws trySig} {p c} : (tryFiltration N x).wp (L.fn p) c 0 ≤ N * (p x + c) + c :=
  wp_tries ((Laws.fn_le_const (x := 0) fun _ _ => le_rfl).trans_eq (add_zero _))

end

theorem Feas.tryQuery {Γ : Ctx} {pace : Pace} {N : Γ.ι → ℕ} {x : Γ.ι → FiltQuery} (hN : PolyU Γ N) (hx : Poly Γ x)
    (small : Small Γ (fun i => filtSig.Answer (x i)) fun i Y => Y = filtrationOf (x i).q.G) :
    Feas Γ (fun _ => tryAns) fun i => tryFiltration (N i) (x i) :=
  .tries hN (.ask (S := fun _ => trySig) hx ((small.image (f := fun _ => some) (.some .var)).of_leafCount_le
    fun i o h => ⟨_, ⟨_, rfl, rfl⟩, by
      cases o
      exacts [Nat.add_le_add (Nat.le_succ _) (BinaryTree.size_pos _), h _ rfl ▸ le_rfl]⟩))

theorem Feas.tryFiltration {Γ : Ctx} {N n r : Γ.ι → ℕ} {q : ∀ i, Given (r i)} (hN : PolyU Γ N) (hn : Poly Γ n)
    (hq : Poly Γ q) (hp : ∀ i, (q i).G.PosDef) :
    Feas Γ (fun _ => tryAns) fun i => tryFiltration (N i) ⟨n i, r i, q i⟩ :=
  tryQuery hN (hn.filtQuery_mk hq) (.filtrationOf (Given.poly_G hq) hp)

end QL
