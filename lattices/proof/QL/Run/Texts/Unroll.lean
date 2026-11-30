/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Inside.Det
public import QL.Text.Alg.Course.Recursion

/-! # One program carries out a recursive text -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg

/-! ## One program for all levels -/

namespace Tape

/-- The code `e`, applied to itself and the input. -/
abbrev selfApply (e : BinaryTree) : BinaryTree := comp (.pair (quote e) .id) e

/-- The code `b` installs the code that it is given as the handler of its own calls. -/
abbrev Installs (b : BinaryTree) (s : ℕ) : Prop :=
  ∀ v, Eval b v (.cond v.tl.hd (call v.tl.hd v.tl.tl.hd (selfApply v.hd)) ⫶ v.tl.tl) s

theorem exists_installs : ∃ᵈ b, ∃ s, (∀ Γ, PBd Γ fun _ => s) ∧ Installs b s := by build

/-- The code `c` for one level, made its own handler, carries out `k` levels, each in the further memory `H`. -/
theorem SimB.recurse {S R : Interface} [InterfaceCode S] [InterfaceCode R] {B : SigBig (S ⊞ R)}
    {body : ∀ q, Alg (S ⊞ R) (R.Answer q)} {ans cor okS ok rank} {a b c : BinaryTree} {w K Z s : ℕ} {H : ℕ∞}
    (h : Descends body ans cor okS ok rank) (installs : Installs b s)
    (level : ∀ q (τ : St) g, ok q → (τ.put 0 (B.q (.inr q))).Le g → @SimB _ _ _ B _ _ (ans.add cor) c
      (a ⫶ InterfaceCode.q q) (τ.put 0 (B.q (.inr q))) w (g + H) (fun x => τ.put 0 (B.a (.inr q) x)) (body q) K Z)
    (k : ℕ) (q) (τ : St) (g : ℕ∞) (hq : ok q) (deep : rank q < k) (low : (τ.put 0 (B.q (.inr q))).Le g) :
    @SimB _ _ _ B.left _ _ ans (selfApply (comp b c)) (a ⫶ InterfaceCode.q q) (τ.put 0 (B.q (.inr q))) w (g + k * H)
      (fun x => τ.put 0 (B.a (.inr q) x)) (Alg.recurse R body k q) (k * (K + (s + 16))) (k * (Z + (2 * s + 31))) := by
  induction k generalizing q τ g with
  | zero => omega
  | succ k ih =>
    have lower q' asked : ok q' ∧ rank q' < k := ((h q hq).asks (.inr q') asked).imp_right fun lt => by omega
    have height : g + H + k * H = g + (k + 1 : ℕ) * H := by push_cast; ring
    refine ((level q τ g hq low).answer (s := s + 15) (D := fun κ => call κ a (selfApply (comp b c)))
      (y := fun q' => a ⫶ InterfaceCode.q q') (fun κ l => ?_) (fun q' κ l => (steps_call ..).mono (by omega))
      (height ▸ le_self_add) (fun q' asked => (h.recurse (lower q' asked).1 (lower q' asked).2).sure)
      fun q' asked τ' low' => height ▸ ih q' τ' (g + H) (lower q' asked).1 (lower q' asked).2 low').mono
        (by rw [Nat.succ_mul k]; omega) (by rw [Nat.succ_mul k]; omega) (by rw [Nat.succ_mul k]; omega)
    exact (((Eval.quote.pair .id).andThen _ l).trans ((installs (comp b c ⫶ κ ⫶ _)).andThen c l)).mono (by omega)

end Tape

open Tape in
/-- The same without stacks. -/
private theorem SimZ.recurse {S R : Interface} [InterfaceCode S] [InterfaceCode R]
    {body : ∀ q, Alg (S ⊞ R) (R.Answer q)} {ans cor okS ok rank} {a b c : BinaryTree} {K Z s k : ℕ} {q}
    (h : Descends body ans cor okS ok rank) (installs : Installs b s)
    (level : ∀ q, ok q → SimZ (ans.add cor) c (a ⫶ InterfaceCode.q q) (body q) K Z) (hq : ok q) (deep : rank q < k) :
    SimZ ans (selfApply (comp b c)) (a ⫶ InterfaceCode.q q) (Alg.recurse R body k q) (k * (K + (s + 16)))
      (k * (Z + (2 * s + 31))) := by
  have run := SimB.recurse (B := .none _) (w := 0) (H := 0) (a := a) (c := c) (K := K) (Z := Z) h installs
    (fun q τ g hq low => by
      simp only [SigBig.q, SigBig.a, St.put_nil] at low ⊢
      exact (level q hq).feas (σ := τ) (fun _ _ => ⟨rfl, fun _ => rfl⟩) (low.mono le_self_add))
    k q .nil ⊤ hq deep fun _ => le_top
  simp only [SigBig.q, SigBig.a, St.put_nil, top_add] at run
  exact run

variable {Γ : Ctx} {S R : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (R i)]
  {ans : ∀ i, AllowedAnswers (S i)} {cor : ∀ i, AllowedAnswers (R i)} {body : ∀ i q, Alg (S i ⊞ R i) ((R i).Answer q)}
  {ok : ∀ i, (R i).Query → Prop} {pace : Pace}

/-- Recursion to a polynomial depth `D`. The queries in `ok` are small; if the number of events is to be bounded, the
calls of the body to itself weigh less than its query, and the weight of the first query is polynomial. -/
theorem Feas.recurse {okS : ∀ i, (S i).Query → Prop} {rank : ∀ i, (R i).Query → ℕ} (w : ∀ i,
    (R i).Query → ℕ) {D m : Γ.ι → ℕ} (h : ∀ i, Descends (body i) (ans i) (cor i) (okS i) (ok i) (rank i))
    (hb : Feas (Γ.query R ok) (fun p => (ans p.1).add (cor p.1)) fun p => body p.1 p.2.1) (hm : PBd Γ m)
    (small : ∀ i q, ok i q → (InterfaceCode.q q).size ≤ m i)
    (light : pace.timed → ∀ i q, ok i q → (body i q).total ((ans i).add (cor i)) (Sum.elim 0 (w i)) + 1 ≤ w i q)
    {x : ∀ i, (R i).Query} (hx : PolyT Γ fun i => InterfaceCode.q (x i)) (ox : ∀ i, ok i (x i)) (hD : PBd Γ D)
    (deep : ∀ i, rank i (x i) < D i) (hw : PBd Γ fun i => w i (x i)) :
    Feas Γ ans fun i => Alg.recurse (R i) (body i) (D i) (x i) := by
  have bound {n} (hn : PBd (Γ.query R ok) n) := hn.of_ext ⟨_, hm, small⟩
  obtain ⟨c, _, _, hK, hZ, sim⟩ := hb.simZ
  obtain ⟨K, hK, leK⟩ := bound hK
  obtain ⟨Z, hZ, leZ⟩ := bound hZ
  obtain ⟨_, hA, asks⟩ := hb.asks
  obtain ⟨A, hA, leA⟩ := bound hA
  obtain ⟨_, hz, outs⟩ := hb.small
  obtain ⟨z, hz, lez⟩ := bound hz
  obtain ⟨_, hE, few⟩ := hb.timely
  obtain ⟨E, hE, leE⟩ := bound hE
  obtain ⟨b, s, hs, installs⟩ := Tape.exists_installs
  have levels i := SimZ.recurse (a := Γ.inp i) (c := c) (K := K i) (Z := Z i) (h i) installs
    (fun q hq => (sim ⟨i, q, hq⟩).mono (leK ..) (leZ ..)) (ox i) (deep i)
  obtain ⟨first, _, hu, start⟩ := Computes.inp.cons hx.1
  have steps := hD.mul (hK.add ((hs _).add (.const 16)))
  refine paced (intro ((hu.add (.const 7)).add steps) steps
    ((hu.add (.const 7)).add (hD.mul (hZ.add (((PBd.const 2).mul (hs _)).add (.const 31)))))
    (fun i => .via (start i) (levels i)) ⟨_, hz, fun i a out => ?small⟩ hA
    (fun i => (((h i).and_asks fun q hq q' asked => ?short).recurse (ox i) (deep i)).asks)
    ((hb.records.of_asked ⟨_, hm, small⟩).mono fun i =>
      (h i).notes_recurse (fun q hq _ noted => ⟨q, hq, noted⟩) (ox i) (deep i))) ⟨_, hw.mul hE, ?_⟩
  case small =>
    obtain ⟨k, e⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt (deep i))
    simp only [e] at out
    refine (Sure.answer_asked (outs ⟨i, _, ox i⟩) (fun q' asked => ?_) a out).trans (lez ..)
    have lower := (h i _ (ox i)).asks (.inr q') asked
    exact ((h i).recurse lower.1 (by have := deep i; have := lower.2; omega)).sure
  case short => exact ((Nat.le_add_left ..).trans (asks ⟨_, q, hq⟩ _ asked)).trans (leA ..)
  exact fun i timed => (h i).events_recurse_le (fun q hq => (few ⟨i, q, hq⟩ timed).trans (Nat.cast_le.2 (leE ..)))
    (light timed i) (ox i) (deep i)

end QL
