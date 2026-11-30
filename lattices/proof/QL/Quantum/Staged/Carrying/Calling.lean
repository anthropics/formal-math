/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Calls.Serves
import QL.Run.Party.Texts.Coined
public import QL.Close.Party.Next

/-! # A marked text whose queries are answered by algorithms with coherent calls -/

public section

namespace QL

open Cryptography

variable [HMode] {Γ : Ctx} {a o L : Γ.ι → ℕ} {N : ℕ} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type}
  [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Text (S i) (β i)} {ok : ∀ i, (S i).Query → Prop}
  {H : ∀ i q, Alg holeSig ((S i).Answer q)}

/-- The draws of `t` are made from fair bits, and `H` answers the queries in `ok`. -/
theorem EffT.exists_calling (ht : EffT Γ (fun _ => false) ans t)
    (small : Small (Γ.query S fun i => (t i).party.Asked (ans i)) (fun p => (S p.1).Answer p.2.1) fun p =>
      ans p.1 p.2.1) (hL : PolyU Γ L) (asks : ∀ i q, (t i).party.Asked (ans i) q → ok i q) (hN : 1 ≤ N)
    (fast : ∀ {P : ∀ i, (S i).Query → Prop}, (∀ i q, P i q → ok i q) →
      (Γ.Bdd fun i K => ∀ q, P i q → (InterfaceCode.q q).size ≤ K) → ∃ c, PBd Γ c ∧
        HFast (Γ.query S P) (fun p => a p.1) (fun p => o p.1) (fun _ => N) (fun p => c p.1) fun p => H p.1 p.2.1)
    (proper : ∀ i q, ok i q → (H i q).Event ∧ (H i q).Sure holeAns (ans i q)) :
    ∃ (c' : Γ.ι → ℕ) (A : ∀ i, Alg (coinSig ⊞ S i) (β i)) (T : ∀ i, Alg holeSig (β i)), PBd Γ c' ∧
      HFast Γ a o (fun _ => N) c' T ∧ ∀ i, (t i).Coined (ans i) (1 / 2 ^ L i) (A i) ∧
        (∀ P : ∀ q, Printed ((S i).Answer q), (∀ q, ok i q → Follows (a i) (o i) (P q) (H i q)) →
          Follows (a i) (o i) (.calling (A i) (Sum.rec .toss P)) (T i)) ∧
        ∀ (𝓒 : HBox (a i) (o i)) (K : ∀ q, PMF ((S i).Answer q)),
          (∀ q, ok i q → (H i q).Dist (holeLaws 𝓒) (K q) ∧ ∀ y ∈ (K q).support, ans i q y) →
            ∃ μ, (T i).Dist (holeLaws 𝓒) μ ∧ μ.totalVariation ((t i).party.call K) ≤ 1 / 2 ^ L i := by
  classical
  obtain ⟨A, brisk, coined⟩ := ht.exists_coined small hL
  let ans' i := AllowedAnswers.add (S := coinSig) ⊤ (ans i)
  have asked i q (h : (A i).Asked (ans' i) (.inr q)) : ok i q := asks i q (((coined i).2 _ fun _ _ => id).asked q h)
  let serve i : ∀ q : (coinSig ⊞ S i).Query, Alg holeSig ((coinSig ⊞ S i).Answer q) :=
    Sum.rec Hole.toss fun q => if ok i q then H i q else .stuck
  have served i q (h : ok i q) : serve i (.inr q) = H i q := ite_eq_left h
  have total i q : (serve i q).Event ∧ (serve i q).Sure holeAns (ans' i q) := by
    rcases q with m | q
    · exact ⟨Alg.Event.subst trivial fun _ => trivial, fun _ _ => trivial⟩
    by_cases h : ok i q
    · exact served i q h ▸ proper i q h
    · rw [show serve i (.inr q) = .stuck from ite_eq_right h]
      exact ⟨trivial, nofun⟩
  obtain ⟨K, hK, queries⟩ := brisk.feas.asks
  obtain ⟨C, hC, fast⟩ := fast asked ⟨K, hK, fun i q h => le_trans (Nat.le_add_left ..) (queries i _ h)⟩
  obtain ⟨E, hE, events⟩ := brisk.events
  refine ⟨fun i => C i * E i, A, fun i => (A i).subst (serve i), hC.mul hE, ?_,
    fun i => ⟨(coined i).1, fun P follows => .calling (total i · |>.2) fun q h => ?_, fun 𝓒 K laws => ?_⟩⟩
  · refine HFast.subst (p := fun i => Sum.elim 0 fun _ => C i) brisk (.query_add (a := a) (o := o) (N := fun _ => N)
      (p := fun i => Sum.elim 0 fun _ => C i) (h := serve)
      ((HFast.toss (@Poly.var _ (fun _ => ℕ) (fun _ => ⟨fun n => enc (UnaryNumber.mk n)⟩) _)).mono (.const 1)
        (fun _ => by omega)
        fun _ => le_rfl) (fast.congr fun p => (served _ _ (asked _ _ p.2.2)).symm)) (fun i q _ => (total i q).2)
      (fun i q => (total i q).1) fun i => ?_
    exact Alg.total_le_of_events (fun q _ => by cases q <;> simp) (events i)
  · rcases q with m | q
    exacts [.toss m, served i q (asked i q h) ▸ follows q (asked i q h)]
  · obtain ⟨μ, law, close⟩ := ((coined i).2 _ fun _ _ => id).dist K fun q h => (laws q (asks i q h)).2
    let all : ∀ q : (coinSig ⊞ S i).Query, PMF ((coinSig ⊞ S i).Answer q) :=
      Sum.rec (fun m => PMF.uniformOfFintype (Fin m → Bool)) K
    have one : Laws.fair.add (.one K) = .one all := funext fun q => by cases q <;> rfl
    refine ⟨μ, (one ▸ law).subst fun q h => ?_, close⟩
    have known : (A i).Asked (ans' i) q := (Alg.mono_of_asked (ans' := ans' i) fun q o y hy => by
      obtain ⟨_, rfl, hy⟩ := hy
      rcases q with m | q
      exacts [trivial, (laws q (asked i q o)).2 y hy]).2 q h
    rcases q with m | q
    exacts [fair_hole 𝓒 m, served i q (asked i q known) ▸ (laws q (asked i q known)).1]

end QL
