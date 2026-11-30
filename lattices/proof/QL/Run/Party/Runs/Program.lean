/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Runs.Plays
public import QL.Run.Short.Subst
import QL.Prob.Uniform.Coins
import QL.Run.Texts.Course
import QL.Run.Texts.Records

/-! # Programs for the text of a party: from an algorithm that unfolds to it, or from a play -/

public section

open scoped ENNReal

namespace QL

open Cryptography Process Alg QL.BinaryTree

/-- The calls are passed on to the state `κ`, the program that answers the calls of the text. -/
private abbrev Forwards : BinaryTree → ℕ → Prop :=
  Interprets foreign (fun κ v _ => κ ⫶ if v.hd = nil then nil ⫶ ofUnary 1 else v)
    (fun κ v _ l r => κ ⫶ (if v.hd = nil then r.hd.tl else r) ⫶ l) fun _ v => v

/-- The emulated party costs what its text costs, and a few steps for each of its own. -/
private theorem Forwards.text {space : Space} {S : Interface} [InterfaceCode S] {α : Type} [Enc α]
    {ans : AllowedAnswers S} {I s z} (H : Forwards I s) {ω} {W : Tape.World ω} {κ E ρ} (hE : Fn.Good E ans.coins)
    (hκ : W.Answers κ E ρ) (τ N k) {c} (hc : 60 * s + z + 15 ≤ c) {n v l} {u : Process S α}
    (h : Plays ans nil n v l u) (small : ∀ q, u.Asked ans q → ∀ a, ans q a → space.free ∨ leafCount a ≤ z)
    (r : W.Room (κ ⫶ v ⫶ l) (I ⫶ k) ((n + 1) * c + ρ)) (μ) :
    W.T N (κ ⫶ v ⫶ l) (I ⫶ k) .nil μ ≤
      ((n + 1) * (4 * s + 1) : ℕ) * W.τ + wp[W] u.text E τ (fun a => W.T N (enc a) k .nil) μ := by
  have call {n m v l v' l'} (p : Loose n v l v' (circ ⫶ l')) (q : (coinSig ⊞ S).Query)
      (e : (if v'.hd = nil then nil ⫶ ofUnary 1 else v') = InterfaceCode.q q) {g}
      (ih : ∀ a, ans.coins q a → (space.free ∨ leafCount a ≤ z + 4) ∧
        ∀ w, w = (if v'.hd = nil then (enc a).hd.tl else enc a) →
          W.Room (κ ⫶ w ⫶ l') (I ⫶ k) ((m + 1) * c + ρ) →
          ∀ μ, W.T N (κ ⫶ w ⫶ l') (I ⫶ k) .nil μ ≤ ((m + 1) * (4 * s + 1) : ℕ) * W.τ + g a μ)
      (r : W.Room (κ ⫶ v ⫶ l) (I ⫶ k) ((n + m + 1 + 1) * c + ρ)) (μ) :
      W.T N (κ ⫶ v ⫶ l) (I ⫶ k) .nil μ ≤ ((n + m + 1 + 1) * (4 * s + 1) : ℕ) * W.τ + E q g μ := by
    obtain ⟨R', enter, after⟩ := H.call κ v' l' k
    simp only [hd_cons, tl_cons] at enter after
    rw [e] at enter
    have before := (H.steps κ _ p).trans enter
    have room : 60 * (n * s) + (m + 1) * c + c ≤ (n + m + 1 + 1) * c := by nlinarith
    have r₁ := r.steps before (n := (m + 1) * c + ρ + 30 * s + z + 5) (by omega)
    grw [W.steps before r (by omega) N _ μ, hκ q N R' .nil μ (r₁.mono (by omega)),
      hE.le_apply q _ g ((s + (m + 1) * (4 * s + 1) : ℕ) * W.τ) fun a ha μ => ?_, ← add_assoc, ← add_mul,
      ← Nat.cast_add]
    · gcongr; nlinarith
    · have r₂ := r₁.fresh ((ih a ha).1.imp_right fun le => ((New.size _ (enc a)).mono le).ret)
        (n := (m + 1) * c + ρ + 30 * s) (by omega)
      refine (W.steps (after _) r₂ (by omega) N _ μ).trans
        ((add_le_add_right ((ih a ha).2 _ rfl (r₂.steps (after _) (by omega)) μ) _).trans_eq ?_)
      rw [← add_assoc, ← add_mul, ← Nat.cast_add]
  induction h generalizing μ with
  | @ret n _ _ a p =>
    have room : 60 * (n * s) + c ≤ (n + 1) * c := by nlinarith
    have halt := (H.steps κ k p).trans (H.halt ..)
    refine (W.steps halt r (by omega) N _ μ).trans (add_le_add ?_ le_rfl)
    gcongr; nlinarith
  | coin p _ ih =>
    rw [text_draw]
    refine call p (.inl 1) rfl (fun (a : Fin 1 → Bool) _ => ?_) r μ
    have e : enc a = (nil ⫶ enc (a 0)) ⫶ nil := rfl
    refine ⟨.inr ?_, fun w ew r μ => ?_⟩
    · unfold leafCount
      erw [e]
      cases a 0 <;> simp
    · obtain rfl : w = enc (a 0) := ew
      exact ih _ (fun q o => small q ⟨_, mem_support_fair _, o⟩) r μ
  | ask p _ ih =>
    exact call p (.inr _) rfl (fun a ha => ⟨(small _ (.inl rfl) a ha).imp_right (·.trans (by omega)), fun w ew r μ => by
      obtain rfl : w = enc a := ew
      exact ih a ha (fun q o => small q (.inr ⟨a, ha, o⟩)) r μ⟩) r μ

variable {Γ : Ctx} {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)]
  {ans : ∀ i, AllowedAnswers (S i)} {space : Space}

/-- The program of an algorithm without records carries out the unrolled text, which does not pay for the rounds. -/
theorem Brisk.alg {t : ∀ i, Alg (S i) (β i)} {u : ∀ i, Text (S i) (β i)} (h : Brisk Γ ans t)
    (unfolds : ∀ i, (t i).Unfolds (ans i) (u i)) (quiet : ∀ i v, ¬(u i).Asked ((ans i).add ⊤) (.inr v))
    (rounds : Γ.Bdd fun i R => ∀ τ, (t i).wp ((Laws.on (ans i)).fn 0) τ 0 ≤ τ * R) :
    Brisk Γ ans fun i => Process.alg (u i) := by
  obtain ⟨R, hR, rounds⟩ := rounds
  obtain ⟨c, K, L, Z, hK, hL, hZ, sim⟩ := h.simY
  obtain ⟨E, hE, events⟩ := h.events
  obtain ⟨m, hm, asks⟩ := h.asks
  have few i : (Process.alg (u i)).events (.on (ans i)) ≤ E i := bind_ret (u i) ▸
    ((unfolds i).wp_alg_le (κ := ret) (g := 0) (good_on _ 1) (quiet i) fun _ _ => le_rfl).trans (events i)
  refine (Feas.of_events (c := c) (hK.add (hL.mul hR)) hL hZ
    (fun i => .intro fun _ W κ F ρ hF high hκ n k μ r => ?_)
    (h.small.mono fun i a o => (unfolds i).out.1 (out_alg o)) hm
    (fun i q o => asks i q ((unfolds i).asked.1 (asked_alg o))) few).brisk ⟨E, hE, few⟩
  refine ((sim i).run hF high hκ n k .nil μ r).trans ((add_le_add_right ((unfolds i).wp_le_alg (κ := ret) (c := 0)
    (f := fun a => W.T n (enc a) k .nil) (hF.price _) (fun _ _ => (Payoff.zero_add _).ge) μ) _).trans ?_)
  rw [bind_ret, Payoff.add_apply, ← add_assoc]
  exact add_le_add_left ((add_le_add_right (rounds i _) _).trans_eq (by push_cast; ring)) _

/-- A party that is played is a text; in bounded space, if the answers are small. -/
theorem Brisk.of_plays {t : ∀ i, Process (S i) (β i)}
    (plays : ∃ᵈ c, ∃ T, PBd Γ T ∧ ∀ i k, Plays (ans i) k (T i) (Γ.inp i) (c ⫶ k) (t i))
    (fair : Γ.Bdd fun i n => (t i).Fair (ans i) n) (small : Small Γ β fun i => (t i).CanReturn (ans i))
    (asks : Γ.Bdd fun i K => ∀ q, (t i).Asked (ans i) q → (InterfaceCode.q q).size ≤ K) {z} (hz : PBd Γ z)
    (short : ∀ i q, (t i).Asked (ans i) q → ∀ a, ans i q a → space.free ∨ leafCount a ≤ z i) :
    Brisk Γ (fun i => (ans i).coins) fun i => (t i).text := by
  obtain ⟨c, T, hT, p⟩ := plays
  obtain ⟨E, hE, fair⟩ := fair
  obtain ⟨I, s, hI, H⟩ : ∃ᵈ I, ∃ s, _ ∧ Forwards I s := exists_interprets
  obtain ⟨m, hm, asks⟩ := asks
  obtain ⟨_, _, g, e⟩ := (Computes.inp (Γ := Γ)).cons (.const (c ⫶ nil))
  have hs : PBd Γ fun _ => s := hI _
  have main i : SimY (ans i).coins I (Γ.inp i ⫶ c ⫶ nil) (t i).text
      ((T i + 1) * (4 * s + 1)) 0 ((T i + 1) * (60 * s + z i + 15)) :=
    .intro fun _ W κ E ρ hE _ hκ n k μ r => (H.text hE hκ _ n k le_rfl (p i nil) (short i) (r.mono (by omega)) μ).trans
      (add_le_add_right (wp_mono_fn_apply (hE.price _) le_rfl (fun _ _ _ _ => le_add_self) μ) _)
  have events i := (fair i).events_text
  refine Feas.brisk (.of_events
    ((g.add (.const 7)).add ((hT.add (.const 1)).mul (((PBd.const 4).mul hs).add (.const 1)))) (.const 0)
    ((g.add (.const 7)).add ((hT.add (.const 1)).mul ((((PBd.const 60).mul hs).add hz).add (.const 15))))
    (fun i => (main i).via (e i)) (small.mono fun i a => (fair i).out_text.1) (hm.add (.const 3))
    (fun i q o => ?_) events) ⟨E, hE, events⟩
  obtain rfl | ⟨q, rfl, o'⟩ := (fair i).asked_text o
  · exact le_add_left le_rfl
  · have := asks i q o'
    change 1 + 1 + (InterfaceCode.q q).size ≤ _; omega

end QL
