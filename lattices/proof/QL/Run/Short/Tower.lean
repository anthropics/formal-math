/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Subst
import QL.Text.Alg.Semantics.Notes

/-! # Recursion along a tower -/

public section

namespace QL

open QL.BinaryTree Alg

/-- The situations `x` of `Γ`, each with an object of `J x`: `inp` is the input, and `m` counts as a further size. -/
abbrev Ctx.above (Γ : Ctx) (J : Γ.ι → Type) (inp : ∀ x, J x → BinaryTree) (m : ∀ x, J x → ℕ) : Ctx :=
  Γ.over (ι := Σ x, J x) (·.1) (fun p => inp p.1 p.2) fun p => m p.1 p.2

section Above
variable {Γ Δ : Ctx} {J : Γ.ι → Type} {inp : ∀ x, J x → BinaryTree} {m : ∀ x, J x → ℕ}

/-- A polynomially bounded function of the situation and of a further size. -/
private abbrev OfSize (Γ : Ctx) (B : Γ.ι → ℕ → ℕ) : Prop :=
  PBd (Γ.above (fun _ => ℕ) (fun _ _ => nil) fun _ M => M) fun p => B p.1 p.2

private theorem PBd.exists_ofSize {n : (Σ x, J x) → ℕ} (h : PBd (Γ.above J inp m) n) :
    ∃ B, OfSize Γ B ∧ (∀ x, Monotone (B x)) ∧ ∀ p, n p ≤ B p.1 (m p.1 p.2) :=
  have ⟨d, h⟩ := h
  ⟨fun x M => d.val (M :: Γ.parts.vars x) - 1, .val d,
    fun _ _ _ le => Nat.sub_le_sub_right (Pol.val_mono_head le) 1, fun p => Nat.le_sub_one_of_lt (h p)⟩

/-- Monotone functions of the further size bound steps, space, outputs, queries and records. -/
private theorem Feas.exists_ofSize {S : (Σ x, J x) → Interface} [∀ p, InterfaceCode (S p)] {α : (Σ x, J x) → Type}
    [∀ p, Enc (α p)] {ans : ∀ p, AllowedAnswers (S p)} {t : ∀ p, Alg (S p) (α p)} (h : Feas (Γ.above J inp m) ans t) :
    ∃ᵈ c, ∃ K Z O A N : Γ.ι → ℕ → ℕ, (OfSize Γ K ∧ OfSize Γ Z ∧ OfSize Γ O ∧ OfSize Γ A ∧ OfSize Γ N) ∧
      ((∀ x, Monotone (K x)) ∧ (∀ x, Monotone (Z x)) ∧ (∀ x, Monotone (A x)) ∧ ∀ x, Monotone (N x)) ∧
      ∀ p, SimZ (ans p) c (inp p.1 p.2) (t p) (K p.1 (m p.1 p.2)) (Z p.1 (m p.1 p.2)) ∧
        (t p).Sure (ans p) (leafCount · ≤ O p.1 (m p.1 p.2)) ∧
        ((t p).Asks (ans p) fun q => (InterfaceCode.q q).size ≤ A p.1 (m p.1 p.2)) ∧
        (t p).Notes (ans p) (·.size ≤ N p.1 (m p.1 p.2)) := by
  obtain ⟨c, _, _, hK, hZ, sim⟩ := h.simZ
  obtain ⟨_, hO, small⟩ := h.small
  obtain ⟨_, hA, short⟩ := h.asks
  obtain ⟨_, hN, brief⟩ := h.records
  obtain ⟨K, hK, monoK, steps⟩ := hK.exists_ofSize
  obtain ⟨Z, hZ, monoZ, space⟩ := hZ.exists_ofSize
  obtain ⟨O, hO, -, size⟩ := hO.exists_ofSize
  obtain ⟨A, hA, monoA, bits⟩ := hA.exists_ofSize
  obtain ⟨N, hN, monoN, noted⟩ := hN.exists_ofSize
  exact ⟨c, K, Z, O, A, N, ⟨hK, hZ, hO, hA, hN⟩, ⟨monoK, monoZ, monoA, monoN⟩, fun p =>
    ⟨(sim p).mono (steps p) (space p), fun a o => (small p a o).trans (size p),
      (short p).mono fun _ e => e.trans (bits p), fun v o => (brief p v o).trans (noted p)⟩⟩

end Above

/-- The queries of all levels of a tower that satisfy `ok x`, in all situations `x`. -/
@[expose, reducible] def Ctx.tower (Γ : Ctx) (T : Γ.ι → ℕ → Interface) [∀ x k, InterfaceCode (T x k)]
    (ok : ∀ x k, (T x k).Query → Prop) (m : ∀ x k, (T x k).Query → ℕ) : Ctx :=
  Γ.above (fun x => Σ k, {q // ok x k q}) (fun _ p => InterfaceCode.q p.2.1) fun x p => m x p.1 p.2.1

/-- Recursion along a tower, in all situations `x`: `H x (k + 1)` is `body x k` with its calls answered by
`H x k`, on queries that are not larger than its own. -/
theorem Feas.tower {Γ : Ctx} {S : Γ.ι → Interface} [∀ x, InterfaceCode (S x)] {ans : ∀ x, AllowedAnswers (S x)}
    {T : Γ.ι → ℕ → Interface} [∀ x k, InterfaceCode (T x k)] {cor : ∀ x k, AllowedAnswers (T x k)}
    {ok : ∀ x k, (T x k).Query → Prop} {m : ∀ x k, (T x k).Query → ℕ}
    (H : ∀ x k, ∀ q : (T x k).Query, Alg (S x) ((T x k).Answer q))
    (body : ∀ x k, ∀ q : (T x (k + 1)).Query, Alg (S x ⊞ T x k) ((T x (k + 1)).Answer q))
    (hH : ∀ x k q, H x (k + 1) q = (body x k q).answer (H x k)) (level : ∀ x k q, ok x k q → k ≤ m x k q)
    (zero : Poly (Γ.tower T ok m) fun p => p.2.1 = 0)
    (h₀ : Feas (Γ.above (fun x => {q // ok x 0 q}) (fun _ q => InterfaceCode.q q.1) fun x q => m x 0 q.1)
      (fun q => ans q.1)
      fun q => H q.1 0 q.2.1)
    (hb : Feas (Γ.tower (fun x k => T x (k + 1)) (fun x k => ok x (k + 1)) fun x k => m x (k + 1))
      (fun p => (ans p.1).add (cor p.1 p.2.1)) fun p => body p.1 p.2.1 p.2.2.1)
    (sure : ∀ x k q, ok x k q → (H x k q).Sure (ans x) (cor x k q))
    (asks : ∀ x k q, ok x (k + 1) q → ∀ q', (body x k q).Asked ((ans x).add (cor x k)) (.inr q') →
      ok x k q' ∧ m x k q' ≤ m x (k + 1) q) :
    Feas (Γ.tower T ok m) (fun p => ans p.1) fun p => H p.1 p.2.1 p.2.2.1 := by
  obtain ⟨z, _, hz, isZero⟩ := zero.1
  obtain ⟨c₀, K₀, Z₀, O₀, A₀, N₀, ⟨hK₀, hZ₀, hO₀, hA₀, hN₀⟩, ⟨monoK₀, monoZ₀, monoA₀, monoN₀⟩, base⟩ :=
    h₀.exists_ofSize
  obtain ⟨c₁, K₁, Z₁, O₁, A₁, N₁, ⟨hK₁, hZ₁, hO₁, hA₁, hN₁⟩, ⟨monoK₁, monoZ₁, monoA₁, monoN₁⟩, step⟩ :=
    hb.exists_ofSize
  obtain ⟨Bz, boundz, monoz, hz⟩ := hz.exists_ofSize
  let run (e : BinaryTree) := comp (pair (quote e) id) e
  obtain ⟨b, s, hs, build⟩ : ConstTime fun v =>
    BinaryTree.cond v.tl.hd (comp (pair (quote v.tl.hd) id) (run v.hd)) ⫶ v.tl.tl := by build
  let C := BinaryTree.cond (comp b c₁) (comp snd c₀)
  let G := comp (pair (comp snd (comp snd z)) id) C
  have test {x M j q} (h : ok x j q) (hM : m x j q ≤ M) κ k : Steps (Bz x M + 15) (κ ⫶ InterfaceCode.q q) (run G ⫶ k)
      (enc (decide (j = 0)) ⫶ G ⫶ κ ⫶ InterfaceCode.q q) (C ⫶ k) := by
    have decided : Eval z (InterfaceCode.q q) (enc (j = 0)) (Bz x M) :=
      (isZero ⟨x, j, q, h⟩).mono ((hz _).trans (monoz x hM))
    have tested : Eval (comp snd (comp snd z)) (G ⫶ κ ⫶ InterfaceCode.q q) (enc (j = 0)) _ :=
      Eval.snd.comp (Eval.snd.comp decided)
    have steps := ((Eval.quote.pair .id).andThen G k).trans ((tested.pair .id).andThen C k)
    exact enc_prop (j = 0) ▸ steps.mono (by omega)
  let P x (M : ℕ) := Bz x M + K₀ x M + K₁ x M + (s + 20)
  let R x (M : ℕ) := 2 * (Bz x M + Z₀ x M + Z₁ x M + (s + 20))
  have levels x M j q (h : ok x j q) (hM : m x j q ≤ M) :
      SimZ (ans x) (run G) (InterfaceCode.q q) (H x j q) ((j + 1) * P x M) ((j + 1) * R x M) ∧
      ((H x j q).Asks (ans x) fun q => (InterfaceCode.q q).size ≤ max (A₀ x M) (A₁ x M)) ∧
      (H x j q).Notes (ans x) (·.size ≤ max (N₀ x M) (N₁ x M)) := by
    induction j with
    | zero =>
      obtain ⟨sim, -, short, brief⟩ := base ⟨x, q, h⟩
      have enter κ k := (test h hM κ k).trans (.tag (Eval.snd.andThen c₀ k))
      refine ⟨((sim.mono (monoK₀ x hM) (monoZ₀ x hM)).pre enter).mono ?_ ?_ ?_,
        short.mono fun _ e => le_max_of_le_left (e.trans (monoA₀ x hM)),
        brief.mono fun _ e => le_max_of_le_left (e.trans (monoN₀ x hM))⟩ <;> simp only [P, R] <;> omega
    | succ j ih =>
      obtain ⟨sim, -, short, brief⟩ := step ⟨x, j, q, h⟩
      have ih q' o := ih q' (asks x j q h q' o).1 ((asks x j q h q' o).2.trans hM)
      have sure q' o := sure x j q' (asks x j q h q' o).1
      have answered := SimY.answer (sim.mono (monoK₁ x hM) (monoZ₁ x hM)) (s := Bz x M + s + 17)
        (D := fun κ => comp (pair (quote κ) id) (run G))
        (fun κ k => ((test h hM κ k).trans (.tag ((build (G ⫶ κ ⫶ _)).andThen c₁ k))).mono (by omega))
        (fun q κ k => ((Eval.quote.pair .id).andThen _ k).mono (by omega)) sure fun q o => (ih q o).1
      rw [hH, Nat.succ_mul (j + 1), Nat.succ_mul (j + 1)]
      refine ⟨answered.mono ?_ ?_ ?_, .answer_asked sure (fun q' o => le_max_of_le_right
        (((Nat.le_add_left ..).trans (short _ o)).trans (monoA₁ x hM))) fun q o => (ih q o).2.1,
        .answer_asked (brief.mono fun _ e => le_max_of_le_right (e.trans (monoN₁ x hM))) sure
          fun q o => (ih q o).2.2⟩ <;> simp only [P, R] <;> omega
  have up {B} : OfSize Γ B → PBd (Γ.tower T ok m) fun p => B p.1 (m p.1 p.2.1 p.2.2.1) :=
    fun ⟨d, h⟩ => ⟨d, fun p => h ⟨p.1, _⟩⟩
  have height n x j q h := Nat.mul_le_mul_right n (Nat.succ_le_succ (level x j q h))
  have steps := (PBd.newest.add (.const 1)).mul
    ((((up boundz).add (up hK₀)).add (up hK₁)).add ((hs _).add (.const 20)))
  refine intro (c := run G) steps steps
    ((PBd.newest.add (.const 1)).mul ((PBd.const 2).mul
      ((((up boundz).add (up hZ₀)).add (up hZ₁)).add ((hs _).add (.const 20)))))
    (fun ⟨x, j, q, h⟩ => (levels x _ j q h le_rfl).1.mono (height _ x j q h) (height _ x j q h))
    ⟨_, (up hO₀).max (up hO₁), ?_⟩ ((up hA₀).max (up hA₁)) (fun ⟨x, j, q, h⟩ => (levels x _ j q h le_rfl).2.1)
    ⟨_, (up hN₀).max (up hN₁), fun ⟨x, j, q, h⟩ => (levels x _ j q h le_rfl).2.2⟩
  rintro ⟨x, _ | j, q, h⟩ a o
  · exact le_max_of_le_left ((base ⟨x, q, h⟩).2.1 a o)
  · exact le_max_of_le_right (Sure.answer_asked (step ⟨x, j, q, h⟩).2.1
      (fun q' o => sure x j q' (asks x j q h q' o).1) a (hH x j q ▸ o))

end QL
