/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Sim.Plain
public import QL.Poly.Machine.Interpreter
import QL.Data.Basic.Compare
public import QL.Poly.Given.Query
public import QL.Poly.Given.Hidden
public import QL.Text.Alg.Cost.Rounds

/-! # The rules for programs with stacks -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape

attribute [poly_role space] Space

/-- One program carries out `t i` from the stacks `σ i`, in polynomial time between events. -/
@[poly_atom]
structure Stk (Γ : Ctx) [Space] (σ : Γ.ι → St) (w : Γ.ι → ℕ) (H : Γ.ι → ℕ∞) {S : Γ.ι → Interface}
    [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {β : Γ.ι → Type} [∀ i, Enc (β i)] (ans : ∀ i, AllowedAnswers (S i))
    (st : ∀ i, β i → St) (t : ∀ i, Alg (S i) (β i)) : Prop where
  run : ∃ᵈ c, ∃ K L Z, PBd Γ K ∧ PBd Γ L ∧ PBd Γ Z ∧
    ∀ i, SimA (ans i) c (Γ.inp i) (σ i) (w i) (H i) (st i) (t i) (K i) (L i) (Z i)
  small : Small Γ β fun i => (t i).Out (ans i)

namespace Stk

variable {Γ Δ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] [∀ i, InterfaceCode (S' i)]
  [∀ i, SigBig (S' i)] {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)} {σ σ' : Γ.ι → St} {w w' : Γ.ι → ℕ}
  {H H' : Γ.ι → ℕ∞} {st : ∀ i, β i → St} {t : ∀ i, Alg (S i) (β i)} {R R' : Γ.ι → Prop} {space : Space}

theorem intro {c K L Z} (hK : PBd Γ K) (hL : PBd Γ L) (hZ : PBd Γ Z)
    (h : ∀ i, SimA (ans i) c (Γ.inp i) (σ i) (w i) (H i) (st i) (t i) (K i) (L i) (Z i))
    (hs : Small Γ β fun i => (t i).Out (ans i)) : Stk Γ σ w H ans st t := ⟨⟨c, K, L, Z, hK, hL, hZ, h⟩, hs⟩

theorem sim (h : Stk Γ σ w H ans st t) :
    ∃ᵈ c, ∃ K Z, PBd Γ K ∧ PBd Γ Z ∧ ∀ i, SimB (ans i) c (Γ.inp i) (σ i) (w i) (H i) (st i) (t i) (K i) (Z i) :=
  have ⟨c, _, _, Z, hK, hL, hZ, h⟩ := h.run
  ⟨c, _, Z, hK.max hL, hZ, fun i => (h i).mono (le_max_left ..) (le_max_right ..) le_rfl⟩

theorem resize (h : Stk Γ σ w H ans st t) (hs : Small Γ β fun i => (t i).Out (ans i)) : Stk Γ σ w H ans st t :=
  ⟨h.run, hs⟩

theorem congr {t' : ∀ i, Alg (S i) (β i)} {st' : ∀ i, β i → St} (h : Stk Γ σ w H ans st t) (e : ∀ i, t i = t' i)
    (eσ : ∀ i, σ i = σ' i) (est : ∀ i b, (t i).Out (ans i) b → st i b = st' i b) : Stk Γ σ' w H ans st' t' :=
  have ⟨_, _, _, _, hK, hL, hZ, h₁⟩ := h.run
  funext e ▸ funext eσ ▸ intro hK hL hZ (fun i => (h₁ i).congr (est i)) h.small

theorem mono (h : Stk Γ σ w H ans st t) (hw : ∀ i, w i ≤ w' i) (hH : ∀ i, H i ≤ H' i) : Stk Γ σ w' H' ans st t :=
  have ⟨_, _, _, _, hK, hL, hZ, h₁⟩ := h.run
  intro hK hL hZ (fun i => (h₁ i).wide (hw i) (hH i)) h.small

theorem anti {ans' : ∀ i, AllowedAnswers (S i)} (h : Stk Γ σ w H ans st t) (e : ∀ i q a, ans' i q a → ans i q a) :
    Stk Γ σ w H ans' st t :=
  have ⟨_, _, _, _, hK, hL, hZ, h₁⟩ := h.run
  intro hK hL hZ (fun i => (h₁ i).anti (e i)) (h.small.mono fun i _ o => o.mono (e i))

theorem le (h : Stk Γ σ w H ans st t) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) :
    Stk Δ (fun j => σ (φ j)) (fun j => w (φ j)) (fun j => H (φ j)) (fun j => ans (φ j)) (fun j => st (φ j))
      fun j => t (φ j) :=
  have ⟨_, _, _, _, hK, hL, hZ, h₁⟩ := h.run
  have ⟨_, _, g, e⟩ := hφ.1
  intro ((g.add (.const 7)).add (hK.le hφ)) (hL.le hφ) ((g.add (.const 7)).add (hZ.le hφ))
    (fun i => (h₁ _).via (e i)) (h.small.le hφ)

theorem pure {b : ∀ i, β i} (h : Poly Γ b) (e : ∀ i, st i (b i) = σ i) : Stk Γ σ w H ans st fun i => .pure (b i) :=
  have ⟨_, _, g, h₁⟩ := h.1
  intro (g.add (.const 2)) (.const 0) (g.add (.const 2)) (fun i => e i ▸ SimA.pure (st := st i) (h₁ i)) h.small

theorem note {v : Γ.ι → BinaryTree} (h : Poly Γ v) : Stk Γ σ w H ans (fun i (_ : Unit) => σ i) fun i => .note (v i) :=
  have ⟨_, _, g, h₁⟩ := h.val_prefixCode.1
  have cost : PBd Γ fun i => noteCost (v i) :=
    (((PBd.const 64).mul h.val_prefixCode.leafCount).add (.const 200)).of_le fun _ =>
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (length_lt_leafCount _).le) _
  have K := (g.add (.const 3)).add cost
  intro K (.const 0) K (fun i => .note (h₁ i)) .unit

theorem push {j : Γ.ι → ℕ} {s : Γ.ι → Sym} (hj : Poly Γ j) (hs : Poly Γ s) (lt : ∀ i, j i < w i)
    (room : ∀ i, ((σ i (j i)).length : ℕ∞) < H i) :
    Stk Γ σ w H ans (fun i (_ : Unit) => (σ i).put (j i) [s i]) fun _ => .pure () :=
  have ⟨_, _, g, h₁⟩ := (hj.mk hs).1
  intro (g.add (.const 4)) (.const 0) (g.add (.const 4)) (fun i => .push (h₁ i) (lt i) (room i)) .unit

theorem pop {j : Γ.ι → ℕ} (hj : Poly Γ j) (lt : ∀ i, j i < w i) :
    Stk Γ σ w H ans (fun i (_ : Sym) => (σ i).pop (j i)) fun i => .pure ((σ i).top (j i)) :=
  have ⟨_, _, g, h₁⟩ := hj.1
  intro (g.add (.const 4)) (.const 0) (g.add (.const 4)) (fun i => .pop (h₁ i) (lt i))
    ⟨_, .const 4, fun _ a _ => by rcases a with _ | _ | _ <;> simp [leafCount]⟩

theorem bind {k : ∀ i, β i → Alg (S i) (γ i)} {st' : ∀ i, γ i → St} (h : Stk Γ σ w H ans st t)
    (hk : Stk (Γ.ext β fun i => (t i).Out (ans i)) (fun p => st p.1 p.2.1) (fun p => w p.1) (fun p => H p.1)
      (fun p => ans p.1) (fun p => st' p.1) fun p => k p.1 p.2.1) :
    Stk Γ σ w H ans st' fun i => (t i).bind (k i) := by
  obtain ⟨_, _, _, _, hK, hL, hZ, first⟩ := h.run
  obtain ⟨_, _, _, _, hK', hL', hY, second⟩ := hk.run
  obtain ⟨_, hK', start⟩ := hK'.of_ext h.small
  obtain ⟨_, hL', steps⟩ := hL'.of_ext h.small
  obtain ⟨_, hY, cells⟩ := hY.of_ext h.small
  obtain ⟨_, hz, small⟩ := h.small
  exact intro ((hK.add hK').add (.const 19)) (hL.max hL') (((hZ.add hY).add hz).add (.const 19))
    (fun i => ((first i).mono le_rfl (le_max_left ..) le_rfl).bind (fun a o => .inr ((New.size ..).mono (small i a o)))
      fun a o => (second ⟨i, a, o⟩).mono (start ..) (le_max_of_le_right (steps ..)) (cells ..))
    ((h.small.bind hk.small).mono fun _ _ ⟨a, o, o'⟩ => ⟨a, o, o'⟩)

theorem cond {c : Γ.ι → BinaryTree} (hc : Computes Γ c) (hR : TellsApart c R R')
    (h : Stk (Γ.sub R) (fun p => σ p.1) (fun p => w p.1) (fun p => H p.1) (fun p => ans p.1) (fun p => st p.1)
      fun p => t p.1)
    (h' : Stk (Γ.sub R') (fun p => σ p.1) (fun p => w p.1) (fun p => H p.1) (fun p => ans p.1) (fun p => st p.1)
      fun p => t p.1) : Stk Γ σ w H ans st t := by
  obtain ⟨c₀, s, hs, e⟩ := hc
  obtain ⟨f, _, _, _, t₁, l₁, z₁, h₁⟩ := h.run
  obtain ⟨g, _, _, _, t₂, l₂, z₂, h₂⟩ := h'.run
  refine intro (c := comp (pair (comp snd c₀) id) (.cond g f)) ((hs.add (.const 8)).add (t₁.of_sub.max t₂.of_sub))
    (l₁.of_sub.max l₂.of_sub) ((hs.add (.const 8)).add (z₁.of_sub.max z₂.of_sub))
    (fun i => ?_) ((h.small.of_sub.or h'.small.of_sub).mono fun i a o => (hR i).imp (⟨·.1, o⟩) (⟨·.1, o⟩))
  have p (κ k) : Steps (s i + 6 + 1) (κ ⫶ Γ.inp i) (comp (pair (comp snd c₀) id) (.cond g f) ⫶ k) (c i ⫶ κ ⫶ Γ.inp i)
      (.cond g f ⫶ k) := .tag ((Eval.pair (.comp .snd (e i)) .id _).mono (by omega))
  obtain ⟨r, hi⟩ | ⟨r, hi⟩ := hR i <;> simp only [dite_eq_left r]
  · refine ((h₁ ⟨i, r⟩).pre fun κ k => (p κ k).trans (m := 1) ?_).mono (by omega) (by omega) (by omega)
    cases e : c i with
    | nil => exact (hi e).elim
    | cons => exact .tag .refl
  · exact ((h₂ ⟨i, r⟩).pre fun κ k => (p κ k).trans (m := 1) (by rw [hi]; exact .tag .refl)).mono (by omega)
      (by omega) (by omega)

theorem loop {b : ∀ i, α i → Alg (S i) (α i ⊕ β i)} {s : ∀ i, α i} {sa : ∀ i, α i → St} (hs : Poly Γ s)
    (e : ∀ i, sa i (s i) = σ i)
    (hb : Stk (Γ.ext α fun i => Reach (ans i) (b i) (s i)) (fun p => sa p.1 p.2.1) (fun p => w p.1) (fun p => H p.1)
      (fun p => ans p.1) (fun p => Sum.elim (sa p.1) (st p.1)) fun p => b p.1 p.2.1)
    (small : Small Γ α fun i => Reach (ans i) (b i) (s i)) : Stk Γ σ w H ans st fun i => .loop (b i) (s i) := by
  obtain ⟨_, _, g, start⟩ := Computes.inp.cons hs.1
  obtain ⟨_, _, _, _, hK, hL, hZ, body⟩ := hb.run
  obtain ⟨_, hK, enter⟩ := hK.of_ext small
  obtain ⟨_, hL, steps⟩ := hL.of_ext small
  obtain ⟨_, hZ, space⟩ := hZ.of_ext small
  obtain ⟨out, hout, outs⟩ := small.bind (β := fun i => α i ⊕ β i) hb.small
  obtain ⟨state, hstate, states⟩ := small
  have new {A v : BinaryTree} {n : ℕ} (h : v.size ≤ n) : New A v n := (New.size A v).mono h
  have rounds i := SimA.loop (b := b i) (s := s i) (x := Γ.inp i) (z := max (state i) (out i)) (sa := sa i)
    (fun s r => new (le_max_of_le_left (states i s r))) (fun s r a o => new (le_max_of_le_right (outs i a ⟨s, r, o⟩)))
    (fun s r => (body ⟨i, s, r⟩).mono (enter i s r) (le_max_of_le_right (steps i s r)) (space i s r)) (le_max_left ..)
  exact intro ((g.add (.const 7)).add (.const 1)) ((hK.add (.const 34)).max hL)
    ((g.add (.const 7)).add ((hZ.add (hstate.max hout)).add (.const 34))) (fun i => e i ▸ (rounds i).via (start i))
    ⟨_, hout, fun i a ⟨s, r, o⟩ => (Nat.le_add_left ..).trans (outs i (.inr a) ⟨s, r, o⟩)⟩

theorem ask {q : ∀ i, (S i).Query} (h : PolyT Γ fun i => InterfaceCode.q (q i))
    (hs : Small Γ (fun i => (S i).Answer (q i)) fun i => ans i (q i))
    (le : ∀ i, ((σ i).put 0 (SigBig.q (q i))).Le (H i)) :
    Stk Γ (fun i => (σ i).put 0 (SigBig.q (q i))) w H ans (fun i a => (σ i).put 0 (SigBig.a (q i) a))
      fun i => .ask (q i) :=
  have ⟨_, _, g, e⟩ := h.1
  intro (g.add (.const 8)) (.const 0) (g.add (.const 8)) (fun i => .ask (e i) (le i)) hs

/-- The oracles do not matter if they are not called. -/
theorem lift {u : ∀ i, Alg (S' i) (β i)} (h : Stk Γ σ w H ans' st u)
    (e : ∀ i ω (_ : Marking (ω → ℝ≥0∞)) (E : FnT (S i) ω) (E' : FnT (S' i) ω) y f μ,
        (u i).wp E' y f μ ≤ (t i).wp E y f μ)
    (out : ∀ i b, (t i).Out (ans i) b → (u i).Out (ans' i) b) : Stk Γ σ w H ans st t :=
  have ⟨_, _, _, _, hK, hL, hZ, h₁⟩ := h.run
  intro hK hL hZ (fun i => (h₁ i).lift (e i)) (h.small.mono out)

section
variable {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)} {t : ∀ i, Alg (S i) (β i)}

/-- The same calls, each query being written anew by `F`. -/
theorem mark {_ : ∀ i, SigBig (S i)} {_ : ∀ i, SigBig (S' i)} {F} (hF : ConstTime F)
    {h : ∀ i, ∀ q : (S i).Query, Alg (S' i) ((S i).Answer q)} (ht : Stk Γ σ w H ans st t)
    (sure : ∀ i q, (h i q).Sure (ans' i) (ans i q)) (event : ∀ i q, (h i q).Event)
    (wp : ∀ i q ω (W : Tape.World ω) κ E ρ, Tape.Answers W κ E ρ (H i) → ∀ x n k (τ : St) μ,
      W.Room (F (InterfaceCode.q q)) (κ ⫶ k) ρ → (τ.put 0 (SigBig.q q)).Le (H i) →
      x + W.T n (F (InterfaceCode.q q)) (κ ⫶ k) (τ.put 0 (SigBig.q q)) μ ≤
        wp[W] (h i q) (E.price x) x (fun a => W.T n (enc a) k (τ.put 0 (SigBig.a q a))) μ) :
    Stk Γ σ w H ans' st fun i => (t i).subst (h i) := by
  obtain ⟨c, K, L, Z, hK, hL, hZ, sim⟩ := ht.run
  obtain ⟨d, r, hr, writes⟩ := hF
  obtain ⟨b, s, hs, build⟩ : ConstTime fun v => comp d v.hd ⫶ v.tl := by build
  obtain ⟨z, hz, small⟩ := ht.small
  refine ⟨⟨comp b c, fun i => K i + (s + 2), fun i => L i + (r + 1), fun i => Z i + (s + r + 2),
    hK.add ((hs _).add (.const _)), hL.add ((hr _).add (.const _)),
    hZ.add (((hs _).add (hr _)).add (.const _)), fun i => ?_⟩, z, hz, fun i => Sure.subst (sure i) (small i)⟩
  refine (sim i).subst (u := r + 1) (K' := K i + (s + 2)) (L' := L i + (r + 1)) (Z' := Z i + (s + r + 2))
    (fun κ => (build (κ ⫶ _)).andThen c)
    (by omega) (by omega) (by omega) le_rfl (fun q _ => sure i q) (event i)
    fun _ W κ E ρ hE _ _ hA q o n k τ μ room le => ?_
  have marked := (writes (InterfaceCode.q q)).andThen (κ ⫶ Γ.inp i).hd k
  refine le_trans ?_ (wp i q _ W κ E ρ hA _ n k τ μ (room.steps marked (by omega)) le)
  grw [W.steps marked room (by omega), ← add_assoc, ← add_mul, ← Nat.cast_add]
  exact add_le_add_left (mul_le_mul_left (Nat.cast_le.2 (by omega)) _) _

theorem to_inl {B : ∀ i, SigBig (S i ⊞ S' i)} {ans : ∀ i, AllowedAnswers (S i ⊞ S' i)}
    (ht : @Stk Γ _ σ w H S _ (fun i => (B i).left) β _ (fun i q => ans i (.inl q)) st t) :
    @Stk Γ _ σ w H _ _ B β _ ans st fun i => (t i).inl :=
  mark (S' := fun i => S i ⊞ S' i) (F := (nil ⫶ ·)) (by build) ht (fun _ _ _ => id) (fun _ _ => trivial)
    fun _ q _ _ _ _ _ h _ n k τ μ r le => add_le_add_right (h (.inl q) n k τ μ r le) _

theorem to_inr {B : ∀ i, SigBig (S' i ⊞ S i)} {ans : ∀ i, AllowedAnswers (S' i ⊞ S i)}
    (ht : @Stk Γ _ σ w H S _ (fun i => (B i).right) β _ (fun i q => ans i (.inr q)) st t) :
    @Stk Γ _ σ w H _ _ B β _ ans st fun i => (t i).inr :=
  mark (S' := fun i => S' i ⊞ S i) (F := ((nil ⫶ nil) ⫶ ·)) (by build) ht (fun _ _ _ => id) (fun _ _ => trivial)
    fun _ q _ _ _ _ _ h _ n k τ μ r le => add_le_add_right (h (.inr q) n k τ μ r le) _

end

/-- The calls to `S'` are answered by programs with stacks, which find the stacks below `H'`. -/
theorem answer {t : ∀ i, Alg (S i ⊞ S' i) (β i)} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    (ht : Stk Γ σ w H' (fun i => (ans i).add (ans' i)) st t)
    (asks : Γ.Bdd fun i K => ∀ q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → (InterfaceCode.q q).size ≤ K)
    (hh : Stk ((Γ.query S' fun i q => (t i).Asked ((ans i).add (ans' i)) (.inr q)).hid (fun _ => St)
        fun p s => (s.put 0 (SigBig.q p.2.1)).Le (H' p.1))
      (fun p => St.put p.2.1.val 0 (SigBig.q p.1.2.1)) (fun p => w p.1.1) (fun p => H p.1.1) (fun p => ans p.1.1)
      (fun p a => St.put p.2.1.val 0 (SigBig.a p.1.2.1 a)) fun p => h p.1.1 p.1.2.1)
    (sure : ∀ i q, (t i).Asked ((ans i).add (ans' i)) (.inr q) → (h i q).Sure (ans i) (ans' i q))
    (hH : ∀ i, H' i ≤ H i) : Stk Γ σ w H ans st fun i => (t i).answer (h i) := by
  obtain ⟨c, K, L, Z, hK, hL, hZ, sim⟩ := ht.run
  obtain ⟨d, _, _, hM, hY, serve⟩ := hh.sim
  obtain ⟨_, hM, steps⟩ := hM.of_hid
  obtain ⟨_, hY, space⟩ := hY.of_hid
  obtain ⟨M, hM, steps'⟩ := hM.of_ext asks
  obtain ⟨Y, hY, space'⟩ := hY.of_ext asks
  let d' := comp (pair fst (pair snd (quote nil))) d
  obtain ⟨b, s, hs, build⟩ : ConstTime fun v => BinaryTree.cond v.hd (call v.hd v.tl d') ⫶ v.tl := by build
  refine intro (c := comp b c) (K := fun i => K i + (s + 20 + 1)) (L := fun i => L i + (s + 20 + 1) + M i)
    (Z := fun i => Z i + (2 * (s + 20) + 1) + Y i) (hK.add (((hs _).add (.const _)).add (.const _)))
    ((hL.add (((hs _).add (.const _)).add (.const _))).add hM)
    ((hZ.add (((PBd.const 2).mul ((hs _).add (.const _))).add (.const _))).add hY) (fun i => ?_)
    (ht.small.mono fun i => Sure.answer_asked (fun _ => id) (sure i))
  have enter (q : (S' i).Query) κ k :
      Steps (s + 20) (InterfaceCode.q q) (call κ (Γ.inp i) d' ⫶ k) (κ ⫶ (Γ.inp i ⫶ InterfaceCode.q q) ⫶ nil) (d ⫶ k) :=
    ((steps_call ..).trans ((Eval.fst.pair (Eval.snd.pair .quote)).andThen d k)).mono (by omega)
  refine (sim i).answer (fun κ k => ((build (κ ⫶ _)).andThen c k).mono (by omega)) enter (hH i) (sure i)
    fun q o τ low => ?_
  exact (serve ⟨⟨i, q, o⟩, ⟨τ⟩, low⟩).mono ((steps ..).trans (steps' i q o)) ((space ..).trans (space' i q o))

end Stk

end QL
