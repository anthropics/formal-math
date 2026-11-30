/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Runs.Program
import QL.Prob.Uniform.Coins
import QL.Run.Texts.Records
import QL.Run.Texts.Hosted
import QL.Run.Texts.Course
import QL.Text.Party.Laws
public import QL.Data.Index.List

/-! # The tree machine carries out a party exactly

A party runs if its text does. The rules are those of `Brisk`: an algorithm is put together from the texts of the
parts, and it unfolds to the party. -/

public section

open scoped ENNReal

namespace QL

open Cryptography Process Alg QL.BinaryTree

variable {Γ Δ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
  {α β σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (σ i)] {ans : ∀ i, AllowedAnswers (S i)}
  {ans' : ∀ i, AllowedAnswers (S' i)} {t : ∀ i, Process (S i) (β i)} {P : ∀ i, α i → Prop}
  {R R' : Γ.ι → Prop}

variable (Γ ans t) in
/-- One program carries out the parties `t i`, which draw fair bits only, in polynomial time; outputs and queries are
small. The answers may have any size. -/
@[expose] def Cryptography.Runs : Prop := @Brisk Γ .any _ _ _ _ (fun i => (ans i).coins) fun i => (t i).text

namespace Cryptography.Runs

theorem of_rounds {a : ∀ i, Alg (coinSig ⊞ S i) (β i)} (h : @Brisk Γ .any _ _ _ _ (fun i => (ans i).coins) a)
    (rounds : Γ.Bdd fun i R => ∀ τ, (a i).wp ((Laws.on (ans i).coins).fn 0) τ 0 ≤ τ * R)
    (unfolds : ∀ i, (a i).Unfolds (ans i).coins (t i).asking) : Runs Γ ans t :=
  h.alg unfolds (fun _ _ => not_noted_asking) rounds

theorem of_unfolds {a : ∀ i, Alg (coinSig ⊞ S i) (β i)} (h : @Brisk Γ .any _ _ _ _ (fun i => (ans i).coins) a)
    (unfolds : ∀ i, (a i).Unfolds (ans i).coins (t i).asking) : Runs Γ ans t :=
  of_rounds h ((Feas.events h).imp fun _ _ few τ =>
    (wp_le_mul_events le_rfl fun _ _ => zero_le).trans (mul_le_mul_right few τ)) unfolds

theorem of_plays (plays : ∃ᵈ c, ∃ T, PBd Γ T ∧ ∀ i k, Plays (ans i) k (T i) (Γ.inp i) (c ⫶ k) (t i))
    (fair : Γ.Bdd fun i n => (t i).Fair (ans i) n) (small : Small Γ β fun i => (t i).CanReturn (ans i))
    (asks : Γ.Bdd fun i K => ∀ q, (t i).Asked (ans i) q → (InterfaceCode.q q).size ≤ K) : Runs Γ ans t :=
  Brisk.of_plays plays fair small asks (.const 0) fun _ _ _ _ _ => .inl trivial

section
variable (h : Runs Γ ans t)
include h

theorem exists_fair : Γ.Bdd fun i n => (t i).Fair (ans i) n :=
  (Feas.events h).imp fun _ _ => fair_of_events

private theorem fair_at (i) : ∃ n, (t i).Fair (ans i) n := have ⟨_, _, fair⟩ := h.exists_fair; ⟨_, fair i⟩

theorem out_text {i a} : (t i).text.Out (ans i).coins a ↔ (t i).CanReturn (ans i) a :=
  have ⟨_, fair⟩ := h.fair_at i; fair.out_text

private theorem rounds (i) {τ c f} (le : ∀ a, (t i).text.Out (ans i).coins a → f a ≤ c) :
    (t i).text.wp ((Laws.on (ans i).coins).fn 0) τ f ≤ c := have ⟨_, fair⟩ := h.fair_at i; fair.rounds_text le

theorem unfolds (i) : (t i).text.Unfolds (ans i).coins (t i).asking := have ⟨_, fair⟩ := h.fair_at i; fair.unfolds_text

theorem callsOn : Γ.Bdd fun i n => (t i).CallsOn (ans i) n :=
  h.exists_fair.imp fun _ _ fair => fair.callsOn

theorem small : Small Γ β fun i => (t i).CanReturn (ans i) := (Feas.small h).mono fun _ _ => h.out_text.2

theorem asks : Γ.Bdd fun i K => ∀ q, (t i).Asked (ans i) q → (InterfaceCode.q q).size ≤ K :=
  (Feas.asks h).imp fun i _ asks _ o =>
    have ⟨_, fair⟩ := h.fair_at i; (Nat.le_add_left ..).trans (asks _ (fair.text_asked o))

/-- The configurations between the messages. -/
theorem plays : ∃ᵈ c, ∃ T, PBd Γ T ∧ ∀ i k, Plays (ans i) k (T i) (Γ.inp i) (c ⫶ k) (t i) := by
  obtain ⟨c, K, L, Z, hK, hL, -, sim⟩ := Feas.simY h
  obtain ⟨E, hE, events⟩ := Feas.events h
  refine ⟨comp (.pair (quote toHost) .id) c, _,
    (PBd.const 11).add ((hK.add ((hL.add (.const 1)).mul hE)).mul (.const 30)), fun i k => Plays.via
      ((h.unfolds i).played (played_asking _ k _) (sim i) (events i) le_rfl (fun a t e => ?_) _ rfl)
      ((Eval.quote.pair .id).mono (by omega : _ ≤ 10))⟩
  induction t using coin_induction with
  | ret => cases e; exact .ret .refl
  | ask => cases e
  | coin => cases (asking_coin _).symm.trans e
  | other _ _ o => cases (asking_other _ o).symm.trans e

/-- The space is bounded if the answers are small. -/
theorem brisk_text
    (hs : Small (Γ.query S fun i => (t i).Asked (ans i)) (fun p => (S p.1).Answer p.2.1) fun p => ans p.1 p.2.1) :
    Brisk Γ (fun i => (ans i).coins) fun i => (t i).text :=
  have ⟨_, hz, short⟩ := hs
  have ⟨_, hz, le⟩ := hz.of_ext h.asks
  Brisk.of_plays h.plays h.exists_fair h.small h.asks hz fun i q o a ha =>
    .inr ((short ⟨i, q, o⟩ a ha).trans (le i q o))

theorem le {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) : Runs Δ (fun j => ans (φ j)) fun j => t (φ j) := Feas.le h hφ

theorem byType (hs : Small Γ β fun _ _ => True) : Runs Γ ans t := Feas.byType hs h

/-- Other answers, which are among the old ones for the queries that occur. -/
theorem anti_asked {ans₁ : ∀ i, AllowedAnswers (S i)}
    (e : ∀ i q, (t i).Asked (ans₁ i) q → ∀ a, ans₁ i q a → ans i q a) : Runs Γ ans₁ t := by
  obtain ⟨c, K, L, Z, hK, hL, hZ, sim⟩ := Feas.simY h
  obtain ⟨n, hn, fair⟩ := h.exists_fair
  obtain ⟨m, hm, asks⟩ := Feas.asks h
  replace fair i := (fair i).anti_asked (e i)
  have fewer i q (o : (t i).text.Asked (ans₁ i).coins q) a (ha : (ans₁ i).coins q a) : (ans i).coins q a := by
    obtain rfl | ⟨q, rfl, asked⟩ := (fair i).asked_text o
    exacts [trivial, e i q asked a ha]
  have events i := (fair i).events_text
  exact (Feas.of_events hK hL hZ (fun i => (sim i).anti_asked (fewer i))
    ((Feas.small h).mono fun i => (mono_of_asked_both fun q o _ => fewer i q o).1) hm
    (fun i q o => asks i q ((mono_of_asked_both fun _ o _ => fewer i _ o).2 q o)) events).brisk ⟨n, hn, events⟩

theorem anti {ans₁ : ∀ i, AllowedAnswers (S i)} (e : ∀ i q a, ans₁ i q a → ans i q a) : Runs Γ ans₁ t :=
  h.anti_asked fun i q _ => e i q

end

theorem cond {c : Γ.ι → BinaryTree} (hc : Computes Γ c) (hR : TellsApart c R R')
    (h : Runs (Γ.sub R) (fun p => ans p.1) fun p => t p.1) (h' : Runs (Γ.sub R') (fun p => ans p.1) fun p => t p.1) :
    Runs Γ ans t := Feas.cond hc hR h h'

local_rules Runs

theorem ret {a : ∀ i, β i} (h : Poly Γ a) : Runs Γ ans fun i => .ret (a i) := Feas.pure h

/-- The answer to the call for one coin is read. -/
private theorem coin {n : Γ.ι → ℕ} (one : ∀ i, n i = 1) : @Brisk Γ .any _ _ _ _ (fun i => (ans i).coins)
    fun i => Alg.ask (S := coinSig ⊞ S i) (.inl (n i)) := by
  obtain rfl : n = fun _ => 1 := funext one
  refine .ask (.const _) (.of_le (.const 6) fun _ (a : Fin 1 → Bool) _ => ?_)
  change ((nil ⫶ enc (a 0)) ⫶ nil).size ≤ 6
  cases a 0 <;> simp

theorem fair : Runs Γ ans fun _ => lift fair :=
  ((coin fun _ => rfl).bind (k := fun _ (ω : Fin 1 → Bool) => .pure (ω 0))
    (.pure (PolyT.congr Poly.var.hd.tl fun _ => rfl))).congr fun _ => (text_draw .ret).symm

theorem query {q : ∀ i, (S i).Query} (h : PolyT Γ fun i => InterfaceCode.q (q i))
    (hs : Small Γ (fun i => (S i).Answer (q i)) fun i => ans i (q i)) : Runs Γ ans fun i => query (q i) :=
  (Feas.ask (S := fun i => coinSig ⊞ S i) (ans := fun i => (ans i).coins) (q := fun i => .inr (q i))
    ((PolyT.const (nil ⫶ nil)).cons h) hs).bind (k := fun _ => .pure) (.pure .var)

theorem bind {u : ∀ i, Process (S i) (α i)} {k : ∀ p : (Γ.ext α P).ι, Process (S p.1) (β p.1)}
    {k' : ∀ i, α i → Process (S i) (β i)} (h : Runs Γ ans u) (hP : ∀ i a, (u i).CanReturn (ans i) a → P i a)
    (hk : Runs (Γ.ext α P) (fun p => ans p.1) k) (e : ∀ i a ha, k' i a = k ⟨i, a, ha⟩) :
    Runs Γ ans fun i => (u i).bind (k' i) := by
  replace hk : Runs (Γ.ext α fun i => (u i).text.Out (ans i).coins) (fun p => ans p.1) fun p => k' p.1 p.2.1 :=
    (hk.le (.extMono fun _ _ o => hP _ _ (h.out_text.1 o))).congr fun _ => (e ..).symm
  exact of_rounds (Feas.bind (k := fun i a => (k' i a).text) h hk)
    ⟨_, .const 0, fun i _ => h.rounds i fun a o => hk.rounds ⟨i, a, o⟩ fun _ _ => zero_le⟩ fun i =>
      asking_bind .. ▸ (h.unfolds i).bind fun a o => hk.unfolds ⟨i, a, o⟩

theorem map {u : ∀ i, Process (S i) (α i)} {f : ∀ i, α i → β i} (h : Runs Γ ans u)
    (hf : Poly (Γ.ext α fun i => (u i).CanReturn (ans i)) fun p => f p.1 p.2.1) :
    Runs Γ ans fun i => (u i).bind fun a => .ret (f i a) := h.bind (fun _ _ => id) (ret hf) fun _ _ _ => rfl

/-- A loop whose states are small. -/
theorem foldlM {l : ∀ i, List (α i)} {f : ∀ i, σ i → α i → Process (S i) (σ i)} {s : ∀ i, σ i}
    (I : ∀ i, List (α i) → σ i → Prop) (hl : Poly Γ l) (hs : Poly Γ s) (h₀ : ∀ i, I i [] (s i))
    (hI : ∀ i u a v x, l i = u ++ a :: v → I i u x → ∀ y, (f i x a).CanReturn (ans i) y → I i (u ++ [a]) y)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ I i u x)
    (hf : Runs (Γ.ext (fun i => α i × σ i) fun i p => ∃ u v, l i = u ++ p.1 :: v ∧ I i u p.2) (fun p => ans p.1)
      fun p => f p.1 p.2.1.2 p.2.1.1) : Runs Γ ans fun i => (l i).foldlM (f i) (s i) := by
  have kept i u a v x (e : l i = u ++ a :: v) (hx : I i u x) : (f i x a).text.Sure (ans i).coins (I i (u ++ [a])) :=
    fun y o => hI i u a v x e hx y ((hf.out_text (i := ⟨i, (a, x), u, v, e, hx⟩)).1 o)
  refine of_rounds (Feas.forEach (f := fun i a x => (f i x a).text) I h₀ kept small hl hs hf)
    ⟨_, (PBd.length hl).add (.const 1), fun i τ => (wp_forEach_le (T := 0) (good_on _ 0) (I i) (h₀ i) (kept i)
      fun u a v x e hx => hf.rounds ⟨i, (a, x), u, v, e, hx⟩ fun _ _ => le_rfl).trans_eq (by push_cast; ring)⟩
    fun i => ?_
  rw [hom_asking.foldlM]
  refine .forEach (fun v x => ∃ u, l i = u ++ v ∧ I i u x) ⟨[], rfl, h₀ i⟩ fun a v x ⟨u, e, hx⟩ => ?_
  exact ⟨hf.unfolds ⟨i, (a, x), u, v, e, hx⟩, fun y o => ⟨_, by simp [e], kept i u a v x e hx y o⟩⟩

theorem iter {f : ∀ i, ℕ → σ i → Process (S i) (σ i)} {s : ∀ i, σ i} {n : Γ.ι → ℕ} (I : ∀ i, ℕ → σ i → Prop)
    (hn : PolyU Γ n) (hs : Poly Γ s) (h₀ : ∀ i, I i 0 (s i))
    (hI : ∀ i j x, j < n i → I i j x → ∀ y, (f i j x).CanReturn (ans i) y → I i (j + 1) y)
    (small : Small Γ σ fun i x => ∃ j ≤ n i, I i j x)
    (hf : Runs (Γ.ext (fun i => UnaryNumber × σ i) fun i p => p.1.n < n i ∧ I i p.1.n p.2) (fun p => ans p.1)
      fun p => f p.1 p.2.1.1.n p.2.1.2) : Runs Γ ans fun i => Process.iter (f i) (s i) (n i) := by
  have place {i} {u : List ℕ} {j v} (e : List.range (n i) = u ++ j :: v) : u.length = j ∧ j < n i :=
    ⟨by simpa [e] using (List.getElem_range (n := n i) (j := u.length) (by simp [e])).symm,
      List.mem_range.1 (by simp [e])⟩
  let Θ := Γ.ext (fun i => ℕ × σ i) fun i p => ∃ u v, List.range (n i) = u ++ p.1 :: v ∧ I i u.length p.2
  have valid (p : Θ.ι) : p.2.1.1 < n p.1 ∧ I p.1 p.2.1.1 p.2.1.2 :=
    p.2.2.elim fun _ h => h.elim fun _ h => ⟨(place h.1).2, (place h.1).1 ▸ h.2⟩
  have round : Poly Θ fun p => (UnaryNumber.mk p.2.1.1, p.2.1.2) :=
    .mk (PolyU.of_le Poly.var.fst hn.weaken fun p => (valid p).1.le) Poly.var.snd
  have kept i u j v x (e : List.range (n i) = u ++ j :: v) (hx : I i u.length x) y
      (o : (f i j x).CanReturn (ans i) y) : I i (u ++ [j]).length y := by
    obtain ⟨rfl, lt⟩ := place e
    simpa using hI i _ x lt hx y o
  exact (foldlM (f := fun i x j => f i j x) (fun i u => I i u.length) (Poly.list_range hn) hs h₀ kept
    (small.mono fun i x ⟨u, v, e, hx⟩ => ⟨_, by simpa using (congrArg List.length e).ge.trans' (by simp), hx⟩)
    (hf.le (Ctx.Le.refl.ext.cut round valid))).congr fun i => iter_eq_foldlM.symm

/-- Independent executions, whose outputs are collected. -/
theorem mapM {l : ∀ i, List (α i)} {f : ∀ i, α i → Process (S i) (β i)} (hl : Poly Γ l)
    (hf : Runs (Γ.ext α fun i x => x ∈ l i) (fun p => ans p.1) fun p => f p.1 p.2.1) :
    Runs Γ ans fun i => (l i).mapM (f i) := by
  refine of_rounds (Feas.mapA (f := fun i a => (f i a).text) hl hf) ⟨_, (PBd.length hl).add (.const 1), fun i τ =>
    (wp_mapA (T := 0) fun a ha => hf.rounds ⟨i, a, ha⟩ fun _ _ => le_rfl).trans_eq (by push_cast; ring)⟩ fun i => ?_
  rw [mapM_eq_foldlM, hom_asking.foldlM]
  refine .forEach (fun v _ => v ⊆ l i) (List.Subset.refl _) fun a v _ sub =>
    ⟨?_, fun _ _ => List.subset_of_cons_subset sub⟩
  exact asking_bind .. ▸ (hf.unfolds ⟨i, a, sub (.head _)⟩).map _

/-- The program is run step by step, and its queries are answered by `h`. -/
theorem sim {h : ∀ i q, σ i → Process (S' i) ((S i).Answer q × σ i)} {s : ∀ i, σ i} {ok : ∀ i, (S i).Query → Prop}
    (I : ∀ i, σ i → Prop) (ht : Runs Γ ans t) (hok : ∀ i q, (t i).Asked (ans i) q → ok i q) (hs : Poly Γ s)
    (h₀ : ∀ i, I i (s i)) (serves : ∀ i, ServesI (ans i) (ok i) (ans' i) (h i) (I i))
    (grow : ∃ m, PBd (Γ.query S ok) m ∧
      ∀ i q hq x, I i x → ∀ r, (h i q x).CanReturn (ans' i) r → leafCount r.2 ≤ leafCount x + m ⟨i, q, hq⟩)
    (hh : Runs ((Γ.query S ok).ext (fun p => σ p.1) fun p => I p.1) (fun p => ans' p.1.1) fun p =>
      h p.1.1 p.1.2.1 p.2.1) :
    Runs Γ ans' fun i => (t i).simulate (h i) (s i) := by
  obtain ⟨n, hn, fair⟩ := ht.exists_fair
  let asked i q := (t i).text.Asked (ans i).coins (.inr q)
  have put {i q} (o : asked i q) : (t i).Asked (ans i) q := by
    obtain ⟨⟨⟩⟩ | ⟨_, ⟨⟩, o⟩ := (fair i).asked_text o
    exact o
  have short : Γ.Bdd fun i K => ∀ q, asked i q → (InterfaceCode.q q).size ≤ K :=
    ht.asks.imp fun _ _ asks q o => asks q (put o)
  have valid := Ctx.Le.query_mono (Γ := Γ) fun i q (o : asked i q) => hok i q (put o)
  obtain ⟨_, hm, grow⟩ := grow
  obtain ⟨m, hm, le_m⟩ := (hm.le valid).of_ext short
  replace hh : Runs ((Γ.query S asked).ext (fun p => σ p.1) fun p => I p.1) (fun p => ans' p.1.1) fun p =>
      h p.1.1 p.1.2.1 p.2.1 := hh.le valid.under
  have after i q x (o : asked i q) (hx : I i x) r (out : (h i q x).CanReturn (ans' i) r) :
      ans i q r.1 ∧ I i r.2 ∧ leafCount r.2 ≤ leafCount x + m i :=
    have ⟨ha, kept⟩ := serves i q x (hok i q (put o)) hx r out
    ⟨ha, kept, (grow i q _ x hx r out).trans (Nat.add_le_add_left (le_m i q o) _)⟩
  have answer i q x (o : (t i).text.Asked (ans i).coins q) (hx : I i x) r
      (out : (hosting (h i) q x).Out (ans' i).coins (some r)) :
      (ans i).coins q r.1 ∧ I i r.2 ∧ leafCount r.2 ≤ leafCount x + m i := by
    obtain n | q := q
    · obtain ⟨_, -, ⟨⟩⟩ := out
      exact ⟨trivial, hx, Nat.le_add_right ..⟩
    · obtain ⟨_, -, _, out, ⟨⟩⟩ := out
      exact after i q x o hx _ ((hh.out_text (i := ⟨⟨i, q, o⟩, x, hx⟩)).1 out)
  obtain ⟨_, hT, once⟩ := hh.exists_fair
  obtain ⟨_, hT, le₁⟩ := PBd.of_ext (Γ := Γ.query S asked) (α := fun p => σ p.1)
    (P := fun p x => I p.1 x ∧ leafCount x ≤ leafCount (s p.1) + n p.1 * m p.1)
    (hT.le (Ctx.Le.refl.ext.cut .var fun p => p.2.2.1))
    (.of_le ((hs.leafCount.add (hn.mul hm)).le Ctx.Le.refl.ofQuery) fun _ _ => And.right)
  obtain ⟨T, hT, le₂⟩ := hT.of_ext short
  have whole i := (fair i).unfolds_hosted (T := T i) (h₀ i) le_rfl fun q x o hx small =>
    have o := (fair i).text_asked o
    ⟨(once ⟨⟨i, q, o⟩, x, hx⟩).mono ((le₁ ⟨i, q, o⟩ x ⟨hx, small⟩).trans (le₂ i q o)), after i q x o hx⟩
  have calls : @Feas ((Γ.query S asked).ext (fun p => σ p.1) fun p => I p.1) .free .any _ _ _ _
      (fun p => (ans' p.1.1).coins) fun p =>
        tick.bind fun _ => (h p.1.1 p.1.2.1 p.2.1).text.bind fun r => .pure (some r) :=
    .bind .tick (.bind (Feas.feas hh).weaken (.pure Poly.var.some))
  have hosted := (Feas.feas ht).hosted (h := fun i => hosting (h i)) (μ := fun _ => leafCount)
    (fun i q x o hx _ out r e => (answer i q x o hx r (e ▸ out)).imp_right And.left) h₀ hs.1 (fun _ _ _ => le_rfl)
    hs.leafCount (fun i q x o hx _ out r e => (answer i q x o hx r (e ▸ out)).2.2) (hm.mul hn)
    (fun i => (wp_le_mul_events zero_le fun _ _ => le_rfl).trans
      ((mul_le_mul_right (fair i).events_text _).trans_eq (Nat.cast_mul ..).symm))
    (.answer_cases ?coins calls)
    (by rintro i (n | q) x <;> trivial) (hn.mul (hT.add (.const 1))) fun i => (whole i).2
  case coins =>
    refine .bind (Feas.feas (coin ?_)) (.pure (Poly.var.mk Poly.var.weaken).some)
    rintro ⟨⟨i, n, o⟩, -⟩
    obtain ⟨⟨⟩⟩ | ⟨_, ⟨⟩, -⟩ := (fair i).asked_text o
    rfl
  have some i o (out : ((t i).text.hosted (hosting (h i)) (s i)).Out (ans' i).coins o) : ∃ r, o = some r :=
    have ⟨r, _, e⟩ := Process.out_bind.1 ((whole i).1.out.2 out); ⟨r, e⟩
  refine of_unfolds (hosted.bind (k := fun _ o => o.elim .stuck .pure)
    (.option_elim .var (.of_empty fun p => ?_) (.pure .var))) fun i => ?_
  · obtain ⟨_, e⟩ := some _ _ p.1.2.2
    cases e.symm.trans p.2
  · have := (whole i).1.bind (k := fun o => o.elim .stuck .pure)
      (v := fun o => o.elim ((t i).simulate (h i) (s i)).asking .ret)
      fun o out => (some i o out).elim fun _ e => e ▸ .pure _
    simpa only [bind_assoc', ret_bind, Option.elim, bind_ret] using this

/-- The same party with the first of two interfaces: its queries are passed on, and the answers are not read. -/
theorem inl {ans : ∀ i, AllowedAnswers (S i ⊞ S' i)} (ht : Runs Γ (fun i q => ans i (.inl q)) t) :
    Runs Γ ans fun i => (t i).subst fun q => .query (S := S i ⊞ S' i) (.inl q) := by
  have brisk : @Brisk Γ .any .. := ht
  obtain ⟨_, m, asks⟩ := brisk.asks
  obtain ⟨_, hE, few⟩ := brisk.events
  obtain ⟨program, -, records, -⟩ := brisk
  let widen i := Keeper.carry fun q => Alg.ask (S := coinSig ⊞ (S i ⊞ S' i)) (.inr (.inl q))
  have sure i : ∀ q, (widen i q).Sure (ans i).coins (AllowedAnswers.coins (fun q => ans i (.inl q)) q) := by
    rintro (n | q) _ <;> exact id
  refine Feas.congr (t := fun i => (t i).text.subst (widen i)) (@Feas.mk _ .brisk .any _ _ _ _ _ _ (.mark
    (F := fun v => if v.hd = nil then v else v.hd ⫶ nil ⫶ v.tl) (by build) program sure
      (by rintro _ (_ | _) <;> trivial) ?_)
    ⟨_, (PBd.const 1).add m, fun i => .subst (sure i) (asks i) ?_⟩
    (records.mono fun i => Notes.subst_asked (fun _ => id) (fun q _ => sure i q) ?_)
    ⟨_, hE, fun i _ => (wp_subst ..).trans_le (le_trans (le_of_eq ?_) (few i))⟩) fun _ => text_subst (fun _ _ => rfl) _
  · rintro i (n | q) _ _ _ _ _ h _ j k τ μ r le
    exacts [add_le_add_right (h (.inl n) j k τ μ r le) _, add_le_add_right (h (.inr (.inl q)) j k τ μ r le) _]
  · rintro (n | q) h
    exacts [.ask (S := coinSig ⊞ (S i ⊞ S' i)) (le_add_left h),
      .ask (S := coinSig ⊞ (S i ⊞ S' i)) (by change 1 + 1 + (1 + _) ≤ _; change 1 + 1 + _ ≤ _ at h; omega)]
  · rintro (n | q) - <;> exact .ask
  · exact congrArg (wp · 1 (t i).text 0) (funext fun | .inl _ | .inr _ => rfl)

/-- A party without queries, among oracles. -/
theorem silent {t : ∀ i, Process silent (β i)} (h : Runs Γ (S := fun _ => silent) (fun _ => ⊤) t) :
    Runs Γ ans fun i => (t i).subst fun q : Empty => q.elim := by
  obtain ⟨n, -, fair⟩ := h.exists_fair
  refine (Feas.subst (h := fun _ => Keeper.carry fun q : Empty => q.elim) h
    (.reply_cases (coin ?_) (.of_empty fun p => p.2.1.elim)) ?_ ?_).congr
    fun _ => text_subst (fun q : Empty => q.elim) _
  · rintro ⟨i, n, o⟩
    obtain ⟨⟨⟩⟩ | ⟨_, ⟨⟩, -⟩ := (fair i).asked_text o
    rfl
  · rintro i (n | ⟨⟨⟩⟩) - a -
    trivial
  · rintro i (n | ⟨⟨⟩⟩)
    trivial

end Cryptography.Runs

end QL
