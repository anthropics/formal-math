/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Short.Lists
import QL.Run.Inside.Basic
import QL.Run.Texts.Records
public import QL.Text.Alg.Hosted.Attempted
import QL.Text.Alg.Hosted.Growth
import QL.Text.Alg.Hosted.Shown

/-! # A feasible text whose calls are answered by a feasible host

The program of the text is run by the interpreter, which keeps the memory; calls go to the host and records are passed
on. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape

/-- The state is `(κ ⫶ x) ⫶ s`, or `nil` after the host `d` has given up. -/
private abbrev Hosts (d : BinaryTree) : BinaryTree → ℕ → Prop :=
  Interprets special (fun x v c => if c.hd.hd = nil then d ⫶ x.hd.hd ⫶ (x.hd.tl ⫶ v) ⫶ x.tl else c ⫶ v)
    (fun x _ c l r => if c.hd.hd = nil then if r.hd = nil then nil ⫶ nil ⫶ nil else (x.hd ⫶ r.tl.tl) ⫶ r.tl.hd ⫶ l
      else x ⫶ r ⫶ l)
    fun x v => if x = nil then nil ⫶ nil else (nil ⫶ nil) ⫶ v ⫶ x.tl

private theorem Hosts.simY {space : Space} {S S' : Interface} [InterfaceCode S] [InterfaceCode S'] {σ α : Type}
    [Enc σ] [Enc α] {ans : AllowedAnswers S} {ans' : AllowedAnswers S'} {t : Alg S α} {h : Host S S' σ} {I : σ → Prop}
    {μ : σ → ℕ} {c d x J : BinaryTree} {K₀ K Z L Y A z m N e : ℕ} {s : σ} (M : Hosts d J e)
    (H : SimY ans c x t K₀ K Z) (small : t.Sure ans (leafCount · ≤ z)) (hh : Serves ans t ans' h I) (hs : I s)
    (event : ∀ q s, (h q s).Event)
    (grow : ∀ q s, t.Asked ans q → I s → (h q s).Sure ans' fun o => ∀ r, o = some r → μ r.2 ≤ μ s + m)
    (calls : t.wp ((Laws.on ans).fn fun _ => m) 0 0 ≤ N) (bits : ∀ s, I s → leafCount s ≤ μ s)
    (host : ∀ q s', t.Asked ans q → I s' → μ s' ≤ μ s + N →
      SimZ ans' d ((x ⫶ InterfaceCode.q q) ⫶ enc s') (h q s') L Y ∧ (h q s').Sure ans' (leafCount · ≤ A)) :
    SimY ans' (entering J c) (x ⫶ enc s) (t.hosted h s) ((K₀ + 1) * (2 * e + 1) + 50)
      ((K + 3) * (2 * e + 1) + 2 * L + 50) (2 * Z + Y + (μ s + N) + c.size + J.size + z + A + 3 * e + 60) := by
  refine .intro fun ω W₀ κ E ρ hE hH hκ n k ν r => ?_
  let W := W₀.upTo n
  let cap := c.size + 16 * Z + z + 40
  let G := {s' // I s' ∧ μ s' ≤ μ s + N}
  let B : Inside G W J c κ x (enc s) k e cap (μ s + N) (16 * Y + ρ + A + 15 * e) :=
    { rep p _ _ _ y τ' := y = enc p.1 ∧ τ' = .nil, base := r.mono (by omega), step _ := id
      small {p} _ _ _ _ _ h := h.1 ▸ (New.size ..).mono ((bits _ p.2.1).trans p.2.2) }
  let τ := (2 * e + 1 : ℕ) * W.τ
  have more {j : ℕ} (le : j ≤ 2 * e + 1) : j * W.τ ≤ τ := mul_le_mul_left (Nat.cast_le.2 le) _
  let V : Tape.World _ :=
    { B.world M special_eq_nil τ (more (by omega)) with
      marking := W.marking.beside _, stamp := nofun
      note _ _ _ _ _ fits cheap := Inside.note M {} (fun _ _ => id)
        (le_self_add.trans fits) (Nat.cast_le.1 cheap) }
  let _ := W.marking
  let g (o : Option (α × σ)) ν := τ + W₀.T n (enc o) k .nil ν
  let E₁ : FnT S (G × ω) := fun q f p => ⨅ _ : t.Asked ans q, (2 * τ + L * W.τ) +
    (h q p.1.1).wp (E.price (L * W.τ)) (L * W.τ)
    (fun o ν => o.elim (g none ν) fun r => ⨅ (s' : G) (_ : s'.1 = r.2), f r.1 (s', ν)) p.2
  have good : E₁.Good ans := .of_apply fun q u u' b le p => by
    simp only [E₁, ENNReal.add_iInf]
    refine iInf_mono fun o => (add_le_add_right (wp_le_add_apply (c := b) (hE.price _) ?_ p.2) _).trans_eq
      (add_left_comm ..)
    rintro (_ | r) out ν
    · exact le_add_self
    · simp only [Option.elim, ENNReal.add_iInf]
      exact iInf₂_mono fun _ _ => le _ (hh q _ o p.1.2.1 _ out r rfl).1 _
  have last {j v l ν} : W.T j v l .nil ν ≤ W₀.T n v l .nil ν :=
    monotone_nat_of_le_succ (W₀.mono · v l _ ν) (min_le_right ..)
  have answers : V.Answers circ E₁ 0 := fun q j l σ p fits => le_iInf fun o => by
    obtain ⟨run, short⟩ := host q _ o p.1.2.1 p.1.2.2
    have cost y : e * W.τ + (L * W.τ + (τ + y)) ≤ 2 * τ + L * W.τ + y :=
      (add_le_add_left (more (by omega)) _).trans_eq (by ring)
    refine (Inside.hand M (by decide) (by decide) fits.fits ?_).trans (cost _)
    rintro _ _ R ⟨rfl, rfl⟩ ⟨near, leave, returned, after⟩
    refine (SimY.run run (W := W) hE hH (fun q j => hκ q _) j R .nil p.2 (near.mono (by omega))).trans
      (add_le_add_right (wp_le_add_apply (hE.price _) (fun a out ν => ?_) _) _)
    have new : New x (enc a) A := (New.size ..).mono (short a out)
    obtain _ | r := a
    · exact (W.steps ((leave _).trans (M.halt ..)) (returned _ _ (28 * e) new (by omega)) (by omega) ..).trans
        (add_le_add (more (by omega)) (last.trans le_add_self))
    · simp only [Option.elim, ENNReal.add_iInf]
      refine le_iInf₂ fun s' same => (after (p := s') ⟨rfl, rfl⟩ (same ▸ rfl) fun _ => new.mono (by omega)).trans
        (add_le_add_left (more (by omega)) _)
  have run := H.run (W := V) good le_top answers n (stopC ⫶ x) .nil (⟨s, hs, le_self_add⟩, ν)
    (Inside.room_start (cap := cap) (by omega))
  let y : ℝ≥0∞ := ((K + 3) * (2 * e + 1) + 2 * L + 50 : ℕ) * W.τ
  have total : y = 50 * W.τ + τ + (K * τ + (2 * τ + L * W.τ) + L * W.τ) := by simp only [y, τ]; push_cast; ring
  have paid := wp_le_hosted hh hs grow calls (F := E₁.price (K * τ)) (y := K * τ) (g := g)
    (f := fun a => B.T n (enc a) (stopC ⫶ x) .nil) (hE.price y) (total ▸ le_add_left (le_self_add.trans le_self_add))
    (fun q o u p => (add_le_add_right (iInf_le _ o) _).trans ((add_assoc ..).ge.trans
      (((event q _).add_wp_le_apply hE _).trans (wp_price_mono_apply hE (total ▸ le_add_self) _))))
    (fun a o p => (Inside.stop M (Nat.add_le_add (le_add_left (small a o)) (by omega))
      (by rintro _ _ ⟨rfl, rfl⟩; exact last)).trans (add_le_add_left (more (by omega)) _)) ν
  refine ((congrArg (W₀.T · _ _ _ _) (min_self n)).ge.trans (Inside.start (B := B) (τ := .nil)
    (μ := (⟨s, hs, le_self_add⟩, ν)) ⟨rfl, rfl⟩)).trans ((add_le_add_right (run.trans (add_le_add_right
      (paid.trans (wp_le_add_apply (hE.price y) (fun _ _ _ => le_rfl) ν)) _)) _).trans ?_)
  rw [← add_assoc, ← add_assoc]
  have start : ((K₀ + 1) * (2 * e + 1) + 50 : ℕ) * W.τ = 50 * W.τ + K₀ * τ + τ := by simp only [τ]; push_cast; ring
  refine add_le_add_left (le_trans ?_ start.ge) _
  gcongr
  norm_num

variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
  {α σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (σ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)} {t : ∀ i, Alg (S i) (α i)}
  {h : ∀ i, Host (S i) (S' i) (σ i)} {I : ∀ i, σ i → Prop} {s : ∀ i, σ i} {m E : Γ.ι → ℕ} {space : Space}

/-- If the number of events is bounded in every execution. The memory has at most `μ` bits, a number that grows by at
most `m` in a call and by at most `B` in all calls. -/
theorem Feas.hosted {μ : ∀ i, σ i → ℕ} {B : Γ.ι → ℕ} (ht : Feas Γ ans t)
    (serves : ∀ i, Serves (ans i) (t i) (ans' i) (h i) (I i)) (h₀ : ∀ i, I i (s i))
    (hs : Computes Γ fun i => enc (s i)) (bits : ∀ i s, I i s → leafCount s ≤ μ i s)
    (hμ : PBd Γ fun i => μ i (s i)) (grow : ∀ i q s, (t i).Asked (ans i) q → I i s →
      (h i q s).Sure (ans' i) fun o => ∀ r, o = some r → μ i r.2 ≤ μ i s + m i) (hB : PBd Γ B)
    (total : ∀ i, (t i).wp ((Laws.on (ans i)).fn fun _ => m i) 0 0 ≤ B i)
    (hh : Feas ((Γ.query S fun i q => (t i).Asked (ans i) q).ext (fun p => σ p.1) fun p => I p.1)
      (fun p => ans' p.1.1) fun p => h p.1.1 p.1.2.1 p.2.1) (event : ∀ i q s, (h i q s).Event) (hE : PBd Γ E)
    (events : ∀ i, ((t i).hosted (h i) (s i)).events (.on (ans' i)) ≤ E i) :
    Brisk Γ ans' fun i => (t i).hosted (h i) (s i) := by
  obtain ⟨c, K₀, K, Z, hK₀, hK, hZ, sim⟩ := ht.simY
  obtain ⟨z, hz, small⟩ := ht.small
  have room : PBd Γ fun i => μ i (s i) + B i := hμ.add hB
  have memory : Small Γ σ fun i s' => I i s' ∧ μ i s' ≤ μ i (s i) + B i :=
    .of_le room fun i _ h => (bits i _ h.1).trans h.2
  let Δ := (Γ.query S fun i q => (t i).Asked (ans i) q).ext (fun p => σ p.1)
    fun p s' => I p.1 s' ∧ μ p.1 s' ≤ μ p.1 (s p.1) + B p.1
  replace hh := hh.le (Δ := Δ) (Ctx.Le.refl.ext.cut .var fun p => p.2.2.1)
  have bound {n : Δ.ι → ℕ} (hn : PBd Δ n) : ∃ b, PBd Γ b ∧ ∀ p, n p ≤ b p.1.1 :=
    have ⟨_, hn, le⟩ := hn.of_ext memory.weaken
    have ⟨b, hb, le'⟩ := hn.of_ext ht.asks
    ⟨b, hb, fun p => (le ..).trans (le' ..)⟩
  obtain ⟨d, _, _, hL, hY, host⟩ := hh.simZ
  obtain ⟨L, hL, steps⟩ := bound hL
  obtain ⟨Y, hY, cells⟩ := bound hY
  obtain ⟨_, hA, brief⟩ := hh.small
  obtain ⟨A, hA, size⟩ := bound hA
  obtain ⟨_, hQ, calls⟩ := hh.asks
  obtain ⟨Q, hQ, le⟩ := bound hQ
  obtain ⟨J, e, he, M⟩ : ∃ᵈ J, ∃ e, _ ∧ Hosts d J e := exists_interprets
  obtain ⟨_, _, hb, load⟩ := Computes.inp.cons hs
  have start := ((hK₀.add (.const 1)).mul (((PBd.const 2).mul (he Γ)).add (.const 1))).add (.const 50)
  have time := (((hK.add (.const 3)).mul (((PBd.const 2).mul (he Γ)).add (.const 1))).add
    ((PBd.const 2).mul hL)).add (.const 50)
  have space := ((((((((PBd.const 2).mul hZ).add hY).add room).add (.const c.size)).add (.const J.size)).add hz).add
    hA).add ((PBd.const 3).mul (he Γ)) |>.add (.const 60)
  refine (of_events ((hb.add (.const 7)).add start) time ((hb.add (.const 7)).add space) (fun i => (M.simY (sim i)
      (small i) (serves i) (h₀ i) (event i) (grow i) (total i) (bits i) fun q s' o hs' short => ?_).via (load i))
    ((Small.option (.prod ⟨z, hz, small⟩ memory)).mono fun i o out r e => ?_) hQ (fun i =>
      asks_hosted_of_le (serves i) (h₀ i) (grow i) (total i) fun q s' o hs' short =>
        (calls ⟨⟨i, q, o⟩, s', hs', short⟩).mono fun _ e => e.trans (le _)) events).brisk ⟨E, hE, events⟩
  · let p : Δ.ι := ⟨⟨i, q, o⟩, s', hs', short⟩
    exact ⟨(host p).mono (steps p) (cells p), fun a out => (brief p a out).trans (size p)⟩
  · exact (sure_hosted (serves i) (h₀ i) o out r e).imp_right
      (⟨·, size_hosted (serves i) (h₀ i) (grow i) (total i) o out r e⟩)

theorem Brisk.hosted {T : Γ.ι → ℕ} (ht : Brisk Γ ans t) (serves : ∀ i, Serves (ans i) (t i) (ans' i) (h i) (I i))
    (h₀ : ∀ i, I i (s i)) (hs : Poly Γ s) (hm : PBd Γ m) (grow : ∀ i q s, (t i).Asked (ans i) q → I i s →
      (h i q s).Sure (ans' i) fun o => ∀ r, o = some r → leafCount r.2 ≤ leafCount s + m i)
    (hh : Feas ((Γ.query S fun i q => (t i).Asked (ans i) q).ext (fun p => σ p.1) fun p => I p.1)
      (fun p => ans' p.1.1) fun p => h p.1.1 p.1.2.1 p.2.1) (event : ∀ i q s, (h i q s).Event) (hT : PBd Γ T)
    (cost : ∀ i q s, (t i).Asked (ans i) q → I i s → (h i q s).events (.on (ans' i)) ≤ T i) :
    Brisk Γ ans' fun i => (t i).hosted (h i) (s i) := by
  obtain ⟨E, hE, events⟩ := ht.events
  refine ht.feas.hosted serves h₀ hs.1 (fun _ _ _ => le_rfl) hs.leafCount grow (hm.mul hE)
    (fun i => (wp_le_mul_events zero_le fun _ _ => le_rfl).trans
      ((mul_le_mul_right (events i) _).trans_eq (Nat.cast_mul ..).symm))
    hh event ((hT.add (.const 1)).mul hE) fun i => ?_
  refine (wp_hosted_le_cost (serves i) (h₀ i) (good_on ..) (cost i)).trans ?_
  push_cast
  exact (wp_le_mul_events le_add_self fun _ _ => le_self_add).trans (mul_le_mul_right (events i) _)

/-- A budget of calls, if it bounds the number of events. -/
theorem Feas.budget {T : Γ.ι → ℕ} (ht : Feas Γ ans t) (hT : Poly Γ T)
    (hq : Feas (Γ.query S fun i q => (t i).Asked (ans i) q) (fun p => ans p.1) fun p => .ask p.2.1) (hE : PBd Γ E)
    (events : ∀ i, ((t i).budget (T i)).events (.on (ans i)) ≤ E i) : Brisk Γ ans fun i => (t i).budget (T i) := by
  have less i q n (hn : n ≤ T i) : (callsLeft q n).Sure (ans i) fun o => ∀ r, o = some r → ans i q r.1 ∧ r.2 ≤ T i := by
    rintro _ ⟨_, -, o⟩ r rfl
    split_ifs at o
    · cases o
    · obtain ⟨a, o, ⟨⟩⟩ := o
      exact ⟨o, (Nat.sub_le ..).trans hn⟩
  exact (ht.hosted (I := fun i n => n ≤ T i) (μ := fun i _ => 2 * leafCount (T i)) (fun i q n _ => less i q n)
    (fun _ => le_rfl) hT.1 (fun _ _ => leafCount_nat_mono) ((PBd.const 2).mul hT.leafCount)
    (m := fun _ => 0) (fun _ _ _ _ _ _ _ _ _ => le_rfl) (.const 0) (fun _ => by rw [Nat.cast_zero]; exact wp_zero.le)
    (Feas.tick.bind (.ite (Poly.var.weaken.eq (.const 0)) (.pure .none) (hq.weaken.weaken.weakenSub.bind
      (.pure (Poly.var.mk ((Poly.var.weaken.weakenSub.weaken).nat_sub (.const 1))).some))))
    (fun _ _ _ => trivial) hE events).bind (.pure (Poly.var.option_map (.fst .var)))

/-- A host without a memory. -/
theorem Feas.attempted [pace : Pace] {u : ∀ i, ∀ q : (S i).Query, Alg (S' i) (Option ((S i).Answer q))}
    (ht : Brisk Γ ans t)
    (hu : Brisk (Γ.query S fun i q => (t i).Asked (ans i) q) (fun p => ans' p.1) fun p => u p.1 p.2.1)
    (sure : ∀ i q, (t i).Asked (ans i) q → (u i q).Sure (ans' i) fun o => ∀ a ∈ o, ans i q a)
    (event : ∀ i q, (u i q).Event) : Feas Γ ans' fun i => (t i).attempted (u i) := by
  obtain ⟨_, hT, cost⟩ := hu.events
  obtain ⟨T, hT, le⟩ := hT.of_ext ht.asks
  have whole := (ht.hosted (m := fun _ => 0) (s := fun _ => ()) (fun i => serves_attempted (sure i)) (fun _ => trivial)
    .unit (.const 0)
    (fun _ _ _ _ _ _ _ _ _ => le_rfl) (hu.feas.weaken.bind (.pure (.option_map .var (Poly.var.mk .unit))))
    (fun i q _ => event i q) hT fun i q _ o _ => (cost ⟨i, q, o⟩).trans (Nat.cast_le.2 (le i q o))).bind
      (k := fun _ o => .pure (o.map Prod.fst)) (.pure (Poly.var.option_map (.fst .var)))
  exact whole.anyPace

end QL
