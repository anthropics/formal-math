/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Player.Stream
public import QL.Text.Alg.Ask.Task
public import QL.Run.Short.Basic
import QL.Run.Short.Lists

/-! # Algorithms that execute long circuits: steps and quantum space up to a polynomial factor -/

public section

open scoped ENNReal

namespace QL

open Alg

/-- Execute the circuit on fresh qubits and read the output off the outcome. -/
@[expose] def Stream.run {Y : Type} (J : Stream) (out : List Bool → Y) : Alg runSig Y :=
  .bind (.ask J) fun l => .pure (out l)

theorem Stream.wp_run {Y : Type} (J : Stream) (out : List Bool → Y) (p τ) (f : Y → ℝ≥0∞) :
    (J.run out).wp (runLaws.fn p) τ f = p J + ∑' y, J.law.map out y * f y :=
  Alg.wp_ask_map (S := runSig) (O := Stream.law) J out p τ f

theorem Stream.asks_run {Y : Type} {J : Stream} {out : List Bool → Y} {ans ok} (h : ok J) :
    (J.run out).Asks ans ok := .bind (.ask h) fun _ _ => .pure

theorem Feas.stream {Γ : Ctx} {Y : Γ.ι → Type} [∀ i, Enc (Y i)] {J : Γ.ι → Stream} {out : ∀ i, List Bool → Y i}
    (hJ : PolyT Γ fun i => (J i).raw) (ho : Poly (Γ.ext (fun _ => List Bool) fun _ _ => True) fun p => out p.1 p.2.1) :
    Feas Γ (fun _ => runAns) fun i => (J i).run (out i) :=
  .bind (.ask hJ (.length_le (PolyU.bd (n := fun i => (J i).b) (PolyT.hd hJ))))
    (.pure (ho.extMono fun _ _ _ => trivial))

/-- All circuits of `t i` have at most `(M i + 1) poly` operations and space `(W i + 1) poly`. -/
@[expose] def Sized (Γ : Ctx) {Y : Γ.ι → Type} (M W : Γ.ι → ℕ) (t : ∀ i, Alg runSig (Y i)) : Prop :=
  ∃ B, PBd Γ B ∧ Γ.Bdd fun i p => (t i).Asks runAns (Stream.Fits (B i) ((M i + 1) * p) ((W i + 1) * p))

theorem Sized.intro {Γ : Ctx} {Y : Γ.ι → Type} {M W p : Γ.ι → ℕ} {t : ∀ i, Alg runSig (Y i)} (hp : PBd Γ p)
    (h : ∀ i, (t i).Asks runAns (Stream.Fits (p i) ((M i + 1) * p i) ((W i + 1) * p i))) : Sized Γ M W t :=
  ⟨p, hp, p, hp, h⟩

/-- Polynomial factors are not counted. -/
theorem Sized.absorb {Γ : Ctx} {Y : Γ.ι → Type} {M W M' W' q : Γ.ι → ℕ} {t : ∀ i, Alg runSig (Y i)} (h : Sized Γ M W t)
    (hq : PBd Γ q) (hM : ∀ i, M i ≤ q i * (M' i + 1)) (hW : ∀ i, W i ≤ q i * (W' i + 1)) : Sized Γ M' W' t := by
  obtain ⟨B, hB, p, hp, h⟩ := h
  have factor {x y q p : ℕ} (h : x ≤ q * (y + 1)) : (x + 1) * p ≤ (y + 1) * ((q + 1) * p) :=
    calc _ ≤ (q * (y + 1) + (y + 1)) * p := by gcongr; omega
      _ = _ := by ring
  exact ⟨B, hB, _, (hq.add (.const 1)).mul hp, fun i => (h i).mono fun _ fits =>
    fits.mono le_rfl (factor (hM i)) (factor (hW i))⟩

/-- Every execution whose outcomes have positive probability. -/
abbrev runAll : Laws runSig := .on runLaws.ans

/-- What is small is at most `B`, the size at most `p M`, the space at most `p W`. -/
@[expose] def Stream.Under (B p : ℕ) (M W : ℝ) (J : Stream) : Prop :=
  ∃ a w : ℕ, a ≤ p * max M 0 ∧ w ≤ p * max W 0 ∧ J.Fits B a w

theorem Stream.Under.mono {B B' p p' : ℕ} {M W : ℝ} {J : Stream} (h : J.Under B p M W) (hB : B ≤ B') (hp : p ≤ p') :
    J.Under B' p' M W :=
  have ⟨a, w, ha, hw, h⟩ := h
  ⟨a, w, ha.trans (by gcongr), hw.trans (by gcongr), h.1.trans hB, h.2⟩

theorem Stream.Under.absorb {B p q : ℕ} {M W M' W' : ℝ} {J : Stream} (h : J.Under B p M W) (hM : M ≤ q * M')
    (hW : W ≤ q * W') : J.Under B (p * q) M' W' := by
  have key {x y : ℝ} (e : x ≤ q * y) : p * max x 0 ≤ (p * q : ℕ) * max y 0 := by
    rw [Nat.cast_mul, mul_assoc]
    gcongr
    exact max_le (e.trans (mul_le_mul_of_nonneg_left (le_max_left y 0) q.cast_nonneg)) (by positivity)
  obtain ⟨a, w, ha, hw, h⟩ := h
  exact ⟨a, w, ha.trans (key hM), hw.trans (key hW), h⟩

theorem Stream.Under.fits {B p : ℕ} {J : Stream} (h : J.Under B p 1 1) : J.Fits B p p :=
  have ⟨_, _, acts, cells, fits⟩ := h
  fits.mono le_rfl (by simpa using acts) (by simpa using cells)

theorem runLaws_subset (J : Stream) : runLaws J ⊆ runAll J := fun μ h _ e => ⟨μ, h, e⟩

theorem good_runAll (p) : (runAll.fn p).Good runLaws.ans := Laws.good_of (fun _ _ h => h) p

/-- One program carries out `t i`; it makes polynomially many calls and rounds (in every execution for `L = runAll`, on
average for `L = runLaws`), and its circuits have size at most `M poly` and space at most `W poly`. -/
structure Timed (Γ : Ctx) (L : Laws runSig) {β : Γ.ι → Type} [∀ i, Enc (β i)] (t : ∀ i, Alg runSig (β i))
    (M W : Γ.ι → ℝ) : Prop where
  feas : Feas Γ (fun _ => runLaws.ans) t
  events : Γ.Bdd fun i E => (t i).events L ≤ E
  fits : ∃ B, PBd Γ B ∧ Γ.Bdd fun i p => (t i).Asks runLaws.ans (Stream.Under (B i) p (M i) (W i))

/-- Polynomially many steps in every execution, and circuits of polynomial size and space. -/
abbrev Long.Prompt (Γ : Ctx) {β : Γ.ι → Type} [∀ i, Enc (β i)] (t : ∀ i, Alg runSig (β i)) : Prop :=
  Timed Γ runAll t 1 1

namespace Timed

variable {Γ : Ctx} {L : Laws runSig} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  {t : ∀ i, Alg runSig (β i)} {M W M' W' : Γ.ι → ℝ}

/-- Polynomial factors are not counted. -/
theorem absorb {p : Γ.ι → ℕ} (h : Timed Γ L t M W) (hp : PBd Γ p) (hM : ∀ i, M i ≤ p i * M' i)
    (hW : ∀ i, W i ≤ p i * W' i) :
    Timed Γ L t M' W' :=
  have ⟨_, hB, _, hq, fits⟩ := h.fits
  ⟨h.feas, h.events, _, hB, _, hq.mul hp, fun i => (fits i).mono fun _ o => o.absorb (hM i) (hW i)⟩

theorem mono (h : Timed Γ L t M W) (hM : ∀ i, M i ≤ M' i) (hW : ∀ i, W i ≤ W' i) : Timed Γ L t M' W' :=
  h.absorb (.const 1) (by simpa) (by simpa)

theorem brisk (h : Timed Γ runAll t M W) : Brisk Γ (fun _ => runLaws.ans) t := h.feas.brisk h.events

/-- The circuits that `t` executes are those of its parts `s`, which depend on a small object. -/
theorem of_parts {P : ∀ i, α i → Prop} {γ : (Γ.ext α P).ι → Type} [∀ p, Enc (γ p)] {s : ∀ p, Alg runSig (γ p)}
    (whole : Brisk Γ (fun _ => runLaws.ans) t) (parts : Timed (Γ.ext α P) L s (fun p => M p.1) fun p => W p.1)
    (small : Small Γ α P)
    (asks : ∀ i ok, (∀ a h, (s ⟨i, a, h⟩).Asks runLaws.ans ok) → (t i).Asks runLaws.ans ok) : Timed Γ runAll t M W :=
  have ⟨_, hB, _, hp, fits⟩ := parts.fits
  have ⟨_, hB, leB⟩ := hB.of_ext small
  have ⟨_, hp, lep⟩ := hp.of_ext small
  ⟨whole.feas, whole.events, _, hB, _, hp,
    fun i => asks i _ fun a h => (fits ⟨i, a, h⟩).mono fun _ under => under.mono (leB i a h) (lep i a h)⟩

/-- One bound for what is small, for the acts and for the cells. -/
theorem fits_all (h : Timed Γ L t 1 1) : Γ.Bdd fun i B => (t i).Asks runLaws.ans (Stream.Fits B B B) :=
  have ⟨_, hB, _, hp, fits⟩ := h.fits
  ⟨_, hB.max hp, fun i => (fits i).mono fun _ o => (o.mono (le_max_left ..) (le_max_right ..)).fits⟩

theorem mean (h : Timed Γ runAll t M W) : Timed Γ runLaws t M W :=
  have ⟨E, hE, le⟩ := h.events
  ⟨h.feas, ⟨E, hE, fun i => (wp_mono_laws runLaws_subset le_rfl le_rfl).trans (le i)⟩, h.fits⟩

local_rules [le, congr, cond, ite] Timed

theorem pure {a : ∀ i, β i} (h : Poly Γ a) : Timed Γ L (fun i => .pure (a i)) M W :=
  ⟨.pure h, ⟨_, .const 0, fun _ => zero_le⟩, _, .const 0, _, .const 0, fun _ => .pure⟩

theorem step {a : ∀ i, β i} (line : List ℕ) (h : Poly Γ a) : Timed Γ L (fun i => .step line (a i)) M W :=
  ⟨.step line h, ⟨_, .const 0, fun _ => zero_le⟩, _, .const 0, _, .const 0, fun _ => .step⟩

theorem bind {s : ∀ i, Alg runSig (α i)} {k : ∀ i, α i → Alg runSig (β i)} (hL : ∀ J l, L.ans J l → runLaws.ans J l)
    (hs : Timed Γ L s M W)
    (hk : Timed (Γ.ext α fun i => (s i).Out runLaws.ans) L (fun p => k p.1 p.2.1) (fun p => M p.1) fun p => W p.1) :
    Timed Γ L (fun i => (s i).bind (k i)) M W := by
  obtain ⟨_, hE, e₁⟩ := hs.events
  obtain ⟨_, hB, _, hp, f₁⟩ := hs.fits
  obtain ⟨_, hF, e₂⟩ := hk.events
  obtain ⟨_, hF, le⟩ := hF.of_ext hs.feas.small
  obtain ⟨_, hC, _, hq, f₂⟩ := hk.fits
  obtain ⟨_, hC, lC⟩ := hC.of_ext hs.feas.small
  obtain ⟨_, hq, lq⟩ := hq.of_ext hs.feas.small
  refine ⟨hs.feas.bind hk.feas, ⟨_, hF.add hE, fun i => ?_⟩, _, hB.max hC, _, hp.max hq, fun i =>
    ((f₁ i).mono fun _ o => o.mono (le_max_left ..) (le_max_left ..)).bind fun a o =>
      (f₂ ⟨i, a, o⟩).mono fun _ o' => o'.mono (le_max_of_le_right (lC i a o)) (le_max_of_le_right (lq i a o))⟩
  rw [Nat.cast_add]
  exact (wp_le_add (g := 0) ((L.good 1).mono hL) fun a o =>
    (e₂ ⟨i, a, o⟩).trans ((Nat.cast_le.2 (le i a o)).trans le_self_add)).trans (add_le_add_right (e₁ i) _)

/-- The value `a` is computed once and kept. -/
theorem step_let {line} {a : ∀ i, α i} {k : ∀ i, α i → Alg runSig (β i)} (ha : Poly Γ a)
    (hk : Timed (Γ.ext α fun i x => x = a i) L (fun p => k p.1 p.2.1) (fun p => M p.1) fun p => W p.1) :
    Timed Γ L (fun i => (Alg.step line (a i)).bind (k i)) M W :=
  have once := hk.le (Ctx.Le.refl.cut (P := fun i x => x = a i) ha fun _ => rfl)
  have ⟨_, hB, _, hp, fits⟩ := once.fits
  ⟨.step_let ha hk.feas, once.events, _, hB, _, hp, fun i => .step_bind (fits i)⟩

local_rules [step_share] Timed

theorem map {s : ∀ i, Alg runSig (α i)} {f : ∀ i, α i → β i} (hs : Timed Γ L s M W)
    (hf : Poly (Γ.ext α fun i => (s i).Out runLaws.ans) fun p => f p.1 p.2.1) :
    Timed Γ L (fun i => (s i).bind fun a => .pure (f i a)) M W :=
  have ⟨_, hB, _, hp, fits⟩ := hs.fits
  ⟨hs.feas.bind (.pure hf), hs.events, _, hB, _, hp, fun i => (fits i).bind fun _ _ => .pure⟩

/-- One step more. -/
theorem tick (h : Timed Γ L t M W) : Timed Γ L (fun i => tick.bind fun _ => t i) M W :=
  have ⟨_, hE, le⟩ := h.events
  have ⟨_, hB, _, hp, fits⟩ := h.fits
  ⟨Feas.tick.bind h.feas.weaken,
    ⟨_, (PBd.const 1).add hE, fun i => wp_tick_le.trans (by push_cast; gcongr; exact le i)⟩, _,
    hB, _, hp, fun i => .bind (fun _ o => (not_asked_tick o).elim) fun _ _ => fits i⟩

/-- Repeat until the output is not "failure". -/
theorem retry {t : ∀ i, Alg runSig (Option (β i))} (h : Timed Γ runLaws t M W)
    (half : ∀ i, (t i).prob runLaws (· = none) ≤ 1 / 2) : Timed Γ runLaws (fun i => retry (t i)) M W := by
  obtain ⟨E, hE, le⟩ := h.events
  obtain ⟨_, hB, _, hp, fits⟩ := h.fits
  refine ⟨h.feas.retry, ⟨_, (PBd.const 2).mul ((PBd.const 1).add hE), fun i => ?_⟩, _, hB, _, hp,
    fun i => (fits i).retry⟩
  refine (wp_retry_le_of_prob (y := 0) (le i) (half i) (le_of_eq ?_) fun _ _ => le_rfl).trans (add_zero _).le
  push_cast
  rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul, two_mul]

end Timed

variable {S S₁ S₂ S' : Interface} [InterfaceCode S] [InterfaceCode S₁] [InterfaceCode S₂] [InterfaceCode S']

/-- A query that satisfies `ok` is given. -/
@[expose, reducible] def Ctx.asked (S : Interface) [InterfaceCode S] (ok : S.Query → Prop)
    (parts : Parts fun q : {q // ok q} => (InterfaceCode.q q.1).size := .one _) : Ctx :=
  @Ctx.mk {q // ok q} (fun q => InterfaceCode.q q.1) (fun q => (InterfaceCode.q q.1).size) parts

/-- A query is handed over together with the object `v q` that is made from it. -/
@[expose, instance_reducible] def InterfaceCode.holding (S : Interface) [InterfaceCode S] (v : S.Query → BinaryTree) :
    InterfaceCode S :=
  ⟨fun q => InterfaceCode.q q ⫶ v q, InterfaceCode.a⟩

/-- The algorithms `t q` answer the queries that satisfy `ok`, with answers in `ans c` for some `c`, by circuits of size
at most `M q poly` and space at most `W q poly`. -/
structure Served (ok : S.Query → Prop) (ans : ℕ → AllowedAnswers S) (t : ∀ q, Alg runSig (S.Answer q))
    (M W : S.Query → ℝ)
    (parts : Parts fun q : {q // ok q} => (InterfaceCode.q q.1).size := .one _) : Prop where
  timed : Timed (.asked S ok parts) runAll (fun q => t q.1) (fun q => M q.1) fun q => W q.1
  sure : ∃ᵈ c : ℕ, ∀ q, ok q → (t q).Sure runLaws.ans (ans c q)
  event : ∀ q, (t q).Event

/-- Bounds in the parts of the size carry over to the queries that `u` asks. -/
@[expose] def Cut (Γ : Ctx) {β : Γ.ι → Type} (u : ∀ i, Alg S (β i)) (ans : AllowedAnswers S) {ok : S.Query → Prop}
    (parts : Parts fun q : {q // ok q} => (InterfaceCode.q q.1).size) : Prop :=
  ∀ (P : Γ.ι → S.Query → Prop) (v : ∀ i q, P i q → ok q), (∀ i q, P i q → (u i).Asked ans q) →
    (Γ.query (fun _ => S) P).Le (.asked S ok parts) fun x => ⟨x.2.1, v _ _ x.2.2⟩

theorem Cut.whole {Γ : Ctx} {β : Γ.ι → Type} {u : ∀ i, Alg S (β i)} {ans : AllowedAnswers S} {ok : S.Query → Prop}
    {parts : Parts fun q : {q // ok q} => (InterfaceCode.q q.1).size} : Cut Γ u ans parts := fun _ _ _ =>
  .of_sz Computes.inp.tl Poly.query.leafCount

/-- The algorithms `t q` answer the queries `asked i` within bounds that are polynomial in the sizes of `Γ`. -/
structure ServedIn (Γ : Ctx) (asked : Γ.ι → S.Query → Prop) (t : ∀ q, Alg runSig (S.Answer q)) (M W : S.Query → ℝ) :
    Prop where
  feas : Feas (Γ.query (fun _ => S) asked) (fun _ => runLaws.ans) fun x => t x.2.1
  events : Γ.Bdd fun i E => ∀ q, asked i q → (t q).events runAll ≤ E
  fits : ∃ B, PBd Γ B ∧ Γ.Bdd fun i p => ∀ q, asked i q → (t q).Asks runLaws.ans (Stream.Under (B i) p (M q) (W q))

/-- Short queries are answered within bounds that do not depend on the query. -/
theorem Timed.servedIn {Γ : Ctx} {asked : Γ.ι → S.Query → Prop} {t : ∀ q, Alg runSig (S.Answer q)} {M W : S.Query → ℝ}
    (h : Timed (Γ.query (fun _ => S) asked) runAll (fun x => t x.2.1) (fun x => M x.2.1) fun x => W x.2.1)
    (short : Γ.Bdd fun i m => ∀ q, asked i q → (InterfaceCode.q q).size ≤ m) : ServedIn Γ asked t M W := by
  obtain ⟨_, hE, e⟩ := h.events
  obtain ⟨_, hE, lE⟩ := hE.of_ext short
  obtain ⟨_, hB, _, hp, fits⟩ := h.fits
  obtain ⟨_, hB, lB⟩ := hB.of_ext short
  obtain ⟨_, hp, lp⟩ := hp.of_ext short
  exact ⟨h.feas, ⟨_, hE, fun i q o => (e ⟨i, q, o⟩).trans (Nat.cast_le.2 (lE i q o))⟩, _, hB, _, hp,
    fun i q o => (fits ⟨i, q, o⟩).mono fun _ under => under.mono (lB i q o) (lp i q o)⟩

/-- One call. -/
theorem ServedIn.call {Γ : Ctx} {asked : Γ.ι → S.Query → Prop} {t : ∀ q, Alg runSig (S.Answer q)} {M W : S.Query → ℝ}
    (h : ServedIn Γ asked t M W) {q : Γ.ι → S.Query} (hq : PolyT Γ fun i => InterfaceCode.q (q i))
    (v : ∀ i, asked i (q i)) :
    Timed Γ runAll (fun i => t (q i)) (fun i => M (q i)) fun i => W (q i) :=
  have ⟨_, hE, events⟩ := h.events
  have ⟨_, hB, _, hp, fits⟩ := h.fits
  ⟨h.feas.le (Ctx.Le.refl.cutQuery hq v), ⟨_, hE, fun i => events i _ (v i)⟩,
    _, hB, _, hp, fun i => fits i _ (v i)⟩

/-- Each kind of queries is answered within its own bounds. -/
theorem ServedIn.add {Γ : Ctx} {asked : Γ.ι → (S₁ ⊞ S₂).Query → Prop} {t₁ t₂ M₁ M₂ W₁ W₂}
    (h₁ : ServedIn (S := S₁) Γ (fun i q => asked i (.inl q)) t₁ M₁ W₁)
    (h₂ : ServedIn (S := S₂) Γ (fun i q => asked i (.inr q)) t₂ M₂ W₂) :
    ServedIn Γ asked (either t₁ t₂) (Sum.elim M₁ M₂) (Sum.elim W₁ W₂) := by
  obtain ⟨_, hE, e₁⟩ := h₁.events
  obtain ⟨_, hF, e₂⟩ := h₂.events
  obtain ⟨_, hB, _, hp, f₁⟩ := h₁.fits
  obtain ⟨_, hC, _, hq, f₂⟩ := h₂.fits
  refine ⟨@Feas.query_add Γ (fun _ => S₁) (fun _ => S₂) (fun _ => runSig) _ _ (fun _ => inferInstance)
    (fun _ => runLaws.ans) _ _ asked (fun _ => either t₁ t₂) h₁.feas h₂.feas, ⟨_, hE.max hF, ?_⟩, _, hB.max hC, _,
    hp.max hq, ?_⟩
  · rintro i (q | q) o
    exacts [(e₁ i q o).trans (Nat.cast_le.2 (le_max_left ..)), (e₂ i q o).trans (Nat.cast_le.2 (le_max_right ..))]
  · rintro i (q | q) o
    · exact (f₁ i q o).mono fun _ under => under.mono (le_max_left ..) (le_max_left ..)
    · exact (f₂ i q o).mono fun _ under => under.mono (le_max_right ..) (le_max_right ..)

namespace Served

variable {ok : S.Query → Prop} {ans : ℕ → AllowedAnswers S} {t : ∀ q, Alg runSig (S.Answer q)} {M W : S.Query → ℝ}
  {parts : Parts fun q : {q // ok q} => (InterfaceCode.q q.1).size}

/-- Fewer queries, more answers, larger bounds. -/
theorem mono {ok' : S.Query → Prop} {ans' : ℕ → AllowedAnswers S} {M' W' : S.Query → ℝ} (h : Served ok ans t M W parts)
    (hq : ∀ q, ok' q → ok q) (ha : ∀ c, ∃ᵈ c', ∀ q a, ok' q → ans c q a → ans' c' q a)
    (hM : ∀ q, ok' q → M q ≤ M' q) (hW : ∀ q, ok' q → W q ≤ W' q) : Served ok' ans' t M' W' :=
  have ⟨c, hc⟩ := h.sure
  have ⟨c', ha⟩ := ha c
  ⟨(Timed.le (Γ := .asked S ok parts) (Δ := .asked S ok') (φ := fun q => ⟨q.1, hq _ q.2⟩) h.timed
    (.of_sz .inp .sz)).mono (fun q => hM _ q.2) fun q => hW _ q.2,
    ⟨c', fun q v => (hc q (hq q v)).mono fun a => ha q a v⟩, h.event⟩

variable {Γ : Ctx}

/-- One call. -/
theorem call (h : Served ok ans t M W parts) {q : Γ.ι → S.Query} (hq : PolyT Γ fun i => InterfaceCode.q (q i))
    (v : ∀ i, ok (q i)) (cut : Γ.Le (.asked S ok parts) fun i => ⟨q i, v i⟩ := .of_sz hq.1 hq.2) :
    Timed Γ runAll (fun i => t (q i)) (fun i => M (q i)) fun i => W (q i) :=
  Timed.le (Γ := .asked S ok parts) (φ := fun i => ⟨q i, v i⟩) h.timed cut

/-- Short queries are answered quickly. -/
theorem servedIn {asked : Γ.ι → S.Query → Prop} (h : Served ok ans t M W parts) (v : ∀ i q, asked i q → ok q)
    (short : Γ.Bdd fun i m => ∀ q, asked i q → (InterfaceCode.q q).size ≤ m)
    (cut : (Γ.query (fun _ => S) asked).Le (.asked S ok parts) fun x => ⟨x.2.1, v _ _ x.2.2⟩) :
    ServedIn Γ asked t M W :=
  (Timed.le (Γ := .asked S ok parts) h.timed cut).servedIn short

/-- The same when only the bound for the length of the queries counts. -/
theorem servedIn_of_le {asked : Γ.ι → S.Query → Prop} {m : Γ.ι → ℕ} (h : Served ok ans t M W parts)
    (v : ∀ i q, asked i q → ok q) (hm : PBd Γ m) (short : ∀ i q, asked i q → (InterfaceCode.q q).size ≤ m i) :
    ServedIn Γ asked t M W :=
  h.servedIn v ⟨m, hm, short⟩ (.of_sz Computes.inp.tl
    (hm.weaken.of_le fun x => short _ _ x.2.2))

/-- Two kinds of queries; `c` is the number of the pair of the two indices. -/
theorem add {ok₁ ok₂ ans₁ ans₂ t₁ t₂ M₁ M₂ W₁ W₂ p₁ p₂} (h₁ : Served (S := S₁) ok₁ ans₁ t₁ M₁ W₁ p₁)
    (h₂ : Served (S := S₂) ok₂ ans₂ t₂ M₂ W₂ p₂) : Served (S := S₁ ⊞ S₂) (Sum.elim ok₁ ok₂)
      (fun c => (ans₁ c.unpair.1).add (ans₂ c.unpair.2)) (either t₁ t₂) (Sum.elim M₁ M₂) (Sum.elim W₁ W₂) := by
  obtain ⟨c₁, s₁⟩ := h₁.sure
  obtain ⟨c₂, s₂⟩ := h₂.sure
  let Γ := Ctx.asked (S₁ ⊞ S₂) (Sum.elim ok₁ ok₂)
  have valid (i : Γ.ι) q (e : i.1 = q) : Sum.elim ok₁ ok₂ q := e ▸ i.2
  have short (i : Γ.ι) q (e : i.1 = q) : (InterfaceCode.q q).size ≤ Γ.sz i :=
    (congrArg (InterfaceCode.q · |>.size) e).ge
  have left := h₁.servedIn_of_le (fun i q => valid i (.inl q)) .sz fun i q e => (Nat.le_add_left ..).trans (short i _ e)
  have right := h₂.servedIn_of_le (fun i q => valid i (.inr q)) .sz
    fun i q e => (Nat.le_add_left ..).trans (short i _ e)
  refine ⟨(ServedIn.add (Γ := Γ) (asked := fun i q => i.1 = q) left right).call ⟨.inp, .sz⟩ fun _ => rfl,
    ⟨c₁.pair c₂, ?_⟩, Event.either h₁.event h₂.event⟩
  rw [Nat.unpair_pair]
  rintro (q | q)
  exacts [s₁ q, s₂ q]

end Served

/-- The calls of a text are answered; the number of calls and rounds grows by a polynomial factor. -/
private theorem ServedIn.subst_parts {ok : S.Query → Prop} {ans ans₀ : AllowedAnswers S}
    {t : ∀ q, Alg runSig (S.Answer q)} {M W : S.Query → ℝ} {Γ : Ctx} {M' W' : Γ.ι → ℝ} {β : Γ.ι → Type} [∀ i, Enc (β i)]
    {u : ∀ i, Alg S (β i)} {L : Laws S} {L' : Laws runSig} {p : Γ.ι → ℕ}
    (h : ServedIn Γ (fun i => (u i).Asked ans) t M W) (keeps : ∀ q, ok q → (t q).Sure runLaws.ans (ans q))
    (event : ∀ q, (t q).Event) (hL' : ∀ J, L' J ⊆ runAll J) (hL : ∀ q a, L.ans q a → ans₀ q a)
    (law : ∀ q, ok q → ∀ f, (t q).wp (L'.fn 0) 0 f ≤ L.fn 0 q f) (sub : ∀ q a, ans q a → ans₀ q a)
    (hu : Feas Γ (fun _ => ans) u) (hp : PBd Γ p)
    (asks : ∀ i, (u i).Asks ans₀ fun q => ok q ∧ M q ≤ p i * M' i ∧ W q ≤ p i * W' i) :
    Feas Γ (fun _ => runLaws.ans) (fun i => (u i).subst t) ∧
      (Γ.Bdd fun i T => ((u i).subst t).events L' ≤ T * (u i).events L) ∧
      ∃ B, PBd Γ B ∧ Γ.Bdd fun i p' => ((u i).subst t).Asks runLaws.ans (Stream.Under (B i) p' (M' i) (W' i)) := by
  have allowed i q (o : (u i).Asked ans q) := asks i q (o.mono sub)
  have sure i q o := keeps q (allowed i q o).1
  obtain ⟨T, hT, e⟩ := h.events
  obtain ⟨_, hB, _, hf, fits⟩ := h.fits
  refine ⟨hu.subst h.feas sure fun _ => event, ⟨_, hT.add (.const 1), fun i => ?_⟩, _, hB, _, hf.mul hp,
    fun i => .subst_asked (sure i) fun q o => (fits i q o).mono fun _ under =>
      have ⟨_, size, space⟩ := allowed i q o
      under.absorb size space⟩
  have good : (L'.fn 0).Good runLaws.ans := Laws.good_of (fun J _ h => hL' J h) 0
  rw [Alg.events, wp_subst]
  calc _ ≤ (u i).wp (Fn.price (fun q => (t q).wp (L'.fn 0) 0) (T i)) 1 0 :=
        wp_mono_fn ((good.subst t).price _) le_rfl fun q o f => wp_le_cost_add.trans (add_le_add_left
          ((wp_mono_laws hL' le_rfl le_rfl).trans (e i q ((mono_of_asked (sure i)).2 q o))) _)
    _ ≤ (T i + 1) * (u i).events L := wp_le_mul ((L.good _).mono hL) (by simp) fun q o f =>
        add_le_add (by simp) ((law q (asks i q o).1 f).trans_eq (zero_add _))
    _ = _ := by push_cast; rfl

namespace Served

variable {ok : S.Query → Prop} {ans : ℕ → AllowedAnswers S} {t : ∀ q, Alg runSig (S.Answer q)} {M W : S.Query → ℝ}
  {parts : Parts fun q : {q // ok q} => (InterfaceCode.q q.1).size} {Γ : Ctx} {M' W' : Γ.ι → ℝ}

/-- The same for a server of all valid queries. -/
theorem subst_parts {β : Γ.ι → Type} [∀ i, Enc (β i)] {u : ∀ i, Alg S (β i)} {ans₀ : AllowedAnswers S} {L : Laws S}
    {L' : Laws runSig} {p : Γ.ι → ℕ} (h : Served ok ans t M W parts) (hL' : ∀ J, L' J ⊆ runAll J)
    (hL : ∀ q a, L.ans q a → ans₀ q a) (law : ∀ q, ok q → ∀ f, (t q).wp (L'.fn 0) 0 f ≤ L.fn 0 q f)
    (sub : ∀ c q a, ans c q a → ans₀ q a) (feas : ∀ c, Feas Γ (fun _ => ans c) u) (hp : PBd Γ p)
    (asks : ∀ i, (u i).Asks ans₀ fun q => ok q ∧ M q ≤ p i * M' i ∧ W q ≤ p i * W' i)
    (cut : Cut Γ u ans₀ parts := .whole) :
    Feas Γ (fun _ => runLaws.ans) (fun i => (u i).subst t) ∧
      (Γ.Bdd fun i T => ((u i).subst t).events L' ≤ T * (u i).events L) ∧
      ∃ B, PBd Γ B ∧ Γ.Bdd fun i p' => ((u i).subst t).Asks runLaws.ans (Stream.Under (B i) p' (M' i) (W' i)) := by
  obtain ⟨c, hc⟩ := h.sure
  have hu := feas c
  have valid i q (o : (u i).Asked (ans c) q) := (asks i q (o.mono (sub c))).1
  exact (h.servedIn valid hu.asks (cut _ valid fun _ _ o => o.mono (sub c))).subst_parts hc h.event hL' hL law (sub c)
    hu hp asks

private theorem subst_laws {β : Γ.ι → Type} [∀ i, Enc (β i)] {u : ∀ i, Alg S (β i)} {ans₀ : AllowedAnswers S}
    {L : Laws S} {L' : Laws runSig} {E p : Γ.ι → ℕ} (h : Served ok ans t M W parts) (hL' : ∀ J, L' J ⊆ runAll J)
    (hL : ∀ q a, L.ans q a → ans₀ q a) (law : ∀ q, ok q → ∀ f, (t q).wp (L'.fn 0) 0 f ≤ L.fn 0 q f)
    (sub : ∀ c q a, ans c q a → ans₀ q a) (feas : ∀ c, Feas Γ (fun _ => ans c) u) (hE : PBd Γ E)
    (events : ∀ i, (u i).events L ≤ E i) (hp : PBd Γ p)
    (asks : ∀ i, (u i).Asks ans₀ fun q => ok q ∧ M q ≤ p i * M' i ∧ W q ≤ p i * W' i)
    (cut : Cut Γ u ans₀ parts := .whole) :
    Timed Γ L' (fun i => (u i).subst t) M' W' :=
  have ⟨h₁, ⟨_, hT, le⟩, h₃⟩ := h.subst_parts hL' hL law sub feas hp asks cut
  ⟨h₁, ⟨_, hT.mul hE, fun i => (le i).trans (by push_cast; gcongr; exact events i)⟩, h₃⟩

/-- The calls of a text `u` are answered. `ans₀` contains all `ans c`; `E` bounds the calls and rounds of `u` in every
execution. -/
theorem subst {β : Γ.ι → Type} [∀ i, Enc (β i)] {u : ∀ i, Alg S (β i)} {ans₀ : AllowedAnswers S} {E p : Γ.ι → ℕ}
    (h : Served ok ans t M W parts) (sub : ∀ c q a, ans c q a → ans₀ q a) (feas : ∀ c, Feas Γ (fun _ => ans c) u)
    (hE : PBd Γ E) (events : ∀ i, (u i).events (.on ans₀) ≤ E i) (hp : PBd Γ p)
    (asks : ∀ i, (u i).Asks ans₀ fun q => ok q ∧ M q ≤ p i * M' i ∧ W q ≤ p i * W' i)
    (cut : Cut Γ u ans₀ parts := .whole) :
    Timed Γ runAll (fun i => (u i).subst t) M' W' :=
  h.subst_laws (fun _ => le_rfl) (fun _ a ⟨_, h, e⟩ => h a e) (fun q v => have ⟨c, hc⟩ := h.sure
    wp_le_on (h := t) (T := 0) (good_runAll 0) ((hc q v).mono (sub c q)) wp_zero.le) sub feas hE events hp asks cut

/-- The same for a Las Vegas text: `E` bounds the expected number of calls and rounds for the laws `L`. -/
theorem subst_mean {β : Γ.ι → Type} [∀ i, Enc (β i)] {u : ∀ i, Alg S (β i)} {ans₀ : AllowedAnswers S} {L : Laws S}
    {E p : Γ.ι → ℕ} (h : Served ok ans t M W parts) (ref : StandsFor runLaws.ans runLaws t ans₀ L ok)
    (sub : ∀ c q a, ans c q a → ans₀ q a) (feas : ∀ c, Feas Γ (fun _ => ans c) u) (hE : PBd Γ E)
    (events : ∀ i, (u i).events L ≤ E i) (hp : PBd Γ p)
    (asks : ∀ i, (u i).Asks ans₀ fun q => ok q ∧ M q ≤ p i * M' i ∧ W q ≤ p i * W' i)
    (cut : Cut Γ u ans₀ parts := .whole) :
    Timed Γ runLaws (fun i => (u i).subst t) M' W' :=
  h.subst_laws runLaws_subset ref.laws ref.wp sub feas hE events hp asks cut

variable {ok₁ ok₂ ans₁ ans₂ t₁ t₂ M₁ M₂ W₁ W₂ p₁ p₂} {β : Γ.ι → Type} [∀ i, Enc (β i)] {u : ∀ i, Alg (S₁ ⊞ S₂) (β i)}
  {ans₀ : AllowedAnswers (S₁ ⊞ S₂)} {E p m : Γ.ι → ℕ}
  (h₁ : Served (S := S₁) ok₁ ans₁ t₁ M₁ W₁ p₁) (h₂ : Served (S := S₂) ok₂ ans₂ t₂ M₂ W₂ p₂)
  (sub : ∀ c₁ c₂ q a, (ans₁ c₁).add (ans₂ c₂) q a → ans₀ q a)
  (feas : ∀ c₁ c₂, Feas Γ (fun _ => (ans₁ c₁).add (ans₂ c₂)) u)
include h₁ h₂ sub feas

/-- Two kinds of queries, those of the first kind being short: a slow algorithm `t₁` is not charged for the length of
the queries to `t₂`. -/
theorem exists_servedIn_add (valid : ∀ i, (u i).Asks ans₀ (Sum.elim ok₁ ok₂)) (hm : PBd Γ m)
    (short : ∀ i q, (u i).Asked ans₀ (.inl q) → (InterfaceCode.q q).size ≤ m i) :
    ∃ ans : AllowedAnswers (S₁ ⊞ S₂), (∀ q a, ans q a → ans₀ q a) ∧ Feas Γ (fun _ => ans) u ∧
      ServedIn Γ (fun i => (u i).Asked ans) (either t₁ t₂) (Sum.elim M₁ M₂) (Sum.elim W₁ W₂) ∧
      ∀ q, Sum.elim ok₁ ok₂ q → (either t₁ t₂ q).Sure runLaws.ans (ans q) := by
  obtain ⟨c₁, sure₁⟩ := h₁.sure
  obtain ⟨c₂, sure₂⟩ := h₂.sure
  have hu := feas c₁ c₂
  obtain ⟨_, hn, long⟩ := hu.asks
  have valid i q (o : (u i).Asked ((ans₁ c₁).add (ans₂ c₂)) q) := valid i q (o.mono (sub c₁ c₂))
  have left := h₁.servedIn_of_le (fun i q => valid i (.inl q)) hm fun i q o => short i q (o.mono (sub c₁ c₂))
  have right := h₂.servedIn_of_le (fun i q => valid i (.inr q)) hn fun i q o => (Nat.le_add_left ..).trans (long i _ o)
  refine ⟨_, sub c₁ c₂, hu, left.add right, ?_⟩
  rintro (q | q)
  exacts [sure₁ q, sure₂ q]

/-- `subst` for such queries. -/
theorem subst_add (hE : PBd Γ E) (events : ∀ i, (u i).events (.on ans₀) ≤ E i) (hp : PBd Γ p)
    (asks : ∀ i, (u i).Asks ans₀ fun q =>
      Sum.elim ok₁ ok₂ q ∧ Sum.elim M₁ M₂ q ≤ p i * M' i ∧ Sum.elim W₁ W₂ q ≤ p i * W' i)
    (hm : PBd Γ m) (short : ∀ i q, (u i).Asked ans₀ (.inl q) → (InterfaceCode.q q).size ≤ m i) :
    Timed Γ runAll (fun i => (u i).subst (either t₁ t₂)) M' W' := by
  obtain ⟨ans, sub, hu, served, keeps⟩ :=
    h₁.exists_servedIn_add h₂ sub feas (fun i => (asks i).mono fun _ => And.left) hm short
  obtain ⟨program, ⟨_, hT, le⟩, fits⟩ := served.subst_parts (L := .on ans₀) keeps
    (Event.either h₁.event h₂.event) (fun _ => le_rfl) (fun _ a ⟨_, h, e⟩ => h a e)
    (fun q v => wp_le_on (h := either t₁ t₂) (T := 0) (good_runAll 0) ((keeps q v).mono (sub q)) wp_zero.le)
    sub hu hp asks
  exact ⟨program, ⟨_, hT.mul hE, fun i => (le i).trans (by push_cast; gcongr; exact events i)⟩, fits⟩

end Served

namespace Task

variable (T : Task S)

/-- The algorithms `t q` keep the promise, with circuits of size at most `M q poly` and space at most `W q poly`. -/
structure Solves (t : ∀ q, Alg runSig (S.Answer q)) (M W : S.Query → ℝ) : Prop where
  implements : T.Implements runLaws.ans runLaws t
  timed : Timed (.asked S T.Valid) runAll (fun q => t q.1) (fun q => M q.1) fun q => W q.1
  event : ∀ q, (t q).Event
  eps : ∀ q, T.Valid q → 0 ≤ T.eps q ∧ T.eps q < 1

variable {T} {t : ∀ q, Alg runSig (S.Answer q)} {M W : S.Query → ℝ}

/-- The object is computed first. -/
theorem Solves.of_holding {v : S.Query → BinaryTree} (h : @Solves S (.holding S v) T t M W)
    (hv : PolyT (.asked S T.Valid) fun q => v q.1) : T.Solves t M W :=
  have both : PolyT (.asked S T.Valid) fun q => InterfaceCode.q q.1 ⫶ v q.1 := .cons ⟨.inp, .sz⟩ hv
  by cases h with | mk implements timed event eps => exact ⟨implements, timed.le (.of_sz both.1 both.2), event, eps⟩

theorem Solves.served (h : T.Solves t M W) : Served T.Valid T.small t M W :=
  have ⟨_, hm, le⟩ := h.timed.feas.small
  have ⟨d, hd⟩ := hm.exists_lt
  ⟨h.timed, ⟨d.1.pair d.2, fun q v a o _ => ⟨h.implements.sure q v a o,
    Nat.unpair_pair .. ▸ (le ⟨q, v⟩ a o).trans_lt (hd ⟨q, v⟩)⟩⟩, h.event⟩

theorem Solves.refines (h : T.Solves t M W) : StandsFor runLaws.ans runLaws t T.ans T.laws T.Valid :=
  have ⟨_, _, le⟩ := h.timed.mean.events
  h.implements.standsFor (fun _ _ => id) (h.implements.solvable (fun _ _ => id) (fun _ => ⟨_, rfl⟩) h.eps fun q v =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (le ⟨q, v⟩))

omit [InterfaceCode S] in
/-- A text over oracles solves a task once its calls are answered in time. The first event `tick` counts the call. -/
theorem Solves.of_subst {T' : Task S'} {u : ∀ q, Alg S (S'.Answer q)} {ok : S.Query → Prop} {ans₀ : AllowedAnswers S}
    {L : Laws S} {M' W' : S'.Query → ℝ} (ref : StandsFor runLaws.ans runLaws t ans₀ L ok) (imp : T'.Implements ans₀ L u)
    (asks : ∀ q, T'.Valid q → (u q).Asks ans₀ ok)
    (timed : Timed (.asked S' T'.Valid) runAll (fun q => (u q.1).subst t) (fun q => M' q.1) fun q => W' q.1)
    (eps : ∀ q, T'.Valid q → 0 ≤ T'.eps q ∧ T'.eps q < 1) :
    T'.Solves (fun q => tick.bind fun _ => (u q).subst t) M' W' :=
  have imp := imp.subst ref asks
  ⟨⟨fun q v a ⟨_, _, o⟩ => imp.sure q v a o, fun q v => wp_tick_le.trans ((zero_add _).trans_le (imp.prob q v))⟩,
    timed.tick, fun _ => trivial, eps⟩

/-- A text over answered oracles solves a task. -/
theorem Solves.of_text {T' : Task S'} {u : ∀ q, Alg S (S'.Answer q)} {ok : S.Query → Prop} {ans : ℕ → AllowedAnswers S}
    {ans₀ : AllowedAnswers S} {L : Laws S} {M' W' : S'.Query → ℝ} {E p : (Ctx.asked S' T'.Valid).ι → ℕ} {parts}
    (h : Served ok ans t M W parts) (ref : StandsFor runLaws.ans runLaws t ans₀ L ok)
    (sub : ∀ c q a, ans c q a → ans₀ q a) (imp : T'.Implements ans₀ L u)
    (feas : ∀ c, Feas (.asked S' T'.Valid) (fun _ => ans c) fun q => u q.1) (hE : PBd _ E)
    (events : ∀ q, (u q.1).events (.on ans₀) ≤ E q) (hp : PBd _ p)
    (asks : ∀ q, (u q.1).Asks ans₀ fun x => ok x ∧ M x ≤ p q * M' q.1 ∧ W x ≤ p q * W' q.1)
    (eps : ∀ q, T'.Valid q → 0 ≤ T'.eps q ∧ T'.eps q < 1)
    (cut : Cut (.asked S' T'.Valid) (fun q => u q.1) ans₀ parts := .whole) :
    T'.Solves (fun q => tick.bind fun _ => (u q).subst t) M' W' :=
  .of_subst ref imp (fun q v => (asks ⟨q, v⟩).mono fun _ o => o.1) (h.subst sub feas hE events hp asks cut) eps

/-- The same for two oracles, the first being asked short queries only. -/
theorem Solves.of_text_add {T' : Task S'} {u : ∀ q, Alg (S₁ ⊞ S₂) (S'.Answer q)}
    {ok₁ ok₂ ans₁ ans₂ t₁ t₂ M₁ M₂ W₁ W₂ p₁ p₂} {ans₀ : AllowedAnswers (S₁ ⊞ S₂)} {L : Laws (S₁ ⊞ S₂)}
    {M' W' : S'.Query → ℝ} {E p m : (Ctx.asked S' T'.Valid).ι → ℕ} (h₁ : Served (S := S₁) ok₁ ans₁ t₁ M₁ W₁ p₁)
    (h₂ : Served (S := S₂) ok₂ ans₂ t₂ M₂ W₂ p₂)
    (ref : StandsFor runLaws.ans runLaws (either t₁ t₂) ans₀ L (Sum.elim ok₁ ok₂))
    (sub : ∀ c₁ c₂ q a, (ans₁ c₁).add (ans₂ c₂) q a → ans₀ q a) (imp : T'.Implements ans₀ L u)
    (feas : ∀ c₁ c₂, Feas (.asked S' T'.Valid) (fun _ => (ans₁ c₁).add (ans₂ c₂)) fun q => u q.1) (hE : PBd _ E)
    (events : ∀ q, (u q.1).events (.on ans₀) ≤ E q) (hp : PBd _ p)
    (asks : ∀ q, (u q.1).Asks ans₀ fun x =>
      Sum.elim ok₁ ok₂ x ∧ Sum.elim M₁ M₂ x ≤ p q * M' q.1 ∧ Sum.elim W₁ W₂ x ≤ p q * W' q.1)
    (eps : ∀ q, T'.Valid q → 0 ≤ T'.eps q ∧ T'.eps q < 1) (hm : PBd _ m)
    (short : ∀ q x, (u q.1).Asked ans₀ (.inl x) → (InterfaceCode.q x).size ≤ m q) :
    T'.Solves (fun q => tick.bind fun _ => (u q).subst (either t₁ t₂)) M' W' :=
  .of_subst ref imp (fun q v => (asks ⟨q, v⟩).mono fun _ o => o.1)
    (h₁.subst_add h₂ sub feas hE events hp asks hm short) eps

end Task

end QL
