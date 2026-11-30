/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Calls.Serves
public import QL.Quantum.Texts.Calls.Noisy
public import QL.Quantum.Listing.Units.Sockets
import QL.Quantum.Listing.Once.Basic
import QL.Quantum.Ops.Calls.FillPoly
import QL.Run.Texts.Repeat

/-! # Algorithms with coherent calls that follow a printed algorithm and reach a goal -/

public section

namespace QL

open Common Alg
open scoped NNReal

/-! ## Answers of polynomial size -/

/-- The answers have polynomial size. -/
@[expose] def ShortAns (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] (ans : ∀ i, AllowedAnswers (S i)) :
    Prop :=
  Small (Γ.query S fun _ _ => True) (fun y => (S y.1).Answer y.2.1) fun y => ans y.1 y.2.1

namespace ShortAns
variable {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
  {ans : ∀ i, AllowedAnswers (S i)}

local_rules [le] ShortAns

theorem ask (h : ShortAns Γ ans) {q : ∀ i, (S i).Query} (hq : PolyT Γ fun i => InterfaceCode.q (q i)) :
    Brisk Γ ans fun i => .ask (q i) :=
  .ask hq (Small.le h (φ := fun i => ⟨i, q i, trivial⟩) (Ctx.Le.refl.cut (x := q) hq _))

theorem inl {ans : ∀ i, AllowedAnswers (S i ⊞ S' i)} (h : ShortAns Γ ans) : ShortAns Γ fun i q => ans i (.inl q) :=
  Small.le h (Δ := Γ.query S fun _ _ => True) (φ := fun y => ⟨y.1, .inl y.2.1, trivial⟩)
    (Ctx.Le.refl.ext.cut Poly.var.inl _)

theorem inr {ans : ∀ i, AllowedAnswers (S i ⊞ S' i)} (h : ShortAns Γ ans) : ShortAns Γ fun i q => ans i (.inr q) :=
  Small.le h (Δ := Γ.query S' fun _ _ => True) (φ := fun y => ⟨y.1, .inr y.2.1, trivial⟩)
    (Ctx.Le.refl.ext.cut Poly.var.inr _)

/-- It is enough that the answers to the queries that are made have polynomial size. -/
theorem of_asked {ok : ∀ i, (S i).Query → Prop}
    (h : Small (Γ.query S ok) (fun y => (S y.1).Answer y.2.1) fun y => ans y.1 y.2.1) :
    ShortAns Γ fun i q a => ok i q ∧ ans i q a :=
  Small.of_sub (Γ := Γ.query S fun _ _ => True) (R := fun y => ok y.1 y.2.1)
    (h.le (Ctx.Le.refl.ext.sub.cut Poly.var.weakenSub (·.2)))

end ShortAns

/-! ## A text whose calls are carried out with errors -/

section
variable [HMode] [Phase] {a o : ℕ} {β : HBox a o} {s : ℝ≥0} {α : Type}

theorem Alg.distWithin_tick {t : Alg holeSig α} {μ} :
    (Alg.tick.bind fun _ => t).DistWithin β s μ ↔ t.DistWithin β s μ := by
  simp only [DistWithin, HBox.Noise.Within, total, Alg.Law, wp_bind, wp_tick, zero_add]

/-- If the algorithms `H q` have the property `L q` whenever they stay within the budget, then `u` is served by an
oracle with this property. -/
theorem HBox.Noise.exists_laws {S : Interface} {u : Alg S α} {H : ∀ q, Alg holeSig (S.Answer q)} {M : β.Noise} {μ}
    (within : M.Within s (u.subst H)) (law : (u.subst H).Dist M.laws μ) {ans : AllowedAnswers S} {ok : S.Query → Prop}
    {L : ∀ q, PMF (S.Answer q) → Prop} (asks : u.Asks ans ok) (sure : ∀ q, (H q).Sure holeAns (ans q))
    (ends : ∀ q, ok q → ∀ M : β.Noise, ∃ ν, (H q).Dist M.laws ν)
    (good : ∀ q, ok q → ∀ ν, (H q).DistWithin β s ν → L q ν) (spare : ∀ q, ¬ok q → ∃ ν, L q ν) :
    ∃ O, (∀ q, L q (O q)) ∧ u.Dist (.one O) μ := by
  classical
  choose ν dist using ends
  choose other other_good using spare
  let orc (M : S.Query → β.Noise) q : PMF (S.Answer q) := if hq : ok q then ν q hq (M q) else other q hq
  have serves (M q) (hq : ok q) : (H q).Dist (M q).laws (orc M q) := by simpa [orc, hq] using dist q hq (M q)
  let kept q := if M.Within s (H q) then M else none β
  have fits q : (kept q).Within s (H q) := by
    unfold kept
    split
    exacts [‹_›, within_none]
  have noisy q (asked : u.Asked (Laws.one (orc fun _ => M)).ans q) := serves (fun _ => M) q <| asks q <|
    (mono_of_asked fun q asked y ⟨_, e, hy⟩ => sure q y
      (((serves (fun _ => M) q (asks q asked)).out (e ▸ hy)).mono M.holeAns_of_laws)).2 q asked
  refine ⟨orc kept, fun q => ?_, fun f => .trans ?_ (law f)⟩
  · by_cases hq : ok q
    exacts [good q hq _ ⟨_, fits q, serves kept q hq⟩, by simpa only [orc, hq, dite_false] using other_good q hq]
  rw [wp_subst]
  refine (wp_congr_fn (Laws.good (.one (orc fun _ => M)) 0) (fun q asked => ?_) f).trans
    (wp_congr_fn (Laws.good ..) (fun q asked => funext fun g => (noisy q asked g).trans (Law.ask rfl g).symm) f).symm
  have part : M.Within s (H q) :=
    within.of_le (asked.total_le_subst fun q asked y ⟨_, e, hy⟩ => (noisy q asked).out (e ▸ hy))
  funext g
  simp only [Laws.fn, Laws.one, orc, kept, ite_eq_left part]

end

/-! ## The judgments -/

section
variable [mode : HMode] [Phase] [Among] {Γ Δ : Ctx} {a o a' o' N N' c c' : Γ.ι → ℕ} {γ δ : Γ.ι → Type} [∀ i, Enc (γ i)]
  [∀ i, Enc (δ i)]

/-- One program carries out the algorithms `t i` (see `HFast`); their jobs have the property `K`. With `𝓑` in the
calls, `t i` follows `P i 𝓑`; its outputs satisfy `R i`; with a box `β` among admitted gates the law of its output
satisfies `G i β`, also if the jobs are carried out with errors that add up to at most `s`. -/
structure HRealizes (Γ : Ctx) (a o N c : Γ.ι → ℕ) {γ : Γ.ι → Type} [∀ i, Enc (γ i)] (P : ∀ i, Plug → Printed (γ i))
    (G : ∀ i, HBox (a i) (o i) → PMF (γ i) → Prop) (s : ℝ≥0) (R : ∀ i, γ i → Prop) (K : HJob → Prop)
    (t : ∀ i, Alg holeSig (γ i)) : Prop where
  fast : HFast Γ a o N c t
  kind : ∀ i, (t i).Asks holeAns K
  follows : ∀ i (𝓑 : Plug), 𝓑.Ready (a i) (o i) → FollowsAt (a i) (o i) (P i 𝓑) (t i) 𝓑 (𝓑.socket (a i) (o i))
  sure : ∀ i, (t i).Sure holeAns (R i)
  goal : ∀ i β, Among.ok β.env → ∀ μ, (t i).DistWithin β s μ → G i β μ

/-- One program with coherent calls runs in the bounds `N`, `c`, follows the printed algorithms `P`, has outputs with
`R` and laws with `G` (see `HRealizes`). -/
@[expose] def HDoes (Γ : Ctx) (a o N c : Γ.ι → ℕ) {γ : Γ.ι → Type} [∀ i, Enc (γ i)] (P : ∀ i, Plug → Printed (γ i))
    (G : ∀ i, HBox (a i) (o i) → PMF (γ i) → Prop) (s : ℝ≥0 := 0) (R : ∀ i, γ i → Prop := ⊤) (K : HJob → Prop := ⊤) :
    Prop := ∃ t, HRealizes Γ a o N c P G s R K t

/-- The units `U i` are computed, have polynomial size and contain at most `c i` copies of the box. With `𝓑` in the
calls they are circuits of the construction `B i 𝓑`; a box `β` among admitted gates and the box that is made of it
satisfy `Post i`. -/
structure HUnits (Γ : Ctx) (a o c : Γ.ι → ℕ) {a' o' : Γ.ι → ℕ} (B : Γ.ι → Plug → Construction)
    (Post : ∀ i, HBox (a i) (o i) → HBox (a' i) (o' i) → Prop) (U : ∀ i, HUnit (a' i) (o' i)) : Prop where
  poly : Poly Γ U
  cost : PBd Γ fun i => (U i).cost
  wf : ∀ i, (U i).WF (a i) (o i)
  calls : ∀ i, (U i).calls ≤ c i
  builds : ∀ i (𝓑 : Plug), 𝓑.Ready (a i) (o i) →
    ∃ 𝓢 e, (U i).Carries 𝓑 (a i) (o i) 𝓢 e ∧ B i 𝓑 (𝓑.socket (a i) (o i)) 𝓢
  post : ∀ i β, Among.ok β.env → Post i β ((U i).box (wf i) β)

omit mode [Phase] [Among] in
/-- The construction whose result is `𝓤`. -/
@[expose] def Socket.is {a o : ℕ} (𝓤 : Socket a o) : Construction :=
  fun _ _ _ a' o' 𝓢 => (⟨a', o', 𝓢⟩ : Σ a o, Socket a o) = ⟨a, o, 𝓤⟩

namespace HUnits
variable {B B' : Γ.ι → Plug → Construction} {Post Post' : ∀ i, HBox (a i) (o i) → HBox (a' i) (o' i) → Prop}
  {U : ∀ i, HUnit (a' i) (o' i)} (h : HUnits Γ a o c B Post U)
include h

theorem le {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) : HUnits Δ (fun j => a (φ j)) (fun j => o (φ j)) (fun j => c (φ j))
    (fun j => B (φ j)) (fun j => Post (φ j)) fun j => U (φ j) :=
  ⟨h.poly.le hφ, h.cost.le hφ, fun _ => h.wf _, fun _ => h.calls _, fun _ => h.builds _, fun _ => h.post _⟩

theorem mono (post : ∀ i β β', (β.Plain → β'.Plain) → Post i β β' → Post' i β β')
    (calls : ∀ i, c i ≤ c' i := by exact fun _ => le_rfl)
    (built : ∀ i (𝓑 : Plug) (𝓤 : Socket (a' i) (o' i)), 𝓑.Ready (a i) (o i) → B i 𝓑 (𝓑.socket (a i) (o i)) 𝓤 →
      B' i 𝓑 (𝓑.socket (a i) (o i)) 𝓤 := by exact fun _ _ _ _ => id) : HUnits Γ a o c' B' Post' U :=
  { h with
    calls i := (h.calls i).trans (calls i)
    builds i 𝓑 ready := have ⟨𝓢, e, carries, made⟩ := h.builds i 𝓑 ready; ⟨𝓢, e, carries, built _ _ _ ready made⟩
    post i β env := post i _ _ (HUnit.plain_box _) (h.post i β env) }

/-- The circuits get a name. -/
theorem exists_sockets : ∃ σ : ∀ i, Plug → Socket (a' i) (o' i), HUnits Γ a o c (fun i 𝓑 => (σ i 𝓑).is) Post U ∧
    ∀ i (𝓑 : Plug), 𝓑.Ready (a i) (o i) → B i 𝓑 (𝓑.socket (a i) (o i)) (σ i 𝓑) := by
  have (i) (𝓑 : Plug) : ∃ 𝓢, 𝓑.Ready (a i) (o i) →
      ∃ e, (U i).Carries 𝓑 (a i) (o i) 𝓢 e ∧ B i 𝓑 (𝓑.socket (a i) (o i)) 𝓢 := by
    by_cases ready : 𝓑.Ready (a i) (o i)
    exacts [(h.builds i 𝓑 ready).imp fun _ built _ => built, ⟨𝓑.socket .., (absurd · ready)⟩]
  choose σ hσ using this
  exact ⟨σ, { h with builds i 𝓑 ready := have ⟨e, carries, _⟩ := hσ i 𝓑 ready; ⟨_, e, carries, rfl⟩ },
    fun i 𝓑 ready => (hσ i 𝓑 ready).choose_spec.2⟩

omit h

theorem carries {σ : ∀ i, Plug → Socket (a' i) (o' i)} (h : HUnits Γ a o c (fun i 𝓑 => (σ i 𝓑).is) Post U) (i)
    {𝓑 : Plug} (ready : 𝓑.Ready (a i) (o i)) : ∃ e, (U i).Carries 𝓑 (a i) (o i) (σ i 𝓑) e := by
  obtain ⟨_, e, carries, ⟨⟩⟩ := h.builds i 𝓑 ready
  exact ⟨e, carries⟩

/-- A unit is carried out in one step. -/
theorem stepping (poly : Poly Γ U) (cost : PBd Γ fun i => (U i).cost) (wf : ∀ i, (U i).WF (a i) (o i))
    (calls : ∀ i, (U i).calls ≤ c i) : HUnits Γ a o c (fun i 𝓑 => ((U i).box (wf i) (𝓑.box _ _)).stepOf.is)
      (fun i β β' => β' = (U i).box (wf i) β) U :=
  ⟨poly, cost, wf, calls, fun i _ _ => ⟨_, _, HUnit.carries_step (hT := wf i), rfl⟩, fun _ _ _ => rfl⟩

/-- The bits `x i` are written into the first qubits of the input register. -/
theorem fix {n : Γ.ι → ℕ} {σ : ∀ i, Plug → Socket (n i + a' i) (o' i)} {Post} {U : ∀ i, HUnit (n i + a' i) (o' i)}
    (h : HUnits Γ a o c (fun i 𝓑 => (σ i 𝓑).is) Post U) {x : ∀ i, Fin (n i) → Bool} (hx : Poly Γ x) :
    HUnits Γ a o c (fun i 𝓑 => ((σ i 𝓑).fixed (x i)).is)
      (fun i β β'' => ∃ β', Post i β β' ∧ ∀ y, β''.law y = β'.law (Fin.append (x i) y)) fun i => (U i).fix (x i) :=
  ⟨h.poly.hunit_fix hx, ((PBd.const 3).mul h.cost).of_le fun _ => HUnit.cost_fix_le, fun i => (h.wf i).fix _,
    fun i => HUnit.calls_fix.trans_le (h.calls i),
    fun i _ ready => (h.carries i ready).elim fun _ carries => ⟨_, (carries.fix _).imp fun _ fixed => ⟨fixed, rfl⟩⟩,
    fun i β env => ⟨_, h.post i β env, HUnit.law_fix (h.wf i) β⟩⟩

/-- Only the first qubits of the registers are used. -/
theorem narrow {A O : Γ.ι → ℕ} {σ : ∀ i, Plug → Socket (A i) (O i)} {Post} {U : ∀ i, HUnit (A i) (O i)}
    (h : HUnits Γ a o c (fun i 𝓑 => (σ i 𝓑).is) Post U) (ha : PolyU Γ a') (ho : PolyU Γ o') (ins : ∀ i, a' i ≤ A i)
    (outs : ∀ i, o' i ≤ O i) : HUnits Γ a o c (fun i 𝓑 => ((σ i 𝓑).narrowed (a' i) (outs i)).is)
      (fun i β β'' => ∃ β', Post i β β' ∧ ∀ y, β''.law y = (β'.law (padTo _ (.ofFn y))).map fun z => padTo _ (.ofFn z))
      fun i => (U i).narrow (a' i) (o' i) :=
  ⟨h.poly.hunit_narrow ha ho, ((PBd.const 2).mul h.cost).of_le fun i => HUnit.cost_narrow_le (ins i) (outs i),
    fun i => (h.wf i).narrow, fun i => HUnit.calls_narrow.trans_le (h.calls i),
    fun i _ ready => (h.carries i ready).elim fun _ carries =>
      ⟨_, (carries.narrow (ins i) (outs i)).imp fun _ narrowed => ⟨narrowed, rfl⟩⟩,
    fun i β env => ⟨_, h.post i β env, HUnit.law_narrow (h.wf i) β⟩⟩

end HUnits

variable {P P' : ∀ i, Plug → Printed (γ i)} {G G' : ∀ i, HBox (a i) (o i) → PMF (γ i) → Prop} {s s' : ℝ≥0}
  {R R' : ∀ i, γ i → Prop} {K : HJob → Prop} {t : ∀ i, Alg holeSig (γ i)}

omit [Among] in
/-- Without errors the law is that of the algorithm. -/
theorem HFast.dist_of_within (h : HFast Γ a o N c t) {i μ} {β : HBox (a i) (o i)} (hμ : (t i).DistWithin β 0 μ) :
    (t i).Dist (holeLaws β) μ :=
  have ⟨_, law⟩ := h.exists_dist i β
  law.congr (PMF.eq_of_tv_le_zero (hμ.tv_le (h.wf i) law)).symm

theorem HRealizes.exists_law (h : HRealizes Γ a o N c P G s R K t) (i β) (env : Among.ok β.env) :
    ∃ μ, (t i).Dist (holeLaws β) μ ∧ G i β μ :=
  (h.fast.exists_dist i β).imp fun μ law => ⟨law, h.goal i β env μ law.within⟩

namespace HDoes

/-- An algorithm whose law is known if the jobs are carried out exactly. -/
theorem of_dist (fast : HFast Γ a o N c t) {P : ∀ i, Printed (γ i)} (follows : ∀ i, Follows (a i) (o i) (P i) (t i))
    (goal : ∀ i β μ, Among.ok β.env → (t i).Dist (holeLaws β) μ → G i β μ)
    (sure : ∀ i, (t i).Sure holeAns (R i) := by exact fun _ _ _ => trivial) :
    HDoes Γ a o N c (fun i _ => P i) G 0 R :=
  ⟨t, fast, fun _ _ _ => trivial, follows, sure, fun i β env μ hμ => goal i β μ env (fast.dist_of_within hμ)⟩

/-- No call is made. -/
theorem alone {r : ∀ i, Alg noInterface (γ i)} (time : Brisk Γ (fun _ => ⊤) r)
    (sure : ∀ i, (r i).Sure ⊤ (R i)) : HDoes Γ a o N c (fun i _ => .alone (r i)) ⊤ s R K :=
  ⟨_, { fast := (HFast.silent time).mono (.const 0) (by simp) (by simp)
        kind _ := .subst_all fun q : Empty => q.elim
        follows _ _ _ := .alone _
        sure i := (sure i).subst_asked fun q : Empty => q.elim
        goal _ _ _ _ _ := trivial }⟩

/-- Fair bits. -/
theorem toss {n : Γ.ι → ℕ} (hn : PolyU Γ n) (kind : ∀ n, K (.ofJob (coinJob n)) := by exact fun _ => trivial) :
    HDoes Γ a o (fun _ => 1) (fun _ => 0) (fun i _ => .toss (n i)) (fun _ _ μ => μ = .uniformOfFintype _) s ⊤ K :=
  ⟨_, .toss hn, fun _ => HJob.asks_run (kind _), fun _ _ _ => .toss _, fun _ _ _ => trivial,
    fun _ _ _ _ ⟨N, _, law⟩ => law.unique (N.fair _)⟩

section
variable (h : HDoes Γ a o N c P G s R K)
include h

theorem le {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) : HDoes Δ (fun j => a (φ j)) (fun j => o (φ j)) (fun j => N (φ j))
    (fun j => c (φ j)) (fun j => P (φ j)) (fun j => G (φ j)) s (fun j => R (φ j)) K :=
  have ⟨_, h⟩ := h
  ⟨_, h.fast.le hφ, fun _ => h.kind _, fun _ => h.follows _, fun _ => h.sure _, fun _ => h.goal _⟩

/-- Weaker bounds; a polynomial factor of the steps is not counted. -/
theorem mono {m : Γ.ι → ℕ} (hm : PBd Γ m) (hN : ∀ i, N i ≤ N' i * m i) (hc : ∀ i, c i ≤ c' i) :
    HDoes Γ a o N' c' P G s R K := have ⟨_, h⟩ := h; ⟨_, { h with fast := h.fast.mono hm hN hc }⟩

theorem calls (hc : ∀ i, c i ≤ c' i) : HDoes Γ a o N c' P G s R K := h.mono (.const 1) (fun _ => (mul_one _).ge) hc

/-- A weaker goal; the outputs that occur satisfy `R`. -/
theorem imp' (goal : ∀ i β μ, Among.ok β.env → (∀ y ∈ μ.support, R i y) → G i β μ → G' i β μ)
    (sure : ∀ i y, R i y → R' i y := by exact fun _ _ => id) : HDoes Γ a o N c P G' s R' K :=
  have ⟨_, h⟩ := h
  ⟨_, { h with
    sure i := (h.sure i).mono (sure i)
    goal i β env μ hμ := have ⟨N, _, law⟩ := hμ
      goal i β μ env (fun y hy => h.sure i y ((law.out hy).mono N.holeAns_of_laws)) (h.goal i β env μ hμ) }⟩

theorem imp (goal : ∀ i β μ, G i β μ → G' i β μ) (sure : ∀ i y, R i y → R' i y := by exact fun _ _ => id) :
    HDoes Γ a o N c P G' s R' K := h.imp' (fun i β μ _ _ => goal i β μ) sure

theorem exists_law (i β) (env : Among.ok β.env) : ∃ μ, G i β μ :=
  have ⟨_, h⟩ := h; (h.exists_law i β env).imp fun _ => And.right

/-- Another description of the printed algorithm. -/
theorem text (le : ∀ i 𝓑 u, Plug.Ready 𝓑 (a i) (o i) → P i 𝓑 (𝓑.socket (a i) (o i)) u →
    P' i 𝓑 (𝓑.socket (a i) (o i)) u) : HDoes Γ a o N c P' G s R K :=
  have ⟨_, h⟩ := h
  ⟨_, { h with follows i 𝓑 ready :=
    have ⟨u, V, printed, serves⟩ := h.follows i 𝓑 ready; ⟨u, V, le i 𝓑 u ready printed, serves⟩ }⟩

/-- The size of the outputs is bounded through `R`. -/
theorem resize (small : Small Γ γ R) : HDoes Γ a o N c P G s R K :=
  have ⟨_, h⟩ := h
  ⟨_, { h with fast := { h.fast with brisk := h.fast.brisk.resize_sure small h.sure } }⟩

omit h in
/-- Errors in the jobs change the law by as much. -/
theorem noisy (h : HDoes Γ a o N c P G 0 R K) (s : ℝ≥0) :
    HDoes Γ a o N c P (fun i β μ => ∃ ν, G i β ν ∧ μ.totalVariation ν ≤ s) s R K :=
  have ⟨_, h⟩ := h
  ⟨_, { h with goal i β env _ hμ :=
    (h.exists_law i β env).imp fun _ exact => ⟨exact.2, hμ.tv_le (h.fast.wf i) exact.1⟩ }⟩

omit h in
/-- The laws get a name. -/
theorem exists_laws (h : HDoes Γ a o N c P G 0 R K) : ∃ L : ∀ i, HBox (a i) (o i) → PMF (γ i),
    (∀ i β, Among.ok β.env → G i β (L i β) ∧ ∀ y ∈ (L i β).support, R i y) ∧
      HDoes Γ a o N c P (fun i β μ => μ = L i β) 0 R K := by
  obtain ⟨t, h⟩ := h
  choose L law using h.fast.exists_dist
  exact ⟨L, fun i β env => ⟨h.goal i β env _ (law i β).within, fun y hy =>
      h.sure i y (((law i β).out hy).mono holeAns_of_laws)⟩,
    t, { h with goal i β _ _ hμ := (h.fast.dist_of_within hμ).unique (law i β) }⟩

/-- The output is changed. -/
theorem map {f : ∀ i, γ i → δ i} (hf : Poly (Γ.ext γ R) fun p => f p.1 p.2.1) :
    HDoes Γ a o N c (fun i 𝓑 => (P i 𝓑).within fun u => u.bind fun y => .pure (f i y))
      (fun i β ν => ∃ μ, G i β μ ∧ ν = μ.map (f i)) s (fun i z => ∃ y, R i y ∧ z = f i y) K := by
  obtain ⟨t, h⟩ := h
  obtain ⟨_, -, events⟩ := h.fast.events
  exact ⟨fun i => (t i).bind fun y => .pure (f i y),
    { fast := h.fast.map (hf.le (Ctx.Le.refl.ext.cut .var fun p => h.sure _ _ p.2.2))
      kind i := (h.kind i).bind fun _ _ => .pure
      follows i 𝓑 ready := (h.follows i 𝓑 ready).within fun serves => serves.bind fun _ _ => .pure _
      sure i := (h.sure i).bind fun y hy => .pure ⟨y, hy, rfl⟩
      goal i β env _ hν := (hν.of_map (events i)).imp fun μ hμ => ⟨h.goal i β env μ hμ.1, hμ.2⟩ }⟩

/-- The output is changed in a printed line. -/
theorem step {f : ∀ i, γ i → δ i} (line : List ℕ) (hf : Poly (Γ.ext γ R) fun p => f p.1 p.2.1) :
    HDoes Γ a o N c (fun i 𝓑 => (P i 𝓑).within fun u => u.bind fun y => .step line (f i y))
      (fun i β ν => ∃ μ, G i β μ ∧ ν = μ.map (f i)) s (fun i z => ∃ y, R i y ∧ z = f i y) K := by
  obtain ⟨t, h⟩ := h
  obtain ⟨_, -, events⟩ := h.fast.events
  exact ⟨fun i => (t i).bind fun y => .step line (f i y),
    { fast := h.fast.bind (N' := fun _ => 0) (c' := fun _ => 0)
        (.step line (hf.le (Ctx.Le.refl.ext.cut .var fun p => h.sure _ _ p.2.2)))
      kind i := (h.kind i).bind fun _ _ => .step
      follows i 𝓑 ready := (h.follows i 𝓑 ready).within fun serves => serves.bind fun _ _ => .step ..
      sure i := (h.sure i).bind fun y hy => .step ⟨y, hy, rfl⟩
      goal i β env ν hν := (DistWithin.of_map (g := f i) (ν := ν) hν (events i)).imp fun μ hμ =>
        ⟨h.goal i β env μ hμ.1, hμ.2⟩ }⟩

end

/-- A value is computed once. -/
theorem share {v : ∀ i, δ i} (hv : Poly Γ v)
    (h : HDoes (Γ.ext δ fun i y => y = v i) (fun p => a p.1) (fun p => o p.1) (fun p => N p.1) (fun p => c p.1)
      (fun p => P p.1) (fun p => G p.1) s (fun p => R p.1) K) : HDoes Γ a o N c P G s R K :=
  have ⟨t, h⟩ := h
  ⟨fun i => t ⟨i, _, rfl⟩, .share hv fun _ => h.fast.congr (by rintro ⟨_, _, rfl⟩; rfl), fun i => h.kind ⟨i, _, rfl⟩,
    fun i => h.follows ⟨i, _, rfl⟩, fun i => h.sure ⟨i, _, rfl⟩, fun i => h.goal ⟨i, _, rfl⟩⟩

/-- A text that only makes records comes first; the rest reads its value `v`. -/
theorem noted {v : ∀ i, δ i} {u : ∀ i, Alg holeSig (δ i)} (hu : Brisk Γ (fun _ => holeAns) u)
    (out : ∀ i, (u i).Sure holeAns (· = v i)) (idle : ∀ i (E : Fn holeSig) τ f, (u i).wp E τ f = f (v i))
    (h : HDoes (Γ.ext δ fun i y => y = v i) (fun p => a p.1) (fun p => o p.1) (fun p => N p.1) (fun p => c p.1)
      (fun p => P p.1) (fun p => G p.1) s (fun p => R p.1) K)
    (follows : ∀ i 𝓑 T, FollowsAt (a i) (o i) (P i 𝓑) T 𝓑 (𝓑.socket (a i) (o i)) →
      FollowsAt (a i) (o i) (P' i 𝓑) ((u i).bind fun _ => T) 𝓑 (𝓑.socket (a i) (o i))) :
    HDoes Γ a o N c P' G s R K := by
  obtain ⟨t, h⟩ := h
  have free i (p : HJob → ℕ) : (u i).total holeAns p ≤ (0 : ℕ) := by simp [total, idle]
  have silent i {ok} : (u i).Asks holeAns ok := fun _ asked => by simpa using asked.le_total.trans (free i 1)
  have first : HFast Γ a o (fun _ => 0) (fun _ => 0) u :=
    ⟨hu, fun _ => silent _, fun _ => free .., _, .const 0, fun _ => free ..⟩
  refine ⟨fun i => (u i).bind fun _ => t ⟨i, _, rfl⟩, ?_, fun i => (silent i).bind fun _ _ => h.kind ⟨i, _, rfl⟩,
    fun i 𝓑 ready => follows i 𝓑 _ (h.follows ⟨i, _, rfl⟩ 𝓑 ready), fun i _ ⟨_, _, last⟩ => h.sure ⟨i, _, rfl⟩ _ last,
    fun i β env μ hμ => h.goal ⟨i, _, rfl⟩ β env μ ?_⟩
  · refine (first.bind (N' := N) (c' := c) ?_).mono (.const 1) (by simp) (by simp)
    refine (h.fast.le (.extMono out)).congr ?_
    rintro ⟨i, x, hx⟩
    obtain rfl := out _ _ hx
    rfl
  · simpa only [DistWithin, HBox.Noise.Within, total, Alg.Law, wp_bind, idle] using hμ

/-- `noted` for one printed line. -/
theorem recorded {v : ∀ i, δ i} (line : List ℕ) (hv : Poly Γ v)
    (h : HDoes (Γ.ext δ fun i y => y = v i) (fun p => a p.1) (fun p => o p.1) (fun p => N p.1) (fun p => c p.1)
      (fun p => P p.1) (fun p => G p.1) s (fun p => R p.1) K)
    (follows : ∀ i 𝓑 T, FollowsAt (a i) (o i) (P i 𝓑) T 𝓑 (𝓑.socket (a i) (o i)) →
      FollowsAt (a i) (o i) (P' i 𝓑) ((Alg.step line (v i)).bind fun _ => T) 𝓑 (𝓑.socket (a i) (o i))) :
    HDoes Γ a o N c P' G s R K :=
  .noted (.step line hv) (fun _ _ => out_step.1) (fun _ _ _ _ => wp_step ..) h follows

/-- A case distinction. -/
theorem cases {Q : Γ.ι → Prop} [DecidablePred Q] (hQ : Poly Γ Q)
    (h : HDoes (Γ.sub Q) (a ·.1) (o ·.1) (N ·.1) (c ·.1) (fun p => P p.1) (fun p => G p.1) s (fun p => R p.1) K)
    (h' : HDoes (Γ.sub (¬Q ·)) (a ·.1) (o ·.1) (N ·.1) (c ·.1) (fun p => P p.1) (fun p => G p.1) s (fun p => R p.1) K) :
    HDoes Γ a o N c P G s R K := by
  obtain ⟨t, h⟩ := h
  obtain ⟨t', h'⟩ := h'
  let T i : Alg holeSig (γ i) := if q : Q i then t ⟨i, q⟩ else t' ⟨i, q⟩
  have fast : HFast Γ a o N c fun i => if Q i then T i else T i :=
    .ite hQ (h.fast.congr fun p => by simp only [T, p.2, dite_true])
      (h'.fast.congr fun p => by simp only [T, p.2, dite_false])
  have each i {Φ : Alg holeSig (γ i) → Prop} (yes : ∀ q, Φ (t ⟨i, q⟩)) (no : ∀ q, Φ (t' ⟨i, q⟩)) : Φ (T i) := by
    unfold T
    split
    exacts [yes _, no _]
  exact ⟨T,
    { fast := fast.congr fun _ => ite_self _
      kind i := each i (Φ := (Asks holeAns · K)) (fun _ => h.kind _) fun _ => h'.kind _
      follows i 𝓑 ready := each i (Φ := (FollowsAt _ _ _ · 𝓑 _)) (h.follows ⟨i, ·⟩ 𝓑 ready) (h'.follows ⟨i, ·⟩ 𝓑 ready)
      sure i := each i (Φ := (Sure holeAns · _)) (h.sure ⟨i, ·⟩) (h'.sure ⟨i, ·⟩)
      goal i β env μ :=
        each i (Φ := fun u => u.DistWithin β s μ → _) (h.goal ⟨i, ·⟩ β env μ) (h'.goal ⟨i, ·⟩ β env μ) }⟩

/-- The algorithm is applied to the units `U`; `wires` bounds the qubits of its jobs. -/
theorem fill {P : ∀ i, Printed (γ i)} {G : ∀ i, HBox (a' i) (o' i) → PMF (γ i) → Prop}
    (h : HDoes Γ a' o' N c (fun i _ => P i) G s R K) {B Post U} (hU : HUnits Γ a o c' B Post U)
    (kind : ∀ i J, K J → K (J.fill (U i)) := by exact fun _ _ _ => trivial)
    (wires : ∀ {t : ∀ i, Alg holeSig (γ i)}, HFast Γ a' o' N c t →
      Γ.Bdd fun i k => ∀ J, (t i).Asked holeAns J → J.w + J.r ≤ k := by
        first | exact HFast.wires_le_cost | exact HFast.wires_le) :
    HDoes Γ a o N (fun i => c i * c' i) (fun i 𝓑 => (P i).after (B i 𝓑)) (fun i β => G i ((U i).box (hU.wf i) β)) s R
      K := by
  obtain ⟨t, h⟩ := h
  exact ⟨fun i => (t i).subst (Hole.fill (U i)),
    { fast := (h.fast.fill hU.poly hU.cost hU.wf (wires h.fast)).mono (.const 1) (by simp)
        fun i => Nat.mul_le_mul_left _ (hU.calls i)
      kind i := .subst_asked (fun J _ => HFast.sure_fill _ J) fun J asked => HJob.asks_run (kind i J (h.kind i J asked))
      follows i 𝓑 ready := have ⟨_, _, carries, built⟩ := hU.builds i 𝓑 ready
        (Follows.seen (h.follows i) ready (hU.wf i) carries).after built
      sure i := (h.sure i).subst_asked fun J _ => HFast.sure_fill _ J
      goal i β env μ hμ := h.goal i _ env μ (hμ.fill (hU.wf i)) }⟩

/-! ## A text whose calls are answered by algorithms with coherent calls -/

section
variable {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]

/-- The algorithms for the calls `q` with `ok i q`; a call has the price `p i q`. -/
abbrev Answer (Γ : Ctx) (S : Γ.ι → Interface) [∀ i, InterfaceCode (S i)] (ok : ∀ i, (S i).Query → Prop)
    (a o N : Γ.ι → ℕ) (p : ∀ i, (S i).Query → ℕ) (P : ∀ i, Plug → ∀ q, Printed ((S i).Answer q))
    (G : ∀ i, HBox (a i) (o i) → ∀ q, PMF ((S i).Answer q) → Prop) (s : ℝ≥0) (ans : ∀ i, AllowedAnswers (S i))
    (K : HJob → Prop) :
    Prop :=
  HDoes (Γ.query S ok) (a ·.1) (o ·.1) (N ·.1) (fun x => p x.1 x.2.1) (fun x 𝓑 => P x.1 𝓑 x.2.1)
    (fun x β => G x.1 β x.2.1) s (fun x => ans x.1 x.2.1) K

/-- The calls to two oracles are treated separately. -/
theorem add {ok : ∀ i, (S i ⊞ S' i).Query → Prop} {p P G ans}
    (hl : Answer Γ S (fun i q => ok i (.inl q)) a o N (fun i q => p i (.inl q)) (fun i 𝓑 q => P i 𝓑 (.inl q))
      (fun i β q => G i β (.inl q)) s (fun i q => ans i (.inl q)) K)
    (hr : Answer Γ S' (fun i q => ok i (.inr q)) a o N (fun i q => p i (.inr q)) (fun i 𝓑 q => P i 𝓑 (.inr q))
      (fun i β q => G i β (.inr q)) s (fun i q => ans i (.inr q)) K) :
    Answer Γ (fun i => S i ⊞ S' i) ok a o N p P G s ans K := by
  obtain ⟨t, hl⟩ := hl
  obtain ⟨t', hr⟩ := hr
  exact ⟨fun | ⟨i, .inl q, h⟩ => t ⟨i, q, h⟩ | ⟨i, .inr q, h⟩ => t' ⟨i, q, h⟩,
    { fast := .reply_cases hl.fast hr.fast
      kind := fun | ⟨_, .inl _, _⟩ => hl.kind _ | ⟨_, .inr _, _⟩ => hr.kind _
      follows := fun | ⟨i, .inl q, h⟩ => hl.follows ⟨i, q, h⟩ | ⟨i, .inr q, h⟩ => hr.follows ⟨i, q, h⟩
      sure := fun | ⟨i, .inl q, h⟩ => hl.sure ⟨i, q, h⟩ | ⟨i, .inr q, h⟩ => hr.sure ⟨i, q, h⟩
      goal := fun | ⟨i, .inl q, h⟩ => hl.goal ⟨i, q, h⟩ | ⟨i, .inr q, h⟩ => hr.goal ⟨i, q, h⟩ }⟩

variable {ok : ∀ i, (S i).Query → Prop} {p : ∀ i, (S i).Query → ℕ} {Q : ∀ i, Plug → ∀ q, Printed ((S i).Answer q)}
  {L : ∀ i, HBox (a i) (o i) → ∀ q, PMF ((S i).Answer q) → Prop} {ans : ∀ i, AllowedAnswers (S i)}
  {u : ∀ i, Alg (S i) (γ i)} (h : Answer Γ S ok a o N p Q L s ans K)
  (time : ∀ {ans'}, (∀ i q y, ans' i q y → ok i q ∧ ans i q y) → ShortAns Γ ans' → Brisk Γ ans' u)
  (asks : ∀ i, (u i).Asks (ans i) (ok i)) (count : ∀ i, (u i).total (ans i) (p i) ≤ c i)
include h time asks count

/-- The call `q` is answered by a tick and a run of the algorithm for `q`; outside `ok`, where `u` does not ask, nothing
is answered. -/
private theorem served (follows : ∀ i 𝓑 (H : ∀ q, Alg holeSig ((S i).Answer q)), (∀ q, (H q).Sure holeAns (ans i q)) →
      (∀ q, ok i q → FollowsAt (a i) (o i) (Q i 𝓑 q) (H q) 𝓑 (𝓑.socket (a i) (o i))) →
      FollowsAt (a i) (o i) (P i 𝓑) ((u i).subst H) 𝓑 (𝓑.socket (a i) (o i))) :
    HDoes Γ a o N c P (fun i β μ => (∀ q, ¬ok i q → ∃ ν, L i β q ν) →
      ∃ O, (∀ q, L i β q (O q)) ∧ (u i).Dist (.one O) μ) s (fun i => (u i).Out (ans i)) K := by
  classical
  obtain ⟨t, h⟩ := h
  let H i q : Alg holeSig ((S i).Answer q) := if hq : ok i q then Alg.tick.bind fun _ => t ⟨i, q, hq⟩ else .stuck
  have eq {i q} (hq : ok i q) : H i q = Alg.tick.bind fun _ => t ⟨i, q, hq⟩ := dite_eq_left hq
  have each {i q} {Φ : Alg holeSig ((S i).Answer q) → Prop} (yes : ∀ hq, Φ (Alg.tick.bind fun _ => t ⟨i, q, hq⟩))
      (no : Φ .stuck) : Φ (H i q) := by
    unfold H
    split
    exacts [yes _, no]
  have fast : HFast (Γ.query S ok) (a ·.1) (o ·.1) (N ·.1) (fun x => p x.1 x.2.1) fun x => H x.1 x.2.1 :=
    h.fast.ticked.congr fun x => (eq x.2.2).symm
  have sure i q : (H i q).Sure holeAns (ans i q) :=
    each (Φ := (Sure holeAns · _)) (fun hq _ ⟨_, _, out⟩ => h.sure ⟨i, q, hq⟩ _ out) nofun
  have idle {α} : (Alg.stuck : Alg holeSig α).Asks holeAns K :=
    .loop ⊤ trivial (fun _ _ _ _ => trivial) fun _ _ => .pure
  let ans' i q y := ok i q ∧ (H i q).Out holeAns y
  have le i q y (hy : ans' i q y) : ans i q y := sure i q y hy.2
  have known {i q} (asked : (u i).Asked (ans' i) q) : ok i q := asks i q (asked.mono (le i))
  have brisk := time (fun i q y hy => ⟨hy.1, le i q y hy⟩) (.of_asked fast.feas.small)
  have calls i : (u i).total (ans' i) (p i) ≤ c i := le_trans
    (wp_mono_laws (L := .on (ans' i)) (L' := .on (ans i)) (fun q _ hμ y hy => le i q y (hμ y hy)) le_rfl le_rfl)
      (count i)
  obtain ⟨_, -, events⟩ := fast.events
  exact ⟨fun i => (u i).subst (H i),
    { fast := .subst brisk (fast.le (Ctx.Le.refl.ext.cut .var fun x => known x.2.2))
        (fun i q asked _ out => ⟨known asked, out⟩) (fun _ _ => each (fun _ => trivial) trivial) calls
      kind i := .subst_all fun q => each (Φ := (Asks holeAns · K)) (fun hq => .bind .tick fun _ _ => h.kind _) idle
      follows i 𝓑 ready := follows i 𝓑 _ (sure i) fun q hq => eq hq ▸ (h.follows ⟨i, q, hq⟩ 𝓑 ready).tick
      sure i _ out := (out_subst.1 out).mono (sure i)
      goal i β env μ := fun ⟨_, within, law⟩ => HBox.Noise.exists_laws within law (asks i) (sure i)
        (fun q hq M => M.exists_dist (events ⟨i, q, hq⟩))
        fun q hq ν hν => h.goal ⟨i, q, hq⟩ β env ν (distWithin_tick.1 (eq hq ▸ hν)) }⟩

/-- The call `q` of the text `u` is answered by a run of the algorithm `Q q`. -/
theorem calling : HDoes Γ a o N c (fun i 𝓑 => .calling (u i) (Q i 𝓑)) (fun i β μ => (∀ q, ¬ok i q → ∃ ν, L i β q ν) →
    ∃ O, (∀ q, L i β q (O q)) ∧ (u i).Dist (.one O) μ) s (fun i => (u i).Out (ans i)) K :=
  served (P := fun i 𝓑 => .calling (u i) (Q i 𝓑)) h time asks count fun i _ _ sure follows =>
    .calling sure ((asks i).mono follows)

end

/-- The algorithm is a part of the text `f`, which may run it several times. -/
theorem within (h : HDoes Γ a o N c P G s R K) {f : ∀ i {S}, Alg S (γ i) → Alg S (δ i)}
    (natural : ∀ i {S} (t : Alg S (γ i)), f i t = (f i (.ask (S := .fn Unit fun _ => γ i) ())).subst fun _ => t)
    (time : ∀ {ans}, (∀ i q y, ans i q y → R i y) → Brisk Γ ans (fun i => .ask (S := .fn Unit fun _ => γ i) ()) →
      Brisk Γ ans fun i => f i (.ask ()))
    (count : ∀ i, (f i (.ask (S := .fn Unit fun _ => γ i) ())).total (fun _ => R i) (fun _ => c i) ≤ c' i) :
    HDoes Γ a o N c' (fun i 𝓑 => (P i 𝓑).within (f i))
      (fun i β μ => ∃ ν, G i β ν ∧ (f i (.ask (S := .fn Unit fun _ => γ i) ())).Dist (.one fun _ => ν) μ) s
      (fun i => (f i (.ask (S := .fn Unit fun _ => γ i) ())).Out fun _ => R i) K := by
  refine (served (S := fun i => .fn Unit fun _ => γ i) (ok := ⊤) (Q := fun i 𝓑 _ => P i 𝓑) (L := fun i β _ => G i β)
    (ans := fun i _ => R i) (p := fun i _ => c i) (h.le (Δ := Γ.query _ ⊤) (φ := (·.1)) Ctx.Le.refl.ext)
      (fun le brief => time (fun i q y hy => (le i q y hy).2)
      (brief.ask (.const _))) (fun _ _ _ => trivial) count fun i 𝓑 H sure follows => ?_).imp
    fun i β μ law => (law fun _ no => (no trivial).elim).elim fun O hO => ⟨O (), hO.1 (), hO.2⟩
  rw [show (f i (.ask ())).subst H = f i (H ()) from (natural i (H ())).symm]
  refine (follows () trivial).within fun serves => ?_
  rw [natural, natural i (H ())]
  exact .under (ans := ⊤) (fun _ _ _ => trivial) fun _ _ => serves

/-- Up to `k` runs, until an output passes the test. -/
theorem firstGood {P : ∀ i, Plug → Printed (Option (γ i))} {G R} (h : HDoes Γ a o N c P G s R K) {k : Γ.ι → ℕ}
    (hk : PolyU Γ k) {test : ∀ i, γ i → Bool} (ht : Poly (Γ.all γ) fun y => test y.1 y.2.1) :
    HDoes Γ a o N (fun i => k i * c i) (fun i 𝓑 => (P i 𝓑).within (.firstGood (k i) (test i)))
      (fun i β μ => ∃ ν, G i β ν ∧ ∀ x, 0 ≤ x → ν.prob {y | ¬∃ d ∈ y, test i d} ≤ x →
        μ.prob {y | ¬∃ d ∈ y, test i d} ≤ x ^ k i) s (fun i y => ∀ d ∈ y, test i d) K := by
  refine (h.within (f := fun i _ => .firstGood (k i) (test i)) (fun i _ t => ?_)
    (fun _ run => .firstGood hk run ht.ofAll) fun i => ?_).imp ?_ ?_
  · rw [Alg.firstGood, Alg.firstGood, subst_tries]
    rfl
  · exact (wp_tries (total_ask_le (S := .fn Unit _) ())).trans_eq (by simp)
  · refine fun i β μ ⟨ν, good, law⟩ => ⟨ν, good, fun x pos fails => law.below.pr_le (pow_nonneg pos _) ?_⟩
    rw [ENNReal.ofReal_pow pos]
    exact prob_firstGood_good (fun _ _ => id) (prob_ask_le fun _ e => e ▸ fails)
  · rintro i _ out d rfl
    exact (out_firstGood out).2

/-- The query `x` of the classical algorithm `u` is answered by a run of `Q x`. -/
theorem via {I : Γ.ι → Type} {O : ∀ i, I i → Type} [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i x, Dec (O i x)]
    {bd : ∀ i, I i → ℕ} {ok : ∀ i, I i → Prop} {Q : ∀ i, Plug → ∀ x, Printed (Option (O i x))}
    {L : ∀ i, HBox (a i) (o i) → ∀ x, PMF (Option (O i x)) → Prop} {u : ∀ i, Alg (Ask (I i) (O i)) (γ i)}
    (h : HDoes (Γ.ext I ok) (a ·.1) (o ·.1) (fun _ => 1) (c ·.1) (fun x 𝓑 => Q x.1 𝓑 x.2.1)
      (fun x β => L x.1 β x.2.1) s ⊤ K)
    (time : Fast Γ bd u) (asks : ∀ i, (u i).Asks (askAns (bd i)) (Sum.elim ⊤ (ok i)))
    (count : ∀ i, (u i).total (askAns (bd i)) (Sum.elim 0 1) ≤ c' i)
    (kind : ∀ n, K (.ofJob (coinJob n)) := by exact fun _ => trivial) :
    HDoes Γ a o (fun _ => 1) (fun i => c' i * c i) (fun i 𝓑 => .via (bd i) (u i) (Q i 𝓑))
      (fun i β μ => (∀ x, ¬ok i x → ∃ ν, L i β x ν) →
        ∃ 𝒪 : RandomFunction (I i) (O i), (∀ x, L i β x (𝒪 x)) ∧ (u i).Dist (askLaws (bd i) 𝒪.spec) μ) s ⊤ K := by
  classical
  obtain ⟨t, h⟩ := h
  obtain ⟨_, -, events⟩ := h.fast.events
  let r i x : Alg holeSig (Option (O i x)) := if hx : ok i x then t ⟨i, x, hx⟩ else .stuck
  have eq {i x} (hx : ok i x) : r i x = t ⟨i, x, hx⟩ := dite_eq_left hx
  have inner := (h.fast.le (Δ := Γ.ext I fun i x => (u i).Asked (askAns (bd i)) (.inr x))
    (Ctx.Le.refl.ext.cut .var fun x => asks _ _ x.2.2)).congr fun x => (eq _).symm
  refine ⟨fun i => (u i).via (bd i) (r i),
    { fast := (HFast.via time inner count).mono (.const 2) (fun _ => le_rfl) fun _ => le_rfl
      kind i := .subst_asked (fun q _ => sure_serve q) ?_
      follows i 𝓑 ready := .via fun x asked => eq (asks i _ asked) ▸ h.follows ⟨i, x, _⟩ 𝓑 ready
      sure _ _ _ := trivial
      goal i β env μ := fun ⟨M, within, law⟩ spare => ?_ }⟩
  · rintro (n | x) asked
    · exact HJob.asks_run (kind n)
    · exact .bind .tick fun _ _ => .bind (eq (asks i _ asked) ▸ h.kind _) fun _ _ => .pure
  let L' : ∀ q, PMF ((Ask (I i) (O i)).Answer q) → Prop :=
    Sum.rec (fun n ν => ν = .uniformOfFintype (Fin n → Bool)) fun x ν => ∃ ν₀, L i β x ν₀ ∧ ν = ν₀.map (clip (bd i x))
  refine (HBox.Noise.exists_laws (L := L') within law (asks i) sure_serve ?_ ?_ ?_).elim fun O' ⟨good, dist⟩ => ?_
  rotate_right
  · choose 𝒪 good' same using fun x => good (.inr x)
    refine ⟨𝒪, good', ?_⟩
    rw [askLaws_spec]
    exact (congrArg (Alg.Dist · _ _) (congrArg _ (funext (Sum.rec (fun n => good (.inl n)) same)))).mp dist
  all_goals rintro (n | x) hx
  · exact fun M => ⟨_, M.fair n⟩
  · refine fun M => (M.exists_dist (events ⟨i, x, hx⟩)).elim fun ν law => ⟨ν.map (clip (bd i x)), fun f => ?_⟩
    exact (wp_tick _).trans ((zero_add _).trans (((eq hx).symm ▸ law).map _ f))
  · exact fun _ ⟨M, _, law⟩ => law.unique (M.fair n)
  · exact fun ν hν => ((distWithin_tick.1 hν).of_map (eq hx ▸ events ⟨i, x, hx⟩)).imp fun _ =>
      .imp_left fun within => h.goal ⟨i, x, hx⟩ β env _ (eq hx ▸ within)
  · exact (hx trivial).elim
  · exact (spare x hx).elim fun ν hν => ⟨_, ν, hν, rfl⟩

end HDoes

/-- Among algorithms with two subroutines, the algorithm does not see the second one. -/
theorem HDoes.toBoth {P : ∀ i, Printed (γ i)} (h : HDoes Γ a o N c (fun i _ => P i) G 0 R K) :
    HDoes (mode := mode.both) Γ a o N c (fun i _ => P i) (fun i δ μ => G i δ μ ∧
      (¬mode.two → ∀ β : HBox (a i) (o i), Among.ok β.env → δ.Alike β.alone → G i β μ)) 0 R K := by
  obtain ⟨t, h⟩ := h
  have both := h.fast.toBoth
  have follows i := Follows.widen (h.follows i) HMode.le_both
  have goal i δ (env : Among.ok δ.env) μ (law : (t i).Dist (holeLaws δ) μ) : G i δ μ ∧
      (¬mode.two → ∀ β : HBox (a i) (o i), Among.ok β.env → δ.Alike β.alone → G i β μ) :=
    ⟨h.goal i δ env μ law.within, fun single β env alike => have ⟨_, law', good⟩ := h.exists_law i β env
      (alike.dist single (h.fast.wf i) law').unique law ▸ good⟩
  have kind := h.kind
  have sure := h.sure
  let _ := mode.both
  exact ⟨t, both, kind, follows, sure, fun i δ env μ hμ => goal i δ env μ (both.dist_of_within hμ)⟩

end

/-! ## Algorithms with coherent calls whose number is not counted exactly -/

/-- A call to the second one of two oracles. -/
theorem ShortAns.askRight {Γ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)]
    {ans : ∀ i, AllowedAnswers (S i ⊞ S' i)} (h : ShortAns Γ ans) {q : ∀ i, (S' i).Query}
    (hq : PolyT Γ fun i => InterfaceCode.q (q i)) :
    Brisk Γ ans fun i => (Alg.ask (q i)).inr :=
  h.ask (q := fun i => .inr (q i)) ((PolyT.const _).cons hq)

variable [HMode] [Phase] {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]

/-- The steps bound the calls. -/
theorem HFast.bounded {t : ∀ i, Alg holeSig (γ i)} (h : HFast Γ a o N c t) :
    ∃ m, PBd Γ m ∧ HFast Γ a o N (fun i => N i * m i) t :=
  have ⟨m, hm, cost⟩ := h.cost
  ⟨m, hm, { h with calls i := (wp_mono_laws (fun _ => le_rfl) (fun _ => Nat.cast_le.2
    (HCirc.calls_le_cost.trans (Nat.le_add_left ..))) le_rfl).trans (cost i) }⟩

namespace HDoes

variable [Among] {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {s : ℝ≥0}
  {K : HJob → Prop}

/-- The algorithm is applied to the units `U`, which are circuits of the constructions `B`. -/
theorem after {a' o' : Γ.ι → ℕ} {P : ∀ i, Printed (γ i)} {G R} (h : HDoes Γ a' o' N c (fun i _ => P i) G s R K)
    {U : ∀ i, HUnit (a' i) (o' i)} (poly : Poly Γ U) (cost : PBd Γ fun i => (U i).cost) (wf : ∀ i, (U i).WF (a i) (o i))
    {B : Γ.ι → Construction} (builds : ∀ i, Builds (a i) (o i) (B i) (U i))
    (kind : ∀ i J, K J → K (J.fill (U i)) := by exact fun _ _ _ => trivial) :
    HDoes Γ a o N (fun i => c i * (U i).calls) (fun i _ => (P i).after (B i))
      (fun i β => G i ((U i).box (wf i) β)) s R K :=
  h.fill (Post := ⊤) ⟨poly, cost, wf, fun _ => le_rfl, builds, fun _ _ _ => trivial⟩ kind

theorem ofKind {P G R} {K' : HJob → Prop} (h : HDoes (γ := γ) Γ a o N c P G s R K) (le : ∀ J, K J → K' J) :
    HDoes Γ a o N c P G s R K' :=
  Exists.imp (fun _ h => { h with kind i := (h.kind i).mono le }) h

/-- Calls for fair bits. -/
theorem coins {ok} (kind : ∀ n, K (.ofJob (coinJob n))) : Answer Γ (fun _ => coinSig) ok a o (fun _ => 1) (fun _ _ => 0)
    (fun _ _ => .toss) (fun _ _ _ μ => μ = .uniformOfFintype _) s (fun _ => ⊤) K :=
  .toss (@Poly.var _ (fun _ => ℕ) (fun _ => ⟨fun n => enc (UnaryNumber.mk n)⟩) _) kind

/-- As `Answer`, in polynomial time and with a number of calls of the box that is not counted. -/
abbrev AnswerUncounted (Γ : Ctx) (S : Γ.ι → Interface) [∀ i, InterfaceCode (S i)] (ok : ∀ i, (S i).Query → Prop)
    (a o : Γ.ι → ℕ) (Q : ∀ i, Plug → ∀ q, Printed ((S i).Answer q))
    (L : ∀ i, HBox (a i) (o i) → ∀ q, PMF ((S i).Answer q) → Prop) (s : ℝ≥0) (ans : ∀ i, AllowedAnswers (S i))
    (K : HJob → Prop) : Prop :=
  ∃ c, HDoes (Γ.query S ok) (a ·.1) (o ·.1) (fun _ => 1) c (fun x 𝓑 => Q x.1 𝓑 x.2.1) (fun x β => L x.1 β x.2.1) s
    (fun x => ans x.1 x.2.1) K

/-- The calls to two oracles are treated separately. -/
theorem AnswerUncounted.add {ok : ∀ i, (S i ⊞ S' i).Query → Prop} {Q L ans}
    (hl : AnswerUncounted Γ S (fun i q => ok i (.inl q)) a o (fun i 𝓑 q => Q i 𝓑 (.inl q))
      (fun i β q => L i β (.inl q)) s
      (fun i q => ans i (.inl q)) K)
    (hr : AnswerUncounted Γ S' (fun i q => ok i (.inr q)) a o (fun i 𝓑 q => Q i 𝓑 (.inr q))
      (fun i β q => L i β (.inr q)) s
      (fun i q => ans i (.inr q)) K) : AnswerUncounted Γ (fun i => S i ⊞ S' i) ok a o Q L s ans K := by
  classical
  obtain ⟨c, hl⟩ := hl
  obtain ⟨c', hr⟩ := hr
  refine ⟨_, HDoes.add (N := fun _ => 1) (p := fun i => Sum.elim (fun q => if h : ok i (.inl q) then c ⟨i, q, h⟩ else 0)
    fun q => if h : ok i (.inr q) then c' ⟨i, q, h⟩ else 0) (hl.calls ?_) (hr.calls ?_)⟩ <;>
    exact fun ⟨i, q, h⟩ => by simp [show ok i _ from h]

/-- The call `q` of the text `u` is answered by a run of the algorithm `Q q`. The oracle of the conclusion answers the
queries that are not `ok`, which `u` does not ask, by `default`. -/
theorem AnswerUncounted.calling {ok : ∀ i, (S i).Query → Prop} {Q L} {ans : ∀ i, AllowedAnswers (S i)}
    (h : AnswerUncounted Γ S ok a o Q L s ans K) {u : ∀ i, Alg (S i) (γ i)} (asks : ∀ i, (u i).Asks (ans i) (ok i))
    (time : ∀ {ans'}, (∀ i q y, ans' i q y → (u i).Asked (ans i) q ∧ ans i q y) → ShortAns Γ ans' → Brisk Γ ans' u)
    (default : ∀ i q, (S i).Answer q) : ∃ c, HDoes Γ a o (fun _ => 1) c (fun i 𝓑 => .calling (u i) (Q i 𝓑))
      (fun i β μ => ∃ O, (∀ q, ok i q → L i β q (O q)) ∧ (u i).Dist (.one O) μ) s ⊤ K := by
  obtain ⟨_, t, h⟩ := h
  obtain ⟨m, hm, fast⟩ := h.fast.bounded
  let outs i : AllowedAnswers (S i) :=
    fun q y => ∃ asked : (u i).Asked (ans i) q, (t ⟨i, q, asks i q asked⟩).Out holeAns y
  have le i q y : outs i q y → ans i q y := fun ⟨_, out⟩ => h.sure ⟨i, q, _⟩ y out
  have short : ShortAns Γ outs := Small.mono (ShortAns.of_asked (ans := outs) ((fast.feas.small.le
    (.query_mono asks)).mono fun _ _ out => out.2)) fun _ _ out => ⟨out.1, out⟩
  have timed := time (fun i q y out => ⟨out.1, le i q y out⟩) short
  have φ := Ctx.Le.query_mono (Γ := Γ) fun i q (asked : (u i).Asked (outs i) q) => asks i q (asked.mono (le i))
  obtain ⟨M, -, bound⟩ := (hm.le φ).of_ext timed.feas.asks
  obtain ⟨E, -, events⟩ := timed.events
  have few : Answer Γ S (fun i => (u i).Asked (outs i)) a o (fun _ => 1) (fun i _ => M i) Q
      (fun i β q ν => ok i q → L i β q ν) s outs K :=
    ⟨_, (fast.le φ).mono (.const 1) (fun _ => le_rfl) fun x => (one_mul _).trans_le (bound _ _ x.2.2),
      fun _ => h.kind _, fun x => h.follows ⟨x.1, x.2.1, _⟩, fun x _ out => ⟨x.2.2.mono (le _), out⟩,
      fun x β env μ hμ ok => h.goal ⟨x.1, x.2.1, ok⟩ β env μ hμ⟩
  refine ⟨_, (HDoes.calling few (fun le _ => timed.mono fun i q y hy => (le i q y hy).2) (fun _ _ => id) fun i =>
    total_le_of_events (fun _ _ => le_rfl) (events i)).imp' (fun i β μ env _ law => law fun q _ => ?_)
      fun _ _ _ => trivial⟩
  by_cases hq : ok i q
  exacts [(h.exists_law ⟨i, q, hq⟩ β env).imp fun _ law _ => law.2, ⟨.pure (default i q), (absurd · hq)⟩]

end HDoes

end QL
