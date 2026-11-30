/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Calls.Fast
import QL.Run.Texts.Repeat

/-! # Jobs that are carried out up to an error

A compiler from one set of gates to another changes the law of each job by at most `η` and leaves alone the jobs that
consist of Hadamard gates and classical reversible gates. An algorithm stays within the budget `s` if `η` times the
number of its jobs is at most `s`. -/

public section

namespace QL

open Alg Common
open scoped ENNReal NNReal

/-! ## The cost of a part is at most the cost of the whole -/

/-- The algorithm that answers a query is a part of the whole, if all answers in `ans` can be given. -/
theorem Alg.Asked.total_le_subst {S S' : Interface} {α : Type} {ans : AllowedAnswers S} {t : Alg S α}
    {ans' : AllowedAnswers S'} {h : ∀ q, Alg S' (S.Answer q)} {p : S'.Query → ℕ} {q} (asked : t.Asked ans q)
    (given : ∀ q, t.Asked ans q → ∀ y, ans q y → (h q).Out ans' y) : (h q).total ans' p ≤ (t.subst h).total ans' p := by
  rw [total, total, wp_subst]
  exact asked.le_wp (fun q o y _ hy => (given q o y hy).le_wp_on)
    fun _ => wp_mono (good_on ..) fun _ _ => zero_le

/-! ## Noise -/

variable {a o a' o' : ℕ} {α : Type}

/-- A Hadamard gate or a classical reversible gate on visible wires. -/
@[expose] def HGate.Bare {ι ρ : Type} : HGate ι ρ → Prop
  | gate (.h _) | gate (.xor ..) | ccx .. => True
  | _ => False

/-- The job consists of Hadamard gates and classical reversible gates on visible wires. -/
@[expose] def HJob.Bare (J : HJob) : Prop := J.gates.All HGate.Bare

theorem HJob.bare_coinJob (n : ℕ) : (ofJob (coinJob n)).Bare :=
  HCirc.all_of.2 (List.forall_mem_map.2 (List.forall_mem_map.2 fun _ _ => trivial))

private theorem HGate.Bare.map {ι κ ρ σ : Type} {g : HGate ι ρ} (h : g.Bare) (e : ι → κ) (f : ρ → σ) :
    (g.map e f).Bare := by
  cases g with
  | gate g => cases g <;> exact h
  | _ => exact h

theorem HJob.Bare.fill {J : HJob} (h : J.Bare) (T : HUnit a' o') : (J.fill T).Bare := by
  refine (HCirc.all_fill h fun g hg => ?_).on fun _ hg => HGate.Bare.map hg ..
  cases g with
  | gate g => exact HCirc.all_of.2 (List.forall_mem_singleton.2 (by cases g <;> exact hg))
  | _ => exact hg.elim

theorem Hole.length_of_map_take {μ : PMF (List Bool)} {w w' : ℕ} (le : w ≤ w') (len : ∀ l, μ l ≠ 0 → l.length = w')
    {l} (hl : μ.map (·.take w) l ≠ 0) : l.length = w := by
  obtain ⟨l', hl', rfl⟩ := (PMF.mem_support_map_iff ..).1 hl
  exact List.length_take_of_le (le.trans_eq (len l' hl').symm)

variable [HMode] [Phase]

/-- A way to carry out the jobs with an error: `law J` is within `η` of the law of the job `J` with the box `β`, and
equal to it if the job is bare. -/
structure HBox.Noise (β : HBox a o) : Type where
  η : ℝ
  law : HJob → PMF (List Bool)
  len : ∀ J l, law J l ≠ 0 → l.length = J.w
  near : ∀ J, J.WF a o → (law J).totalVariation (J.law β) ≤ η
  bare : ∀ J, J.WF a o → J.Bare → law J = J.law β

namespace HBox.Noise

variable {β : HBox a o} (N : β.Noise) {s s' : ℝ≥0} {t : Alg holeSig α}

/-- The laws of the jobs. -/
@[expose] def laws : Laws holeSig := .one N.law

/-- The errors of the jobs of `t` add up to at most `s`. -/
@[expose] def Within (s : ℝ≥0) (t : Alg holeSig α) : Prop := t.total N.laws.ans 1 * .ofReal N.η ≤ s

variable (β) in
/-- No error. -/
@[expose] noncomputable def none : β.Noise :=
  ⟨0, (·.law β), fun _ _ => HJob.length_of_law, fun _ _ => (PMF.tv_self _).le, fun _ _ _ => rfl⟩

theorem within_none : (none β).Within s t := by simp [Within, none]

theorem holeAns_of_laws (J l) (h : N.laws.ans J l) : holeAns J l :=
  have ⟨_, e, h⟩ := h; N.len J l (e ▸ h)

theorem fair : Fair N.laws := fun n f => by
  have coins : N.law (.ofJob (coinJob n)) = (HJob.ofJob (coinJob n)).law β :=
    N.bare _ (HJob.wf_ofJob (wf_coinJob n)) (HJob.bare_coinJob n)
  refine .trans ?_ (fair_hole β n f)
  change N.laws.fn 0 (.ofJob (coinJob n)) _ = (holeLaws β).fn 0 (.ofJob (coinJob n)) _
  simp only [Laws.fn, laws, Laws.one, holeLaws, coins]
  rfl

theorem exists_dist {E : ℕ} (h : t.events (.on holeAns) ≤ E) : ∃ μ, t.Dist N.laws μ :=
  exists_dist_on N.len (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) h)

variable {N}

theorem Within.mono (h : N.Within s t) (le : s ≤ s') : N.Within s' t := h.trans (ENNReal.coe_le_coe.2 le)

theorem Within.of_le {γ : Type} {u : Alg holeSig γ} (h : N.Within s t)
    (le : u.total N.laws.ans 1 ≤ t.total N.laws.ans 1) : N.Within s u := (mul_le_mul_left le _).trans h

/-- It is enough to count the jobs for arbitrary outcomes. -/
theorem within_of_events {E : ℕ} (h : t.events (.on holeAns) ≤ E) (le : E * N.η ≤ s) : N.Within s t := by
  have jobs : t.total N.laws.ans 1 ≤ E := (count_le_events fun _ => le_rfl).trans
    ((events_mono fun J l ⟨_, hμ, hl⟩ => N.holeAns_of_laws J l (hμ l hl)).trans h)
  refine (mul_le_mul_left jobs _).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul E.cast_nonneg, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal le

private theorem nearLaws (wf : t.Asks holeAns (HJob.WF a o)) : t.NearLaws N.laws (holeLaws β) fun _ => N.η := by
  rintro J asked _ rfl
  exact ⟨_, rfl, N.near J (wf J (asked.mono N.holeAns_of_laws))⟩

private theorem Within.errors (h : N.Within s t) : t.wp (N.laws.fn fun _ => .ofReal N.η) 0 0 ≤ s := by
  refine le_trans ?_ ((mul_comm ..).trans_le h)
  refine (wp_price_le_mul (p := fun _ => 1) (τ := 0) (by simp) fun _ _ => (mul_one _).ge).trans ?_
  exact mul_le_mul_right ((wp_le_wp_on fun _ _ => id).trans_eq (by simp [total])) _

theorem Within.prob_le (h : N.Within s t) (wf : t.Asks holeAns (HJob.WF a o)) (P) :
    t.prob N.laws P ≤ t.prob (holeLaws β) P + s := (nearLaws wf).prob_le.trans (add_le_add_right h.errors _)

theorem Within.tv_le (h : N.Within s t) (wf : t.Asks holeAns (HJob.WF a o)) {μ ν} (hμ : t.Dist N.laws μ)
    (hν : t.Dist (holeLaws β) ν) : μ.totalVariation ν ≤ s :=
  (nearLaws wf).tv_le hμ hν s.2 (h.errors.trans_eq ENNReal.ofReal_coe_nnreal.symm)

/-! ### The box is a unit -/

variable {T : HUnit a' o'} (hT : T.WF a o)

/-- The jobs with copies of `T` are carried out with an error. -/
@[expose] noncomputable def fill (N : β.Noise) (hT : T.WF a o) : (T.box hT β).Noise where
  η := N.η
  law J := (N.law (J.fill T)).map (·.take J.w)
  len J _ := Hole.length_of_map_take HJob.le_w_fill (N.len _)
  near J wf := HJob.law_fill wf hT β ▸ (PMF.tv_map_le ..).trans (N.near _ (wf.fill hT))
  bare J wf bare := by rw [N.bare _ (wf.fill hT) (bare.fill T), HJob.law_fill wf hT β]

private theorem dist_fill (J : HJob) : (Hole.fill T J).Dist N.laws ((N.fill hT).law J) :=
  (Law.ask (S := holeSig) (q := J.fill T) rfl).map _

theorem wp_fill (f : α → ℝ≥0∞) :
    (t.subst (Hole.fill T)).wp (N.laws.fn 0) 0 f = t.wp ((N.fill hT).laws.fn 0) 0 f := by
  rw [wp_subst]
  congr 1
  funext J g
  exact (dist_fill hT J g).trans (Law.ask (S := holeSig) (L := (N.fill hT).laws) (q := J) rfl g).symm

theorem Within.fill (h : N.Within s (t.subst (Hole.fill T))) : (N.fill hT).Within s t := by
  refine le_trans (mul_le_mul_left ?_ _) h
  rw [total, total, wp_subst]
  refine wp_mono_fn (ans := ⊤) ((good_on ..).subst _).top le_rfl fun J _ g => ?_
  refine (Laws.fn_le_const (x := (Laws.on N.laws.ans).fn 0 (J.fill T) fun l => g (l.take J.w)) ?_).trans ?_
  · rintro y ⟨_, hμ, hy⟩
    obtain ⟨_, rfl, outcome⟩ := hμ y hy
    obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 outcome
    exact le_add_self.trans (Laws.le_fn_on (S := holeSig) (q := J.fill T) (f := fun l => g (l.take J.w)) ⟨_, rfl, hl⟩)
  · exact add_le_add le_rfl (zero_add _).le

/-! ### The queries of a classical algorithm are answered by algorithms with coherent calls -/

variable {I γ : Type} {O : I → Type} [∀ x, Enc (O x)] {bd : I → ℕ} {t : Alg (Ask I O) γ}
  {r : ∀ x, Alg holeSig (Option (O x))}

private theorem Within.query (h : N.Within s (t.via bd r)) {𝒪 : RandomFunction I O}
    (law : ∀ x, t.Asked (askLaws bd 𝒪.spec).ans (.inr x) → (r x).Dist N.laws (𝒪 x)) {x}
    (asked : t.Asked (askLaws bd 𝒪.spec).ans (.inr x)) : N.Within s (r x) := by
  refine h.of_le (le_trans ?_ (asked.total_le_subst ?_))
  · refine le_trans ?_ (le_add_self.trans le_wp_tick)
    exact wp_mono (good_on ..) fun _ _ => zero_le
  · rintro (n | x) asked y hy
    · obtain ⟨_, rfl, hy⟩ := hy
      exact (N.fair n).out hy
    · obtain ⟨_, rfl, z, hz, rfl⟩ := askLaws_ans_inr.1 hy
      exact ⟨(), Out.stop rfl, z, (law x asked).out hz, rfl⟩

/-- If the algorithms `r x` have the property `G x` whenever they stay within the budget, then `t` is served by an
oracle with this property. -/
theorem Within.exists_orc (h : N.Within s (t.via bd r)) {ok : I → Prop} {G : ∀ x, PMF (Option (O x)) → Prop}
    (asks : t.Asks (askAns bd) (Sum.elim ⊤ ok)) (fin : ∀ x, ok x → ∃ E : ℕ, (r x).events (.on holeAns) ≤ E)
    (good : ∀ x, ok x → ∀ N : β.Noise, N.Within s (r x) → ∀ μ, (r x).Dist N.laws μ → G x μ)
    (other : ∀ x, ¬ok x → ∃ μ, G x μ) :
    ∃ 𝒪 : RandomFunction I O, (∀ x, G x (𝒪 x)) ∧ ∀ P, (t.via bd r).prob N.laws P ≤ t.prob (askLaws bd 𝒪.spec) P := by
  classical
  choose law dist using fun (N : β.Noise) x (hx : ok x) => (fin x hx).elim fun _ => N.exists_dist
  choose spare spare_good using other
  let orc (N : I → β.Noise) : RandomFunction I O := fun x => if hx : ok x then law (N x) x hx else spare x hx
  have serves (N x) (hx : ok x) : (r x).Dist (N x).laws (orc N x) := by simpa [orc, hx] using dist (N x) x hx
  let kept x := if N.Within s (r x) then N else none β
  have within x : (kept x).Within s (r x) := by
    unfold kept
    split
    exacts [‹_›, within_none]
  refine ⟨orc kept, fun x => ?_, fun P => ?_⟩
  · by_cases hx : ok x
    · exact good x hx _ (within x) _ (serves kept x hx)
    · simpa only [orc, hx, dite_false] using spare_good x hx
  have noisy x (asked : t.Asked (askLaws bd (orc fun _ => N).spec).ans (.inr x)) :=
    serves (fun _ => N) x (asks _ (asked.mono askAns_of_laws))
  refine (Plugs.prob_le ⟨N.fair, fun x asked => .of_dist (noisy x asked) rfl⟩ P).trans_eq ?_
  refine (wp_congr_fn (Laws.good ..) ?_ _).symm
  rintro (n | x) asked
  · rfl
  · have same : orc kept x = orc (fun _ => N) x := by simp only [orc, kept, ite_eq_left (h.query noisy asked)]
    funext f
    simp only [Laws.fn, askLaws_spec, Laws.one, RandomFunction.clip, same]

end HBox.Noise

/-! ## Laws and probabilities within a budget -/

namespace Alg

variable {β : HBox a o} {s s' : ℝ≥0} {t : Alg holeSig α} {μ ν : PMF α} {P Q : α → Prop} {x : ℝ≥0∞}

/-- The output has the law `μ` when the jobs are carried out with errors that add up to at most `s`. -/
@[expose] def DistWithin (t : Alg holeSig α) (β : HBox a o) (s : ℝ≥0) (μ : PMF α) : Prop :=
  ∃ N : β.Noise, N.Within s t ∧ t.Dist N.laws μ

/-- The largest probability of `P` when the jobs are carried out with errors that add up to at most `s`. -/
@[expose] noncomputable def risk (t : Alg holeSig α) (β : HBox a o) (s : ℝ≥0) (P : α → Prop) : ℝ≥0∞ :=
  ⨆ (N : β.Noise) (_ : N.Within s t), t.prob N.laws P

theorem Law.within (h : t.Dist (holeLaws β) μ) : t.DistWithin β s μ := ⟨.none β, HBox.Noise.within_none, h⟩

theorem DistWithin.mono (h : t.DistWithin β s μ) (le : s ≤ s') : t.DistWithin β s' μ :=
  h.imp fun _ => .imp_left (·.mono le)

theorem DistWithin.tv_le (h : t.DistWithin β s μ) (wf : t.Asks holeAns (HJob.WF a o)) (hν : t.Dist (holeLaws β) ν) :
    μ.totalVariation ν ≤ s := have ⟨_, within, law⟩ := h; within.tv_le wf law hν

theorem DistWithin.le_pr (h : t.DistWithin β s μ) {p : ℝ} (hp : p ≤ 1)
    (fails : (t.risk β s fun a => ¬P a) ≤ .ofReal (1 - p)) : p ≤ μ.prob {a | P a} :=
  have ⟨N, within, law⟩ := h
  law.below.le_pr hp ((le_iSup₂_of_le N within le_rfl).trans fails)

theorem DistWithin.fill {T : HUnit a' o'} (hT : T.WF a o) (h : (t.subst (Hole.fill T)).DistWithin β s μ) :
    t.DistWithin (T.box hT β) s μ :=
  have ⟨N, within, law⟩ := h
  ⟨N.fill hT, within.fill hT, fun f => (HBox.Noise.wp_fill hT f).symm.trans (law f)⟩

theorem DistWithin.of_map {γ : Type} {g : α → γ} {ν} (h : (t.bind fun y => pure (g y)).DistWithin β s ν) {E : ℕ}
    (events : t.events (.on holeAns) ≤ E) : ∃ μ, t.DistWithin β s μ ∧ ν = μ.map g :=
  have ⟨N, within, law⟩ := h
  have ⟨μ, hμ⟩ := N.exists_dist events
  ⟨μ, ⟨N, within, hμ⟩, law.unique (hμ.map g)⟩

theorem risk_le (h : ∀ N : β.Noise, N.Within s t → t.prob N.laws P ≤ x) : t.risk β s P ≤ x := iSup₂_le h

theorem prob_le_risk : t.prob (holeLaws β) P ≤ t.risk β s P :=
  le_iSup₂_of_le (HBox.Noise.none β) HBox.Noise.within_none le_rfl

theorem risk_le_add (wf : t.Asks holeAns (HJob.WF a o)) : t.risk β s P ≤ t.prob (holeLaws β) P + s :=
  risk_le fun _ within => within.prob_le wf P

theorem risk_mono (h : ∀ a, P a → Q a) : t.risk β s P ≤ t.risk β s Q :=
  iSup₂_mono fun _ _ => prob_mono fun a _ => h a

theorem risk_fill {T : HUnit a' o'} (hT : T.WF a o) : (t.subst (Hole.fill T)).risk β s P ≤ t.risk (T.box hT β) s P :=
  risk_le fun N within => le_iSup₂_of_le (N.fill hT) (within.fill hT) (HBox.Noise.wp_fill hT _).le

/-- A classical algorithm that fails with probability at most `x` for every oracle with the property `G`. -/
theorem risk_via {I : Type} {O : I → Type} [∀ q, Enc (O q)] {bd : I → ℕ} {t : Alg (Ask I O) α}
    {r : ∀ q, Alg holeSig (Option (O q))} {ok : I → Prop} {G : ∀ q, PMF (Option (O q)) → Prop}
    (asks : t.Asks (askAns bd) (Sum.elim ⊤ ok)) (fin : ∀ q, ok q → ∃ E : ℕ, (r q).events (.on holeAns) ≤ E)
    (good : ∀ q, ok q → ∀ μ, (r q).DistWithin β s μ → G q μ) (other : ∀ q, ¬ok q → ∃ μ, G q μ)
    (fails : ∀ 𝒪 : RandomFunction I O, (∀ q, G q (𝒪 q)) → t.prob (askLaws bd 𝒪.spec) P ≤ x) :
    (t.via bd r).risk β s P ≤ x := risk_le fun _ within =>
  have ⟨𝒪, serves, le⟩ := within.exists_orc asks fin (fun q hq N w μ law => good q hq μ ⟨N, w, law⟩) other
  (le P).trans (fails 𝒪 serves)

/-- The same if every query may be asked. -/
theorem risk_via_all {I : Type} {O : I → Type} [∀ q, Enc (O q)] {bd : I → ℕ} {t : Alg (Ask I O) α}
    {r : ∀ q, Alg holeSig (Option (O q))} (fin : ∀ q, ∃ E : ℕ, (r q).events (.on holeAns) ≤ E)
    (fails : ∀ 𝒪 : RandomFunction I O, (∀ q, (r q).DistWithin β s (𝒪 q)) → t.prob (askLaws bd 𝒪.spec) P ≤ x) :
    (t.via bd r).risk β s P ≤ x :=
  risk_via (ok := ⊤) (fun q _ => by cases q <;> trivial) (fun q _ => fin q) (fun _ _ _ => id)
    (fun _ no => (no trivial).elim) fails

end Alg

end QL
