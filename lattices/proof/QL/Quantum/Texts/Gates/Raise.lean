/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Gates.Up

/-! # The foreign gates in the jobs of an algorithm are replaced by words over the gates of the machine -/

public section

namespace QL

open Alg Gates
open scoped NNReal

variable {a o : ℕ} {α : Type}

/-- Compiled jobs are carried out with errors: both errors add up. -/
theorem Hole.Compiles.distWithin_add {mode' mode : HMode} {ph' ph : Phase} {D : HJob → HJob} {β β' : HBox a o} {η : ℝ}
    (h : Compiles D β' β η) (hη : 0 ≤ η) (wf : ∀ J : HJob, J.WF a o → (D J).WF (mode := mode') (ph := ph') a o)
    (bare : ∀ J : HJob, J.Bare → (D J).Bare) {t : Alg holeSig α} {E : ℕ} (events : t.events (.on holeAns) ≤ E)
    {s s' : ℝ≥0} (le : E * η ≤ s') {μ} (law : @DistWithin _ _ _ mode' ph' (t.subst (Hole.compiled D)) β' s μ) :
    t.DistWithin β (s + s') μ := by
  obtain ⟨⟨ε, ν, len, near, exact⟩, within, law⟩ := law
  let L : Laws holeSig := .one ν
  have close (J : HJob) (hJ : J.WF a o) : ((ν (D J)).map (·.take J.w)).totalVariation (J.law β) ≤ max ε 0 + η := by
    have words := (PMF.tv_map_le (g := (·.take J.w)) ..).trans (near _ (wf J hJ))
    exact (PMF.tv_triangle ..).trans (add_le_add (words.trans (le_max_left ..)) (h.near J hJ))
  have kept (J : HJob) (hJ : J.WF a o) (plain : J.Bare) : (ν (D J)).map (·.take J.w) = J.law β := by
    rw [exact _ (wf J hJ) (bare J plain), h.bare J hJ plain]
  let N : β.Noise := ⟨_, _, fun J _ => Hole.length_of_map_take (h.wide J) (len _), close, kept⟩
  have jobs : t.total N.laws.ans 1 ≤ (t.subst (Hole.compiled D)).total L.ans 1 := by
    rw [total, total, wp_subst]
    refine wp_mono_fn (ans := ⊤) ((good_on ..).subst _).top le_rfl fun J _ g => ?_
    refine (Laws.fn_le_const (x := (Laws.on L.ans).fn 0 (D J) fun l => g (l.take J.w)) ?_).trans ?_
    · rintro y ⟨_, hμ, hy⟩
      obtain ⟨_, rfl, outcome⟩ := hμ y hy
      obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 outcome
      exact le_add_self.trans (Laws.le_fn_on (S := holeSig) (q := D J) (f := fun l => g (l.take J.w)) ⟨_, rfl, hl⟩)
    · exact add_le_add le_rfl (zero_add _).le
  have few : t.total N.laws.ans 1 ≤ E := (count_le_events fun _ => le_rfl).trans
    ((events_mono fun J l ⟨_, hμ, hl⟩ => N.holeAns_of_laws J l (hμ l hl)).trans events)
  refine ⟨N, ?_, fun g => .trans ?_ (law g)⟩
  · change _ * ENNReal.ofReal (max ε 0 + η) ≤ _
    rw [ENNReal.ofReal_add (le_max_right ..) hη, ENNReal.ofReal_max, ENNReal.ofReal_zero, max_eq_left zero_le, mul_add,
      ENNReal.coe_add]
    refine add_le_add ((mul_le_mul_left jobs _).trans within) ((mul_le_mul_left few _).trans ?_)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul E.cast_nonneg, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal le
  · rw [wp_subst]
    congr 1
    funext J g
    exact (Law.ask (S := holeSig) (L := N.laws) (q := J) rfl g).trans
      ((Law.ask (S := holeSig) (L := L) (q := D J) rfl).map _ g).symm

private theorem HJob.law_take {J : HJob} {β : HBox a o} {w : ℕ} (h : J.w = w) : (J.law β).map (·.take w) = J.law β :=
  PMF.map_eq_self fun _ hl => List.take_of_length_le ((HJob.length_of_law hl).trans h).le

variable {G : Type} [Gates G] [Spelling G] {R : ∀ g : G, List (Placed (arity g))} {J : HJob}

theorem HJob.Bare.up_eq (h : J.Bare) : J.up R = J := by
  refine congrArg (HJob.mk J.w J.r) ((List.map_congr_left fun b hb => ?_).trans (List.map_id _))
  refine Prod.ext rfl ((List.flatMap_congr fun g hg => ?_).trans (List.flatMap_singleton' _))
  have bare := h b hb g hg
  rcases g with (_ | _ | _) | _ <;> first | rfl | exact bare.elim

theorem HJob.calls_up : (J.up R).calls = J.calls := HCirc.calls_lift

variable [Gates.Matrices G] [Enc G] [Spelling.Polys G] [Compiled G] {E : HEnv} [Spelling.Sound G E] {mode : HMode}
  {ph : Phase} {Γ : Ctx} {a o N c L : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg holeSig (γ i)}

variable (G) in
include G in
/-- The algorithm `T` has no foreign gates. If its jobs are carried out with errors of at most `s` in all, those of `t`
are carried out with errors of at most `s + 2^(-L)`. -/
theorem HFast.exists_raised (h : HFast Γ (mode := mode) (ph := ph) a o N c t) (hΓ : (QCtx.of Γ).Ok) (hL : PolyU Γ L) :
    ∃ T : ∀ i, Alg holeSig (γ i), HFast Γ (mode := mode.over fun _ => False) (ph := .all) a o (fun i => N i + 1) c T ∧
      ∀ i (β : HBox (a i) (o i)) s μ, @DistWithin _ _ _ (mode.over fun _ => False) .all (T i) β s μ →
        @DistWithin _ _ _ mode ph (t i) (β.over E) (s + 2⁻¹ ^ L i) μ := by
  obtain ⟨_, _, up, words⟩ := Compiled.exists_compiles (G := G)
  obtain ⟨n, hn, jobs⟩ := letI := mode; letI := ph; h.exists_jobs_le hΓ
  let digits (i) (J : HJob) := L i + (n i).size + J.gates.count.size
  have precision : PolyU (Γ.all fun _ => HJob) fun p => L p.1 + (n p.1).size := (hL.un_add hn.un_size).weaken
  have exact : PolyU (Γ.all fun _ => HJob) fun p => digits p.1 p.2.1 :=
    precision.un_add Poly.var.hjob_gates.hcirc_count.un_size
  obtain ⟨m, hm, cost⟩ := Poly.cost_hjob_up (Γ := Γ.all fun _ => HJob) (R := fun p => up (digits p.1 p.2.1)) .var
    (words.poly_up exact.weaken .var)
  have wf i (J : HJob) (hJ : J.WF (mode := mode) (ph := ph) (a i) (o i)) :=
    (hJ.mono (ph' := .all) .refl fun _ => trivial).up (R := up (digits i J))
  refine ⟨_, h.compiled (D := fun i J => J.up (up (digits i J))) (.hjob_up_words words precision .var) hm
    (fun _ _ => le_rfl) (fun _ _ => HJob.calls_up.le)
    (fun i J => (cost ⟨i, J, trivial⟩).trans ((mul_comm ..).trans_le (Nat.mul_le_mul_right _ (Nat.le_succ _)))) wf,
    fun i β s μ law => ?_⟩
  have same (J : HJob) (hJ : J.WF (a i) (o i)) :
      ((J.up (up (digits i J))).law β).map (·.take J.w) = (J.up (up (digits i J))).law (β.over E) :=
    (HJob.law_take rfl).trans
      (HJob.WF.law_over (mode := mode.over fun _ => False) (ph := .all) (β := β) (E := E) (wf i J hJ) nofun).symm
  have compiles : Hole.Compiles (fun J => J.up (up (digits i J))) β (β.over E) (2⁻¹ ^ (L i + (n i).size)) := by
    refine ⟨fun _ => le_rfl, fun J hJ => (same J hJ).symm ▸ ?_, fun J hJ bare => (same J hJ).trans ?_⟩
    · have anyPhase := hJ.mono (ph' := .all) .refl fun _ => trivial
      exact (HJob.tv_law_up (β := β.over E) rfl (words.near_up _) (by positivity) anyPhase).trans
        (mul_half_pow_add_size_le le_rfl _)
    · rw [bare.up_eq]
  exact compiles.distWithin_add (by positivity) (wf i) (fun J bare => by rwa [bare.up_eq]) (jobs i)
    (by simpa using mul_half_pow_add_size_le le_rfl (L i)) law

end QL
