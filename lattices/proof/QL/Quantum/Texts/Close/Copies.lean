/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Texts.Gates.Write
import QL.Quantum.Texts.Close.Words
import QL.Quantum.Listing.Read.Kinds
import QL.Quantum.Texts.Gates.Assemble
public import QL.Quantum.Texts.Gates.Down
public import QL.Quantum.Texts.Calls.Serves
public import QL.Quantum.Texts.Close.Mixture
import QL.Quantum.Texts.Basic
import QL.Comb.Digits

/-! # Closing on copies of the advice: the templates are written out with the gates of the given circuit -/

public section

namespace QL

open Common Density Alg

variable {G : Type} [Gates G] {a o w k t r : ℕ}

/-- The given circuit with the advice `σ` on the first qubits of its register. -/
noncomputable abbrev Common.QuantumCircuit.SpeltAs.box [Gates.Matrices G] {G₀ : Type} [Gates G₀] [Gates.Matrices G₀]
    [Gates.Lawful G₀] {C : Common.QuantumCircuit G₀}
    {U : Density.StepList (C.inputQubits + C.outputQubits + C.otherQubits) G} (h : C.SpeltAs U) {σ : Crypto.QState k}
    (hσ : IsState σ) (le : k ≤ C.otherQubits) (E : HEnv := .trivial) : HBox C.inputQubits C.outputQubits :=
  C.boxM h.wf (C.padded hσ le) E

/-- The outcomes of a circuit are read in full. -/
theorem Density.clip_lab [Gates.Matrices G] (σ : Crypto.QState k) :
    RandomFunction.clip (fun R : Routine k G => R.out.length * 2 + 1) (laboratory σ G) = laboratory σ G :=
  funext fun R => by
  simp only [RandomFunction.clip, laboratory, Routine.law, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun y => ?_)
  exact clip_eq_some.2 ⟨rfl, (leafCount_bits_le _).trans (by simp [mul_comm])⟩

variable {α : Type} {τ : Alg (Ask (Template G) fun _ => List Bool) α} {write : Template G → Routine k G}

/-- The templates are written out before they are handed to the oracle. -/
@[expose] def Alg.sent (τ : Alg (Ask (Template G) fun _ => List Bool) α) (write : Template G → Routine k G) :
    Alg (Ask (Routine k G) fun _ => List Bool) α := τ.via (·.qubits * 2 + 1) fun T => query (write T)

theorem shown_sent [Enc G] {as : Template G → Routine k G → Prop}
    (measured : ∀ {T R}, as T R → R.out.length = T.qubits)
    (written : τ.Asks (askAns (·.qubits * 2 + 1)) (Sum.elim ⊤ fun T => as T (write T)))
    {W l y} (run : (τ.sent write).Shown (askDisplay (·.out.length * 2 + 1) W) l y) :
    τ.Shown (sentDisplay as W) l y := by
  have short {T : Template G} {R : Routine k G} (hR : as T R) {l} {o : Option (List Bool)}
      (seen : (askDisplay (O := fun _ => List Bool) (·.out.length * 2 + 1) W).call (.inr R) l (some o)) :
      ∀ b ∈ o, leafCount b ≤ T.qubits * 2 + 1 := by
    obtain ⟨_, _, -, -, ⟨-, ⟨⟩⟩ | ⟨_, ⟨_, _, -, ⟨-, read⟩, -⟩, same⟩⟩ := seen
    exact fun b hb => ((read b).1 ((same _ rfl).symm.trans hb)).2.trans_eq (congrArg (· * 2 + 1) (measured hR))
  refine Shown.of_subst (D := askDisplay _ W) (ans' := askAns (·.qubits * 2 + 1)) rfl ?_ ?_ run
  · rintro (n | T) l y shown
    exacts [trivial, shown.elim fun _ h => short h.1 h.2]
  rintro (n | T) asked l y shown
  · exact shown
  refine ⟨_, written _ asked, ?_⟩
  obtain ⟨idle, rfl⟩ | ⟨_, _, _, idle, answered, rfl⟩ := shown <;> obtain rfl := shown_tick idle
  · exact (Display.starts_ask ..).1 _
  obtain ⟨begun, rfl⟩ | ⟨_, o, _, seen, ⟨rfl, clipped⟩, rfl⟩ := answered
  · exact begun
  rw [clip_of_le (short (written _ asked) seen)] at clipped
  obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, read, same⟩⟩ := seen
  exact ⟨first, l, by simp, idle, .inr ⟨_, read, fun b hb => (clipped b hb).trans (same _ rfl)⟩⟩

/-- A routine takes as many copies as its template has registers. -/
private theorem spends_sent {U : Density.StepList (a + o + w) G} {L : OracleClass (Routine k G) fun _ => List Bool} :
    (τ.sent (·.write U k)).wp
      ((Laws.on (askLaws (·.out.length * 2 + 1) L).ans).fn (Sum.elim 0 fun R : Routine k G => R.copyCount)) 0 0 ≤
      τ.wp ((Laws.on (askAns (·.qubits * 2 + 1))).fn (Sum.elim 0 fun T : Template G => T.registerCount)) 0 0 := by
  refine wp_via_on (fun _ => ?_) (fun _ _ => ?_) 0
  · exact (Laws.fn_le (x := 0) fun _ _ => by simp).trans (add_zero _).le
  · exact (zero_add _).trans_le ((Laws.fn_le (x := 0) fun _ _ => by simp).trans (add_zero _).le)

private theorem asks_sent {ok : Routine k G → Prop} {ans}
    (h : ∀ T : Template G, τ.Asked ⊤ (Sum.inr T) → ok (write T)) :
    (τ.sent write).Asks ans (Sum.elim ⊤ ok) := by
  refine .subst_asked (ans := ⊤) (fun _ _ _ _ => trivial) ?_
  rintro (n | T) asked
  · exact .ask trivial
  · exact .bind (fun _ ticked => (not_asked_tick ticked).elim) fun _ _ => .bind (.ask (h T asked)) fun _ _ => .pure

/-- The oracle that runs circuits on copies of `σ` stands in for the oracle `L` for templates. -/
theorem plugs_sent [Gates.Matrices G] {σ : Crypto.QState k} {L : OracleClass (Template G) fun _ => List Bool}
    (law : ∀ T, τ.Asked (askLaws (·.qubits * 2 + 1) L).ans (.inr T) → laboratory σ G (write T) ∈ L T) :
    Plugs (·.qubits * 2 + 1) τ (fun T => query (write T)) (askLaws (·.out.length * 2 + 1) (laboratory σ G).spec) L :=
  ⟨fair_ask, fun T asked => .of_dist (dist_query _) ((clip_lab (G := G) σ).symm ▸ law T asked)⟩

section
variable [Enc G] [Spelling G] [HMode] [Phase] {Γ : Ctx} {a o N c : Γ.ι → ℕ} {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
  {t : ∀ i, Alg holeSig (γ i)} (fast : HFast Γ a o N c t)
include fast

omit [Enc G] in
/-- The templates of the jobs are well formed and of polynomial size: at most three times the cost of the job. -/
theorem HFast.exists_templates (hN : PBd Γ N) : Γ.Bdd fun i M => ∀ ans, ((t i).subst (Hole.trusted · G)).Asks ans
    (Sum.elim ⊤ fun T => T.WellFormed (a i) (o i) ∧ (¬HMode.allow → T.Plain) ∧ T.size ≤ M) := by
  obtain ⟨m, hm, cost⟩ := fast.cost_le
  refine ⟨fun i => 3 * (N i * m i), (PBd.const 3).mul (hN.mul hm), fun i ans =>
    .subst_asked (fun J _ => sure_trusted J) fun J asked => .bind (.ask ?_) fun _ _ => .pure⟩
  have wf := fast.wf i J asked
  exact ⟨wf.template, fun plain => wf.plain_template plain,
    HJob.size_template_le.trans (Nat.mul_le_mul_left _ (cost i J asked))⟩

/-- The text that sends the templates is fast if they are written out in polynomial time. -/
theorem HFast.fast_sent [Spelling.Polys G] {k : Γ.ι → ℕ} {write : ∀ i, Template G → Routine (k i) G}
    (written : Poly (Γ.ext _ fun i T => ((t i).subst (Hole.trusted · G)).Asked (askAns (·.qubits * 2 + 1)) (.inr T))
      fun p => write p.1 p.2.1) :
    Fast Γ (fun _ R => R.out.length * 2 + 1) fun i => ((t i).subst (Hole.trusted · G)).sent (write i) :=
  (fast.fast (G' := G)).via (P' := ⊤) (feas_query written (polyU_outcomes written).bd)
    ⟨polyU_outcomes .var, .list .bool⟩

end

variable [Gates.Matrices G] [Enc G] [Gates.Lawful G] [Spelling G] {E : HEnv} [Spelling.Sound G E] (mode' : HMode)
  (ph : Phase) [Hosts G (mode := mode') (ph := ph)] [Spelling.Polys G]

variable {mode' ph} in
/-- The closing in the model of the papers: the program knows the unitary circuit `U i` and has circuits over `G` run on
copies of a state of `k i` qubits. -/
theorem HFast.exists_sent {ι : Type} {u a o w k N c : ι → ℕ} {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)]
    [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i} {t : ∀ i, Alg holeSig (Option (γ i))} {U : ∀ i, Density.StepList
        (a i + o i + w i) G}
    (fast : HFast (told u x) (mode := mode') (ph := ph) a o N c t) (hN : PBd (told u x) N) (hU : Poly (told u x) U)
    (hk : PolyU (told u x) k) (hw : PolyU (told u x) w) (fits : ∀ i, k i ≤ w i)
    (plain : ¬mode'.allow := by exact id) : ∃ᵈ s : Made, ∀ i,
      (∀ (G₀ : Type) [Gates G₀] [Gates.Matrices G₀] [Gates.Lawful G₀] steps
        (hC : (Common.QuantumCircuit.mk (G := G₀) (a i) (o i) (w i) steps).SpeltAs (U i)) σ (hσ : IsState σ),
        (∀ R : ℕ, (t i).total holeAns HJob.r ≤ R →
          s.oalg.Spends (u i) (x i) (laboratory σ G).spec Routine.copyCount R) ∧
        ∀ Φ, (∀ μ, (t i).Below (holeLaws (hC.box hσ (fits i) E)) μ → Φ μ) →
          oracleAccess (laboratory σ G) s.oalg (u i) (x i) Φ ∧ ((t i).Asks holeAns HJob.Once →
            s.oalg.Runs (u i) (x i) (laboratory σ G).spec (fun R => ∃ T : Template G, T.Once ∧
              T.WrittenAs (U i) R) ⊤ Φ)) ∧
      ∀ follows, (∀ C : Common.QuantumCircuit G, C.WellFormed → C.inputQubits = a i → C.outputQubits = o i →
        follows ((t i).subst (Hole.trusted · G)) C) → s.oalg.OnCopies (k i) (U i) (u i) (x i) follows := by
  let _ := mode'
  let _ := ph
  let τ i := (t i).subst (Hole.trusted · G)
  obtain ⟨M, hM, asks⟩ := fast.exists_templates (G := G) hN
  have wf i {ans} {T : Template G} (asked : (τ i).Asked ans (Sum.inr T)) : T.WellFormed (a i) (o i) :=
    (asks i _ (.inr T) asked).1
  have written i {ans} : (τ i).Asks ans (Sum.elim ⊤ fun T => T.WrittenAs (U i) (T.write (U i) (k i))) := by
    rintro (_ | T) asked
    · trivial
    · obtain ⟨wf, simple, -⟩ := asks i _ _ asked
      exact Template.writtenAs_write _ wf (simple plain) (fits i)
  let Δ := (told u x).ext _ fun i V => V = U i
  have kept : Poly Δ fun j => U j.1 := Poly.var.congr fun j => j.2.2
  let Θ := Δ.ext _ fun j T => (τ j.1).Asked (askAns (·.qubits * 2 + 1)) (.inr T)
  have size : PBd Θ fun p => p.2.1.size := hM.weaken.weaken.of_le fun p => (asks _ _ _ p.2.2).2.2
  have routine : Poly Θ fun p => p.2.1.write (U p.1.1) (k p.1.1) :=
    poly_write kept.weaken hk.weaken⁺ hw.weaken⁺ .var size fun p => wf _ p.2.2
  have sending : Fast Δ (fun _ R => R.out.length * 2 + 1) fun j => (τ j.1).sent (·.write (U j.1) (k j.1)) :=
    (fast.le Ctx.Le.refl.ext).fast_sent routine
  obtain ⟨s, carries⟩ := Fast.exists_oalg (t := fun i => (τ i).sent (·.write (U i) (k i)))
    (bd := fun _ R => R.out.length * 2 + 1) ⟨Feas.share hU fun _ => sending.brisk, polyU_outcomes .var, .list .bool⟩
  refine ⟨s, fun i => ⟨fun _ _ _ _ steps hC σ hσ => ⟨fun R copies => (carries i).spends _ _ _ (spends_sent.trans ?_),
    fun Φ hΦ => ?_⟩, fun follows all => ⟨τ i, all, fun κ input given => ((carries i).executes κ input given).mono
      fun l y _ run result => ⟨y, Behavior.to_loose (shown_sent (·.length_out) (written i) run), result⟩⟩⟩⟩
  · refine (spends_trusted Template.registerCount).trans ?_
    simpa only [HJob.r_template] using copies
  have plugs := plugs_sent (τ := τ i) (write := (·.write (U i) (k i))) fun T asked =>
    (written i _ asked).law_mem hC (wf i asked) hσ (fits i)
  have good ν (law : Below ((τ i).sent (·.write (U i) (k i)))
      (askLaws (·.out.length * 2 + 1) (laboratory σ G).spec) ν) : Φ ν :=
    hΦ ν fun f => ((plugs.below law) f).trans
      ((refines_trusted rfl (QuantumCircuit.answers_boxM hC.wf _ plain)).wp_subst (fast.wf i) f)
  refine ⟨(carries i).law good, fun once => (carries i).runs _ _ ⊤ Φ (asks_sent ?_) le_top good⟩
  have single : (τ i).Asks ⊤ (Sum.elim ⊤ Template.Once) := .subst_asked (fun J _ => sure_trusted J)
    fun J asked => .bind (.ask (once J asked).template) fun _ _ => .pure
  exact fun T asked => ⟨T, single _ asked, written i _ asked⟩

/-- The same with words over `G` for the T gates. -/
theorem HFast.exists_onCopies [TWords (mode := mode') (ph := ph) E] {ι : Type} {u a o w k N c L : ι → ℕ}
    {α γ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc.Injective (γ i)] {x : ∀ i, α i}
    {t : ∀ i, Alg holeSig (Option (γ i))} {U : ∀ i, Density.StepList (a i + o i + w i) G}
    (h : HFast (told u x) (mode := .plain) (ph := .all) a o N c t) (le : HMode.plain.Le mode')
    (hL : PolyU (told u x) L) (hN : PBd (told u x) N) (hU : Poly (told u x) U)
    (hk : PolyU (told u x) k) (hw : PolyU (told u x) w) (fits : ∀ i, k i ≤ w i)
    (plain : ¬mode'.allow := by exact id) : ∃ᵈ s : Made, ∀ i,
      (∀ (G₀ : Type) [Gates G₀] [Gates.Matrices G₀] [Gates.Lawful G₀] steps
        (hC : (Common.QuantumCircuit.mk (G := G₀) (a i) (o i) (w i) steps).SpeltAs (U i)) σ (hσ : IsState σ),
        ∃ μ : PMF (Option (γ i)), @Alg.DistWithin _ _ _ .plain .all (t i) (hC.box hσ (fits i)) (2⁻¹ ^ L i) μ ∧
          (∀ Φ, Φ μ → oracleAccess (laboratory σ G) s.oalg (u i) (x i) Φ) ∧
          (∀ R : ℕ, (t i).total holeAns HJob.r ≤ R →
            s.oalg.Spends (u i) (x i) (laboratory σ G).spec Routine.copyCount R) ∧
          ((t i).Asks holeAns HJob.Once → ∀ Φ, Φ μ →
            s.oalg.Runs (u i) (x i) (laboratory σ G).spec (fun R => ∃ T : Template G, T.Once ∧
              T.WrittenAs (U i) R) ⊤ Φ)) ∧
      ∀ A, (letI := HMode.plain; letI := Phase.all; Follows (a i) (o i) A (t i)) →
        s.oalg.FollowsOn (k i) (U i) (2⁻¹ ^ L i) (u i) (x i) A := by
  obtain ⟨_, W, n, fast, spec⟩ := h.exists_words (mode' := mode') (ph := ph) (E := E) le .given hL
  let _ := mode'
  let _ := ph
  obtain ⟨s, H⟩ := fast.exists_sent (E := E) (hN.add (.const 1)) hU hk hw fits plain
  refine ⟨s, fun i => ⟨fun _ _ _ _ steps hC σ hσ => ?_, fun A follows => (H i).2 _ fun C wf ha ho => ?_⟩⟩
  · obtain ⟨μ, below, only⟩ := fast.exists_law i (hC.box hσ (fits i) E)
    obtain ⟨regs, runs⟩ := (H i).1 _ steps hC σ hσ
    exact ⟨μ, (spec i).1.law (mode := .plain) (hC.box hσ (fits i)) rfl rfl nofun μ below,
      fun Φ hΦ => (runs Φ fun ν law => only ν law ▸ hΦ).1,
      fun R copies => regs R (((spec i).1.regs (mode := .plain)).trans copies),
      fun once Φ hΦ => (runs Φ fun ν law => only ν law ▸ hΦ).2 ((spec i).1.once (mode := .plain) once)⟩
  · obtain ⟨script, out, n, δ, small, printed, shown⟩ :=
      Follows.words G wf (spec i).2.2 le (ha ▸ ho ▸ follows) (spec i).2.1
    exact ⟨script, out, n, δ, small, printed, fun _ _ _ => shown _ _ _⟩

end QL
