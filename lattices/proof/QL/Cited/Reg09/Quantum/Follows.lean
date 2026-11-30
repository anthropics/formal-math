/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Reg09.Quantum.Circuit
import QL.Cited.Reg09.Classical.Routines
public import QL.Quantum.Built.Party.Enact
import QL.Quantum.Staged.Carrying.Calling
import QL.LinAlg.Matrix.Denominator
import QL.Quantum.Uniform.Template.Flat

/-! # Texts with quantum steps are followed by algorithms with coherent calls -/

public section

namespace QL

open Common Cryptography Process Matrix

namespace Reg09

variable [HMode] {Γ : Ctx} {a o L n : Γ.ι → ℕ} {Ξ I O β : Γ.ι → Type} [∀ i, Enc (I i)]
  [∀ i, Enc.Injective (I i)] [∀ i, Enc (O i)] [∀ i, Enc.Injective (O i)] [∀ i, Enc (β i)]
  {rd : ∀ i, List Bool → Option (O i)}

section Text
omit [HMode]

private theorem Query.Valid.isBasis_scaled {n : ℕ} {Ξ : Type} {x : Query n Ξ} (h : x.Valid) :
    HasIndependentColumns ((x.fineBasis.den : ℚ) • x.fineBasis) ∧ HasIndependentColumns ((x.modulus : ℚ) • x.B) :=
  ⟨h.isBasis_fine.smul (mod_cast x.fineBasis.den_pos.ne'), h.basis.smul (mod_cast Query.modulus_pos.ne')⟩

/-- The text of Lemma 3.14 is given `R` and the basis of `L*`; it inverts neither basis. -/
theorem brisk_textOf {x : ∀ i, Query (n i) (Ξ i)} (hx : Poly Γ fun i => (x i).head) (valid : ∀ i, (x i).Valid)
    (hR : Poly Γ fun i => (x i).modulus) (hD : Poly Γ fun i => dualB (x i).B) :
    Brisk Γ (fun _ => ⊤) fun i => (x i).textOf (x i).modulus (dualB (x i).B) := by
  have hB := (head_parts hx).1
  have := hB.enum_of_matrix
  have fine : Poly Γ fun i => (x i).fineBasis := by poly [Query.fineBasis]
  simp only [Query.textOf, ← Query.fineBasis.eq_1]
  keep fine
  have scale := fine.matrix_den
  keep scale
  have scaled : Poly Γ fun i => ((x i).fineBasis.den : ℚ) • (x i).fineBasis := by poly
  keep scaled
  have coarse : Poly Γ fun i => ((x i).modulus : ℚ) • (x i).B := by poly
  have transposed : Poly Γ fun i => ((x i).modulus : ℚ)⁻¹ • (dualB (x i).B)ᵀ := by poly
  have inverse : Poly Γ fun i => (((x i).modulus : ℚ) • (x i).B)⁻¹ := transposed.congr fun i => by
    rw [Matrix.inv_smul_of_ne (mod_cast Query.modulus_pos.ne'), dualB, transpose_transpose]
  refine .bind ?lll (.bind ?circuit (.bind ?babai (.step _ ?offset)))
  case lll => exact brisk_basisText scaled fun i => (valid i).isBasis_scaled.1
  case circuit =>
    exact .ask ((hR.mk (hD.mk fine)).weaken.mk (scale.weaken.mk (scaled.weaken.mk .var))) (reg_second hx).weaken
  case babai =>
    exact brisk_babaiText_of coarse.weaken⁺ (fun _ => (valid _).isBasis_scaled.2) inverse.weaken⁺
      (poly_point hB.weaken⁺ (Poly.var.fun_map (φ := fun _ a => ((ZMod.val a : ℕ) : ℤ)) Poly.var.zmod_val.int_natCast))
  case offset => exact poly_offset (polyU_log_of_modulus hR).weaken⁺ Poly.var.weaken .var

private theorem brisk_text {x : ∀ i, Query (n i) (Ξ i)} (hx : Poly Γ fun i => (x i).head) (valid : ∀ i, (x i).Valid) :
    Brisk Γ (fun _ => ⊤) fun i => (x i).text :=
  .step_share (poly_dualB (head_parts hx).1) fun hD => .step_share (poly_modulus_of_dual hx.weaken hD) fun hR =>
    brisk_textOf hx.weaken⁺ (fun _ => valid _) hR hD.weaken

variable {n : ℕ} {Ξ : Type} {x : Query n Ξ} (h : x.Valid)
include h

/-- The circuit is run once, for the data that the text has computed. -/
theorem meets_textOf : ∃ e, Alg.Meets ⊤ (· = x.handed) (x.textOf x.modulus (dualB x.B)) 1 e x.Output :=
  ⟨_, .step_bind <| .step_bind <| .step_bind <| (meets_basisText h.isBasis_scaled.1).bind fun _ reduced => .ask
    (reduced ▸ rfl) fun t _ => (meets_babaiText h.isBasis_scaled.2 _).bind (c' := 0) (e' := 0) fun _ e =>
      .step (e ▸ h.output_recover t)⟩

/-- The output, if the measured value has the law `ν`. -/
theorem dist_textOf (ν : PMF (Regev.Words n x.log)) :
    (x.textOf x.modulus (dualB x.B)).Dist (.one fun _ => ν) (ν.map x.recover) := by
  let S := functionInterface (Handed n) (Regev.Words n x.log)
  have lll := (meets_basisText (ok := ⊤) h.isBasis_scaled.1).dist (S := S) (O := fun _ => ν)
  have circuit y := Alg.Law.ask (S := S) (L := .one fun _ => ν) (q := y) rfl
  have babai (t : Regev.Words n x.log) := (meets_babaiText (ok := ⊤) h.isBasis_scaled.2
    (point x.B fun i => (t i).val)).dist (S := S) (O := fun _ => ν)
  have law := lll.bind fun L _ => (circuit (x.handed.1, x.handed.scale, x.handed.scaled, L)).bind fun t _ =>
    (babai t).bind fun c _ => Alg.Law.step (l := [2009, 3, 14, 2]) (offset t c)
  simpa only [PMF.pure_bind] using! law

end Text

/-- `T` carries out `A`, with outputs in `Out`; with the box `𝓒` its law satisfies `Law 𝓒`. -/
structure Performs {a o : ℕ} {β : Type} (A : Printed β) (Out : β → Prop) (Law : HBox a o → PMF β → Prop)
    (T : Alg holeSig β) : Prop where
  event : T.Event
  sure : T.Sure holeAns Out
  follows : Follows a o A T
  law : ∀ 𝓒, ∃ K, T.Dist (holeLaws 𝓒) K ∧ Law 𝓒 K

/-- A unit that is built from the given circuit stands in the calls. -/
theorem Performs.after {a o a' o' : ℕ} {β : Type} {A : Printed β} {Out} {Law : HBox a' o' → PMF β → Prop} {T}
    (h : Performs A Out Law T) (wf : T.Asks holeAns (HJob.WF a' o')) {U : HUnit a' o'} (hU : U.WF a o) {B}
    (builds : Builds a o B U) {Law' : HBox a o → PMF β → Prop} (law : ∀ 𝓒 K, Law (U.box hU 𝓒) K → Law' 𝓒 K) :
    Performs (A.after B) Out Law' (T.subst (Hole.fill U)) where
  event := h.event.subst fun _ => trivial
  sure := h.sure.subst (HFast.sure_fill U)
  follows := h.follows.after hU builds
  law 𝓒 := (h.law _).imp fun K run => ⟨run.1.hole_fill wf, law 𝓒 K run.2⟩

/-- `T` carries out `A` by one run of the job `J`, whose outcome `out` reads. -/
structure PerformsBy {a o : ℕ} {β : Type} (J : HJob) (out : List Bool → β) (A : Printed β) (Out : β → Prop)
    (Law : HBox a o → PMF β → Prop) (T : Alg holeSig β) : Prop where
  wf : J.WF a o
  copies : J.r = 1
  total : T.total holeAns HJob.r ≤ 1
  performs : Performs A Out (fun 𝓒 K => K = (J.law 𝓒).map out ∧ Law 𝓒 K) T

/-- `t` computes the data `d` and runs the circuit `C` once, as the job `J` written from `d`. -/
theorem exists_performs {x : ∀ i, Query (n i) (Ξ i)} (hx : Poly Γ fun i => (x i).head) (valid : ∀ i, (x i).Valid)
    {D : Γ.ι → Type} [∀ i, Enc (D i)] {d : ∀ i, D i}
    (handed : Poly (Γ.ext _ fun i y => y = d i) fun p => (x p.1).handed)
    {C : ∀ i, D i → ∀ 𝓢 : Socket (a i) (o i), Caller 𝓢.W 1 (Regev.Words (n i) (x i).log)}
    (calls : ∀ {P}, Query.Known ((Γ.ext _ fun i y => y = d i).ext
      (fun p => (RatMatrix (n p.1) (n p.1) × RatMatrix (n p.1) (n p.1)) × ℚ × UnaryNumber) P) (fun p => x p.1.1) →
      HCalls (.of ((Γ.ext _ fun i y => y = d i).ext _ P)) (fun p => a p.1.1) (fun p => o p.1.1)
        (fun _ => 8) (fun _ => 2) (fun _ => 1) ⊤ fun 𝓑 p => C p.1.1 (d p.1.1) (𝓑.socket ..))
    {t : ∀ i, Alg (functionInterface (D i) (Regev.Words (n i) (x i).log)) (β i)} (brisk : Brisk Γ (fun _ => ⊤) t)
    (event : ∀ i, (t i).Event) {Out : ∀ i, β i → Prop} (meets : ∀ i, ∃ e, Alg.Meets ⊤ (· = d i) (t i) 1 e (Out i))
    {read : ∀ i, _ → β i} (dist : ∀ i (ν : PMF _), (t i).Dist (.one fun _ => ν) (ν.map (read i)))
    {A : ∀ i, Printed (β i)} (printed : ∀ i (𝓢 : Socket (a i) (o i)), A i 𝓢 ⟨_, t i, fun y => (C i y 𝓢).trial 𝓢.zero⟩)
    {Law : ∀ i, HBox (a i) (o i) → PMF (β i) → Prop}
    (law : ∀ i 𝓒 ν, (C i (d i) ((Plug.single 𝓒).socket ..)).HasLaw (W := 𝓒.W) 𝓒.adv ν → Law i 𝓒 (ν.map (read i))) :
    ∃ (T : ∀ i, Alg holeSig (β i)) (J : Γ.ι → HJob) (out : ∀ i, List Bool → β i),
      HFast Γ a o (fun _ => 9) (fun _ => 2) T ∧ ∀ i, PerformsBy (J i) (out i) (A i) (Out i) (Law i) (T i) := by
  have first := poly_prepared hx.weaken (fun p => valid p.1) handed
  let Δ := (Γ.ext _ fun i y => y = d i).ext _ fun p y => y = (x p.1).prepared
  have known : Query.Known Δ fun p => x p.1.1 := ⟨hx.weaken⁺, handed.weaken, Poly.var.congr fun p => p.2.2⟩
  obtain ⟨w, G, out, hJ, hout, ⟨m, hm, cost⟩, spec⟩ := (calls known).job (dec := fun _ => Dec.dec)
    ((PolyDec.pi (.fin known.rank.weaken) (.zmod known.modulus.weaken)).feed Ctx.Le.refl .var) fun _ => dec_enc
  choose wf few runs using spec
  choose e meets using meets
  let S i := functionInterface (D i) (Regev.Words (n i) (x i).log)
  let ready i : Δ.ι := ⟨⟨i, _, rfl⟩, _, rfl⟩
  let J i : HJob := ⟨w (ready i), 1, G (ready i)⟩
  let V i : Server (S i) := ⟨fun _ => J i, fun _ => out (ready i)⟩
  have prepare : (Γ.ext _ fun i y => y = d i).Le Δ fun p => ⟨p, _, rfl⟩ := Ctx.Le.refl.cut first _
  have prepared := (HFast.run (Γ := Δ) (out := out) hJ hout.ofAll wf hm cost few).le prepare
  have written : HFast (Γ.ext _ fun i L => L = d i) _ _ _ _ fun p => (V p.1).run p.2.1 :=
    prepared.congr (by rintro ⟨i, _, rfl⟩; rfl)
  have served := written.le (Ctx.Le.query_mono (Γ := Γ) (S := S) fun i => (meets i).asks)
  have fast : HFast Γ a o (fun _ => 9) (fun _ => 2) fun i => (t i).subst (V i).run :=
    .subst (p := fun _ _ => 2) brisk served (fun _ _ _ _ _ => trivial) (fun _ _ => trivial)
      fun i => by simpa using! (meets i).cost 2 0
  refine ⟨_, J, fun i l => read i (out (ready i) l), fast, fun i =>
    { wf := wf (ready i), copies := rfl, total := ?_
      performs :=
        { event := (event i).subst fun _ => trivial, sure := (meets i).sure.subst fun _ _ _ => trivial
          follows 𝓑 plugged := ?_, law 𝓒 := ?_ } }⟩
  · refine (Alg.total_subst_le (ans := ⊤) (p := 1) (fun _ _ _ _ => trivial) fun _ _ => HJob.total_run ..).trans ?_
    simpa [Alg.total, Pi.one_def] using (meets i).cost 1 0
  · refine ⟨_, V i, printed i _, .subst (ans := ⊤) (fun _ _ _ => trivial) fun y asked => ?_⟩
    obtain rfl := (meets i).asks y asked
    exact .ask (V := V i) ⟨wf (ready i), (runs (ready i) 𝓑 plugged.good).tries⟩
  · have measured := (runs (ready i) (.single 𝓒) Plug.good_single).hasLaw (wf _)
    exact ⟨_, (dist i _).subst fun _ _ f => (HJob.wp_run ..).trans (zero_add _), PMF.map_comp .., law i 𝓒 _ measured⟩

/-- Lemma 3.14, the circuit being run as a job. -/
theorem exists_stepping {x : ∀ i, Query (n i) (Ξ i)} (hΓ : (QCtx.of Γ).Ok) (hx : Poly Γ fun i => (x i).head)
    (valid : ∀ i, (x i).Valid) (ha : PolyU Γ a) (ho : PolyU Γ o) : ∃ T : ∀ i, Alg holeSig (Coef (n i)),
      HFast Γ a o (fun _ => 9) (fun _ => 2) T ∧ ∀ i, Performs (stepping (x i)) (x i).Output
        (fun 𝓒 : HBox (a i) (o i) => (x i).IsRun fun y => (𝓒.law (padTo _ (bitsOf y))).map fun z =>
          (reading (.ofFn z)).getD 0) (T i) := by
  have hn := polyU_rank hx
  have dec : PolyDec Γ fun i => Coef (n i) := .pi (.fin hn) .int
  obtain ⟨T, _, _, fast, spec⟩ := exists_performs hx valid (d := fun i => (x i).handed) (Poly.var.congr fun p => p.2.2)
    (C := fun i y 𝓢 => (valid i).tools.circuit y 𝓢 (fun y => padTo _ (bitsOf y)) fun _ z => (reading (.ofFn z)).getD 0)
    (fun known => known.hCalls_circuit (fun _ => valid _) hΓ.ofExt.ofExt ha.weaken⁺ ho.weaken⁺
      (.pad_bits ha.weaken⁺ Poly.var.bitsOf) ((Poly.reading dec.weaken⁺ Poly.var.ofFn_fun).option_getD
        (.pi_zero (.fin hn.weaken⁺) (.const 0))))
    (brisk_text hx valid) (fun _ => trivial) (fun i => (meets_textOf (valid i)).imp fun _ inner => .step_bind
      (.step_bind inner))
    (fun i => dist_textOf (valid i))
    (A := fun i => stepping (x i)) (fun i _ => ⟨(valid i).tools, (valid i).chosen, rfl⟩)
    fun i 𝓒 _ => isRun_circuit (valid i) _ _ 𝓒
  refine ⟨T, fast, fun i => { (spec i).performs with law 𝓒 := ?_ }⟩
  obtain ⟨K, dist, -, run⟩ := (spec i).performs.law 𝓒
  exact ⟨K, dist, run⟩

variable (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (hL : PolyU Γ L)
  (hrd : Poly (Γ.all fun _ => List Bool) fun p => rd p.1 p.2.1) (short : Small Γ I ⊤) {d : ∀ i, I i} (hd : Poly Γ d)
include hΓ ha ho hL hrd short hd

/-- The quantum step, its oracle being the decoder `D`. -/
private theorem exists_quantumStep {x : ∀ i, Query (n i) (Ξ i)} (hx : Poly Γ fun i => (x i).head)
    (valid : ∀ i, (x i).Valid) {D : ∀ i, RatVector (n i) → Text (functionInterface (I i) (Option (O i))) (Coef (n i))}
    (hD : EffT (Γ.all fun i => RatVector (n i)) (fun _ => false) (fun _ => ⊤) fun p => D p.1 p.2.1) :
    ∃ (c : Γ.ι → ℕ) (H : ∀ i, Alg holeSig (Coef (n i))), PBd Γ c ∧ HFast Γ a o (fun _ => 9) c H ∧ ∀ i,
      Performs ((stepping (x i)).after (decoding (rd i) (1 / 2 ^ L i) (D i) (x i))) (x i).Output
        (fun (𝓒 : HBox (a i) (o i)) K => ∃ C', (x i).IsRun C' K ∧ ∀ y, (x i).Input y →
          (C' y).totalVariation ((D i y).party.call (𝓒.answer (rd i))) ≤ 1 / 2 ^ (2 * (x i).k + 3)) (H i) := by
  have hn := polyU_rank hx
  have hk := (head_parts hx).2.2
  have zero : Poly Γ fun i => (0 : RatVector (n i)) := .pi_zero (.fin hn) (.const 0)
  obtain ⟨b, hb, inputs⟩ := small_input hx
  obtain ⟨b, hb, le⟩ := hΓ.exists_le hb
  obtain ⟨a', o', r, R, U, ha', ho', hU, cost, unit⟩ := exists_enacting (L := fun i => L i + (2 * (x i).k + 3))
    (z := fun i => (0 : Coef (n i))) hΓ ha ho hb (by poly) hrd short hd (.pi (.fin hn) .rat) zero
    (.pi_zero (.fin hn) (.const 0)) hD ⊤ nofun
  choose wf builds _ _ spec using unit
  replace spec i y (hy : (x i).Input y) := spec i y ((inputs i y hy).trans (le i))
  obtain ⟨T, fast, step⟩ := exists_stepping hΓ hx valid ha' ho'
  refine ⟨_, _, (PBd.const 2).mul (cost.of_le fun i => HCirc.calls_le_cost.trans (Nat.le_add_left ..)),
    fast.fill hU cost wf, fun i => (step i).after (fast.wf i) (wf i) ?_ fun 𝓒 K run => ⟨_, run, fun y hy => ?_⟩⟩
  · exact (builds i).mono fun 𝓢 𝓢' built => ⟨_, R i, built, fun t =>
      ((spec i _ (Query.input_target t)).1 𝓢).mono (by gcongr; exacts [one_le_two, by omega])⟩
  · exact ((spec i y hy).2 𝓒).trans (by gcongr _ / 2 ^ ?_; exacts [one_le_two, by omega])

/-- Coherent calls follow `t` with the steps for `D`; steps with heads outside `H` never run. -/
theorem exists_withSteps [∀ i, Enc (Ξ i)] {ok : ∀ i, Query (n i) (Ξ i) → Prop} (valid : ∀ i x, ok i x → x.Valid)
    {D : ∀ i, Query (n i) (Ξ i) → RatVector (n i) → Text (functionInterface (I i) (Option (O i))) (Coef (n i))}
    (hD : ∀ {P : ∀ i, Query (n i) (Ξ i) → Prop}, (∀ i x, P i x → ok i x) →
      Poly (Γ.query (fun i => stepSig (n i) (Ξ i)) P) (fun p => p.2.1.head) →
      Poly (Γ.query (fun i => stepSig (n i) (Ξ i)) P) (fun p => p.2.1.B) →
      EffT ((Γ.query (fun i => stepSig (n i) (Ξ i)) P).all fun p => RatVector (n p.1)) (fun _ => false) (fun _ => ⊤)
        fun p => D p.1.1 p.1.2.1 p.2.1)
    {t : ∀ i, Text (stepSig (n i) (Ξ i)) (β i)} (ht : EffT Γ (fun _ => false) (fun _ => Query.Output) t)
    {H : ∀ i, Query (n i) Unit → Prop} (heads : Small Γ _ H)
    (bases : Small Γ (fun i => RatMatrix (n i) (n i)) fun i B => ∃ y, H i y ∧ B = y.B)
    (asks : ∀ i x, (t i).party.Asked Query.Output x → ok i x ∧ H i x.head) :
    ∃ (c : Γ.ι → ℕ) (T : ∀ i, Alg holeSig (β i)), PBd Γ c ∧ HFast Γ a o (fun _ => 9) c T ∧ ∀ i,
      Follows (a i) (o i) (withSteps (rd i) (1 / 2 ^ L i) (D i) (t i)) (T i) ∧ ∀ 𝓒 : HBox (a i) (o i), ∃ K μ,
        (∀ ok' C, (∀ x, ok' x → ok i x ∧ ∀ y, C x.ξ y = (D i x y).party.call (𝓒.answer (rd i))) → IsStep ok' C K) ∧
          (T i).Dist (holeLaws 𝓒) μ ∧ μ.totalVariation ((t i).party.call K) ≤ 1 / 2 ^ L i := by
  classical
  have steps {P : ∀ i, Query (n i) (Ξ i) → Prop} (le : ∀ i x, P i x → ok i x) head basis :=
    exists_quantumStep (Γ := Γ.query (fun i => stepSig (n i) (Ξ i)) P) (x := fun p => p.2.1)
      (D := fun p => D p.1 p.2.1) (rd := fun p => rd p.1) hΓ.ofExt ha.weaken ho.weaken hL.weaken
      (hrd.le Ctx.Le.refl.ext.all) short.weaken hd.weaken head (fun p => valid _ _ (le _ _ p.2.2)) (hD le head basis)
  obtain ⟨c, U, hc, fast, step⟩ := steps (P := fun i x => ok i x ∧ H i x.head) (fun _ _ => And.left)
    ((poly_head .var).resize_small heads.weaken fun ⟨_, _, _, asked⟩ => asked)
    ((poly_parts .var).1.resize_small bases.weaken fun ⟨_, _, _, asked⟩ => ⟨_, asked, rfl⟩)
  let serve i x : Alg holeSig (Coef (n i)) := if h : ok i x ∧ H i x.head then U ⟨i, x, h⟩ else .stuck
  have served i x (h : ok i x ∧ H i x.head) : serve i x = U ⟨i, x, h⟩ := dite_eq_left h
  obtain ⟨c', s, T, hc', fastT, spec⟩ := ht.exists_calling (a := a) (o := o) (N := 9) (H := serve) small_step hL asks
    (by norm_num) (fun le size => by
      have inside := Ctx.Le.query_mono (Γ := Γ) (S := fun i => stepSig (n i) (Ξ i)) le
      obtain ⟨C, hC, price⟩ := (hc.le inside).of_ext size
      exact ⟨C, hC, ((fast.le inside).mono (.const 1) (by simp) fun p => price p.1 p.2.1 p.2.2).congr
        fun p => (served ..).symm⟩)
    fun i x h => served i x h ▸ ⟨(step ⟨i, x, h⟩).event, (step ⟨i, x, h⟩).sure⟩
  refine ⟨c', T, hc', fastT, fun i => ?_⟩
  obtain ⟨coined, follows, law⟩ := spec i
  refine ⟨(follows _ fun x h => served i x h ▸ (step ⟨i, x, h⟩).follows).mono fun 𝓢 script printed =>
    ⟨Query.Output, s i, fun x h y => (valid i x (asks i x h).1).output_recover y, coined, printed⟩, fun 𝓒 => ?_⟩
  have runs x (h : ok i x) : ∃ K, (∀ h', (U ⟨i, x, h, h'⟩).Dist (holeLaws 𝓒) K) ∧ ∃ C', x.IsRun C' K ∧
      ∀ y, x.Input y → (C' y).totalVariation ((D i x y).party.call (𝓒.answer (rd i))) ≤ 1 / 2 ^ (2 * x.k + 3) := by
    by_cases h' : H i x.head
    · exact ((step ⟨i, x, h, h'⟩).law 𝓒).imp fun _ run => ⟨fun _ => run.1, run.2⟩
    · obtain ⟨_, _, -, -, every⟩ := steps (fun _ _ => id) (poly_head .var) (poly_parts .var).1
      exact ((every ⟨i, x, h⟩).law 𝓒).imp fun _ run => ⟨fun h'' => (h' h'').elim, run.2⟩
  choose K dist C' run near using runs
  let K' x : PMF (Coef (n i)) := if h : ok i x then K x h else .pure 0
  have same x h : K' x = K x h := dite_eq_left h
  obtain ⟨μ, close⟩ := law 𝓒 K' fun x h =>
    same x h.1 ▸ served i x h ▸ ⟨dist x h.1 h.2, (run x h.1).output (valid i x h.1)⟩
  exact ⟨K', μ, fun ok' C spec => ⟨fun x h => valid i x (spec x h).1, fun x h => ⟨C' x (spec x h).1, fun y hy =>
    (spec x h).2 y ▸ near x _ y hy, same x (spec x h).1 ▸ run x _⟩⟩, close⟩

end Reg09

end QL
