/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Sieve.Group.Generators
import QL.P01.Stab.Conversion.Staged
import QL.Quantum.Staged.Long.Nested
public import QL.Quantum.Stages.Rules.Along
import QL.Quantum.Uniform.Staged.QForms
import QL.Quantum.Staged.Long.Held
public import QL.Quantum.Stages.Count

/-! # The circuits of Section 4: their operators, the laws of their outputs, and larger registers -/

public section

namespace QL

open Crypto Matrix Ket Staged Stab Function

/-! ## Trials on larger registers -/

/-- `R` is `R₀` on larger registers, of which only the states `d t` occur. -/
@[expose] def Trial.Along {Y : Type} (R₀ R : Trial Y) : Prop :=
  ∃ d : R₀.T → R.T, R₀.circuit.Along id d R.circuit ∧ (∀ t, R.out (d t) = R₀.out t) ∧ ∀ t, R.kept (d t) = R₀.kept t

namespace Trial.Along

variable {Y Z : Type} {R₀ R : Trial Y}

theorem refl (R : Trial Y) : R.Along R := ⟨id, .refl _, fun _ => rfl, fun _ => rfl⟩

theorem map (h : R₀.Along R) (f : Y → Z) : (R₀.map f).Along (R.map f) :=
  have ⟨d, along, out, kept⟩ := h
  ⟨d, along, fun t => congrArg f (out t), kept⟩

theorem keeping [Enc Y] (h : R₀.Along R) : R₀.keeping.Along R.keeping :=
  have ⟨d, along, out, kept⟩ := h
  ⟨d, along, out, fun t => congrArg₂ (fun y => both (enc y).bitAt) (out t) (kept t)⟩

theorem shown (h : R₀.Along R) (v : Y → BinaryTree) : (R₀.shown v).Along (R.shown v) :=
  have ⟨d, along, out, kept⟩ := h
  ⟨d, along.seq (.holds along.tgt fun t => congrArg v (out t)), out,
    fun t => congrArg₂ (fun y => both (v y).bitAt) (out t) (kept t)⟩

theorem measured (h : R₀.Along R) (v : Y → BinaryTree) : (R₀.measured v).Along (R.measured v) :=
  have ⟨d, along, out, kept⟩ := h.shown v
  ⟨d, along.seq (.measured along.tgt fun t => congrArg v (out t)), out, kept⟩

theorem bind (h : R₀.Along R) {L₀ L : Y → Trial Z} (hL : ∀ y, (L₀ y).Along (L y)) : (R₀.bind L₀).Along (R.bind L) := by
  obtain ⟨d, along, out, kept⟩ := h
  have next t : (L₀ (R₀.out t)).Along (L (R.out (d t))) := out t ▸ hL _
  choose d' along' out' kept' using next
  refine ⟨Sigma.map d d', along.seq (.seq (.map along.tgt (along.tgt.sigma_map fun _ => injective_id) (fun _ => rfl) ?_)
    (.ctl along.tgt along')), fun x => out' x.1 x.2, fun x => congrArg₂ both (kept x.1) (kept' x.1 x.2)⟩
  rintro _ ⟨x, e⟩
  exact ⟨x.1, congrArg Sigma.fst e⟩

theorem knowing [Enc Y] {v : Y} {L₀ L : Y → Trial Z} (h : ∀ y, (L₀ y).Along (L y)) :
    (Trial.knowing v L₀).Along (.knowing v L) := by
  choose d along out kept using h
  have body := (Staged.Along.ctl (φ := id) (C := fun y => (L y).circuit) injective_id along).guarded
    (v := (enc ·.1)) (v' := (enc ·.1)) (fun _ => rfl) fun _ => rfl
  refine ⟨d v, (Staged.Along.refl _).seq ((Staged.Along.refl _).seq (.seq body (.seq (.holds body.tgt fun _ => rfl)
    (.adj (.map (along v).tgt body.tgt (fun _ => rfl) ?_))))), out v, kept v⟩
  rintro _ ⟨⟨_, t⟩, ⟨⟩⟩
  exact ⟨t, rfl⟩

theorem rounds {O A : ℕ → Type} [Enc Y] [∀ l, Enc (A l)] {M₀ M : ∀ l, Y → Trial (O l)} {a : ∀ l, O l → A l} {f}
    (h : ∀ l s, (M₀ l s).Along (M l s)) : ∀ n l s, (rounds M₀ a f n l s).Along (rounds M a f n l s)
  | 0, _, _ => refl _
  | n + 1, l, _ => knowing fun s => (h l s).bind fun _ => knowing fun _ => rounds h n ..

theorem each [Enc Y] :
    ∀ {n : ℕ} {R₀ R : Fin n → Trial Y}, (∀ i, (R₀ i).Along (R i)) → (Trial.each n R₀).Along (.each n R)
  | 0, _, _, _ => refl _
  | _ + 1, _, _, h => (each fun i => h i.castSucc).bind fun _ => ((h _).map _).keeping

theorem hasLaw (h : R₀.Along R) {μ : PMF Y} (law : R₀.HasLaw μ) : R.HasLaw μ := fun y => by
  classical
  obtain ⟨d, along, out, -⟩ := h
  rw [law y, ← along.tgt.tsum_eq fun t ne => by_contra fun off => ne (by simp [amp, along.mat.out t () off])]
  exact tsum_congr fun t => by rw [out, amp, amp, ← along.mat.eq t ()]

end Trial.Along

namespace Sieve

open F2 Gamma

variable {r k : ℕ} {G : Matrix (Fin r) (Fin r) ℤ} {Λ₀ Λ : Type}

/-! ## The register of `Prep` may hold strings that do not occur -/

section
variable {T₀ : Action (Gamma G k) Λ₀} {T : Action (Gamma G k) Λ} {prep₀ : Staged Unit Λ₀} {prep : Staged Unit Λ}
  {e : Λ₀ → Λ}

/-- The map of the leaves. -/
private def Tree.map (r : ℕ) (e : Λ₀ → Λ) : ∀ n, Tree r Λ₀ n → Tree r Λ n
  | 0 => e
  | n + 1 => Prod.map id (Prod.map id (map r e n) ∘ ·)

private theorem enc_treeMap [Enc Λ₀] [Enc Λ] (code : ∀ l, enc (e l) = enc l) :
    ∀ n (x : Tree r Λ₀ n), enc (Tree.map r e n x) = enc x
  | 0, x => code x
  | n + 1, x => congrArg (enc x.1 ⫶ ·) (enc_map_congr fun l _ => congrArg (enc l ⫶ ·) <|
      congrArg (enc (x.2 l).1 ⫶ ·) (enc_treeMap code n _))

private theorem along_estimate {D : ℕ} (h : ∀ g, (T₀ g).Along e e (T g)) (F : V D → Gamma G k) :
    (estimate T₀ F).Along (Prod.map id e) (Prod.map id e) (estimate T F) :=
  have inj := (h 1).src
  have outcome (C : Staged (V D) (V D)) : (onFst fun _ => C).Along (Prod.map id e) (Prod.map id e) (onFst fun _ => C) :=
    .onFst inj injective_id injective_id fun _ => .refl _
  (outcome _).seq (.seq (.onSnd injective_id inj inj fun _ => .given h) (outcome _))

private theorem along_swept {w μ : ℕ} (inj : e.Injective) : (swept (w := w) (μ := μ)).Along
    (Prod.map id (Prod.map id e ∘ ·)) (Prod.map id (Prod.map id e ∘ ·)) swept :=
  .cleanBut (d := (e ∘ ·)) (injective_id.prodMap (injective_id.prodMap inj).comp_left) inj.comp_left (fun _ => rfl)
    fun _ => rfl

variable (hT : ∀ g, (T₀ g).Along e e (T g))
include hT

private theorem along_treeAction : ∀ n g, (treeAction T₀ n g).Along (Tree.map r e n) (Tree.map r e n) (treeAction T n g)
  | 0 => hT
  | n + 1 => fun _ =>
    have inj := (along_treeAction n 1).src
    have block := injective_id (α := V (r * r)).prodMap inj
    (along_swept inj).seq <| .seq (.onSnd injective_id block.comp_left block.comp_left fun _ => .each block block
      fun _ => .given fun g => .onSnd injective_id inj inj fun _ => along_treeAction n g) (along_swept inj)

variable (hp : prep₀.Along id e prep)
include hp

private theorem along_sourceCircuit :
    ∀ n, (sourceCircuit T₀ prep₀ n).Along id (Tree.map r e n) (sourceCircuit T prep n)
  | 0 => .named hp
  | n + 1 => by
    have inj := (along_treeAction hT n 1).src
    have block := injective_id (α := V (r * r)).prodMap inj
    have node := (along_treeAction hT (n + 1) 1).src
    refine (Staged.Along.refl _).seq (.seq (.each injective_id inj fun _ => along_sourceCircuit n) (.seq
      (.map inj.comp_left node (fun _ => rfl) ?_) (.seq (.onSnd injective_id block.comp_left block.comp_left fun _ =>
        .each block block fun _ => along_estimate (along_treeAction hT n) _)
        ((along_swept inj).seq (.seq (.writes node node (fun _ => rfl) ?_ fun _ => rfl) (along_swept inj))))))
    · rintro a ⟨x, eq⟩
      exact ⟨fun l => (x.2 l).2, funext fun l => congrArg (fun y => (y.2 l).2) eq⟩
    · rintro a ⟨x, eq⟩
      exact ⟨(a.1, x.2), Prod.ext rfl (congrArg Prod.snd eq :)⟩

variable [Enc Λ₀] [Enc Λ] (code : ∀ l, enc (e l) = enc l)
include code

private theorem along_samplings {D : ℕ} (i : ℕ) (F : V D → Gamma G k) :
    (samplings T₀ prep₀ i F).Along (samplings T prep i F) :=
  have inj := (along_treeAction hT (k - i) 1).src
  .shown (.each fun _ => .measured ⟨Prod.map id (Tree.map r e _), .settled ((along_sourceCircuit hT hp _).seq (.seq
    (.map inj (injective_id.prodMap inj) (fun _ => rfl) fun _ ⟨x, eq⟩ => ⟨x.2, congrArg Prod.snd eq⟩)
    (along_estimate (along_treeAction hT _) F))), fun _ => rfl,
    fun t : V D × _ => congrArg (fun y => (enc t.1 ⫶ y).bitAt) (enc_treeMap code _ t.2)⟩ _) _

theorem along_lifting (basis) : (lifting T₀ prep₀ basis).Along (lifting T prep basis) :=
  (along_samplings hT hp code ..).bind fun _ => .knowing fun _ =>
    .rounds (fun _ _ => .each fun _ => along_samplings hT hp code ..) ..

end

/-! ## The copies of `Prep` -/

private theorem prepCount_eq_range (r k j : ℕ) : prepCount r k j = outcomes r (k + 1) * (r * r + 1) ^ (k - 1) +
    ∑ l ∈ Finset.range j, r * (outcomes r (k + 1) * (r * r + 1) ^ (k - (l + 2))) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, prepCount]

section
variable {T : Action (Gamma G k) Λ} {prep : Staged Unit Λ} {name : ℕ} (hT : ∀ g, (T g).count name = 0)
include hT

private theorem count_treeAction : ∀ n g, (treeAction T n g).count name = 0
  | 0 => hT
  | n + 1 => fun _ => add_eq_zero.2 ⟨rfl, add_eq_zero.2 ⟨(count_onSnd _).trans <| ENat.iSup_eq_zero.2 fun _ =>
    count_each_eq_zero fun _ => by simp [Action.after, count_treeAction n], rfl⟩⟩

private theorem count_estimate {D : ℕ} (F : V D → Gamma G k) : (estimate T F).count name = 0 := by
  simp [estimate, count, hT]

variable (hp : prep.count name = 0) (other : name ≠ 0)
include hp other

private theorem count_sourceCircuit : ∀ n, (sourceCircuit T prep n).count name = 0
  | 0 => (congrArg (_ + ·) hp).trans (by simp [other.symm])
  | n + 1 => by
    have node : (estimates (digit G k (k - (n + 1))) fun _ : Fin (r * r + 1) => treeAction T n).count name = 0 :=
      (count_onSnd _).trans <| ENat.iSup_eq_zero.2 fun _ =>
        count_each_eq_zero fun _ => count_estimate (count_treeAction hT n) _
    simp [sourceCircuit, central, swept, cleanBut, writes, count, count_each_eq_zero, count_sourceCircuit n, node]

/-- Only the copies of `Prep` have a name. -/
theorem count_lifting [Enc Λ] (basis) : (lifting T prep basis).circuit.count name = 0 := by
  have samples {D : ℕ} (i : ℕ) (F : V D → Gamma G k) : (samplings T prep i F).circuit.Applies name 0 0 :=
    Trial.applies_shown <| .mono (Trial.applies_each fun _ => Trial.applies_measured <| Trial.applies_leaving <|
      Trial.applies_born (.before (.never (count_sourceCircuit hT hp other _))
        (by simp [count_estimate (count_treeAction hT _)])) _) (by simp) (by simp)
  have rounds j (L : Fin r → Gamma G k) : (nextSamplings T prep j L).circuit.Applies name 0 0 :=
    .mono (Trial.applies_each fun _ => samples ..) (by simp) (by simp)
  exact nonpos_iff_eq_zero.1 (Trial.applies_before (samples ..) fun _ => Trial.applies_knowing fun _ =>
    (Trial.applies_rounds rounds).mono (by simp) (by simp)).count_le

end

section
variable {T : Action (Gamma G k) Λ} {prep : Staged Unit Λ} (hT : ∀ g, (T g).count 0 = 0)
include hT

omit hT in
theorem le_least_sourceCircuit : ∀ n, (r * r + 1) ^ n ≤ (sourceCircuit T prep n).least 0
  | 0 => by simp [sourceCircuit, least]
  | n + 1 => by
    have children := ((Applies.self _).mono (le_least_sourceCircuit n) le_rfl).each (r * r + 1)
    simpa [sourceCircuit, pow_succ'] using le_add_right children.le_least

variable [Nonempty Λ] (hp : prep.count 0 = 0)
include hp

/-- Corollary 4.6: `U_(k-n)` contains `w^n` applications of `Prep`. -/
theorem cor_sources.applications : ∀ n, (sourceCircuit T prep n).count 0 = (r * r + 1) ^ n
  | 0 => (congrArg (_ + ·) hp).trans (by simp)
  | n + 1 => by
    have node : (estimates (digit G k (k - (n + 1))) fun _ : Fin (r * r + 1) => treeAction T n).count 0 = 0 :=
      (count_onSnd _).trans <| ENat.iSup_eq_zero.2 fun _ =>
        count_each_eq_zero fun _ => count_estimate (count_treeAction hT n) _
    simp [sourceCircuit, central, swept, cleanBut, writes, count, count_each, applications n, node, pow_succ']

variable [Enc Λ]

private theorem applies_samplings {D : ℕ} (i : ℕ) (F : V D → Gamma G k) : (samplings T prep i F).circuit.Applies 0
    (outcomes r (k + 1) * (r * r + 1) ^ (k - i)) (outcomes r (k + 1) * (r * r + 1) ^ (k - i)) :=
  Trial.applies_shown <| Trial.applies_each fun _ => Trial.applies_measured <| Trial.applies_leaving <|
    Trial.applies_born (.before ⟨le_least_sourceCircuit _, (cor_sources.applications hT hp _).le⟩
      (by simp [count_estimate (count_treeAction hT _)])) _

/-- Proof of 4.11, Step 1: the copies, round by round; they are prepared whatever the outcomes are. -/
theorem applies_lifting (basis) :
    (lifting T prep basis).circuit.Applies 0 (prepCount r k (k - 1)) (prepCount r k (k - 1)) := by
  have rounds j (L : Fin r → Gamma G k) : (nextSamplings T prep j L).circuit.Applies 0 _ _ :=
    Trial.applies_each fun _ => applies_samplings hT hp ..
  rw [prepCount_eq_range]
  push_cast
  exact Trial.applies_bind (applies_samplings hT hp ..) fun _ => Trial.applies_knowing fun _ =>
    (Trial.applies_rounds rounds).mono (by simp) (by simp)

/-- Theorem 4.11: the circuit contains at most `N` applications of `Prep`. -/
theorem thm_sieve.applications (basis) : (lifting T prep basis).circuit.count 0 ≤ copies r (k + 1) :=
  (applies_lifting hT hp basis).count_le.trans (mod_cast prepCount_le)

end

/-! ## Operators and laws -/

variable [Fintype Λ] [DecidableEq Λ] {T : Action (Gamma G k) Λ} {Δ : Representation (Gamma G k) Λ}
  {prep : Staged Unit Λ}
  (hT : T.Is id Δ)

include hT in
/-- Corollary 4.6: the register of `U_(k-n)` is the `Γ`-register `treeRep Δ n`. -/
theorem cor_sources.acts : ∀ n, (treeAction T n).Is id (treeRep Δ n)
  | 0 => hT
  | n + 1 => Action.Is.onNode fun _ => acts n

/-- The law of the outcome of Fourier sampling (Definition 4.7). -/
theorem hasLaw_fourier {Γ : Type} [Group Γ] [Enc Γ] [Nonempty Λ] {T : Action Γ Λ} {Δ : Representation Γ Λ}
    (hT : T.Is id Δ) (one : Quantum.nsq (prep.mat · ()) = 1) {D : ℕ} (F : V D → Γ) :
    (Trial.born (prep ⨾ .map (0, ·) ⨾ estimate T F) Prod.fst).HasLaw (fourierLaw Δ F (prep.mat · ())) := by
  have state :
      ((prep ⨾ .map (0, ·) ⨾ estimate T F).mat · ()) = sampleOp Δ F *ᵥ tensorOfTwo (ket 0) (prep.mat · ()) := by
    rw [ket_tensorOfTwo, mulVec_mulVec, mat_seq, mat_seq, mat_map, ← hT.mat_estimate F]
    rfl
  have law := Trial.HasLaw.born (state ▸ (Quantum.nsq_mulVec_of_isometry _ (isUnitary_sampleOp ..) _).trans
    (by simp [one])) Prod.fst
  rwa [state] at law

/-- The children are prepared beside the fresh qubits of a node, and `D` is applied. -/
private theorem mat_node (C : Staged Unit Λ) (D : Staged (Node r Λ) (Node r Λ)) :
    ((Staged.map (fun _ _ => ()) ⨾ each (r * r + 1) (fun _ => C) ⨾ .map (fresh (r * r)) ⨾ D).mat · ()) =
      D.mat *ᵥ nodeIn fun _ => (C.mat · ()) := by
  have children : nodeIn (fun _ => (C.mat · ())) =
      funMatrix (fresh (r * r)) *ᵥ ((each (r * r + 1) fun _ => C).mat · fun _ => ()) :=
    (Stab.fresh_mulVec _).symm.trans (congrArg _ (funext fun _ => (congrFun₂ (mat_each ..) ..).symm))
  rw [children, mat_map_seq, mat_seq, mat_seq, mat_map, mulVec_mulVec]
  rfl

include hT

/-- Corollary 4.6: `U_(k-n)` maps `|0⟩` to `source Δ ψ n`, where `ψ = Prep |0⟩`. -/
theorem cor_sources.state : ∀ n, ((sourceCircuit T prep n).mat · ()) = source Δ (prep.mat · ()) n
  | 0 => rfl
  | n + 1 => (mat_node ..).trans (congrArg₂ (fun U ψ => U *ᵥ nodeIn fun _ => ψ)
      (Action.Is.mat_central (fun _ => acts hT n) _) (state n))

variable [Nonempty Λ] [Enc Λ] (one : Quantum.nsq (prep.mat · ()) = 1)
include one

private theorem hasLaw_samplings {D : ℕ} (i : ℕ) (F : V D → Gamma G k) :
    (samplings T prep i F).HasLaw (outcomesLaw Δ.act (prep.mat · ()) i F) := by
  have law := hasLaw_fourier (cor_sources.acts hT (k - i)) (cor_sources.state hT _ ▸ nsq_source one _) F
  rw [cor_sources.state hT] at law
  exact outcomesLaw_eq Δ one i F ▸ .shown (.each fun _ => (law.leaving _).measured _) _

/-- Theorem 4.11: the law of the output of Algorithm 4.10, from the states that the `U_i` prepare. -/
theorem thm_sieve.law (basis) : (lifting T prep basis).HasLaw (liftLaw Δ.act (prep.mat · ()) basis (k - 1)) := by
  obtain ⟨κ, later, total⟩ := Trial.exists_law_rounds (I := fun _ _ => True) (M := nextSamplings T prep)
    (a := fun _ o l => solution (o l)) (f := fun j L z l => nextEntry (L l) (j + 1) (z l)) (μ := liftLaw Δ.act _ basis)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ => .each fun _ => hasLaw_samplings hT one _ _)
    (fun _ _ => congrArg _ (funext fun _ => (PMF.map_pi ..).symm)) (Nat.zero_add (k - 1)).le
  rw [← Nat.zero_add (k - 1), ← total]
  exact (PMF.bind_map ..).symm ▸ (hasLaw_samplings hT one _ _).bind fun _ _ => .knowing (later _ trivial)

end Sieve

end QL
