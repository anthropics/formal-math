/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Padded
public import QL.P01.Stab.Conversion.Prepared
import QL.Quantum.Uniform.Staged.QAll
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Staged.Long.Held
public import QL.Quantum.Uniform.Calls.QTrial
import QL.Num.ZMod.Basic

/-! # The circuits of Proposition 32.15 and Theorem 32.16: outputs, sizes, spaces, applications of `Prep`

`T` is the size of the parameters. -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Ket Sieve F2 Stab Staged

namespace Stab

variable {Γ : Type} [Group Γ] {n m : ℕ} (e : Γ ≃ V n)

/-! ## The text on strings and the group -/

private theorem Strings.lift_of (φ : V m → Γ) (a : V n) :
    (Strings.of e).lift (fun z => e (φ z)) a = fun v => e (liftMap φ (e.symm a) v) := funext fun v => by
  obtain h | h := ZMod.two_cases (v 0) <;> simp [Strings.lift, Strings.of, liftMap, h, ZMod.val_one]

/-- Fourier sampling after `𝒰` has the outcomes of Fourier sampling on the state `ψ`. -/
private def Shadows (𝒰 : Preparation (V n)) {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z] (ψ : V n × Z → ℂ) :
    Prop :=
  ∀ {m} (F : V m → Γ), ((Strings.of e).sample 𝒰 fun v => e (F v)).HasLaw (fourierLaw ((regular e).beside Z) F ψ)

/-- Fourier sampling acts on the distinguished register only. -/
private theorem onFirst_sampleOp {Y Z : Type} [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (Δ : Representation Γ Y) (F : V m → Γ) (ψ : Y × Z → ℂ) :
    onFirst (sampleOp Δ F * funMatrix fun a : Y => ((0 : V m), a)) ψ =
      sampleOp (Δ.beside Z) F *ᵥ tensorOfTwo (ket 0) ψ := by
  ext ⟨v, y, z⟩
  have seen := (embeds_sampleOp (Δ' := Δ.beside Z) (fun _ => .beside _ z) F).inv (isUnitary_sampleOp ..)
    (isUnitary_sampleOp ..)
  refine .trans ?_ (congrFun (seen.pull _) (v, y)).symm
  simp [onFirst, mulVec, dotProduct, Fintype.sum_prod_type, tensorOfTwo_apply, mul_funMatrix_apply, Pi.single_apply]

private theorem nonempty_of_unit {Z : Type} [Fintype Z] {ψ : V n × Z → ℂ} (one : nsq ψ = 1) : Nonempty Z := by
  by_contra empty
  rw [not_nonempty_iff] at empty
  simp [nsq] at one

private theorem shadows_of_lives {𝒰 : Preparation (V n)} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z]
    {f : Z → 𝒰.Z} {ψ : V n × Z → ℂ} (lives : 𝒰.Lives f ψ) (one : nsq ψ = 1) : Shadows e 𝒰 ψ := fun {m} F => by
  have op : (map (fun a : V n => ((0 : V m), a)) ⨾ estimate (Strings.of e).regular fun v => e (F v)).mat =
      sampleOp (regular e) F * funMatrix fun a : V n => ((0 : V m), a) := by
    rw [mat_seq, mat_map, (Action.Is.regular e).mat_estimate]
  have state : (fun x : (V m × V n) × Z => ((map (fun a : V n => ((0 : V m), a)) ⨾
      estimate (Strings.of e).regular fun v => e (F v)).mat *ᵥ fun r => ψ (r, x.2)) x.1) =
      (sampleOp ((regular e).beside Z) F *ᵥ tensorOfTwo (ket 0) ψ) ∘ Equiv.prodAssoc .. := by
    rw [op, ← onFirst_sampleOp]; rfl
  have unit : nsq (sampleOp ((regular e).beside Z) F *ᵥ tensorOfTwo (ket 0) ψ) = 1 := by
    rw [nsq_mulVec_of_isometry _ (isUnitary_sampleOp _ F), nsq_tensorOfTwo, nsq_ket, one, one_mul]
  have unit' := ((Equiv.prodAssoc (V m) (V n) Z).sum_comp fun x =>
    ‖(sampleOp ((regular e).beside Z) F *ᵥ tensorOfTwo (ket 0) ψ) x‖ ^ 2).trans unit
  have law := lives.hasLaw_born (D := map (fun a : V n => ((0 : V m), a)) ⨾
    estimate (Strings.of e).regular fun v => e (F v)) (state ▸ unit') Prod.fst
  rw [state] at law
  rw [fourierLaw, born_eq_map (Equiv.prodAssoc ..).injective rfl unit unit', PMF.map_comp]
  exact (law.leaving _).measured _

section
variable {e} {Z : Type} [Fintype Z] [DecidableEq Z] [Nonempty Z] {𝒰 : Preparation (V n)} {ψ : V n × Z → ℂ}

private theorem Shadows.outcomes (h : Shadows e 𝒰 ψ) (c : ℕ) (φ : V m → Γ) (a : V n) :
    ((Strings.of e).outcomes c 𝒰 (fun z => e (φ z)) a).HasLaw
      (PMF.pi fun _ => fourierLaw ((regular e).beside Z) (liftMap φ (e.symm a)) ψ) :=
  .each fun _ => Strings.lift_of e φ a ▸ h _

private theorem Shadows.round (h : Shadows e 𝒰 ψ) (c : ℕ) (φ : V m → Γ) {M : ℕ} {s : List (V n)}
    (hs : s.length ≤ M) :
    ((Strings.of e).round c 𝒰 (fun z => e (φ z)) M s).HasLaw ((round e c ψ φ (s.map e.symm)).map (List.map e)) := by
  have first := Shadows.outcomes h c φ (e 1)
  rw [e.symm_apply_apply] at first
  simp only [round_eq e ψ φ hs, basisLaw, PMF.bind_map, ← PMF.map_pi, PMF.map_map]
  exact first.bind fun _ _ => (Trial.HasLaw.each fun _ => Shadows.outcomes h c φ _).bind_pure fun _ =>
    .knowing (.knowing (.returning _))

end

variable {μ : ℕ → ℕ} {φ : ∀ j, V (μ j) → Γ} {𝒰 : ℕ → Preparation (V n)} {ℓ c : ℕ}

variable (φ 𝒰 c) in
/-- The circuit up to the list `𝓛_i`. -/
private noncomputable abbrev upTo (i : ℕ) : Trial (List (V n)) :=
  Trial.iter (S := fun _ => List (V n)) (.keeping (.pure []))
    (fun i => (Strings.of e).round c (𝒰 i) (fun z => e (φ i z)) (muBelow μ i)) i

private theorem hasLaw_upTo {Z : ℕ → Type} [∀ j, Fintype (Z j)] [∀ j, DecidableEq (Z j)] [∀ j, Nonempty (Z j)]
    {ψ : ∀ j, V n × Z j → ℂ} (h : ∀ j < ℓ, Shadows e (𝒰 j) (ψ j)) :
    ∀ i ≤ ℓ, (upTo e φ 𝒰 c i).HasLaw ((lists e c φ ψ i).map (List.map e))
  | 0, _ => (PMF.pure_map (List.map e) []).symm ▸ .keeping (.pure _)
  | i + 1, hi => by
    have before := hasLaw_upTo h i (by omega)
    rw [map_lists_succ]
    exact before.bind fun s hs =>
      Shadows.round (h i hi) c (φ i) (length_le_of_mem_map_lists _ (before.mem_support.2 hs))

/-- The last list generates `H` with high probability. -/
theorem find_output {S : ℕ → Subgroup Γ} (hS : IsSeries ℓ μ S φ) {H : Subgroup Γ} {δ : ℕ → ℝ}
    (near : ∀ j < ℓ, (𝒰 j).Near (regular e) (H ⊔ S (j + 1)) (δ j)) :
    ∃ K, ((Strings.of e).find ℓ (fun j z => e (φ j z)) 𝒰).HasLaw K ∧
      FindsGenerators e K H (muBelow μ ℓ) (1 / 16 + muBar ℓ μ * ∑ l ∈ Finset.range ℓ, (1 + muBelow μ l) * δ l) := by
  have shadow j : ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (_ : Nonempty Z) (ψ : V n × Z → ℂ),
      j < ℓ → Prepares e (H ⊔ S (j + 1)) (δ j) ψ ∧ Shadows e (𝒰 j) ψ := by
    by_cases hj : j < ℓ
    · obtain ⟨Z, _, _, _, ψ, lives, within⟩ := near j hj
      have := nonempty_of_unit within.unit
      exact ⟨Z, _, _, this, ψ, fun _ => ⟨within, shadows_of_lives e lives within.unit⟩⟩
    · exact ⟨Unit, inferInstance, inferInstance, inferInstance, 0, fun h => (hj h).elim⟩
  choose Z _ _ _ ψ hψ using shadow
  have law := hasLaw_upTo e (φ := φ) (c := muBar ℓ μ) fun j hj => (hψ j hj).2
  obtain ⟨short, likely⟩ := pr_find e hS fun j hj => (hψ j hj).1
  refine ⟨_, law ℓ le_rfl, fun L hL => length_le_of_mem_map_lists _ hL, ?_⟩
  rw [PMF.pr_map, ← sub_sub]
  simpa [Set.preimage_ofPred_eq, find] using likely

/-- The circuits `𝒰'` stand for the `𝒰`: the lists have at most `μ_(<i+1)` members, and the distances add up. -/
private theorem replaced {𝒰' : ℕ → Preparation (V n)} {η : ℕ → ℝ} (apart : ∀ j < ℓ, (𝒰 j).Apart (𝒰' j) (η j)) :
    (∀ i ≤ ℓ, ∀ s, (upTo e φ 𝒰' c i).Occurs s → s.length ≤ muBelow μ i) ∧
    ∃ K K', (upTo e φ 𝒰 c ℓ).HasLaw K ∧ (upTo e φ 𝒰' c ℓ).HasLaw K' ∧
      K.totalVariation K' ≤ c * ∑ l ∈ Finset.range ℓ, (1 + muBelow μ l) * η l := by
  have shadow j : ∃ (Z : Type) (_ : Fintype Z) (_ : DecidableEq Z) (_ : Nonempty Z) (ψ ψ' : V n × Z → ℂ), j < ℓ →
      (nsq ψ = 1 ∧ nsq ψ' = 1 ∧ knorm (ψ - ψ') ≤ η j) ∧ Shadows e (𝒰 j) ψ ∧ Shadows e (𝒰' j) ψ' := by
    by_cases hj : j < ℓ
    · obtain ⟨Z, _, _, _, _, ψ, ψ', lives, lives', close⟩ := apart j hj
      have := nonempty_of_unit close.1
      exact ⟨Z, _, _, this, ψ, ψ',
        fun _ => ⟨close, shadows_of_lives e lives close.1, shadows_of_lives e lives' close.2.1⟩⟩
    · exact ⟨Unit, inferInstance, inferInstance, inferInstance, 0, 0, fun h => (hj h).elim⟩
  choose Z _ _ _ ψ ψ' hψ using shadow
  have law := hasLaw_upTo e (φ := φ) (c := c) fun j hj => (hψ j hj).2.1
  have law' := hasLaw_upTo e (φ := φ) (c := c) fun j hj => (hψ j hj).2.2
  exact ⟨fun i hi s hs => length_le_of_mem_map_lists _ ((law' i hi).mem_support.2 hs), _, _, law ℓ le_rfl,
    law' ℓ le_rfl, (PMF.tv_map_le ..).trans (tv_lists_le e fun j hj => (hψ j hj).1)⟩

/-- `𝒰_(l+1)` is applied `μ̄ (1 + μ_(<l+1))` times, whatever the outcomes are. -/
theorem Strings.applies_find (S : Strings n) (φ : ∀ j, V (μ j) → V n) {a : ℕ} {lo hi : ℕ → ℕ∞}
    (h : ∀ l, (𝒰 l).circuit.Applies a (lo l) (hi l)) : (S.find ℓ φ 𝒰).circuit.Applies a
      (∑ l ∈ Finset.range ℓ, (muBar ℓ μ * (1 + muBelow μ l) : ℕ) * lo l)
      (∑ l ∈ Finset.range ℓ, (muBar ℓ μ * (1 + muBelow μ l) : ℕ) * hi l) := by
  have basis l g : (S.outcomes (muBar ℓ μ) (𝒰 l) (φ l) g).circuit.Applies a (muBar ℓ μ * lo l) (muBar ℓ μ * hi l) :=
    Trial.applies_each fun _ => Trial.applies_measured <| Trial.applies_leaving <|
      Trial.applies_born ((h l).before (by simp [estimate])) _
  have times l (c : ℕ∞) : (muBar ℓ μ * (1 + muBelow μ l) : ℕ) * c = muBar ℓ μ * c + muBelow μ l * (muBar ℓ μ * c) := by
    push_cast
    ring
  simp only [times]
  refine .mono (Trial.applies_iter (.never rfl) (fun l _ => ?_) ℓ) (zero_add _).ge (zero_add _).le
  exact Trial.applies_bind (basis l _) fun _ => Trial.applies_before (Trial.applies_each fun _ => basis l _)
    fun _ => Trial.applies_knowing fun _ => Trial.applies_knowing fun _ => .never rfl

/-- The copies of `start`, if `𝒰_(l+1)` applies it `h l` times. -/
theorem Strings.copies_find (S : Strings n) (φ : ∀ j, V (μ j) → V n) {start : Preparation (V n)} {h : ℕ → ℕ} {a : ℕ}
    (each : ∀ l, (𝒰 l).Repeats start (h l)) (once : start.circuit.Applies a 1 1) :
    let copies : ℕ := ∑ l ∈ Finset.range ℓ, muBar ℓ μ * (1 + muBelow μ l) * h l
    (S.find ℓ φ 𝒰).circuit.Applies a copies copies := by
  simpa only [mul_one, Nat.cast_sum, Nat.cast_mul (_ * _)] using S.applies_find φ fun l => each l once

/-- Circuits of size `N l + 1`, where `N l ≤ h l`, are applied `a l` times. -/
theorem sum_succ_le {a N h : ℕ → ℕ} {S : ℕ} (le : ∀ l, N l ≤ h l) (pos : ∀ l, 0 < h l)
    (total : ∑ l ∈ Finset.range ℓ, a l * h l ≤ S) : ∑ l ∈ Finset.range ℓ, a l * (N l + 1) ≤ 2 * (S + 1) :=
  calc _ ≤ ∑ l ∈ Finset.range ℓ, 2 * (a l * h l) := Finset.sum_le_sum fun l _ => by nlinarith [le l, pos l]
    _ ≤ _ := (Finset.mul_sum ..).ge.trans (Nat.mul_le_mul_left 2 (total.trans S.le_succ))

end Stab

variable [Extra] [Sockets] {Q : QCtx} {n ℓ d W : Q.par.ι → ℕ} {μ : Q.par.ι → ℕ → ℕ} {G : Q.all.ι → Type}
  [∀ j, Group (G j)] {e : ∀ j, G j ≃ V (n (Q.π j))} {φ : ∀ j l, V (μ (Q.π j) l) → G j}

section
variable {m c M N : Q.par.ι → ℕ} {𝒰 : ∀ j, Preparation (V (n (Q.π j)))} {S : ∀ j, Strings (n (Q.π j))}
  {φ : ∀ j, V (m (Q.π j)) → V (n (Q.π j))} (he : Strings.FastOn Q S φ) (hc : PolyU Q.par c) (hW : Poly Q.par W)
  (h𝒰 : CPrep Q N W 𝒰)
include he

/-- Fourier sampling with respect to `φ` on a group register. -/
theorem Stab.Strings.FastOn.sampling :
    QStg Q False ⊤ ⊤ fun j => .map ((0 : V (m (Q.π j))), ·) ⨾ estimate (S j).regular (φ j) :=
  have estimation := (Acting.regular he.toFast).estimate (rev := False) he.gens he.map
  (QStg.injection (fun _ => Prod.snd) (hf := by staged [he.gens]) (hQ := he.ok) (hA := he.reg)
    (hB := estimation.src.small)).seq estimation

include hc

section
variable (hM : PolyU Q.par M) {t : ∀ j, List (V (n (Q.π j)))} (ht : Poly Q.all t)
  {o₁ : ∀ j, Fin (c (Q.π j)) → V (m (Q.π j) + 1)} (h₁ : Poly Q.all o₁)
  {o : ∀ j, Fin (M (Q.π j)) → Fin (c (Q.π j)) → V (m (Q.π j) + 1)} (ho : Poly Q.all o)
include hM h₁ ho

omit [Extra] [Sockets] in
private theorem poly_bases : (Poly Q.all fun j => perpBasis _ (List.ofFn (o₁ j))) ∧
    Poly Q.all fun j => List.ofFn fun l => perpBasis _ (List.ofFn (o j l)) :=
  have hQ := he.ok
  ⟨.perpBasis_ofFn (hQ.poly he.gens.un_succ) (hQ.pbd hc.bd) h₁, .ofFn_fun (.lam (.fin (hQ.poly hM))
    (.perpBasis_ofFn (hQ.poly he.gens.un_succ).weaken (hQ.pbd hc.bd).weaken (ho.weaken.app .var)))⟩

include ht

/-- The bases and item 2 of Algorithm 32.14; only the new list is left. -/
theorem Stab.qCoded_reading [Phase] :
    QCoded Q (fun _ _ => .nil) ⊤ (fun j u => enc (((S j).reading (φ j) (t j) (o₁ j) (o j)).out u) ⫶ .nil) ⊤
      fun j => ((S j).reading (φ j) (t j) (o₁ j) (o j)).circuit := by
  obtain ⟨first, others⟩ := poly_bases he hc hM h₁ ho
  have held := (he.weaken first.small).weaken others.weaken.small
  let next j := (S j).next (φ j) (t j)
  have inner := QCoded.knowing (Q := Q.ext _ _) (R := fun p B => .returning (next p.1 p.2.1 B))
    (c := fun p B _ => enc (next p.1 p.2.1 B) ⫶ .nil) (P := ⊤) (he.ok.ext first.small) others.weaken (fun _ => ())
    (.returning held.ok (by exact held.next ht.weaken⁺ Poly.var.weaken .var))
  exact QCoded.knowing (R := fun j B₁ => .knowing _ fun B => .returning (next j B₁ B))
    (c := fun j B₁ _ => enc (next j B₁ (List.ofFn fun l => perpBasis _ (List.ofFn (o j l)))) ⫶ .nil) (P := ⊤)
    he.ok first (fun _ => ()) inner

include hW in
/-- The same among long circuits. -/
private theorem CTrial.reading (hQ : Q.Fine) : CTrial Q N W fun j => (S j).reading (φ j) (t j) (o₁ j) (o j) :=
  have ⟨first, others⟩ := poly_bases he hc hM h₁ ho
  .knowing_share hQ first fun small first => .knowing_share (hQ.ext small) others.weaken fun small' held =>
    .returning ((hQ.ext small).ext small') hW (((he.weaken small).weaken small').next ht.weaken⁺ first.weaken held)

end

include hW h𝒰

private theorem CTrial.outcomes {a : ∀ j, V (n (Q.π j))} (ha : Poly Q.all a) :
    CTrial Q N W fun j => (S j).outcomes (c (Q.π j)) (𝒰 j) (φ j) (a j) :=
  have one : CTrial Q N W fun j => (S j).sample (𝒰 j) ((S j).lift (φ j) (a j)) :=
    (h𝒰.born (he.lift ha).sampling (out := fun _ x => x.1) (.resize_small (.fst .var)
      (QCtx.Reg.bits (he.ok.pbd he.gens.un_succ.bd)).weaken fun _ => trivial)).measured
  (CTrial.each (R := fun j _ => (S j).sample (𝒰 j) ((S j).lift (φ j) (a j))) h𝒰.fine hW hc one.weakenPar).absorb
    hc.bd fun _ => le_rfl

private theorem CTrial.lists (hM : PolyU Q.par M) {t : ∀ j, List (V (n (Q.π j)))} (ht : Poly Q.all t) :
    CTrial Q N W fun j => (S j).round (c (Q.π j)) (𝒰 j) (φ j) (M (Q.π j)) (t j) := by
  have first := outcomes he hc hW h𝒰 he.one
  have others := (CTrial.each (R := fun j l => (S j).outcomes (c (Q.π j)) (𝒰 j) (φ j) ((t j).getD l (S j).one))
    h𝒰.fine hW hM (outcomes (Q := Q.round M) he.weakenPar hc.weaken hW.weaken h𝒰.weakenPar (he.member ht))).absorb
      (N' := N) hM.bd fun _ => le_rfl
  have later := others.weaken first.small
  exact first.bind (later.bind (reading ((he.weaken first.small).weaken later.small) hc hW hM ht.weaken⁺
    Poly.var.weaken .var (later.fine.ext later.small)))

end

/-- Proposition 32.15 as Theorems 32.16 and 37.13 use it; for a program that is not given the circuits `𝒰_i` it
is `Stab.FindCircuit`. The machine carries out `𝒰_(l+1)` by a circuit `𝒰' l` within `η l`, of size at
most `(N l + 1) poly(T)` and space at most `(W + 1) poly(T)`, for a bound `W` that is computed from the parameters (one
exists: `LStgX.exists_cstg`). If all gates are gates of the machine, take `𝒰' = 𝒰` and `η = 0`. The further operations
and qubits alone, beside copies of any circuits `𝒰_i`: `Stab.find_written`. -/
theorem Stab.find_circuit (hQ : Q.Fine) (h : Computable Q e ℓ φ) (hW : Poly Q.par W) {N : Q.par.ι → ℕ → ℕ}
    {𝒰 𝒰' : ∀ j, ℕ → Preparation (V (n (Q.π j)))}
    (h𝒰 : CPrep (Q.round ℓ) (fun p => N p.1 p.2.1.n) (fun p => W p.1) fun p => 𝒰' p.1 p.2.1.n)
    {Γ : ∀ j, ℕ → Subgroup (G j)} (hΓ : ∀ j, IsSeries (ℓ (Q.π j)) (μ (Q.π j)) (Γ j) (φ j)) {H : ∀ j, Subgroup (G j)}
    {δ η : Q.all.ι → ℕ → ℝ} (near : ∀ j, ∀ l < ℓ (Q.π j), (𝒰 j l).Near (regular (e j)) (H j ⊔ Γ j (l + 1)) (δ j l))
    (apart : ∀ j, ∀ l < ℓ (Q.π j), (𝒰 j l).Apart (𝒰' j l) (η j l)) :
    let R j := (Strings.of (e j)).find (ℓ (Q.π j)) fun l z => e j (φ j l z)
    let total j (δ : ℕ → ℝ) : ℝ :=
      muBar (ℓ (Q.π j)) (μ (Q.π j)) * ∑ l ∈ Finset.range (ℓ (Q.π j)), (1 + muBelow (μ (Q.π j)) l) * δ l
    (CTrial Q (fun i => ∑ l ∈ Finset.range (ℓ i), muBar (ℓ i) (μ i) * (1 + muBelow (μ i) l) * (N i l + 1)) W
      fun j => R j (𝒰' j)) ∧
    (∀ j 𝒱 a, (R j 𝒱).circuit.count a ≤ ∑ l ∈ Finset.range (ℓ (Q.π j)),
      (muBar (ℓ (Q.π j)) (μ (Q.π j)) * (1 + muBelow (μ (Q.π j)) l) : ℕ) * (𝒱 l).circuit.count a) ∧
    ∀ j, ∃ K, (R j (𝒰 j)).HasLaw K ∧
      FindsGenerators (e j) K (H j) (muBelow (μ (Q.π j)) (ℓ (Q.π j))) (1 / 16 + total j (δ j)) ∧
      ∃ K', (R j (𝒰' j)).HasLaw K' ∧ Replaces K' K (muBelow (μ (Q.π j)) (ℓ (Q.π j))) (total j (η j)) := by
  have replaced j := replaced (e j) (φ := φ j) (c := muBar (ℓ (Q.π j)) (μ (Q.π j))) (apart j)
  refine ⟨?_, fun j 𝒱 a => (Strings.applies_find _ _ fun _ => .self _).count_le, fun j => ?_⟩
  on_goal 2 =>
    obtain ⟨K, law, found⟩ := find_output (e j) (hΓ j) (near j)
    obtain ⟨short, K₀, K', law₀, law', close⟩ := replaced j
    exact ⟨K, law, found, K', law', fun L hL => short _ le_rfl L (law'.mem_support.1 hL), law₀.unique law ▸ close⟩
  have small : Small (Q.round ℓ).all (fun p => List (V (n (Q.π p.1)))) fun p =>
      (upTo (e p.1) (φ p.1) (𝒰' p.1) (muBar (ℓ (Q.π p.1)) (μ (Q.π p.1))) p.2.1.n).Occurs :=
    (h.coded.reg.extPar.list ((h.coded.ok.round ℓ).pbd h.muBelow.bd)).mono
      fun p s hs => ⟨(replaced p.1).1 _ (le_of_lt p.2.2) s hs, fun _ _ => trivial⟩
  have step := CTrial.lists (Q := (Q.round ℓ).ext _ _) (h.level.weaken small) (c := fun p => muBar (ℓ p.1) (μ p.1))
    h.muBar.weaken hW.weaken (h𝒰.via (h𝒰.fine.ext small) (.weaken ..)) h.muBelow (t := fun p => p.2.1) .var
  refine (CTrial.iter (T := fun j _ => List (V (n (Q.π j)))) (N := fun _ => 0) (N' := N)
    (L := fun j l => (Strings.of (e j)).round (muBar (ℓ (Q.π j)) (μ (Q.π j))) (𝒰' j l) (fun z => e j (φ j l z))
      (muBelow (μ (Q.π j)) l)) h.len (.pure hQ hW .nil) step).mono (fun i => ?_) hW fun _ => le_rfl
  refine (zero_add _).trans_le (Finset.sum_le_sum fun l hl => Nat.le_mul_of_pos_left _ ?_)
  have : 0 < muBar (ℓ i) (μ i) := muBar_pos ((Nat.zero_le l).trans_lt (Finset.mem_range.1 hl))
  positivity

/-! ## Theorem 32.16 -/

variable {Λ : Q.all.ι → Type} [∀ j, Enc (Λ j)] {U : ∀ j, Action (V (n (Q.π j))) (Λ j)} {prep : ∀ j, Staged Unit (Λ j)}
  {H : ∀ j, Subgroup (G j)} {ε₁ : Q.all.ι → ℝ}

variable (Q e U prep H ε₁) in
/-- The circuits for `Prep` and for the controlled action of `U` are uniform; `Prep |0⟩` is within `ε₁` of a state that
hides `H`. The register `Λ` consists of all qubits of `Prep` (`Circuits.Printed.source`); finitely many of its basis
states occur. -/
structure Stab.Source : Prop where
  uniform : ∃ O, Acting Q False O U ∧
    LStg Q False (fun _ => 0) (fun _ => 0) (fun _ => 1) (fun _ => .cell) ⊤ (fun _ => .cell) O prep
  near : ∀ j, ∃ (Λ₀ : Type) (_ : Fintype Λ₀) (_ : DecidableEq Λ₀) (f : Λ₀ → Λ j) (Δ : Representation (G j) Λ₀)
    (ψ : Λ₀ → ℂ), (∀ g, Restricts f f (Δ.act g) (U j (e j g)).mat) ∧ (∀ a, (prep j).mat (f a) () = ψ a) ∧
      (∀ l ∉ Set.range f, (prep j).mat l () = 0) ∧ Within Δ (H j) (ε₁ j) ψ
  plain : ∀ j, (prep j).count prepName = 0 ∧ ∀ g, (U j g).count prepName = 0

theorem Stab.Source.near_embedded (h : Source Q e U prep H ε₁) (j) :
    (embedded (U j) (prep j)).Near (regular (e j)) (H j) (ε₁ j) :=
  have ⟨_, _, _, _, _, _, action, state, out, within⟩ := h.near j
  Preparation.near_embedding (D := named prepName (prep j)) action state out within

theorem Stab.Source.cprep (h : Source Q e U prep H ε₁) [∀ j, Enc.Injective (Λ j)] (hQ : Q.Fine) (hn : PolyU Q.par n) :
    CPrep Q (fun _ => 0) (fun _ => 0) fun j => embedded (U j) (prep j) :=
  have ⟨_, action, state⟩ := h.uniform
  .ofCell hQ (.const 0) (.bits (hQ.ok.pbd hn.bd)) action.occ.small
    ((state.named prepName).seq (.small hQ (action.embedding hn)))

section
variable {Γ : Type} [Group Γ] {n ℓ d : ℕ} {μ : ℕ → ℕ} {e : Γ ≃ V n} {φ : ∀ j, V (μ j) → Γ} {central : Bool}
  {start : Preparation (V n)}

omit [Extra] [Sockets]

/-- `δ_i = w_(i+1) δ_(i+1) + δ`; by induction `δ_i ≤ h_i ε₁ + (h_i - 1) δ`, as `w_(i+1) ≥ 2`. -/
private theorem error_step {w h ε₁ δ : ℝ} (two : 2 ≤ w) (nonneg : 0 ≤ δ) :
    w * (h * ε₁ + (h - 1) * δ) + δ ≤ w * h * ε₁ + (w * h - 1) * δ :=
  calc _ = w * h * ε₁ + (w * h - w + 1) * δ := by ring
    _ ≤ _ := by gcongr; linarith

/-- Step 1 of the proof of Theorem 32.16. -/
private theorem near_tower {S : ℕ → Subgroup Γ} (hS : IsSeries ℓ μ S φ) (hc : Case central d ℓ S) {H : Subgroup Γ}
    {ε₁ : ℝ} (first : start.Near (regular e) H ε₁) {h : ℕ} (hh : h < ℓ) :
    ((Strings.of e).tower ℓ (fun l z => e (φ l z)) central d start h).Near (regular e) (H ⊔ S (ℓ - h))
      (widths ℓ μ d (ℓ - h) * ε₁ + (widths ℓ μ d (ℓ - h) - 1) * stepError central d) := by
  induction h with
  | zero => simpa [hS.bot, widths, Strings.tower] using first
  | succ h ih =>
    have layer := hS.layer (ℓ - 1 - h) (by omega)
    have two : (2 : ℝ) ≤ (μ (ℓ - 1 - h) + d : ℕ) := mod_cast Nat.add_le_add (hS.mu_pos _ (by omega)) hc.pos
    have central' (yes : central) := hc.series yes (ℓ - 1 - h) (by omega)
    rw [show ℓ - 1 - h + 1 = ℓ - h by omega] at layer central'
    have next := (ih (by omega)).convert (Action.Is.regular e) hc.pos layer le_sup_right fun yes =>
      ⟨central' yes, hc.one yes⟩
    rw [sup_assoc, sup_eq_right.2 layer.le] at next
    rw [widths_succ (by omega), show ℓ - (h + 1) = ℓ - 1 - h by omega, Nat.cast_mul]
    exact next.mono (error_step two stepError_nonneg)

/-- `𝒰_(ℓ-h)` applies the first circuit `h_(ℓ-h)` times. -/
private theorem repeats_tower (S : Strings n) (φ : ∀ j, V (μ j) → V n) :
    ∀ h, (S.tower ℓ φ central d start h).Repeats start (towerCount ℓ μ d h)
  | 0 => .refl
  | h + 1 => by
    rw [towerCount, Finset.prod_range_succ_comm]
    exact (repeats_tower S φ h).node fun _ => count_conversion (count_regular S) ..

variable {Λ : Type} [Enc Λ] {U : Action (V n) Λ} {prep : Staged Unit Λ} (plain : prep.count prepName = 0)
  (plain' : ∀ g, (U g).count prepName = 0)
include plain plain'

theorem Stab.applies_embedded : (embedded U prep).circuit.Applies prepName 1 1 :=
  (Applies.once plain).before ((count_embedding U).trans (by simp [plain']))

/-- The circuit of Theorem 32.16 applies `Prep` exactly `prepCount ℓ μ d` times, whatever the outcomes are. -/
theorem Stab.Strings.copies_stabilizer (S : Strings n) (φ : ∀ j, V (μ j) → V n) :
    (S.stabilizer ℓ φ central d U prep).circuit.Applies prepName (prepCount ℓ μ d) (prepCount ℓ μ d) :=
  S.copies_find φ (fun _ => repeats_tower ..) (applies_embedded plain plain')

end

variable {c : Q.par.ι → Bool} (hQ : Q.Fine) (h : Computable Q e ℓ φ) (hc : Poly Q.par c) (hd : PolyU Q.par d)
  (pos : ∀ i, 1 ≤ d i) (mu : ∀ i, ∀ l < ℓ i, 1 ≤ μ i l)
include hQ h hc hd pos mu

omit hQ in
/-- Step 2 of the proof of Theorem 32.16: `𝒰_(l+1)` contains fewer than `2 h_(l+1)` preparation circuits, as each of
them applies `w ≥ 2` others (`CNested.levels`), and they are nested to a depth of at most `ℓ`. -/
private theorem CNested.tower [Extra.Had] {start : ∀ j, Preparation (V (n (Q.π j)))}
    (first : CPrep Q (fun _ => 0) (fun _ => 0) start) :
    CNested (Q.round ℓ) (fun p => start p.1) (fun p => widths (ℓ p.1) (μ p.1) (d p.1) (p.2.1.n + 1)) (fun p => ℓ p.1)
      fun p => (Strings.of (e p.1)).tower (ℓ (Q.π p.1)) (fun l z => e p.1 (φ p.1 l z)) (c (Q.π p.1)) (d (Q.π p.1))
        (start p.1) (ℓ (Q.π p.1) - 1 - p.2.1.n) := by
  have down {Γ : Ctx} {π : Γ.ι → Q.par.ι} {l : Γ.ι → ℕ} (hℓ : PolyU Γ fun i => ℓ (π i)) (hl : PolyU Γ l) :
      PolyU Γ fun i => ℓ (π i) - 1 - l i := (hℓ.un_sub (.const (UnaryNumber.mk 1))).un_sub hl
  let k (p : (Q.round ℓ).par.ι) := ℓ p.1 - 1 - p.2.1.n
  have lt {a b c : ℕ} (h : c < a) : a - 1 - b < a := by omega
  have hm : PolyU ((Q.round ℓ).round k).par fun p => μ p.1.1 (ℓ p.1.1 - 1 - p.2.1.n) :=
    Poly.le h.mu (Ctx.Le.refl.ext.ext.cut (down h.len.weaken⁺ .var) fun p => lt p.1.2.2)
  have he := (h.coded.weakenPar (α := fun _ => UnaryNumber) (P := fun i l => l.n < ℓ i)).weakenPar
    (α := fun _ => UnaryNumber)
    (P := fun i l => l.n < k i)
  have step := (Acting.regular he).conversion he.len hm hd.weaken⁺ he.one hc.weaken⁺
    (φ := fun p z => e p.1.1 (φ p.1.1 (ℓ (Q.π p.1.1) - 1 - p.2.1.n) z))
    (h.phi.le ((Ctx.Le.refl.ext.ext.ext.cut (down (h.coded.ok.poly h.len).weaken⁺ Poly.var.weaken)
      fun p => lt p.1.1.2.2).cut .var fun _ => trivial))
  have width (i : (Q.round ℓ).par.ι) t (_ : t < k i) :
      2 ≤ μ i.1 (ℓ i.1 - 1 - t) + d i.1 ∧ μ i.1 (ℓ i.1 - 1 - t) + d i.1 ≤ muBelow (μ i.1) (ℓ i.1) + d i.1 :=
    ⟨Nat.add_le_add (mu _ _ (lt i.2.2)) (pos _), Nat.add_le_add_right (le_muBelow (lt i.2.2)) _⟩
  have levels := CNested.levels (Q := Q.round ℓ) (k := k) (w := fun p t => μ p.1 (ℓ p.1 - 1 - t) + d p.1)
    (P := fun p => (Strings.of (e p.1)).tower (ℓ (Q.π p.1)) (fun l z => e p.1 (φ p.1 l z)) (c (Q.π p.1))
      (d (Q.π p.1)) (start p.1))
    (V := fun p t => conversion (e p.1 1) (c (Q.π p.1)) (d (Q.π p.1))
      (fun z => e p.1 (φ p.1 (ℓ (Q.π p.1) - 1 - t) z)) (Strings.of (e p.1)).regular)
    (down h.len.weaken .var) ((PolyU.muBelow h.mu h.len fun _ => le_rfl).un_add hd).weaken (hm.un_add hd.weaken⁺) width
    (.refl first.weakenPar) step (Small.snd step.tgt.small fun _ => 0) fun _ _ _ => rfl
  have applications (p : (Q.round ℓ).par.ι) : (∏ t ∈ Finset.range (k p), (μ p.1 (ℓ p.1 - 1 - t) + d p.1)) * 1 =
      widths (ℓ p.1) (μ p.1) (d p.1) (p.2.1.n + 1) := by
    have hl : p.2.1.n < ℓ p.1 := p.2.2
    rw [← towerCount, towerCount_eq (lt hl), show ℓ p.1 - k p = p.2.1.n + 1 by simp only [k]; omega, mul_one]
  have depth (p : (Q.round ℓ).par.ι) : 0 + k p ≤ ℓ p.1 := by simp only [k]; omega
  exact (levels.congr applications fun _ => rfl).mono h.len.toPoly.weaken depth

/-- Theorem 32.16 as Section 36 uses it; `Stab.StabilizerCircuit` is read off it.
The hypothesis `mu` repeats for the parameters that `μ_i ≥ 1` in a series. -/
theorem Stab.sieve_circuit [Extra.Had] [∀ j, Enc.Injective (Λ j)] (source : Source Q e U prep H ε₁)
    {Γ : ∀ j, ℕ → Subgroup (G j)} (hΓ : ∀ j, IsSeries (ℓ (Q.π j)) (μ (Q.π j)) (Γ j) (φ j))
    (case : ∀ j, Case (c (Q.π j)) (d (Q.π j)) (ℓ (Q.π j)) (Γ j)) :
    let R j := (Strings.of (e j)).stabilizer (ℓ (Q.π j)) (fun l z => e j (φ j l z)) (c (Q.π j)) (d (Q.π j)) (U j)
      (prep j)
    (∀ j, (R j).circuit.count prepName ≤ copies (ℓ (Q.π j)) (μ (Q.π j)) (d (Q.π j))) ∧
    CTrial Q (fun i => copies (ℓ i) (μ i) (d i)) (fun _ => 0) R ∧
    ∀ j, ∃ K, (R j).HasLaw K ∧ FindsGenerators (e j) K (H j) (muBelow (μ (Q.π j)) (ℓ (Q.π j)))
      (1 / 16 + copies (ℓ (Q.π j)) (μ (Q.π j)) (d (Q.π j)) * (ε₁ j + stepError (c (Q.π j)) (d (Q.π j)))) := by
  have level {ℓ l : ℕ} (hl : l < ℓ) : ℓ - 1 - l < ℓ ∧ ℓ - (ℓ - 1 - l) = l + 1 := by omega
  have near j l (hl : l < ℓ (Q.π j)) := (near_tower (hΓ j) (case j) (source.near_embedded j) (level hl).1).mono
    ((add_le_add_right (mul_le_mul_of_nonneg_right (sub_one_lt _).le stepError_nonneg) _).trans_eq (mul_add ..).symm)
  obtain ⟨circuit, counted, output⟩ := find_circuit hQ h (.const 0) (N := fun i l => widths (ℓ i) (μ i) (d i) (l + 1))
    (𝒰 := fun j l => (Strings.of (e j)).tower (ℓ (Q.π j)) (fun l z => e j (φ j l z)) (c (Q.π j)) (d (Q.π j))
      (embedded (U j) (prep j)) (ℓ (Q.π j) - 1 - l))
    ((CNested.tower h hc hd pos mu (source.cprep hQ h.coded.len)).cprep h.len.bd.weaken) hΓ (H := H)
    (δ := fun j l => widths (ℓ (Q.π j)) (μ (Q.π j)) (d (Q.π j)) (l + 1) * (ε₁ j + stepError (c (Q.π j)) (d (Q.π j))))
    (fun j l hl => (level hl).2 ▸ near j l hl) fun j l hl => (near j l hl).apart
  refine ⟨fun j => (counted j _ _).trans ?_, circuit.absorb (.const 2) fun i => ?_,
    fun j => (output j).imp fun K hK => ⟨hK.1, hK.2.1.mono le_rfl ?_⟩⟩
  · have once := applies_embedded (source.plain j).1 (source.plain j).2
    refine (Finset.sum_le_sum fun l _ => mul_le_mul_right (repeats_tower _ _ _ once).count_le _).trans ?_
    simp only [mul_one]
    exact_mod_cast prepCount_le (pos _)
  · exact sum_succ_le (fun _ => le_rfl) (fun _ => Finset.prod_pos fun _ _ => Nat.add_pos_right _ (pos i))
      (sum_le_copies (pos i))
  · have error_nonneg : 0 ≤ ε₁ j + stepError (c (Q.π j)) (d (Q.π j)) :=
      add_nonneg (source.near_embedded j).nonneg stepError_nonneg
    simp only [Finset.mul_sum, ← mul_assoc, ← Finset.sum_mul]
    gcongr
    exact_mod_cast sum_le_copies (pos _)

end QL
