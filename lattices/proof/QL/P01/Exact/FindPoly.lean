/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Exact.Find
import QL.P01.Exact.VerifierPoly
import QL.P01.Data.Invariants
import QL.Poly.Tactic.Reuse.Keep
import QL.P01.Data.PseudoText
import QL.P01.Data.Check.Text
public import QL.Run.Short.Basic
import QL.P01.Data.PolyZGiven
import QL.Data.Basic.Prefix
import QL.NumberField.RealSubfield.PrimeTwo

/-! # The running times of Verify and of Find over `𝒪_N` (proof of Theorem A) -/

public section

namespace QL

open Module Shape Echelon Alg

variable {Γ : Ctx} {k δ : Γ.ι → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {A : ∀ i, Mat (δ i)}
  {β : Γ.ι → Type} [∀ i, Enc (β i)] {tr : ∀ i, Submodule (EN (k i)) (Fin (δ i) → EN (k i)) → β i}

theorem Small.mat (hδ : PolyU Γ δ) : Small Γ (fun i => Mat (δ i)) fun _ _ => True :=
  ((Small.zmod (q := fun _ => 2) (.const 2)).matrix (.fin hδ) (.fin hδ)).mono fun _ _ _ _ _ => trivial

private theorem mem_prime2_mul {k : ℕ} (𝔞 : FractionalIdealOf (EN k)) (x : EN k) :
    x ∈ (prime2 k : FractionalIdealOf (EN k)) * 𝔞 ↔ x ∈ prime2 k • (𝔞 : Submodule (ON k) (EN k)) := by
  refine ⟨fun h => FractionalIdeal.mul_induction_on h (fun c hc a ha => ?_) fun _ _ => add_mem, fun h =>
    Submodule.smul_induction_on h (fun r hr a ha => ?_) fun _ _ => (FractionalIdeal.coeToSubmodule _).add_mem⟩
  · obtain ⟨r, hr, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hc
    exact Submodule.smul_mem_smul hr ha
  · exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_coeIdeal_of_mem _ hr) ha

private theorem length_terms_le {k δ : ℕ} {U : LatData (EN k) (Fin δ)} {l : List (Submodule (EN k) (Fin δ → EN k))}
    (h : l.Nodup) (h' : ∀ S ∈ l, U.lat.IsTerm (U.lat.saturatedCut S)) : l.length ≤ δ + 1 := by
  have := (h.map_on (f := fun S : Submodule (EN k) (Fin δ → EN k) => finrank (EN k) S) fun X hX Y hY e =>
    HermitianLattice.saturatedCut_injective ((h' X hX).eq_of_rk_eq
    (h' Y hY) ((HermitianLattice.rk_saturatedCut X).trans
    (e.trans (HermitianLattice.rk_saturatedCut Y).symm)))).subperm (l₂ :=
      List.range (δ + 1))
      fun _ hx => by
        obtain ⟨S, -, rfl⟩ := List.mem_map.1 hx
        simpa [Nat.lt_succ_iff] using S.finrank_le
  simpa using this.length_le

/-- The calls of Find are made on the lattices `U_S`. -/
theorem Ctx.Le.findCalls {S : Γ.ι → Interface} {ans : ∀ i, AllowedAnswers (S i ⊞ approxSig (k i) (δ i))} :
    (Γ.query (fun i => approxSig (k i) (δ i)) fun i V => ((U i).findCalls (tr i)).Asked (ans i) (.inr V)).Le
      (Γ.ext _ fun i V => ∃ A ∈ proper (δ i), V = (U i).modif A) fun p => ⟨p.1, p.2.1, LatData.findCalls_input p.2.2⟩ :=
  Ctx.Le.refl.ext.cut .var _

namespace Poly

theorem firstPart {π : Γ.ι → List Bool} (h : Poly Γ π) : Poly Γ fun i => firstPart (π i) := by
  have first := h.val_parse
  have rest := list_drop first.val_prefixCode.list_length h
  refine (ite' ((first.val_prefixCode.list_append rest).eq h) (first.mk rest).some none).congr fun i =>
    Option.ext fun p => ?_
  rw [firstPart_eq_some, Option.ite_none_right_eq_some, Option.some.injEq]
  refine ⟨fun ⟨string, parts⟩ => parts ▸ string, fun string => ?_⟩
  simp [← string, BinaryTree.parse_prefixCode_append]

theorem claim_written {l : ∀ i, List (Claim (EN (k i)) (δ i))} (h : Poly Γ l) : Poly Γ fun i => Claim.written (l i) :=
  h.list_flatMap (val_prefixCode var.enc)

/-- The ideal `𝔭𝔞` is formed once, from the given ideal `𝔭`. -/
private theorem residueGen {𝔞 : ∀ i, FractionalIdealOf (EN (k i))} (hk : PolyU Γ fun i => 2 ^ k i)
    (prime : Poly Γ fun i => (prime2 (k i) : FractionalIdealOf (EN (k i)))) (h : Poly Γ 𝔞) :
    Poly Γ fun i => residueGen (𝔞 i) := by
  classical
  have product := Poly.ideal_mul hk prime h
  refine product.share ?_
  keep product
  have test : Poly (Γ.all fun i => EN (k i)) fun p =>
      p.2.1 ∈ (prime2 (k p.1) : FractionalIdealOf (EN (k p.1))) * 𝔞 p.1 :=
    NumberFields.poly_mem_ideal (en_one hk).weaken var product.weaken
  exact ((idealBasis hk h).ofFn_fun.list_find?
    (decide (test.congr_iff fun _ => mem_prime2_mul ..).not.ofAll)).option_getD (en_one hk).ring_zero

variable (hk : PolyU Γ fun i => 2 ^ k i) (hι : PolyEnum Γ fun i => Fin (δ i))
include hk hι

theorem claim {o : ∀ i, Approx.Output (U i)} (hU : Poly Γ U) (h : Poly Γ o) : Poly Γ fun i => (o i).claim :=
  (sub_basesOf hk hι hU (Approx.Output.poly_held h)).mk
    ((Approx.Output.poly_m h).mk (Approx.Output.poly_φ h))

variable (hU : Poly Γ U)
include hU

theorem _root_.QL.Feas.residueText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} :
    Feas Γ (pace := pace) ans fun i => (U i).residueText := by
  keep vectors : Poly Γ fun i => (U i).residueVec := (coe_prime2 hk).share fun prime =>
    .lam hι.weaken (.pi_single hι.weaken.weaken var
      (residueGen hk.weaken.weaken prime.weaken ((LatData.poly_ideal hU).weaken.weaken.app var))
      (en_one hk).ring_zero.weaken.weaken)
  exact (Feas.step _ (prime2_smul hk hι (data_mod hk hι hU))).bind (.pure (vectors.weaken.mk var))

private theorem residues : Poly Γ fun i => (U i).residues :=
  of_plain (.residueText hk hι hU) fun _ => LatData.plain_residueText ..

omit hU in
private theorem rowVec {x : ∀ i, Fin (δ i) → Fin (δ i) → EN (k i)} (hx : Poly Γ x) (hA : Poly Γ A) :
    Poly Γ fun i => rowVec (x i) (A i) := by
  replace hA := hA.resize_small (Small.mat hι.un) fun _ => trivial
  refine lam hι (finset_sum_pi hι.weaken (finset_univ hι).weaken (pi_smul ?_ (ring_nsmul ?_ var))
    (list_sum (en_one hk).weaken.weaken var))
  · exact app (f := fun (p : ((Γ.all _).ext _ _).ι) => x p.1.1) hx.weaken.weaken var
  · refine zmod_val (mapp ?_ ?_ ?_)
    exacts [hA.weaken.weaken.weaken, var.weaken.weaken, var.weaken]

/-- `U_S` from its generators. -/
private theorem modifLat_mod (hv : Poly Γ fun i => QL.rowVec (U i).residueVec (A i))
    (hr : Poly Γ fun i => (U i).residues) : Poly Γ fun i => ((U i).modifLat (A i)).carrierModule := by
  have computed : Poly Γ fun i => ((U i).modifLat (A i)).carrierModule :=
    (mod_sup hk hι (mod_span_range hk hι hv) hr.snd).congr fun _ => (LatData.modifLat_mod ..).symm
  have two i : ((2 : ℕ) : ON (k i)) ∈ prime2 (k i) := absNorm_prime2 (k i) ▸ Ideal.absNorm_mem _
  have height i :=
    (piNear_bits (U i).ne).coordHt_between (n := 1) ((U i).modifLat (A i)).finitelyGenerated Residue.preimage_le
    two_pos le_rfl fun x hx =>
      Residue.smul_le_preimage (Nat.cast_smul_eq_nsmul (ON (k i)) 2 x ▸ Submodule.smul_mem_smul (two i) hx)
  exact computed.restrictScalars_int.resize_small (.basis (vec_zero hk hι) (.vec_dim hk hι)
    ((LatData.poly_ideal hU).bits_bd.add (.const 1))) fun i =>
      ⟨fg_restrictScalars ((U i).modifLat (A i)).finitelyGenerated, height i⟩

/-- The encoding of one lattice `U_S` is computed in time `β ^ C` (text after Construction 24.6). -/
theorem _root_.QL.Feas.modifText {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {ans : ∀ i, AllowedAnswers (S i)}
    {pace : Pace} (hr : Poly Γ fun i => (U i).residues) (hA : Poly Γ A) :
    Feas Γ (pace := pace) ans fun i => (U i).modifText (U i).residues (A i) := by
  keep combinations := rowVec hk hι hr.fst hA
  simp only [← LatData.modifLat_mod]
  keep basis := hnfFamily (modifLat_mod hk hι hU combinations hr)
  have frame := zframe_hnf (M := fun i => (U i).modifLat (A i)) hk hι (fun i => (U i).over) basis (LatData.poly_T hU)
  refine .step_share frame.data fun data => (ZFrame.text { frame.weaken with data } _).bind ?_
  refine (Feas.step _ ?_).bind (.pure (var.weaken.fst.mk var))
  exact pseudoCols hk.weaken.weaken hι.weaken.weaken frame.rank.weaken.weaken basis.weaken.weaken
    hk.weaken.weaken hι.weaken.weaken var

private theorem modif_frame (hA : Poly Γ A) : Poly Γ fun i => ((U i).modif (A i), (U i).frame (A i)) :=
  (residues hk hι hU).share fun hr =>
    of_plain (.modifText hk.weaken hι.weaken hU.weaken hr hA.weaken) fun _ => LatData.plain_modifText ..

/-- The encoding of `U_S` alone; its size is bounded apart from that of the pseudo-basis. -/
theorem modif (hA : Poly Γ A) : Poly Γ fun i => (U i).modif (A i) := by
  have encoded : Poly Γ fun i => ((U i).modifLat (A i)).encoded (U i).over := by
    have hr := residues hk hι hU
    refine hr.share ?_
    keep hr
    have frame := zframe_hnf (M := fun i => (U i).modifLat (A i)) hk hι (fun i => (U i).over)
      (hnfFamily (modifLat_mod hk hι hU (rowVec hk hι hr.fst hA) hr)) (LatData.poly_T hU)
    exact of_plain (frame.text _) fun p => (frame.valid p).plain_text _
  exact (modif_frame hk hι hU hA).fst.resize encoded.fst.leafCount

/-- The pseudo-bases of the lattices `U_S` have polynomial size. -/
private theorem _root_.QL.Small.frame :
    Small Γ (fun i => Matrix (Fin (δ i)) (Fin (δ i)) (EN (k i))) fun i B => ∃ A, B = (U i).frame A :=
  ((Small.mat hι.un).image (modif_frame hk.weaken hι.weaken hU.weaken var).snd).mono
    fun _ _ ⟨A, e⟩ => ⟨A, trivial, e⟩

/-- Proof of Theorem A, Step 3: the inputs of Approx have at most `β ^ C` bits. -/
theorem _root_.QL.Small.modif :
    Small Γ (fun i => LatData (EN (k i)) (Fin (δ i))) fun i V => ∃ A ∈ Echelon.proper (δ i), V = (U i).modif A :=
  ((Small.mat hι.un).image (by poly [Poly.modif])).mono fun _ _ ⟨A, _, e⟩ => ⟨A, trivial, e⟩

variable {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)]

private theorem _root_.QL.Feas.verifyRound {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} {s} (two : ∀ i, 2 ≤ δ i)
    (hr : Poly Γ fun i => (U i).residues) (hη : Poly Γ fun i => etaU (k i)) (hs : Poly Γ s)
    (rest : Poly Γ fun i => (s i).2.1) :
    Feas Γ (pace := pace) ans fun i => (U i).verifyRound (U i).residues (s i) := by
  refine .step_option (hs.fst.nextProper.congr fun _ => (head?_after _).symm) (by poly) ?_
  enter A hA next
  refine .bind (.modifText hk hι hU hr hA) ?_
  enter V hV lattice
  refine .step_option rest.firstPart (by poly) ?_
  enter p hp part
  have short := hV.fst.resize ((modif hk hι hU hA).leafCount.of_le fun i => by
    rw [((LatData.plain_modifText ..).out ..).1 (lattice i)])
  exact .bind (.verifier hk hι two hp.fst short hη fun _ => ⟨etaU_pos, etaU_le_one⟩) (by poly)

/-- Proof of Theorem A, Step 1: for every `S` a nonempty part of `π` is read; so the number of lattices `U_S` that
Verify computes is at most the length of `π`. -/
private theorem _root_.QL.Feas.rounds {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace} {π : Γ.ι → List Bool}
    (two : ∀ i, 2 ≤ δ i) (hr : Poly Γ fun i => (U i).residues) (hη : Poly Γ fun i => etaU (k i)) (hπ : Poly Γ π) :
    Feas Γ (pace := pace) ans fun i => Alg.loop ((U i).verifyRound (U i).residues) (0, π i, []) := by
  obtain ⟨F, hF, frame_le⟩ := Small.frame hk hι hU
  let inv i (s : Mat (δ i) × List Bool × List (LatData.Framed (k i) (δ i))) := s.2.1.length ≤ (π i).length ∧
    QL.leafCount s.2.2 + s.2.1.length * (F i + 1) ≤ 1 + (π i).length * (F i + 1)
  have length := PBd.length hπ
  refine .loop_measure inv (fun _ s => s.2.1.length) ((matrix_zero hι hι (const _)).mk (hπ.mk nil)) ?_
    (((Small.mat hι.un).prod ((Small.bool.list length).prod
      (.of_le ((PBd.const 1).add (length.mul (hF.add (.const 1)))) fun _ _ h => h))).mono fun _ _ h =>
        ⟨trivial, ⟨h.1, fun _ _ => trivial⟩, (Nat.le_add_right ..).trans h.2⟩) length (fun _ => ⟨le_rfl, le_rfl⟩)
    fun i s s' ⟨rest, total⟩ out => ?_
  · exact .verifyRound hk.weaken hι.weaken hU.weaken (fun _ => two _) hr.weaken hη.weaken var
      (var.snd.fst.resize_small (Small.bool.list length.weaken) fun p => ⟨p.2.2.1, fun _ _ => trivial⟩)
  · obtain ⟨c, read, string, -⟩ := (LatData.verifyRound_abides s).sure _ out
    have parts := congrArg List.length string
    have size : (QL.enc c).prefixCode.length + 1 = 2 * QL.leafCount c := BinaryTree.length_prefixCode _
    rw [List.length_append] at parts
    have grown :
        QL.leafCount s'.2.2 + 1 = QL.leafCount s.2.2 + (QL.leafCount ((U i).frame s'.1) + QL.leafCount c + 1) :=
      read ▸ leafCount_append ..
    have paid : QL.leafCount ((U i).frame s'.1) + QL.leafCount c ≤ (QL.enc c).prefixCode.length * (F i + 1) :=
      mul_add_one _ (F i) ▸ add_le_add ((frame_le i _ ⟨_, rfl⟩).trans (Nat.le_mul_of_pos_left _ (by omega))) (by omega)
    rw [← parts, add_mul] at total
    exact ⟨⟨by omega, by omega⟩, by omega⟩

variable (htr : Poly (Γ.all fun i => Submodule (EN (k i)) (Fin (δ i) → EN (k i))) fun p => tr p.1 p.2.1)
include htr

@[poly] theorem _root_.QL.Feas.chainText {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
    {l : ∀ i, List (LatData.Framed (k i) (δ i))} (hl : Poly Γ l) :
    Feas Γ (pace := pace) ans fun i => (U i).chainText (tr i) (l i) := by
  have one := en_one hk
  have units : Poly Γ fun i => (List.ofFn (Pi.single · 1) : List (Fin (δ i) → EN (k i))) :=
    (lam hι (pi_single hι.weaken var one.weaken one.ring_zero.weaken)).ofFn_fun
  have images : Poly Γ fun i => (l i).flatMap fun p => p.2.bases.map (List.map p.1.mulVec) :=
    hl.list_flatMap (list_map (claim_bases (snd var)) (list_map var
      (mulVec one.weaken⁺ var.weaken.weaken.fst var)))
  refine (Feas.step _ (nil.cons (units.cons images))).bind ?_
  enter c hc listed
  refine (Feas.test_vertices hk hι hU hc).bind ?_
  enter V hV found
  have basis : Poly (Γ.ext _ fun i p => p ∈ V i) fun p => p.2.1.1 := var.fst.resize
    (hc.leafCount.weaken.of_le fun p => leafCount_le_of_mem (Test.vertices_mem _ _ _ (found p.1) _ p.2.2))
  have spans : Poly Γ fun i => (V i).map fun p => listSpan (EN (k i)) p.1 :=
    hV.list_map_small ((PBd.length hc).of_le fun i => Test.vertices_length _ _ _ (found i)) (.mem hV) <|
      (span_range (en_one hk.weaken) hι.weaken basis.list_get).congr fun _ => by rw [Set.range_list_get]
  exact .step _ ((spans.list_dedup.list_insertionSort ((un_finrank one.weaken var.fst).un_le
    (un_finrank one.weaken var.snd))).list_map (htr.feed Ctx.Le.refl.ext var fun _ => trivial))

/-- Proof of Theorem A, Step 1: Verify terminates in polynomial time. -/
theorem _root_.QL.Feas.verify [∀ i, Enc.Injective (β i)] {ans : ∀ i, AllowedAnswers (S i)} {pace : Pace}
    {Y : ∀ i, List (β i)} {π : Γ.ι → List Bool} (pos : ∀ i, 1 ≤ δ i) (hY : Poly Γ Y) (hπ : Poly Γ π) :
    Feas Γ (pace := pace) ans fun i => (U i).verify (tr i) (Y i) (π i) := by
  classical
  have one := en_one hk
  have ends := (htr.cut (sub_bot one hι) fun _ => trivial).cons ((htr.cut (sub_top one hι) fun _ => trivial).cons nil)
  have precision : Poly Γ fun i => etaU (k i) :=
    (const 1).rat_div ((const 3).rat_mul ((const 2).rat_pow one.en_level))
  keep hU
  refine .ite (hι.un.toPoly.eq (const 1)) (.step _ ((hY.eq ends).and' hπ.list_eq_nil).decide.weakenSub)
    ((Feas.residueText hk.weakenSub hι.weakenSub hU.weakenSub).plain_bind (fun _ => LatData.plain_residueText ..)
      fun hr => .share precision.weaken⁺ fun hη => .bind
        (.rounds hk.weaken⁺ hι.weaken⁺ hU.weaken⁺ (fun p => ?_) hr.weaken hη hπ.weaken⁺) (by poly))
  have := pos p.1.1.1
  have := p.1.1.2
  omega

variable [∀ i, Enc.Injective (β i)] {ans : ∀ i, AllowedAnswers (S i ⊞ approxSig (k i) (δ i))}

omit [∀ i, Enc.Injective (β i)] htr [∀ i, Enc (β i)] in
private theorem _root_.QL.Feas.findRound {s} {m : Γ.ι → ℕ} (hr : Poly Γ fun i => (U i).residues) (hs : Poly Γ s)
    (hm : PBd Γ m) (short : ∀ i, ∀ A ∈ after (s i).1, ∀ o : Approx.Output ((U i).modif A),
      ans i (.inr ((U i).modif A)) o → QL.leafCount o ≤ m i) :
    Feas Γ ans fun i => (U i).findRound (U i).residues (s i) := by
  refine .step_option (hs.fst.nextProper.congr fun _ => (head?_after _).symm) (by poly) ?_
  enter A hA next
  refine (Feas.modifText hk hι hU hr hA).plain_bind (fun _ => LatData.plain_modifText ..) fun lattice => ?_
  exact .bind (.ask ((PolyT.const _).cons (lattice.fst.resize (modif hk hι hU hA).leafCount.weaken))
      (.of_le hm.weaken fun p => short _ _ (List.mem_of_mem_head? (next p.1))))
    (.bind (.step _ (claim hk.weaken⁺ hι.weaken⁺ lattice.fst.weaken var)) (.pure (hA.weaken.weaken.weaken.mk
        (hs.snd.weaken.weaken.weaken.list_append ((lattice.snd.weaken.weaken.mk var).cons nil))).inl))

variable (pos : ∀ i, 1 ≤ δ i) (h : PBd Γ fun i => 2 ^ (δ i * δ i)) (small : Small Γ (fun _ => BinaryTree) fun i v =>
  ∃ A ∈ Echelon.proper (δ i), ∃ o : Approx.Output ((U i).modif A), ans i (.inr ((U i).modif A)) o ∧ v = QL.enc o)
  (claims : Small Γ (fun i => Claim (EN (k i)) (δ i)) fun i c =>
    ∃ A ∈ Echelon.proper (δ i), ∃ o : Approx.Output ((U i).modif A), ans i (.inr ((U i).modif A)) o ∧ c = o.claim)
include small claims h

omit [∀ i, Enc.Injective (β i)] htr [∀ i, Enc (β i)] in
/-- The executions of Approx, one for each subspace `S`. -/
private theorem _root_.QL.Feas.findRounds (hr : Poly Γ fun i => (U i).residues) :
    Feas Γ ans fun i => Alg.loop ((U i).findRound (U i).residues) (0, []) := by
  let Part i (c : Claim (EN (k i)) (δ i)) :=
    ∃ A ∈ Echelon.proper (δ i), ∃ o : Approx.Output ((U i).modif A), ans i (.inr ((U i).modif A)) o ∧ c = o.claim
  let inv i (s : Mat (δ i) × List (LatData.Framed (k i) (δ i))) := after s.1 ⊆ Echelon.proper (δ i) ∧
    s.2.length + (after s.1).length ≤ 2 ^ (δ i * δ i) ∧ ∀ p ∈ s.2, (∃ A, p.1 = (U i).frame A) ∧ Part i p.2
  obtain ⟨m, hm, short⟩ := small
  have start i : inv i (0, []) := ⟨List.Subset.refl _, (zero_add _).trans_le length_proper_le, nofun⟩
  have lists := ((Small.frame hk hι hU).prod claims).list h
  have states : Small Γ _ inv := ((Small.mat hι.un).prod lists).mono
    fun _ _ ⟨_, count, parts⟩ => ⟨trivial, by omega, parts⟩
  have round i s s' (hs : inv i s) (out : ((U i).findRound (U i).residues s).Out (ans i) (.inl s')) :
      inv i s' ∧ (after s'.1).length < (after s.1).length := by
    obtain ⟨rest, count, parts⟩ := hs
    obtain ⟨next, o, answer, found⟩ := (LatData.findRound_abides s).sure _ out
    rw [next] at rest count ⊢
    refine ⟨⟨List.subset_of_cons_subset rest, by simp [found] at count ⊢; omega, ?_⟩, Nat.lt_succ_self _⟩
    rw [found, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨parts, ⟨_, rfl⟩, _, rest (.head _), o, answer, rfl⟩
  refine (Feas.loop_measure inv (fun _ s => (after s.1).length) ((matrix_zero hι hι (const _)).mk nil) ?_ states
    (h.of_le fun _ => length_proper_le) start round).resize_sure lists fun i => .loop (inv i) (start i) ?_
  · exact .findRound hk.weaken hι.weaken hU.weaken hr.weaken var hm.weaken fun p A hA o answer =>
      short _ _ ⟨A, p.2.2.1 hA, o, answer, rfl⟩
  · rintro s hs (s' | l) out
    · exact (round i s s' hs out).1
    · obtain ⟨-, rfl⟩ := (LatData.findRound_abides s).sure _ out
      exact ⟨(Nat.le_add_right ..).trans hs.2.1, hs.2.2⟩

omit small claims h in
include pos in
/-- The last line of Find: the execution of Verify takes time polynomial in the length of `π` (proof of Theorem A,
Step 3, last sentence). -/
private theorem _root_.QL.Feas.checked {Y : ∀ i, List (β i)} {π : Γ.ι → List Bool} (hY : Poly Γ Y) (hπ : Poly Γ π) :
    Feas Γ ans fun i => ((U i).verify (tr i) (Y i) (π i)).bind
      fun b => .pure (if b then Option.some (Y i, π i) else Option.none) :=
  (Feas.verify hk hι hU htr pos hY hπ).bind (.pure (ite' var.eq_true (hY.mk hπ).some.weaken none))

include pos h

private theorem _root_.QL.Feas.findTry (hr : Poly Γ fun i => (U i).residues) :
    Feas Γ ans fun i => (U i).findTry (U i).residues (tr i) := by
  refine .bind (.findRounds hk hι hU h small claims hr) ?_
  clear small claims h hr
  enter l hl parts
  refine .bind (.step _ (hl.list_map var.snd).claim_written) ?_
  clear parts
  enter π hπ string
  refine .bind (.chainText hk hι hU htr hl) ?_
  clear string hl
  enter Y hY chain
  exact .checked hk hι hU htr pos hY hπ

/-- Find takes polynomial time outside the executions of Approx, if their outputs, and the claims that are read
off them, are small. -/
theorem _root_.QL.Feas.findCalls : Feas Γ ans fun i => (U i).findCalls (tr i) := by
  have one := en_one hk
  have ends : Poly Γ fun i => [tr i ⊥, tr i ⊤] :=
    (htr.cut (sub_bot one hι) fun _ => trivial).cons ((htr.cut (sub_top one hι) fun _ => trivial).cons nil)
  keep hU
  suffices passes : Feas Γ ans fun i => (U i).residueText.bind fun r => Alg.retry ((U i).findTry r (tr i)) from
    .ite (hι.un.toPoly.eq (const 1)) (.step _ (ends.weakenSub.mk nil)) passes.weakenSub
  refine (Feas.residueText hk hι hU).bind ?_
  enter r hr value
  have value i : r i = (U i).residues := ((LatData.plain_residueText _).out ..).1 (value i)
  exact (Feas.findTry hk hι hU htr pos h small claims (hr.congr value)).retry.congr fun i => by rw [value]

end Poly

variable {m : Γ.ι → ℕ} {η : Γ.ι → ℝ} (hδ : ∀ i, 1 ≤ δ i) (hk : PolyU Γ fun i => 2 ^ k i)
  (hι : PolyEnum Γ fun i => Fin (δ i)) (hU : Poly Γ U)
include hδ hk hι hU

/-- One part of `π` has `((1 + m) ^ δ² β) ^ C` bits, by Proposition 24.1 (b). -/
private theorem Small.claim (hm : PBd Γ fun i => (1 + m i) ^ δ i ^ 2) :
    Small Γ (fun i => Claim (EN (k i)) (δ i)) fun i c => c.OfTerms (U i) (η i) (m i) := by
  let P i (x : List (Submodule (EN (k i)) (Fin (δ i) → EN (k i))) × ℕ) :=
    (x.1.length ≤ δ i + 1 ∧ ∀ S ∈ x.1, (U i).lat.IsTerm ((U i).lat.saturatedCut S)) ∧ x.2 ≤ m i
  have hW : Small Γ _ P := ((Small.term_span hk hι hU).list (hι.un.bd.add (.const 1))).prod
    ((Small.nat_le_two_pow hm).mono (P' := fun i n => n ≤ m i) fun i _ h => ((h.trans (Nat.le_add_left ..)).trans
      (Nat.le_self_pow (by have := hδ i; positivity) _)).trans Nat.lt_two_pow_self.le)
  have hφ := Small.certificate (Γ := Γ.ext _ P) (m := fun p => p.2.1.2) (𝒲 := fun p => (U p.1).lat.satSet p.2.1.1)
    (η := fun p => η p.1) hk.weaken hι.weaken hU.weaken Poly.var.snd
    (hm.weaken.of_le fun p => Nat.pow_le_pow_left (Nat.add_le_add_left p.2.2.2 1) _)
  refine (hW.bind (β := fun i => Claim (EN (k i)) (δ i))
    (hφ.image (f := fun p φ => ⟨p.2.1.1.map (U p.1).basisOf, p.2.1.2, φ⟩) ?_)).mono fun i c h =>
      ⟨(c.𝒲, c.m), ⟨⟨length_terms_le h.nodup h.term, h.term⟩, h.le⟩, c.φ, h.cert, by rw [← h.written]⟩
  have bases : Poly (Γ.ext _ P) fun p => p.2.1.1.map (U p.1).basisOf := by poly
  poly

/-- The parts of `π` for the lattices `U_S`. -/
theorem Small.claims (hm : PBd Γ fun i => (1 + m i) ^ δ i ^ 2) :
    Small Γ (fun i => Claim (EN (k i)) (δ i)) fun i c => ∃ A, c.OfTerms ((U i).modif A) (η i) (m i) :=
  have hV : Poly (Γ.all fun i => Mat (δ i)) fun p => (U p.1).modif p.2.1 := .modif hk.weaken hι.weaken hU.weaken .var
  ((Small.mat hι.un).bind (Small.claim (Γ := Γ.all _) (η := fun p => η p.1) (m := fun p => m p.1) (fun _ => hδ _)
    hk.weaken hι.weaken hV hm.weaken)).mono fun _ _ ⟨A, terms⟩ => ⟨A, trivial, terms⟩

/-- The string `π` has fewer than `4 δ 2^(δ²/4) ≤ 2^δ²` parts, each of `((1 + m) ^ δ² β) ^ C` bits (proof of Theorem A,
Step 2). -/
theorem Small.parts (hm : PBd Γ fun i => (2 + m i) ^ δ i ^ 2) :
    Small Γ (fun _ => List Bool) fun i π => ∃ l,
      List.Forall₂ (fun A c => c.OfTerms ((U i).modif A) (η i) (m i)) (proper (δ i)) l ∧ π = Claim.written l := by
  have count : PBd Γ fun i => 2 ^ (δ i * δ i) :=
    hm.of_le fun i => sq (δ i) ▸ Nat.pow_le_pow_left (Nat.le_add_right ..) _
  have part := Small.claims (η := η) (m := m) hδ hk hι hU (hm.of_le fun _ => Nat.pow_le_pow_left (by omega) _)
  refine ((part.list count).image Poly.var.claim_written).mono fun i _ ⟨l, h, e⟩ =>
    ⟨l, ⟨h.length_eq ▸ length_proper_le, fun c hc => ?_⟩, e⟩
  obtain ⟨j, rfl⟩ := List.get_of_mem hc
  exact ⟨_, h.get (j.2.trans_eq h.length_eq.symm) j.2⟩

end QL
