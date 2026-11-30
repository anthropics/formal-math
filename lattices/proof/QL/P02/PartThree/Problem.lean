/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Party.Untold
import QL.Text.Alg.Runs.History
import QL.P02.QKit
public import QLStatement.P02.EndsThree
public import QL.P02.PartThree.Sub
import QL.P02.PartThree.Input
import QL.Num.Logs.Basic

/-! # Paper 2, Problem 23.2: the instances, and the remark on circuits

The hypothesis `kit.Fits 𝒢` says that the kit describes the set of gates `𝒢`. -/

public section

namespace QL.P02

open Alg Real Euclid End Matrix
open Common hiding AreIndependentLatticeVectors

/-- P02 Problem 23.2, the instances: `κ c` is the distribution of the output of the randomized algorithm on the coset
`c`, and `R = 2^l`. -/
structure ShortInst {d : ℕ} (B : List (QVec d)) (s : ℚ) (l : ℕ) (κ : Coset B.length l → PMF (Coefficients B.length)) :
    Prop where
  indep : Indep B
  s_pos : 0 < s
  fine : ∀ j, 6 * √B.length * ‖dualFamily (fam B) j‖ / s ≤ 2 ^ l
  succ : 0.997 ≤ decodingProbability (fam B) l s κ

/-- Problem 23.2, the solutions. -/
@[expose] def ShortSol {d : ℕ} (g : ℝ) (B : List (QVec d)) (s : ℚ) (U : List (QVec d)) : Prop :=
  IsFull (latL B) (fam U) ∧ ∀ u ∈ U, ‖toSpace u‖ ≤ g / s

section
variable {d l : ℕ} {B : List (QVec d)} {s : ℚ}

/-- The grid of an instance satisfies (Discretization) for the width `√2 / s`. -/
theorem ShortInst.fine_width {κ} (h : ShortInst B s l κ) : Fine (fam B) l B.length (√2 / s) := fun j => by
  have s_pos := h.s_pos
  grw [← h.fine j, show √2 ≤ 1.5 by interval]
  exact le_of_eq (by ring)

/-- No instance has `R = 1`: by Theorem 19.6 (a) the dual lattice has a small mass, and `b₁^*` would be short. -/
theorem ShortInst.l_pos {κ} (h : ShortInst B s l κ) (hn : 1 ≤ B.length) : 1 ≤ l := by
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  have s_pos : (0 : ℝ) < s := mod_cast h.s_pos
  have dual_basis := h.indep.isBasis.dual
  let b := dualFamily (fam B) ⟨0, hn⟩
  have short : ‖b‖ / s ≤ 1 / 6 := by logs [h.fine ⟨0, hn⟩, norm_pos_iff.2 (dual_basis.indep.ne_zero ⟨0, hn⟩)]
  have heavy : 1 / 2 ≤ gaussianWeight s b := by
    have exponent : π * (‖b‖ / s) ^ 2 ≤ 4 * (1 / 6) ^ 2 := by gcongr; exact pi_le_four
    rw [gaussianWeight, ← div_pow]
    linarith [add_one_le_exp (-π * (‖b‖ / s) ^ 2)]
  have mass : gaussianWeight s b ≤ gaussianMass s ((Euclid.dual (latL B) : Set (EuclideanSpace ℝ (Fin d))) \ {0}) :=
    gaussianWeight_le_gaussianMass dual_basis.isLat s_pos Set.sdiff_subset
      ⟨dual_basis.mem _, dual_basis.indep.ne_zero _⟩
  have certified := rhoSet_dual_le_inv_succProb h.indep.isBasis s_pos (h.succ.trans_lt' (by norm_num))
  have inv_le : 1 / decodingProbability (fam B) 0 s κ ≤ 1 / 0.997 := one_div_le_one_div_of_le (by norm_num) h.succ
  linarith [gaussianMass_diff_zero dual_basis.isLat s_pos]

theorem prob_shortFrom {Z : Type} [Fintype Z] [DecidableEq Z] {D : Decoder B.length l Z} (h : ShortInst B s l D.law)
    (hn : 16 ≤ B.length) {ν} (near : D.NearQ (fam B) B.length s (√2 / s) ν) :
    (shortFrom B s).prob (.one fun _ => ν) (¬ShortSol √(2 * B.length) B s ·) ≤ .ofReal (2⁻¹ ^ (B.length + 1)) := by
  let L : Laws (onceSig B.length) := .one fun _ => ν
  have success : 1 - D.success (fam B) s ≤ 0.003 := by rw [Decoder.success]; linarith [h.succ]
  have runs : 54 * (B.length + log (1 / 2⁻¹ ^ (B.length + 1))) ≤ (108 * B.length : ℕ) := by logs
  refine le_trans (prob_mono fun V _ => mt fun ⟨length, indep, short⟩ => ?_)
    (pr_keepShort_qsample (upper_laws L) h.indep (by omega) le_rfl hn (h.l_pos (by omega)) D (mod_cast h.s_pos) success
      h.fine_width (Law.ask (S := onceSig B.length) (L := L) rfl) near (by simp) le_rfl (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) runs)
  exact ⟨⟨indep, fun _ => (short _ (List.getElem_mem _)).1, length.trans h.indep.rk_latL.symm⟩,
    fun u hu => (short u hu).2⟩

end

/-! ## The instances in the form of the trusted statement -/

variable {n r l c : ℕ}

theorem cols_rowsOf (B : List (QVec n)) : cols (rowsOf B)ᵀ = B := List.ofFn_getElem

/-- The weighted means of the trusted statement are expectations. -/
private theorem mean_eq {B : List (QVec n)} (h : Indep B) {s : ℝ} (hs : 0 < s) (f : Coefficients B.length → ℝ) :
    (∑' e : Coefficients B.length, QL.gaussianWeight s (End.dualPt (rowsOf B)ᵀ fun j => e j / 2 ^ l) * f e) /
      ∑' e : Coefficients B.length, QL.gaussianWeight s (End.dualPt (rowsOf B)ᵀ fun j => e j / 2 ^ l) =
        (gridGaussian (fam B) l s).expectation f := by
  have point (x : Coefficients B.length) : End.dualPt (rowsOf B)ᵀ (fun j => x j / 2 ^ l) = gridPoint (fam B) l x :=
    vecR_gptQ h l x
  have summable : GaussSummable fun x => ‖gridPoint (fam B) l x‖ ^ 2 / s ^ 2 := by
    have grid := h.isBasis.grid l
    simpa only [Function.comp_def, LinearEquiv.coe_toEquiv, grid.coe_point, gpt_eq, latPoint_smul, GaussSummable,
      QL.gaussianWeight, mul_div_assoc] using grid.point.toEquiv.summable_iff.2
        (summable_gaussianWeight_subset grid.isLat hs subset_rfl)
  simp only [gridGaussian, ex_gaussianLaw summable, point, QL.gaussianWeight, gaussianSum]

private theorem Indep.dualPt_single {B : List (QVec n)} (h : Indep B) (j) :
    End.dualPt (rowsOf B)ᵀ (Pi.single j 1) = dualFamily (fam B) j :=
  (h.vecR_dualOf_mulVec _).trans (by simp [Pi.single_apply, apply_ite])

/-- A decoder on a fine grid with success probability at least `0.997` is an instance of the problem. -/
theorem decodes {B : List (QVec n)} (h : Indep B) {s : ℚ} (hs : 0 < s)
    (fine : ∀ j, 6 * √B.length * ‖dualFamily (fam B) j‖ / s ≤ 2 ^ l)
    {κ : Coset B.length l → PMF (Coefficients B.length)} (succ : 0.997 ≤ decodingProbability (fam B) l s κ) :
    End.Decodes (rowsOf B)ᵀ s l fun x => (κ x).map some where
  basis := indep_cols.1 ((cols_rowsOf B).symm ▸ h)
  pos := hs
  fine j := h.dualPt_single j ▸ fine j
  succ := by
    have returns (c) (e : Coefficients B.length) : ((κ c).map some (some e)).toReal = (κ c).real e :=
      (κ c).real_map_of_injective (Option.some_injective _) e
    simp only [returns]
    exact succ.trans_eq (mean_eq h (mod_cast hs) _).symm

/-- Conversely, an instance gives a decoder. -/
theorem shortInst_of_decodes {B : List (QVec n)} {s : ℚ} {𝒪} (h : End.Decodes (rowsOf B)ᵀ s l 𝒪) :
    ShortInst B s l fun c => (𝒪 c).map (·.getD 0) := by
  have indep : Indep B := cols_rowsOf B ▸ indep_cols.2 h.basis
  have returns (c) (e : Coefficients B.length) : (𝒪 c).real (some e) ≤ ((𝒪 c).map (·.getD 0)).real e := by
    rw [← PMF.pr_singleton, ← PMF.pr_singleton, PMF.pr_map]
    exact PMF.pr_mono _ (by rintro _ rfl; rfl)
  exact ⟨indep, h.pos, fun j => indep.dualPt_single j ▸ h.fine j,
    (h.succ.trans_eq (mean_eq indep (mod_cast h.pos) fun e => (𝒪 fun j => e j).real (some e))).trans
      (PMF.ex_le_ex fun e _ => returns _ e)⟩

/-- Linearly independent vectors of a lattice, as many as its rank, are given by the list of that length. -/
theorem _root_.QL.IsFull.getD {B : RatMatrix n r} (hB : Common.HasIndependentColumns B) {U : List (QVec n)}
    (full : IsFull (latL (cols B)) (fam U)) :
    Common.AreIndependentLatticeVectors B (fun i => U.getD i 0) ∧ ∀ i : Fin r, U.getD i 0 ∈ U := by
  obtain rfl : U.length = r := full.card.trans ((indep_cols.2 hB).rk_latL.trans List.length_ofFn)
  have entries : (fun i : Fin U.length => U.getD i 0) = fun i => U[i] := funext fun i => by simp
  have indep : Indep (.ofFn fun i : Fin U.length => U[i]) := by simpa using (full.indep : Indep U)
  rw [entries]
  exact ⟨⟨fun i => lat_eq_latL B ▸ full.mem i, indep_ofFn.1 indep⟩, fun i => by simp⟩

/-! ## The remark after Problem 23.2 on the machine -/

/-- The procedure of Corollary 19.7 for the decoder that Lemma 19.4 makes of a circuit which reads written cosets. -/
private theorem realized_shortFrom_of [HMode] [Phase] [Among] [Turns] [Turns.Built] {Γ : Ctx}
    {d l a o : Γ.ι → ℕ}
    {B : ∀ i, List (QVec (d i))} {s : Γ.ι → ℚ} (hΓ : (QCtx.of Γ).Ok) (hd : PolyU Γ d) (hB : Poly Γ B)
    (hl : PolyU Γ l) (ha : PolyU Γ a) (ho : PolyU Γ o) (hn : ∀ i, 16 ≤ (B i).length)
    (inst : ∀ i, ∃ κ, ShortInst (B i) (s i) (l i) κ) (frame : Poly Γ fun i => dualFrame (B i))
    (numbers : Poly Γ fun i => (s i ^ 2, 2 / s i ^ 2, 2 * (B i).length / s i ^ 2)) :
    Realized Γ a o (fun i => (Printed.calling (shortFrom (B i) (s i)) fun _ =>
      qsampleP (B i) (B i).length (l i) (s i ^ 2) (2 / s i ^ 2)).afterChain [23, 2, 0] 1
        (decoderOf 1 fun c : Coset (B i).length (l i) => (runCircuit (a i) reading c).bind fun y => .pure (y.getD 0)))
      fun i β μ =>
        (ShortInst (B i) (s i) (l i) fun c => (β.orc _ (fun _ => Coefficients (B i).length) c).map (·.getD 0)) →
        μ.prob {U | ¬ShortSol √(2 * (B i).length) (B i) (s i) U} ≤ 2⁻¹ ^ ((B i).length + 1) := by
  have hr : PolyU Γ fun i => (B i).length := hB.un_length
  let Δ := Γ.all fun i => Coset (B i).length (l i)
  let u (x : Δ.ι) : Alg runsSig (Coefficients (B x.1).length) :=
    (runOn (a x.1) readOut x.2.1).bind fun y => .pure (y.getD 0)
  have fast : Brisk Δ (fun x => runsAns (o x.1)) u :=
    (brisk_runOn ha.weaken ho.weaken .var (poly_readOut (PolyDec.pi (.fin hr.weaken⁺) .int) .var)).bind (by poly)
  have runs (x : Δ.ι) : (u x).total (runsAns (o x.1)) 1 ≤ (1 : ℕ) :=
    (total_bind_le (y := 0) (total_runOn _ _) fun _ _ => (total_pure _).le).trans_eq (by simp)
  obtain ⟨w, U, hw, hU, cost, unit⟩ := exists_chain_unit hΓ hr hl ha ho (.const (UnaryNumber.mk 1)) fast runs
  choose wf chain simulates law using unit
  choose κ hκ using inst
  have s_pos (i) : (0 : ℝ) < s i := mod_cast (hκ i).s_pos
  have root_r (i) : √((2 / s i ^ 2 : ℚ) : ℝ) = √2 / s i := by push_cast; rw [sqrt_div zero_le_two, sqrt_sq (s_pos i).le]
  have root_s (i) : √((s i ^ 2 : ℚ) : ℝ) = s i := by push_cast; exact sqrt_sq (s_pos i).le
  have le (i) : 1 / s i ^ 2 ≤ 2 / s i ^ 2 := by gcongr; norm_num
  have fine (i) : Fine (fam (B i)) (l i) (B i).length √(2 / s i ^ 2 : ℚ) := root_r i ▸ (hκ i).fine_width
  have sample := (does_qsample_of (sq := fun i => s i ^ 2) (rq := fun i => 2 / s i ^ 2) hΓ hB numbers.fst
    numbers.snd.fst hr hl hw (fun i => (hκ i).indep) (fun _ => le_rfl) (fun i => (hn i).trans' (by norm_num))
    (fun i => pow_pos (hκ i).s_pos 2) le (fun i => (fine i).grid (le i)) frame).imp (R' := ⊤)
    (G' := fun i β => (boxDecoder β).NearQ (fam (B i)) (B i).length (s i) (√2 / s i))
    (fun i _ _ near => by simpa only [root_r, root_s] using Decoder.nearQ_of_le (near (fine i))) fun _ _ _ => trivial
  obtain ⟨_, served⟩ := HDoes.AnswerUncounted.calling (S := fun i => onceSig (B i).length) (ok := ⊤) (ans := fun _ => ⊤)
    (u := fun i => shortFrom (B i) (s i))
    (Q := fun i _ _ => qsampleP (B i) (B i).length (l i) (s i ^ 2) (2 / s i ^ 2))
    (L := fun i β _ => (boxDecoder β).NearQ (fam (B i)) (B i).length (s i) (√2 / s i))
    ⟨_, (sample.ofKind fun _ => And.left).le Ctx.Le.refl.ext⟩ (fun _ _ _ => trivial)
      (fun _ short => brisk_keepShort ((short.ask (q := fun _ => ()) (.const _)).bind
      (.pure (poly_xptQ hd.weaken hB.weaken .var))) numbers.snd.snd (by poly) (by poly)) fun _ _ => (0 : Coefficients _)
  refine (Realized.afterChain (fun i => ?_) hU cost wf chain [23, 2, 0] ⟨_, served⟩).imp fun _ does => does.imp ?_
  · simpa only [runCircuit_reading] using (simulates i).builds
  rintro i β μ ⟨β', _, written, O, near, dist⟩ inst
  have decoder : (boxDecoder β').law = fun c => (β.orc _ (fun _ => Coefficients (B i).length) c).map (·.getD 0) := by
    funext c
    rw [law_boxDecoder, written.law, ← law_boxDecoder]
    refine law i (wf i) β c _ (((dist_runOn β _ c).map _).congr ?_)
    simp only [HBox.orc, readOut_eq]
  have wrong := prob_shortFrom (decoder ▸ inst) (hn i) (near () trivial)
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((dist.prob _).ge.trans wrong)

/-- The data of the basis and the numbers are computed before the first run. -/
private theorem realized_shortFrom [HMode] [Phase] [Among] [Turns] [Turns.Built] {Γ : Ctx}
    {d l a o : Γ.ι → ℕ}
    {B : ∀ i, List (QVec (d i))} {s : Γ.ι → ℚ} (hΓ : (QCtx.of Γ).Ok) (hd : PolyU Γ d) (hB : Poly Γ B) (hs : Poly Γ s)
    (hl : PolyU Γ l) (ha : PolyU Γ a) (ho : PolyU Γ o) (hn : ∀ i, 16 ≤ (B i).length)
    (inst : ∀ i, ∃ κ, ShortInst (B i) (s i) (l i) κ) :
    Realized Γ a o (fun i => (Printed.calling (shortFrom (B i) (s i)) fun _ =>
      qsampleP (B i) (B i).length (l i) (s i ^ 2) (2 / s i ^ 2)).afterChain [23, 2, 0] 1
        (decoderOf 1 fun c : Coset (B i).length (l i) => (runCircuit (a i) reading c).bind fun y => .pure (y.getD 0)))
      fun i β μ =>
        (ShortInst (B i) (s i) (l i) fun c => (β.orc _ (fun _ => Coefficients (B i).length) c).map (·.getD 0)) →
        μ.prob {U | ¬ShortSol √(2 * (B i).length) (B i) (s i) U} ≤ 2⁻¹ ^ ((B i).length + 1) :=
  have frame := poly_dualFrame (poly_gramL hB).matrix_inv fun i => (inst i).elim fun _ h => h.indep
  have numbers : Poly Γ fun i => (s i ^ 2, 2 / s i ^ 2, 2 * (B i).length / s i ^ 2) := by poly
  .share (frame.mk numbers) fun kept => realized_shortFrom_of (hΓ.extPar ..) hd.weaken hB.weaken hl.weaken ha.weaken
    ho.weaken (hn ·.1) (inst ·.1) kept.fst kept.snd

private theorem exists_rows {d r : ℕ} (B : RatMatrix d r) :
    ∃ (U : List (QVec d)) (e : r = U.length), (e ▸ B : RatMatrix d U.length) = (rowsOf U)ᵀ := by
  have cast_eq (k) (e : r = k) (M : RatMatrix d k) (h : ∀ i j, M i (j.cast e) = B i j) :
      (e ▸ B : RatMatrix d k) = M := by
    subst e; exact funext₂ fun i j => (h i j).symm
  exact ⟨cols B, List.length_ofFn.symm, cast_eq _ _ _ fun i j => congrFun (List.getElem_ofFn _) i⟩

variable (G : Type) [Gates G]

/-- An instance of Problem 23.2, with the circuit. -/
private structure InstFrom : Type where
  d : ℕ
  B : List (QVec d)
  s : ℚ
  l : ℕ
  C : Common.QuantumCircuit G
  wf : C.WellFormed
  rank : 16 ≤ B.length
  inst : ∃ κ, ShortInst B s l κ

variable {G}

/-- The input determines the dimension, the basis, the width and `lg R`. -/
private theorem InstFrom.given {Γ : Ctx} {z : Γ.ι → InstFrom G}
    (hx : Poly Γ fun i => ((z i).d, (z i).B.length, (rowsOf (z i).B)ᵀ, (z i).s, 2 ^ (z i).l)) :
    (PolyU Γ fun i => (z i).d) ∧ (Poly Γ fun i => (z i).B) ∧ (Poly Γ fun i => (z i).s) ∧ PolyU Γ fun i => (z i).l := by
  have matrix : Poly Γ fun i => (rowsOf (z i).B)ᵀ := by poly
  have modulus : Poly Γ fun i => 2 ^ (z i).l := by poly
  have d_pos (i) : 0 < (z i).d := by
    obtain ⟨_, inst⟩ := (z i).inst
    exact lt_of_lt_of_le (by norm_num) ((z i).rank.trans inst.indep.length_le)
  have row := matrix.rows.app (j := fun i => ⟨0, d_pos i⟩) ((Poly.const (0 : ℕ)).of_enc fun _ => rfl)
  have rank : PolyU Γ fun i => (z i).B.length :=
    row.enum_of_fun.enumCard.congr fun _ => congrArg UnaryNumber.mk (Enumeration.card_fin _)
  refine ⟨matrix.rows.enum_of_fun.enumCard.congr fun _ => congrArg UnaryNumber.mk (Enumeration.card_fin _),
    ?_, by poly, ?_⟩
  · exact (poly_cols rank matrix).congr fun i => cols_rowsOf (z i).B
  · exact modulus.un_log2.congr fun _ => congrArg UnaryNumber.mk Nat.log2_two_pow

/-- P02, the remark after Problem 23.2, on the machine, by Lemma 19.4 and Corollary 19.7. -/
theorem exists_shortFromCircuit (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ s : MadeBoxAfter, ShortFromCircuit 𝒢.Gate s.prog := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let G := 𝒢.Gate
  let Γ := boxCtx (fun _ : InstFrom G => 0) (fun z => (z.d, z.B.length, (rowsOf z.B)ᵀ, z.s, 2 ^ z.l)) (·.C)
  obtain ⟨ok, -, hx, ha, ho⟩ : BoxGiven Γ _ _ _ := boxCtx_given
  obtain ⟨hd, hB, hs, hl⟩ := InstFrom.given (Γ := Γ) (z := id) hx
  have zero := poly_zero hd
  have indices := PolyEnum.fin hB.un_length
  have real [HMode] [Phase] [Among] [Turns] [Turns.Built] := (realized_shortFrom ok hd hB hs hl ha ho (·.rank)
    (·.inst)).imp fun _ does => (does.map (f := fun z U => some fun j : Fin z.B.length => U.getD j 0) (by poly)).imp
      (fun _ _ _ => id) fun _ _ _ => trivial
  obtain ⟨Q, closed⟩ := Realized.exists_prog worded (A := fun _ z => fromP (rowsOf z.B)ᵀ z.s z.l)
    (real.imp fun _ does => does.text fun z _ _ _ follows => by
      change fromP _ _ _ _ _
      unfold fromP
      rwa [cols_rowsOf]) (·.wf) (hB.un_length.un_add (.const (UnaryNumber.mk 2)))
  refine ⟨Q, inferInstance, inferInstance, ⟨τ, .machine⟩, inferInstance, fun d r B s l C f hr wf h => ?_⟩
  obtain ⟨U, rfl, rfl⟩ := exists_rows B
  obtain ⟨obeys, runs⟩ := closed ⟨d, U, s, l, C, wf, hr, _, shortInst_of_decodes h⟩
  refine ⟨obeys, runs f _ fun _ _ near => near.likely (half_pow_add_two _) ?_⟩
  rintro _ ⟨μ, rarely, rfl⟩
  rw [f.orc_box] at rarely
  have solves V (sol : ShortSol √(2 * U.length) U s V) :
      ∃ y ∈ some fun j : Fin U.length => V.getD j 0, ShortVectors (rowsOf U)ᵀ s y :=
    have ⟨full, mem⟩ := IsFull.getD h.basis ((cols_rowsOf U).symm ▸ sol.1)
    ⟨_, rfl, full, fun j => sol.2 _ (mem j)⟩
  have room : (2⁻¹ : ℝ) ^ (U.length + 1) ≤ 3 / 4 * 2⁻¹ ^ U.length := by logs
  exact (PMF.pr_map ..).trans_le
    ((PMF.pr_mono _ fun V => mt (solves V)).trans ((rarely (shortInst_of_decodes h)).trans room))

end QL.P02
