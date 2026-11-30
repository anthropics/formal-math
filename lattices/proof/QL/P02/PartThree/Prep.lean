/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Prep
public import QL.P02.QKit
import QL.P02.QFinite.Lift
import QL.Quantum.Staged.Written.Applied
import QL.Close.Short.FP
import QL.Algo.Lattice.Basis.ListsPoly
public import QL.Host.Stacks.Plain
import QL.Quantum.Stages.Rules.Forms

/-! # Paper 2, Lemma B.1: the circuit is written out -/

public section

namespace QL.P02

open Crypto Quantum Matrix Real Ket Prep Gates
open scoped Kronecker

/-! ## Over a set of gates with words for the rotations -/

/-- The state of an approximation, with a phase `z`, if the ideal state is `φ`. -/
private theorem stateNear_of_good {A N Y : Type} [Fintype A] [DecidableEq A] [Zero A] [Fintype N] [DecidableEq N]
    [Zero N] {X : Apx A A N} {ε : ℝ} (good : X.Good ε) {val : A → Y} (inj : val.Injective) {φ : Y → ℂ}
    (held : φ.support ⊆ Set.range val) (ideal : X.ideal *ᵥ ket 0 = φ ∘ val) {z : ℂ} (phase : ‖z‖ = 1) :
    StateNear (Prod.map val id) ((z • X.op) · 0) (besideZero (z • φ)) ε := by
  have outside y (off : y ∉ Set.range val) : ‖(z • φ) y‖ ^ 2 = 0 := by
    simp [Function.notMem_support.1 (mt (@held y) off)]
  refine .of_gap_prod ?_ inj (summable_of_hasFiniteSupport ((Set.finite_range val).subset fun y =>
    not_imp_comm.1 (outside y)))
  have none : tail val (z • φ) = 0 := (tsum_congr fun y : ↥(Set.range val)ᶜ => outside y y.2).trans tsum_zero
  have meant : funMatrix (·, 0) *ᵥ ((z • φ) ∘ val) = z • tensorOfTwo (X.ideal *ᵥ ket 0) (ket (0 : N)) := by
    rw [tensorOfTwo_ket, ← mulVec_smul, ideal]
    rfl
  have near := good.near (ket 0)
  rw [tensorOfTwo_single, mulVec_single_one] at near
  rw [gap, none, add_zero, meant]
  refine (congrArg _ ((congrArg nsq (smul_sub z _ _).symm).trans (nsq_smul ..))).trans_le ?_
  rw [phase, one_pow, one_mul]
  exact near.trans_eq (by simp [knorm])

private theorem PrepInput.fine (x : PrepInput) (j) : √x.n * ‖Euclid.dualFamily (fam x.B) j‖ ≤ √x.sq * 2 ^ x.l := by
  obtain ⟨length, dual⟩ := x.indep.dualL
  have member : toSpace (dualL x.B)[j.cast length.symm] = Euclid.dualFamily (fam x.B) j := congrFun dual _
  exact member ▸ x.wide _ (List.getElem_mem _)

private theorem PrepInput.law_eq (x : PrepInput) :
    gridGaussian (fam x.B) x.l √x.sq = gaussianLaw fun y => normSq (gptQ x.B x.l y) / x.sq := by
  simp only [gridGaussian, ← vecR_gptQ x.indep, norm_vecR_sq, sq_sqrt (Rat.cast_pos.2 x.pos).le]

/-- The input, with the numbers that are fixed before the circuit. -/
private abbrev fixedCtx : Ctx := prepCtx (.given PrepInput.told) (·.n) (·.l) (·.p) (·.B) (·.sq)

/-- The circuit of `exists_prep`, gate by gate. -/
private theorem exists_writesState {G : Type} [Gates G] [Gates.Matrices G] [Lawful G] [Enc G] [Spelling G] {E : HEnv}
    [Spelling.Sound G E] [Spelling.Polys G] [HMode] [Phase] [Hosts G] [Turns] {W} (worded : Turns.Worded E W)
    {e : PrepInput → ℕ} {ε : PrepInput → ℝ} {Z : Set ℂ} (he : PolyU fixedCtx fun x => e x.1)
    (hε : ∀ x, (∑ c, depth x.n (x.sq / gsSq (fineGram x.B x.l) c) : ℕ) *
      ((prepDigits x.B x.n x.l x.sq x.p + 5 : ℕ) * Turns.rotError (e x)) ≤ ε x)
    (hZ : ∀ z : ℂ, ‖z‖ = 1 → (Turns.Exact → z = 1) → z ∈ Z) :
    ∃ᵈ (s : Machine.Source) (C : ℕ), WritesState G s.plain C e ε Z := by
  obtain ⟨_, _, spelt⟩ := worded.spelt
  let Γ := Ctx.given PrepInput.told
  have given : Poly Γ PrepInput.told := .given
  have hn : PolyU Γ (·.n) := .of_unary given.fst
  have hp : PolyU Γ (·.p) := .of_unary given.snd.fst
  have hl : PolyU Γ (·.l) := .of_unary given.snd.snd.fst
  have hB : Poly Γ (·.B) := given.snd.snd.snd.fst
  have hs : Poly Γ (·.sq) := given.snd.snd.snd.snd
  have ok : (QCtx.of fixedCtx).Ok := (QCtx.Ok.of given.un_leafCount .sz).extPar ..
  have fixed : Poly fixedCtx _ := poly_prepData_var
  obtain ⟨w, hw, prep⟩ :=
    exists_prep ok hB.weaken hn.weaken he fixed (·.1.indep) (·.1.rank.2) (·.1.large) (·.1.pos)
  obtain ⟨staged, spec⟩ := prep w hw fun _ => le_rfl
  have angle := Poly.un_add fixed.snd.snd (.const (UnaryNumber.mk 5))
  have blank : Poly fixedCtx fun x =>
      (0 : Coset x.1.B.length (w x) × Dial (prepDigits x.1.B x.1.n x.1.l x.1.sq x.1.p + 5)) :=
    (Poly.pi_zero (.fin hB.un_length.weaken) ((Poly.const 2).nat_pow hw).zmod_zero).mk
      ((Poly.pi_zero (.fin angle) (.const 0)).mk (.pi_zero (.fin worded.spare) (.const 0)))
  obtain ⟨D, hD, applies⟩ := (staged.onZero blank).exists_circuit (G := G) spelt ⟨.inp, ok.inp⟩
  have frame := poly_dualFrame (poly_gramL hB).matrix_inv (·.indep)
  let fix (x : PrepInput) : fixedCtx.ι := ⟨x, _, rfl⟩
  obtain ⟨s, C, computes⟩ := Poly.exists_fp (β := fun _ => Common.QuantumCircuit G)
    (hD.le (le_prepCtx .refl (poly_prepData hB (poly_fineOrtho frame hs hl) hn hp)))
  refine ⟨s, C, fun x => D (fix x), fun x => w (fix x), computes C le_rfl, fun x => ⟨applies (fix x), ?_⟩⟩
  obtain ⟨-, good, small, ideal, close⟩ := spec (fix x)
  obtain ⟨unit, near⟩ := close x.fine
  obtain ⟨z, phase, exact, state⟩ := mat_gaussianState x.B x.n x.l x.sq (w (fix x)) x.p (e x)
  have held : (prepAmp x.B x.n x.l x.sq x.p).support ⊆ Set.range QS.centeredCoset :=
    fun y hy => ⟨_, QS.cent_red (small y hy)⟩
  refine ⟨_, ⟨(Set.finite_range _).subset held, unit.tsum_eq, x.law_eq ▸ near⟩, z, hZ z phase exact, ?_⟩
  rw [Staged.mat_map_seq, state]
  exact stateNear_of_good (good.mono (hε x)) (Function.LeftInverse.injective QS.red_cent) held (funext ideal) phase

/-! ## The gates with controlled rotations and phase shifts -/

namespace TurnGate

private instance : Lawful TurnGate where
  unitary
    | .inl g => Lawful.unitary g.1
    | .inr (shift, inverse, d) => Matrix.mem_unitaryGroup_iff'.2 <| by
      have gate : IsUnitary (bif shift then ctlShift d else ctlRot d) := by
        cases shift
        exacts [isUnitary_ctlRot d, isUnitary_ctlShift d]
      cases inverse
      exacts [gate.submatrix Turn.bits, gate.adj.submatrix Turn.bits]
  keeps
    | .inl g, j, x, y => Lawful.keeps g.1 j x y
    | .inr (shift, inverse, d), j, x, y => fun control ne => by
      have first (x y : BitVec 2) : x[0] ≠ y[0] → (two x).1 ≠ (two y).1 := by decide +revert
      have kept (u v : Two) (differ : u.1 ≠ v.1) : (bif shift then ctlShift d else ctlRot d) u v = 0 := by
        cases shift
        exacts [ite_eq_right differ, diagonal_apply_ne _ (mt (congrArg Prod.fst) differ)]
      obtain rfl : j = (0 : Fin 2) := Fin.ext (of_decide_eq_true control)
      refine by_contra fun differ => ne ?_
      cases inverse
      exacts [kept _ _ (first x y differ), star_eq_zero.2 (kept _ _ (first x y differ).symm)]

private instance : Enc.Injective TurnGate := inferInstanceAs (Enc.Injective (_ ⊕ _))

/-- The rotations and phase shifts are foreign gates of templates. -/
@[reducible] private noncomputable def letters : Letters TurnGate where
  own := Sum.elim (some ·.1) fun _ => none
  letter γ := if h : γ ≠ .s ∧ γ ≠ .t then some (.inl ⟨γ, h⟩) else none
  inv := Sum.map id fun g => (g.1, !g.2.1, g.2.2)
  read := Function.partialInv enc
  is_own := by
    rintro (g | g) _ ⟨⟩
    exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  is_letter e := by
    obtain ⟨_, ⟨⟩⟩ := Option.dite_none_right_eq_some.1 e
    exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩
  basic := by decide
  is_inv := by
    rintro (g | ⟨shift, _ | _, d⟩) ⟨⟩
    exacts [⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, ⟨rfl, fun _ => rfl, fun _ _ => (star_star _).symm⟩]
  read_eq := (Enc.Injective.inj.isPartialInv ..).trans eq_comm

attribute [local instance] letters

private instance : Letters.Fast TurnGate where
  own h := .sum_elim h Poly.var.val.some .none
  letter h := .dite ((h.ne (.const .s)).and' (h.ne (.const .t))) h.weakenSub.subtypeMk.inl.some .none
  inv h := .sum_map h .var (Poly.var.fst.mk (Poly.var.snd.fst.bool_not.mk Poly.var.snd.snd))
  read {Γ v} h := by
    classical
    have names : Reads Γ fun _ => TurnGate := ((Gates.Readable.reads Γ).subtype
      (P := fun _ (g : Crypto.Gate) => g ≠ .s ∧ g ≠ .t) ((Poly.var.ne (.const _)).and' (Poly.var.ne (.const _)))).sum
        (.prod .bool (.prod .bool .nat))
    refine ((names.spells .refl h).ite' h.some .none).of_enc fun i => ?_
    split
    next named =>
      obtain ⟨g, code, -⟩ := named
      rw [← code, Letters.read_eq.2 rfl]
      rfl
    next other =>
      rw [Option.eq_none_iff_forall_ne_some.2 fun g e => other ⟨g, (Letters.read_eq.1 e).symm, trivial⟩]
      rfl
  mask h := by
    have controls {Δ : Ctx} {γ : Δ.ι → Crypto.Gate} (hγ : Poly Δ γ) : Poly Δ fun i =>
        if γ i = .cnot then [true, false] else if γ i = .ccx then [true, true, false] else [false] := by poly
    refine Poly.sumSplit (F := fun _ => Gates.mask (G := TurnGate)) h ((controls Poly.var.val).congr ?_)
      (.const [true, false])
    rintro ⟨_, ⟨_ | _ | _ | _ | _ | _, noS, noT⟩, _⟩
    exacts [rfl, rfl, (noS rfl).elim, (noT rfl).elim, rfl, rfl]

/-- No gate is approximated. -/
@[reducible] private noncomputable def exact : Turns where
  spare := 0
  rot _ d := ctlRot d ⊗ₖ 1
  shift _ d := ctlShift d ⊗ₖ 1
  rot_near _ d := ⟨1, norm_one, (one_smul ℂ (ctlRot d)).symm ▸
    ((Apx.Good.exact (isUnitary_ctlRot d)).mono (by positivity)).approximates⟩
  shift_near _ d := ⟨1, norm_one, (one_smul ℂ (ctlShift d)).symm ▸
    ((Apx.Good.exact (isUnitary_ctlShift d)).mono (by positivity)).approximates⟩

/-- The gate on two qubits. -/
private def alone (shift : Bool) (d : ℕ) : Placed 2 TurnGate := ⟨.inr (shift, false, d), id, Function.injective_id⟩

private theorem worded [HMode] [Phase] [Hosts TurnGate] :
    @Turns.Worded _ _ exact (Letters.env TurnGate) fun shift _ d => .of (alone shift d).hgates := by
  let _ := exact
  have op shift d :
      ((HCirc.of (alone shift d).hgates).op (Letters.env TurnGate)).submatrix (turnWires 0) (turnWires 0) =
      (bif shift then ctlShift d else ctlRot d) ⊗ₖ 1 := by
    have single := HCirc.op_hgates (E := Letters.env TurnGate) [alone shift d]
    rw [List.flatMap_singleton] at single
    rw [single]
    have wires (x : Two × Bits 0) : two ((bitsEquiv 2).symm (turnWires 0 x)) = x.1 := by decide +revert
    ext x y
    rw [circuitOperator, circuitOperator, one_mul, kroneckerMap_apply, Subsingleton.elim x.2 y.2, one_apply_eq, mul_one,
      ← wires x, ← wires y]
    exact congrFun₂ (onQubits_id (Gates.Matrices.mat (alone shift d).gate)) _ _
  refine ⟨.un_const 0, fun {Γ k e d} hk _ hd => ?_, fun _ _ _ _ _ => HCirc.all_of.2 fun _ => Hosts.wf,
    fun _ d => (op false d).symm, fun _ d => (op true d).symm⟩
  have gate : Poly Γ fun i => alone (k i) (d i) :=
    ((hk.mk (by poly)).inr (α := fun _ => Unit).mk (.const ([0, 1] : List ℕ))).of_enc fun _ => rfl
  exact ⟨gate.placed_hgates.hcirc_of, gate.placed_hgates.cost_of⟩

end TurnGate

/-! ## The two forms of the lemma -/

attribute [local instance] TurnGate.letters in
/-- Lemma B.1 on the machine: the circuit with controlled rotations. -/
theorem exists_gaussianStates : ∃ᵈ (s : Machine.Source) (C : ℕ), GaussianStates s.plain C := by
  let gates := HMode.plain.gates TurnGate
  let withoutT := Phase.none
  have hosts : Hosts TurnGate := Letters.hosts (fun g _ => ⟨g, rfl⟩) (by
    rintro (⟨_, noS, noT⟩ | _) _ ⟨⟩
    exact fun phase => phase.elim noS noT) nofun
  let τ := TurnGate.exact
  have exact : Turns.Exact := fun _ _ => rfl
  obtain ⟨s, C, writes⟩ := exists_writesState (G := TurnGate) TurnGate.worded (e := 0) (ε := 0) (Z := {1})
    (.un_const 0) (fun _ => by simp [exact.rotError_eq]) fun _ _ one => one exact
  exact ⟨s, C, _, _, τ, exact, writes⟩

/-- Lemma B.1 over a set of gates as in Section 19.1 that a kit describes: the same circuit, with words for the
rotations. -/
theorem exists_gaussianStatesOver (kit : Kit) (𝒢 : GateSet) (fits : kit.Fits 𝒢) :
    ∃ᵈ (s : Machine.Source) (C : ℕ), GaussianStatesOver 𝒢 s.plain C := by
  obtain ⟨letters, equipped, τ, W, worded⟩ := fits.turned
  let gates := HMode.plain.gates 𝒢.Gate
  let withoutT := Phase.none
  have given : Poly (.given PrepInput.told) PrepInput.told := .given
  have hp : PolyU (.given PrepInput.told) (·.p) := .of_unary given.snd.fst
  have count : Poly fixedCtx fun x => turnCount x.1.B x.1.n x.1.l x.1.sq x.1.p :=
    poly_turnCount given.snd.snd.snd.fst.weaken (PolyU.of_unary given.snd.snd.fst).weaken poly_prepData_var
  obtain ⟨s, C, writes⟩ := exists_writesState (G := 𝒢.Gate) worded
    (e := fun x => x.p + Nat.clog 2 (turnCount x.B x.n x.l x.sq x.p)) (hp.weaken.un_add ((Poly.const 2).un_clog count))
    (ε := fun x => 2⁻¹ ^ x.p) (Z := {z | ‖z‖ = 1}) (fun x => by
      grw [Turns.rotError_le]
      exact (le_add_of_nonneg_right (by positivity)).trans (errors_le ..)) fun _ phase _ => phase
  exact ⟨s, C, _, _, τ, writes⟩

/-- The hypotheses of the lemma can be met, for all `n ≥ 8`, `R = 2^l ≥ 2` and `p ≥ 1`. -/
theorem exists_prepInput {n l p : ℕ} (large : 8 ≤ n) (even : 1 ≤ l) (precision : 1 ≤ p) :
    ∃ x : PrepInput, x.n = n ∧ x.l = l ∧ x.p = p := by
  let B : List (QVec 1) := [1]
  have indep : Indep B := (linearIndependent_unique_iff (ι := Fin 1)).2 fun zero => by
    simpa [fam, toSpace, toSpace, B] using congrArg (·.ofLp 0) zero
  let b := (dualL B)[0]
  obtain ⟨sq, wide⟩ := exists_rat_gt (n * ‖toSpace b‖ ^ 2)
  have pos : (0 : ℝ) < sq := lt_of_le_of_lt (by positivity) wide
  refine ⟨⟨1, n, l, p, B, sq, indep, ⟨le_rfl, le_trans (by decide) large⟩, large, even, mod_cast pos, fun v mem => ?_,
    precision⟩, rfl, rfl, rfl⟩
  obtain rfl : v = b := List.mem_singleton.1 mem
  calc _ = √(n * ‖toSpace b‖ ^ 2) := by simp
    _ ≤ √sq := sqrt_le_sqrt wide.le
    _ ≤ √sq * 2 ^ l := le_mul_of_one_le_right (sqrt_nonneg _) (one_le_pow₀ one_le_two)

end QL.P02
