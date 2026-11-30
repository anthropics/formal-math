/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Adjoint.Decomposition.Groups
public import QL.Quantum.Long.SeenLong
import QL.Data.Sizes.Rules
import QL.Num.Logs.Basic
import QL.P01.Adjoint.Chains.Params
import QL.Quantum.Staged.Long.Run
public import QL.P01.Adjoint.Decomposition.Staged
import QL.P01.Adjoint.Poly.Params

/-! # The circuit of Theorem 36.3 is executed; the algorithm of Theorem 31.4 -/

public section

namespace QL.Pair

open Adjoint
open scoped Pointwise

theorem _root_.QL.Adjoint.Params.one_le_sz {r D μ R₁sq Rsq} (h : Params r D μ R₁sq Rsq) : 1 ≤ sz r D μ Rsq := by
  have := seven_le_kap (Rsq := Rsq)
  have := nine_le_dd h.one_le_r h.one_le_R
  exact sz_eq_copies .. ▸ Stab.copies_pos (by unfold Adjoint.len; omega) (by split <;> omega)

/-- The parameters of Theorem 36.3; bounds are polynomial in `β`. -/
@[expose, reducible] def genPars : Ctx :=
  ⟨{p : ℕ × ℕ × GenPar // Params p.1 p.2.2.D p.2.2.μ p.2.2.R₁sq p.2.2.Rsq ∧ p.2.2.D₂ ≤ p.2.2.D ∧ p.1 ≤ p.2.1 ∧
      leafCount p.2.2.R₁sq ≤ p.2.1 ∧ leafCount p.2.2.Rsq ≤ p.2.1},
    fun p => enc (UnaryNumber.mk p.1.1, UnaryNumber.mk p.1.2.1, p.1.2.2), fun p => p.1.2.1⟩

theorem short_genPars : PBd genPars fun p => (genPars.inp p).size := by
  refine (((PBd.sz.add (.const 2)).pow 2).mul (.const 30)).of_le fun ⟨(r, β, P), h, hD, hr, h₁, hR⟩ => ?_
  dsimp only at h hD hr h₁ hR
  have rank := h.one_le_r
  have square : r ^ 2 < 2 ^ (2 * β + 1) := by logs
  have hl : P.μ.length ≤ 2 * β + 3 := by logs [h.len_le]
  have hμ := leafCount_le_mul (u := P.μ) fun x hx =>
    leafCount_nat_le_of_lt (((h.mem x hx).2.trans h.D_le).trans_lt square)
  have := h.D_le
  have hs : r ^ 2 ≤ β ^ 2 := Nat.pow_le_pow_left hr 2
  have := hμ.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) 1)
  change (BinaryTree.ofUnary r).size +
    ((BinaryTree.ofUnary β).size +
      ((BinaryTree.ofUnary P.D).size +
        ((BinaryTree.ofUnary P.D₂).size + (leafCount P.μ + (leafCount P.R₁sq + leafCount P.Rsq))))) ≤
    (β + 2) ^ 2 * 30
  simp only [BinaryTree.size_ofUnary] at *
  nlinarith

theorem GenQuery.bits_leafCount {r : ℕ} {ι : Type} [Enumeration ι] [Enc ι] (q : GenQuery r ι) :
    q.Bits (leafCount q) := by
  have : leafCount q =
      (BinaryTree.ofUnary r).size +
        ((BinaryTree.ofUnary q.D).size +
          ((BinaryTree.ofUnary q.D₂).size + (leafCount q.μ + (leafCount q.R₁sq + leafCount q.Rsq)))) +
    q.input.size := rfl
  have := q.data_le_input
  rw [BinaryTree.size_ofUnary] at *
  constructor <;> omega

/-! ## The input register -/

attribute [fields] encGenInput

theorem GenQuery.Valid.query_given {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] {q : GenQuery r ι}
    (valid : q.Valid) : q.given.query q.par = q := by
  have terms : q.given.chain.map (fun l => Submodule.span ℤ {X | X ∈ l}) = q.chain := by
    rw [given, List.map_map]
    refine (List.map_congr_left fun X hX => ?_).trans q.chain.map_id
    exact span_ofFn_zgen (valid.fg_chain X hX)
  rw [GenInput.query, terms]
  simp only [given, valid.basis.spannedLattice_eq, valid.basis'.spannedLattice_eq]

theorem GenQuery.leafCount_given_le_input {r : ℕ} {ι : Type} [Enumeration ι] [Enc ι] (q : GenQuery r ι) :
    leafCount q.given ≤ q.input.size := by
  have chain : leafCount q.given.chain ≤ leafCount q.chain := by
    rw [GenQuery.given, leafCount_list, leafCount_list, List.map_map]
    exact Nat.succ_le_succ (List.sum_le_sum fun X _ => Nat.le_add_left ..)
  change leafCount q.S + (leafCount q.b + (leafCount q.b' + (leafCount q.Ω + (leafCount q.given.chain +
    (leafCount q.v + leafCount q.v'))))) ≤
      leafCount q.S + (leafCount q.L + (leafCount q.N + (leafCount q.Ω + (leafCount q.chain +
      (leafCount q.v + (leafCount q.v' + (leafCount q.b + leafCount q.b')))))))
  omega

theorem GenQuery.leafCount_given_le {r : ℕ} {ι : Type} [Enumeration ι] [Enc ι] (q : GenQuery r ι) :
    leafCount q.given ≤ leafCount q := q.leafCount_given_le_input.trans (Nat.le_add_left ..)

theorem GenQuery.par_within {r β : ℕ} {ι : Type} [Enumeration ι] [Enc ι] {q : GenQuery r ι} (le : leafCount q ≤ β) :
    q.par.Within r β :=
  have bits := q.bits_leafCount
  ⟨bits.r_le.trans le, bits.R₁sq.trans le, bits.Rsq.trans le⟩

/-- The input in a valid query, as an input for its parameters. -/
@[expose]
noncomputable def GenCall.data {q : GenCall} {β : ℕ} {ok : GenQuery q.rank q.ix.T → Prop} (valid : q.query.Valid)
    (h : ok q.query) (le : leafCount q.query ≤ β) : GenData q.ix q.rank β q.query.par ok :=
  ⟨q.query.given, q.query.leafCount_given_le.trans le, valid.query_given.symm ▸ h⟩

theorem GenQuery.poly_given {Γ : Ctx} {r : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
    {q : ∀ i, GenQuery (r i) (ι i)} (hq : Poly Γ q) : Poly Γ fun i => (q i).given :=
  ((poly_S hq).mk ((poly_b hq).mk ((poly_b' hq).mk ((poly_Ω hq).mk (((poly_chain hq).list_map Poly.var.zgen_list).mk
    ((poly_v hq).mk (poly_v' hq))))))).of_enc fun _ => rfl

/-- The Hermite forms of the lattices are computed from the given bases. -/
theorem GenInput.poly_lattices {Γ : Ctx} {r : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)]
    {x : ∀ i, GenInput (r i) (ι i)} {p : Γ.ι → GenPar} (hx : Poly Γ x) (valid : ∀ i, ((x i).query (p i)).Valid) :
    (Poly Γ fun i => ((x i).query (p i)).L) ∧ (Poly Γ fun i => ((x i).query (p i)).N) ∧
      Poly Γ fun i => ((x i).query (p i)).chain := by
  have hS := poly_S hx
  have h0 := poly_zero_like hS
  have lattice {e : ∀ i, Fin (r i) → ι i → ℚ} (he : Poly Γ e)
      (lat : ∀ i, (Submodule.span ℤ (Set.range (e i))).IsLattice ℚ) (indep : ∀ i, LinearIndependent ℚ (e i)) :
      Poly Γ fun i => Submodule.span ℤ (Set.range (e i)) :=
    (Poly.zspan_range (.pi_zero hS.enum_of_matrix (.const 0)) he).resize_small
      (small_near_std hS (by poly)) fun i =>
      IsBasis.near_std_form ⟨indep i, rfl⟩ (valid i).frame.card (x i).S
  have hL := lattice (poly_b hx) (valid · |>.pair.latL) (valid · |>.basis.indep)
  have hN := lattice (poly_b' hx) (valid · |>.pair.latN) (valid · |>.basis'.indep)
  have terms := small_between_rr h0 hL hN (poly_Ω hx) (valid · |>.pair.latL) (valid · |>.pair.latN)
  exact ⟨hL, hN, ((poly_chain hx).list_map (.zspan_list h0.weaken .var)).resize_small
    (terms.list (.length (poly_chain hx))) fun i => ⟨(List.length_map _).le, (valid i).between⟩⟩

/-- The other data are read off. -/
theorem GenInput.poly_data {Γ : Ctx} {r : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
    {x : ∀ i, GenInput (r i) (ι i)} (hx : Poly Γ x) :
    Poly Γ fun i => ((x i).S, (x i).b, (x i).b', (x i).Ω, (x i).v, (x i).v') := by poly

/-! ## The family of the inputs with given parameters -/

/-- The parameters, and the name of the coordinates, which is not told. -/
abbrev ToldPar : Type := genPars.ι × Ix

/-- The parameters of an input. -/
@[expose] def GenInput.pars {I : Ix} {r β : ℕ} {p : GenPar} (x : GenInput r I.T) (valid : (x.query p).Valid)
    (h : p.Within r β) : ToldPar := (⟨(r, β, p), valid.params, valid.D₂_le, h⟩, I)

section
variable {ι α : Type} [Enc α] (φ : ι → ToldPar) (p : ι → α) (ok : ∀ i, GenQuery (φ i).1.1.1 (φ i).2.T → Prop)

/-- The parameters are given. -/
abbrev toldPars : Ctx :=
  ⟨ι, fun i => enc (UnaryNumber.mk (φ i).1.1.1, UnaryNumber.mk (φ i).1.1.2.1, p i), fun i => (φ i).1.1.2.1⟩

/-- The parameters and an input. -/
noncomputable abbrev toldInputs : QCtx :=
  (QCtx.of (toldPars φ p)).reg fun i => GenData (φ i).2 (φ i).1.1.1 (φ i).1.1.2.1 (φ i).1.1.2.2 (ok i)

variable {φ p ok}
  (short : PBd ⟨ι, fun _ => .nil, fun i => (φ i).1.1.2.1⟩ fun i =>
    leafCount (UnaryNumber.mk (φ i).1.1.1, UnaryNumber.mk (φ i).1.1.2.1, p i))
include short

theorem poly_told : Poly (toldPars φ p) fun i => (UnaryNumber.mk (φ i).1.1.1, UnaryNumber.mk (φ i).1.1.2.1, p i) :=
  ⟨.inp, short.via id .sz⟩

theorem family_told (hP : Poly (toldPars φ p) fun i => (φ i).1.1.2.2) (valid : ∀ i q, ok i q → q.Valid) :
    GenFamily (Q := toldInputs φ p ok) (ι := fun j => (φ j.1).2.T) (r := fun i => (φ i).1.1.1) (fun i => (φ i).1.1.2.1)
      (fun i => (φ i).1.1.2.2) fun j => j.2.1.1.query (φ j.1).1.1.2.2 := by
  have all := poly_told short
  have rank := all.fst.resize (PBd.sz.of_le fun i => (φ i).1.2.2.2.1).leafCount_un
  have bound := all.snd.fst.resize PBd.sz.leafCount_un
  have input : Poly (toldInputs φ p ok).all fun j => j.2.1.1 := Poly.var.of_enc fun _ => rfl
  obtain ⟨hL, hN, chain⟩ := GenInput.poly_lattices input fun j => valid _ _ j.2.1.2.2
  refine ⟨(QCtx.Fine.of bound all.2).ext (.of_le .sz fun _ x _ => x.2.1), rank, bound, hP,
    fun i => (φ i).1.2.1, GenInput.poly_data input, hL, hN, chain, fun j => valid _ _ j.2.1.2.2,
    fun ⟨i, ⟨x, bits, _⟩, _⟩ => ⟨(φ i).1.2.2.2.1, (φ i).1.2.2.2.2.1, (φ i).1.2.2.2.2.2, le_trans ?_ bits⟩⟩
  change leafCount (x.S, x.b, x.b', x.Ω, x.v, x.v') ≤ leafCount x
  size

end

theorem short_one : PBd ⟨ToldPar, fun _ => .nil, fun i => i.1.1.2.1⟩ fun i =>
    leafCount (UnaryNumber.mk i.1.1.1, UnaryNumber.mk i.1.1.2.1, i.1.1.2.2) :=
  (short_genPars.via (fun i : ToldPar => i.1) .sz).of_le fun _ => le_of_eq (by rfl)

private theorem succ_sz_le {q : GenCall} (h : q.query.Valid) : (q.query.sz + 1 : ℝ) ≤ (2 : ℕ) * q.query.sz := by
  have : 1 ≤ q.query.sz := h.params.one_le_sz
  norm_cast
  omega

/-- An output that is passed on unchanged. -/
private theorem runsUnder_of_map_self {X Y : Type} {J : Stream} {τ out bits} {R : X → Trial Y} {x : X}
    (h : J.RunsUnder τ out ⟨X, bits, fun x => (R x).map fun y => y, x, True⟩) :
    J.RunsUnder τ out ⟨X, bits, R, x, True⟩ := h

/-- The circuit of Theorem 36.3 for the parameters of the query is executed on its input. -/
theorem exists_solves_gen : ∃ t, genTask.Solves t (fun q => q.query.sz) (fun _ => 1) ∧ AnswersOn (S := genSig)
    (fun q => q.executions (leafCount q.query) q.query.par (·.Valid) (·.generatorsTrial (leafCount q.query))) t := by
  have family := family_told (φ := id) (ok := fun _ q => q.Valid) short_one (poly_told short_one).snd.snd fun _ _ => id
  obtain ⟨staged, output⟩ := circuit family
  have coordinates := family.form.enum_of_matrix
  have hq : Poly (Ctx.asked genSig genTask.Valid) fun q => q.1.query := ⟨.inp, .sz⟩
  let x (q : (Ctx.asked genSig genTask.Valid).ι) := GenCall.data (ok := (·.Valid)) q.2 q.2 le_rfl
  let par (q : (Ctx.asked genSig genTask.Valid).ι) := (x q).1.pars (x q).2.2 (GenQuery.par_within le_rfl)
  have le : (Ctx.asked genSig genTask.Valid).Le (toldPars id fun i => i.1.1.2.2) par :=
    .of_sz ((GenQuery.polyU_r hq).mk (hq.un_leafCount.mk (GenQuery.poly_par hq))).1 .sz
  have hx : Poly _ x := (GenQuery.poly_given hq).of_enc fun _ => rfl
  obtain ⟨J, out, feas, sized, _, after⟩ := CTrial.run_input (f := fun _ y => y) (dec := fun _ => Dec.dec)
    (X := fun i : ToldPar => GenData i.2 i.1.1.1 i.1.1.2.1 i.1.1.2.2 (·.Valid))
      (R := fun i x => (x.1.query i.1.1.2.2).generatorsTrial i.1.1.2.1) staged
    (PolyDec.list (.matrix coordinates coordinates .rat)) (fun _ => dec_enc) le (x := x) hx
  replace after q := runsUnder_of_map_self (after q)
  have runs q := (after q).runsOn
  have returns (q : (Ctx.asked genSig genTask.Valid).ι) : q.1.query.ReturnsFew ((J q).law.map (out q)) := by
    obtain ⟨K, law, returns⟩ := output ⟨par q, x q, trivial⟩
    replace returns : (q.1.query.given.query q.1.query.par).ReturnsFew K := returns
    rwa [q.2.query_given, show K = (J q).law.map (out q) from law.unique (runs q).hasLaw] at returns
  have pars := GenQuery.poly_par hq
  have count := muSum.polyU (GenPar.polyU_D pars) (GenPar.poly_μ pars) (fun q x hx => (q.2.params.mem x hx).2)
    (GenPar.poly_Rsq pars)
  have small := (small_isometry (GenQuery.poly_S hq) (·.2.pair.posDef) (GenQuery.poly_L hq).leafCount
    (·.2.pair.latL)).list count.bd
  have timed := Timed.run feas sized (small.mono fun q l hl => ⟨(returns q).length l hl, fun g hg =>
    have ⟨_, mem, same⟩ := (returns q).sound l hl g hg
    same ▸ mem.1.1⟩)
  obtain ⟨t, solves, eq, idle⟩ := Task.Solves.of_outLaw (T := genTask) (M := fun q => q.query.sz + 1)
    (W := fun _ => (0 : ℕ) + 1) timed (fun _ => Stream.outLaw_run ..)
    (fun q => (returns q).toReturns.mem_laws) fun _ _ => by norm_num [genTask]
  exact ⟨t, solves.absorb (.const 2) (fun q => succ_sz_le q.2) fun _ => by simp, .of_runs fun q =>
    (em (genTask.Valid q)).symm.imp (idle q) fun v =>
      ⟨_, ⟨GenQuery.par_within le_rfl, x ⟨q, v⟩, v.query_given, rfl⟩, _, _, eq ⟨q, v⟩, after ⟨q, v⟩⟩⟩

/-- The query comes with the ring and the numbers `f'`, `R₁²`, `R²`. -/
@[expose, instance_reducible] noncomputable def preparedGroups : InterfaceCode groupsSig :=
  .holding groupsSig fun q => enc q.prepared

section
variable {t} (h : genTask.Solves t (fun q => q.query.sz) fun _ => 1)
include h

/-- The algorithm of Theorem 31.4 on such queries; `t` executes the circuit of Theorem 36.3. -/
theorem solves_prepared : @Task.Solves _ preparedGroups groupsTask
    (fun q => Alg.tick.bind fun _ => (groups q).subst t) (fun q => q.toGen.sz) fun _ => 1 :=
  letI := preparedGroups
  have both : Poly (.asked groupsSig groupsTask.Valid) fun q => (q.1, q.1.prepared) := ⟨.inp, .sz⟩
  have events : PBd (.asked groupsSig groupsTask.Valid) fun q => 2 * repeats q.1.ε + 1 + (1 + q.1.steps) := by
    have hq := both.fst
    have steps : PolyU (.asked groupsSig groupsTask.Valid) fun q => q.1.steps :=
      (Poly.const 2).un_clog (PolyU.toPoly both.snd.snd.fst)
    poly
  .of_text h.served h.refines (fun _ _ _ => Task.ans_of_small) implements_groups (feas_groups both.fst (·.2) both.snd)
    events (fun q => (events_groups ..).trans_eq (by simp)) (.const 1)
    (fun q => (asks_groups q.2).of_top.mono (by rintro _ rfl; exact ⟨q.2.toGen, by simp, by simp⟩))
    fun _ v => v.eps.lt_one

/-- Theorem 31.4. The algorithm is not given `f`: its circuits have size at most `𝖲 poly(β)`, and `𝖲` satisfies the
bound for every `f` with `𝔮^f ⊆ 2𝔯`. -/
theorem solves_groups :
    groupsTask.Solves (fun q => Alg.tick.bind fun _ => (groups q).subst t) (fun q => q.toGen.sz) (fun _ => 1) ∧
    ∃ᵈ C : ℕ, ∀ (q : GroupQuery) (f β : ℕ), q.Valid → IsNil q.ring q.q f → 2 ≤ β → leafCount q ≤ β →
      (q.toGen.sz : ℝ) ≤ groupsSteps C q.r (Module.finrank ℤ q.ring) f q.R β :=
  ⟨(solves_prepared h).of_holding (GroupQuery.poly_prepared ⟨.inp, .sz⟩ (·.2)), 2 ^ 11,
    fun _ _ _ valid nil two bits => valid.sz_le nil two bits le_rfl⟩

end

end QL.Pair
