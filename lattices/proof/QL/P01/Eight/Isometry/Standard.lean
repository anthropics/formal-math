/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.Eight.Isometry.Engine
public import QL.P01.Eight.Isometry.CM
import QL.P01.Adjoint.Decomposition.Split
import QL.P01.Adjoint.Decomposition.PairPolyRing
import QL.Text.Alg.Semantics.Walk
import QL.Text.Alg.Course.Meets
import QL.Run.Short.Lists
import QL.Algo.Field.Order.TablePoly
import QL.Data.ZModule.Size
import QL.Data.Algebra.Table
import QL.P01.Pair.Signs
public import QL.P01.Eight.Isometry.Any
public import QLStatement.Cited.Text.Lattice.LS19
import QL.P01.Adjoint.Chains.Ring
import QL.P01.Adjoint.Chains.Chain

/-! # Isometries onto `A^u` (Corollary 39.8)

The algorithm of Lenstra and Silverberg that the proof cites is an oracle, `lsTask`: the corollary is proved for every
algorithm that solves this task; `QL.LS.solves_isomorphism` gives one. -/

public section

namespace QL.Eight

open Matrix QL.Pair Alg Module
open scoped ENNReal Pointwise

/-- The task of [LS19], Theorem 1.5: given a CM-order `A` and an `A`-lattice, decide whether it is isomorphic to the
standard `A`-lattice, and if so, compute an isomorphism. -/
@[expose] def lsTask : Task lsSig where
  Valid := CMData.Valid
  Ok x o := ∀ (A : Type) [CommRing A] (bar : A ≃+* A) b ρ, x.Gives bar b ρ →
    (∀ φ ∈ o, IsAIso (ratM x.G) (integerVectors _) ρ (traceForm bar b) (integerVectors _) (regular b) φ) ∧
    (o = none → ∀ φ, ¬IsAIso (ratM x.G) (integerVectors _) ρ (traceForm bar b) (integerVectors _) (regular b) φ)
  Good _ _ := True
  eps _ := 0

/-- The algorithm of Corollary 39.8. Steps: `T_u(m, β)`; space: `T₁(m, β)`. -/
@[expose] def standardTask : Task standardSig where
  Valid q := SmallEps q.ε ∧ 1 ≤ q.u ∧ ∃ (A : Type) (_ : CommRing A) (bar : A ≃+* A) (b : _) (ρ : _),
    q.Gives bar b ρ ∧ IsConnected A ∧ ∃ φ, IsStdIso bar b q.u (ratM q.G) (integerVectors _) ρ φ
  Ok _ _ := True
  Good q φ := ∀ (A : Type) [CommRing A] (bar : A ≃+* A) b ρ, q.Gives bar b ρ → IsStdIso bar b q.u (ratM q.G)
    (integerVectors _) ρ φ
  eps q := q.ε

@[instance_reducible] noncomputable instance : InterfaceCode Gen := @instInterfaceCodeAdd hullSig anySig _ _

@[instance_reducible] noncomputable instance : InterfaceCode (Gen ⊞ lsSig) := @instInterfaceCodeAdd Gen lsSig _ _

/-- A submodule in its canonical basis `B`; the coordinates are found from the Gram matrix for a form `S`. -/
theorem inBasis_zBasis {A ι : Type} [CommRing A] [Fintype ι] [DecidableEq ι] [Enumeration ι] {S : Matrix ι ι ℚ}
    (hS : S.PosDef) {ρ : A →+* Matrix ι ι ℚ} {P : Submodule ℤ (ι → ℚ)} (fg : P.FG) (sub : IsSub ρ P) {B}
    (hB : B = (of (zBasis P))ᵀ) :
    InBasis ρ P B ((Bᵀ * S * B)⁻¹ * Bᵀ * S) := by
  have pos := hS.conjTranspose_mul_mul_same (B := B) (hB ▸ mulVec_injective_iff.2 (isBasis_zBasis fg).indep)
  refine ⟨?_, hB ▸ IsBasis.act_std (isBasis_zBasis fg), sub⟩
  rw [Matrix.mul_assoc _ _ S, Matrix.mul_assoc]
  exact nonsing_inv_mul _ pos.isUnit_det

namespace CMData

variable (x : CMData) (p : Matrix (Fin x.m) (Fin x.m) ℚ)

/-- The Gram matrix of the basis of `P = p Λ`. -/
private noncomputable def gram : Matrix (Fin (finrank ℤ (act p (integerVectors _))))
    (Fin (finrank ℤ (act p (integerVectors _)))) ℚ :=
  (x.basis p)ᵀ * ratM x.G * x.basis p

/-- The coordinates of `p y` in this basis. -/
private noncomputable def coords : Matrix (Fin (finrank ℤ (act p (integerVectors _)))) (Fin x.m) ℚ :=
  (x.gram p)⁻¹ * (x.basis p)ᵀ * ratM x.G

/-- The data of the `A`-lattice `P`. -/
private noncomputable abbrev partOf : CMData := x.part (x.basis p) (x.gram p) (x.coords p)

private theorem single_lists : (endStr x.lists).Single := by
  simp [EndStr.Single, endStr, lists]

variable {x p} {A : Type} [CommRing A] {bar : A ≃+* A} {b : Basis (Fin x.n) ℤ A}
  {ρ : A →+* Matrix (Fin x.m) (Fin x.m) ℚ} (h : x.Gives bar b ρ)
include h

private theorem Gives.endStr_lists : endStr x.lists = mulStr b ρ := by
  simp [endStr, lists, mulStr, h.mul, List.map_ofFn, Function.comp_def]

theorem Gives.traceForm_eq : traceForm bar b = ratM (LS.gramOf x.table x.bar) := by
  ext i j
  simp only [traceForm, LS.gramOf, LS.traceMat, map_apply, mul_apply (M := of _), of_apply, h.map_bar, h.table, map_sum,
    Finset.mul_sum, mul_smul_comm, map_zsmul, ← map_mul, ← Algebra.trace_eq_matrix_trace b, smul_eq_mul,
    mul_comm (x.bar _ j), eq_intCast, Int.cast_sum]

/-- The data determine the isomorphisms onto `A^u`. -/
theorem Gives.isStdIso {A' : Type} [CommRing A'] {bar' : A' ≃+* A'} {b' ρ'} (h' : x.Gives bar' b' ρ') {u φ}
    (hφ : IsStdIso bar b u (ratM x.G) (integerVectors _) ρ φ) : IsStdIso bar' b' u (ratM x.G)
    (integerVectors _) ρ' φ := by
  refine ⟨by rw [h'.traceForm_eq, ← h.traceForm_eq]; exact hφ.isometry, linear_of_basis (b := b') fun k => ?_⟩
  have := hφ.linear (b k)
  simp only [RingHom.comp_apply, regular, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, ← h.table, ← h'.table, h.mul,
    h'.mul] at this ⊢
  exact this

variable (hp : p ∈ BBE (ratM x.G) (integerVectors _) (integerVectors _) (endStr x.lists))
include hp

private theorem Gives.inBasis : InBasis ρ (act p (integerVectors _)) (x.basis p) (x.coords p) :=
  inBasis_zBasis h.lattice.posDef ((Submodule.IsLattice.fg (A := ℚ)).map _)
    (h.lattice.isSub_act (mem_rr_mulStr.1 (h.endStr_lists ▸ hp.2)).2) rfl

private theorem Gives.basis_mul_coords : x.basis p * x.coords p = p := by
  have fix : p * x.basis p = x.basis p := ext_of_lattice (L := integerVectors _) fun y hy => by
    obtain ⟨z, -, e⟩ := mem_act.1 ((h.inBasis hp).onto.le (mulVec_mem_act hy))
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, hp.1.1]
  have e : x.coords p * p = x.coords p := by
    rw [coords, Matrix.mul_assoc, ← hp.1.2.1, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ pᵀ, ← transpose_mul, fix]
  rw [← e, (h.inBasis hp).mul_eq fun _ => mulVec_mem_act]

private theorem Gives.part : ratM (x.partOf p).G = (x.basis p)ᵀ * ratM x.G * x.basis p ∧
    (x.partOf p).Gives bar b (h.inBasis hp).action :=
  ((h.inBasis hp).isALattice h.lattice (mem_nn_iff_act.1 hp.1.2.2)).gives h.order h.table h.map_bar
    fun k => congrArg (x.coords p * · * x.basis p) (h.mul k)

/-- The answer of the oracle gives `φ p` for an isomorphism `φ : P → A`, with inverse `ψ`. -/
private theorem Gives.exists_of_ok
    {ψ} (hψ : IsAIso (traceForm bar b) (integerVectors _) (regular b) (ratM x.G) (act p (integerVectors _)) ρ ψ)
    {o} (ho : lsTask.Ok (x.partOf p) o) :
    ∃ ψ, IsAIso (traceForm bar b) (integerVectors _) (regular b) (ratM x.G) (act p (integerVectors _)) ρ ψ ∧
      ψ * (o.getD 0 * x.coords p) = p := by
  have F := h.inBasis hp
  obtain ⟨gram, gives⟩ := h.part hp
  obtain ⟨found, absent⟩ := ho A bar b _ gives
  rcases o with _ | φ
  · have e := F.mul_eq fun _ => hψ.isometry.mulVec_mem
    have : IsAIso (traceForm bar b) (integerVectors _) (regular b) (ratM (x.partOf p).G) (integerVectors _) F.action
      (x.coords p * ψ) := by
      refine ⟨⟨?_, ?_⟩, fun a => ?_⟩
      · rw [gram, ← hψ.isometry.form, ← Matrix.mul_assoc _ _ (x.basis p), Matrix.mul_assoc _ (x.basis p), e,
          ← Matrix.mul_assoc _ _ (ratM x.G), ← transpose_mul, e]
      · rw [act_mul, hψ.isometry.onto, ← F.onto, ← act_mul, F.inv, act_one]
      · rw [Matrix.mul_assoc, hψ.linear, ← Matrix.mul_assoc]
        exact ((Matrix.mul_assoc ..).trans (congrArg _ e)).symm
    obtain ⟨φ, -, hφ⟩ := this.exists_inv (h.order.standard b).posDef
    exact (absent rfl φ hφ).elim
  · obtain ⟨φ₁, e, hφ⟩ := (found φ rfl).exists_inv gives.lattice.posDef
    refine ⟨x.basis p * φ₁, ⟨.mul ⟨gram.symm, F.onto⟩ hφ.isometry, fun a => ?_⟩, ?_⟩
    · rw [Matrix.mul_assoc, hφ.linear, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact congrArg (· * φ₁) (F.basis_mul a)
    · rw [Option.getD_some, Matrix.mul_assoc, ← Matrix.mul_assoc φ₁, e, Matrix.one_mul, h.basis_mul_coords hp]

end CMData

/-- The call to the algorithm of Theorem 39.6, for the chain that consists of `2𝔯`. -/
abbrev CMQuery.anyCall (q : CMQuery) (x : HullOut (Fin q.m)) : AnyQuery :=
  q.chainCall ((2 : ℤ) • rr (integerVectors _) (integerVectors _) (endStr q.lists)) x

section
variable {q : CMQuery} (h : standardTask.Valid q)
include h

private theorem one_le_m : 1 ≤ q.m := h.2.1.trans (Nat.div_le_self ..)

private theorem hullIn : hullTask.Valid q.hullCall := by
  obtain ⟨hε, -, A, _, bar, b, ρ, hg, -⟩ := id h
  exact ⟨⟨hg.lattice.posDef, inferInstance, inferInstance, le_rfl, ⟨⟨0, one_le_m h⟩⟩⟩, hg.lattice.integral, hε.half⟩

private theorem anyIn {x} (hx : HullOk (ratM q.G) (integerVectors _) (integerVectors _) x) : anyTask.Valid
    (q.anyCall x) := by
  refine ⟨hx.isHull, fun A hA => Finset.card_pos.1 (q.single_lists A hA).ge, List.cons_ne_nil _ _,
    (isChain_zero_iff (rr_mul_rr le_rfl)).2 rfl, ?_, hx.isFrame_self.2, (hullIn h).eps⟩
  have := one_le_m h
  change 2 ^ 0 ≤ 4 * Fintype.card (Fin q.m) ^ 2
  rw [Fintype.card_fin]
  nlinarith

private theorem valid_part {p} (hp : p ∈ BBE (ratM q.G) (integerVectors _) (integerVectors _) (endStr q.lists)) :
    lsTask.Valid (q.partOf p) :=
  have ⟨_, _, A, _, bar, b, _, hg, _⟩ := h
  ⟨A, _, bar, b, _, (hg.part hp).2⟩

variable {g} (hg : AllIn g
  (OrthQ (ratM q.G) (integerVectors _) (endStr q.lists)
  ((2 : ℤ) • rr (integerVectors _) (integerVectors _) (endStr q.lists))))
include hg

omit h hg in
private theorem last_scanl : ((halves g).scanl splitBy []).getLastD [] = splitProj g := by
  simp [splitProj, List.getLastD_eq_getLast?, List.getLast?_scanl]

/-- The list of projections has at most `u` members. -/
private theorem length_splitProj_le : (splitProj g).length ≤ q.u := by
  have hP := (hullIn h).pair
  obtain ⟨-, hu, A, _, bar, b, ρ, hG, hc, φ, hφ⟩ := id h
  have card := (ncard_atoms hG.lattice hφ hc hu).1
  rw [← hG.endStr_lists, ← BBE] at card
  exact card ▸ ((idems_BBE hP).length_le_ncard_atoms (mem_splitProj hP q.single_lists hg)
    (pairwise_splitProj hP q.single_lists hg)).1

/-- The last two steps do not fail. -/
private theorem good_of_generates
    (gen : Generates g (OrthQ (ratM q.G) (integerVectors _) (endStr q.lists)
    ((2 : ℤ) • rr (integerVectors _) (integerVectors _) (endStr q.lists))))
    {f : List (Matrix (Fin q.n) (Fin q.m) ℚ)}
    (hf : List.Forall₂ (fun p y => ∃ o, lsTask.ans (q.partOf p) o ∧ y = o.getD 0 * q.coords p) (splitProj g) f) :
    standardTask.Good q (of fun k j => f.getD k.1 0 k.2 j) := by
  intro A' _ bar' b' ρ' hg'
  have hP := (hullIn h).pair
  have mem := mem_splitProj hP q.single_lists hg
  have orth := pairwise_splitProj hP q.single_lists hg
  have atoms := splitProj_eq_atoms hP q.single_lists hg gen
  obtain ⟨-, hu, A, _, bar, b, ρ, hG, hc, φ, hφ⟩ := id h
  refine hG.isStdIso hg' ?_
  obtain ⟨card, sum⟩ := ncard_atoms hG.lattice hφ hc hu
  have at' {p} := exists_of_atom (p := p) hG.lattice hφ hc hu
  rw [← hG.endStr_lists, ← BBE, ← atoms] at card sum at'
  generalize splitProj g = l at *
  have nd : l.Nodup :=
    orth.imp_of_mem fun {p _} hp _ e e' => (mem p hp).2 ((mem p hp).1.1.1.symm.trans (by rwa [← e'] at e))
  rw [← List.coe_toFinset] at card sum
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup nd] at card
  rw [finsum_mem_coe_finset, List.sum_toFinset _ nd, List.map_id', ← Fin.sum_univ_getElem] at sum
  rw [← card]
  have hm (i : Fin l.length) := List.getElem_mem i.2
  have key (i : Fin l.length) : ∃ ψ, IsAIso (traceForm bar b) (integerVectors _) (regular b) (ratM q.G)
    (act l[i.1] (integerVectors _)) ρ ψ ∧
      ψ * f.getD i 0 = l[i.1] := by
    obtain ⟨o, ho, e⟩ := hf.get i.2 (hf.length_eq ▸ i.2)
    obtain ⟨ψ, hψ⟩ := at' (hm i)
    rw [show f.getD i 0 = _ from (by simp [← hf.length_eq] : _ = f.get ⟨i, hf.length_eq ▸ i.2⟩), e]
    exact hG.exists_of_ok (mem _ (hm i)).1 hψ (ho (valid_part h (mem _ (hm i)).1))
  choose ψ hψ e using key
  refine isStdIso_of_parts hG.order (fun i => (mem _ (hm i)).1.1) (fun i j ne => ?_) sum hψ e
  exact (idems_BBE hP).mul_eq_zero_of_atoms (atoms.le (hm i)) (atoms.le (hm j))
    fun e => ne (Fin.ext (nd.getElem_inj_iff.1 e))

end

/-- Corollary 39.8: the output. -/
theorem implements_standard : standardTask.Implements ((hullTask.ans.add anyTask.ans).add lsTask.ans)
    ((hullTask.laws.add anyTask.laws).add lsTask.laws) standard := by
  refine ⟨fun _ _ _ _ => trivial, fun q h => ?_⟩
  change _ ≤ ENNReal.ofReal q.ε
  rw [← h.1.ofReal_half]
  refine prob_bind_le (P := (· = none)) (by simpa using prob_ask_hull (hullIn h)) ?_
  rintro (_ | x) o hx
  · exact (hx rfl).elim
  have hx := anyIn h (Task.ans_of_laws (T := hullTask) (out_inl.1 (out_inl.1 o)) (hullIn h) x rfl)
  refine (prob_bind_le (r' := 0) (prob_inl.trans_le (prob_inr.trans_le (anyTask.prob_ask hx)))
    fun g o gen => (prob_eq_zero ?_).le).trans_eq (add_zero _)
  have hg := Task.ans_of_laws (T := anyTask) (out_inr.1 (out_inl.1 o)) hx
  refine .step_bind <| .step_bind (.bind (fun f o => Sure.mapA (fun p _ => ?_) f (out_inr.1 o))
    fun f hf => .step (not_not.2 (good_of_generates h hg (not_not.1 gen) (last_scanl ▸ hf))))
  exact .step_bind <| .step_bind fun _ ⟨a, ha, e⟩ => ⟨a, Task.ans_of_laws ha, out_step.1 e⟩

/-- Corollary 39.8: in the call to Theorem 39.6 we have `j₀ = 0` and `D = u m`. -/
private theorem steps_anyCall {q : CMQuery} (h : standardTask.Valid q) (x C β) :
    (q.anyCall x).steps C β = Iso.T C q.u q.m β := by
  obtain ⟨-, hu, A, _, bar, b, ρ, hG, -, φ, hφ⟩ := h
  have rank : finrank ℤ (rr (integerVectors _) (integerVectors _) (endStr q.lists)) = q.u * q.m := by
    rw [hG.endStr_lists, finrank_rr_mulStr hG.lattice hφ, sq, mul_assoc, ← card_eq hG.lattice hφ, Fintype.card_fin]
  change anySteps C (Fintype.card (Fin q.m))
    (finrank ℤ (rr (integerVectors _) (integerVectors _) (endStr q.lists))) _ β = _
  simp [anySteps, dims, Iso.T, rank, Nat.one_le_iff_ne_zero.1 hu]

/-- Corollary 39.8: the calls. -/
theorem asks_standard {q : CMQuery} (h : standardTask.Valid q) (C β : ℕ) :
    (standard q).Asks ((hullTask.ans.add anyTask.ans).add ⊤) (Sum.elim (Sum.elim (fun x => hullTask.Valid x ∧ x.r = q.m)
      fun x => anyTask.Valid x ∧ x.steps C β = Iso.T C q.u q.m β) lsTask.Valid) := by
  refine .bind (.inl (.inl (.ask ⟨hullIn h, Fintype.card_fin _⟩))) ?_
  rintro (_ | x) o
  · exact .pure
  have hx := anyIn h (out_inl.1 (out_inl.1 o) (hullIn h) x rfl)
  refine .step_bind <| .bind (.inl (Alg.Asks.inr (.ask ⟨hx, steps_anyCall h ..⟩))) fun g o => .step_bind <|
    .step_bind (.bind (Alg.Asks.inr (.mapA fun p hp => .step_bind <| .step_bind (.bind (.ask ?_) fun _ _ => .step)))
      fun _ _ => .step)
  exact valid_part h (mem_splitProj (hullIn h).pair q.single_lists (out_inr.1 (out_inl.1 o) hx) p (last_scanl ▸ hp)).1

theorem events_standard {q : CMQuery} (h : standardTask.Valid q) {𝓛 : Laws (Gen ⊞ lsSig)}
    (h𝓛 : ∀ x a, 𝓛.ans x a → ((hullTask.ans.add anyTask.ans).add ⊤ : AllowedAnswers (Gen ⊞ lsSig)) x a) :
    (standard q).events 𝓛 ≤ (1 + (1 + (2 * q.u + 1)) : ℕ) := by
  push_cast
  refine wp_bind_le ((𝓛.good 1).mono h𝓛) ?_ ?_
  · rw [wp_inl, wp_inl]
    exact events_ask (fun q => 𝓛 (.inl (.inl q))) _
  rintro (_ | x) o
  · exact zero_le
  have hx := anyIn h (out_inl.1 (out_inl.1 o) (hullIn h) x rfl)
  refine wp_bind_le (t := (ask (S := anySig) (q.anyCall x)).inr.inl) ((𝓛.good 1).mono h𝓛) ?_ fun g o => ?_
  · rw [wp_inl, wp_inr]
    exact events_ask (fun q => 𝓛 (.inl (.inr q))) _
  have le := last_scanl ▸ length_splitProj_le h (out_inr.1 (out_inl.1 o) hx)
  refine (wp_inr _).trans_le ((wp_mapA (f := q.component) (T := 1) fun p _ =>
    events_ask (fun q => 𝓛 (.inr q)) (q.partOf p)).trans ?_)
  rw [one_add_one_eq_two, mul_comm]
  gcongr

variable {Γ : Ctx}

namespace CMData
variable {x : Γ.ι → CMData} (hx : Poly Γ x) {p : ∀ i, Matrix (Fin (x i).m) (Fin (x i).m) ℚ}
include hx

private theorem parts :
    Poly Γ fun i => (UnaryNumber.mk (x i).n, (x i).table, (x i).bar, UnaryNumber.mk (x i).m, (x i).G, (x i).mul) := by
  poly

private theorem un_n : PolyU Γ fun i => (x i).n := by poly

private theorem un_m : PolyU Γ fun i => (x i).m := by poly

private theorem poly_S : Poly Γ fun i => ratM (x i).G := by poly

private theorem poly_mul : Poly (Γ.all fun i => Fin (x i).n) fun k => ratM ((x k.1).mul k.2.1) := by poly

private derive_poly lists

/-! ### Heights of the basis, the Gram matrix and the coordinates of a summand -/

variable (pair : ∀ i, IsPair (ratM (x i).G) (integerVectors _) (integerVectors _))
  (mem : ∀ i, p i ∈ BB (ratM (x i).G) (integerVectors _) (integerVectors _))
include pair mem

omit hx in
/-- `P = p Λ` is a summand of `ℤ^m`. -/
private theorem zht_sub (i) : ZHt (5 * leafCount (ratM (x i).G)) (act (p i) (integerVectors _)) := by
  have summand := (pair i).levelTwo.summands.mapsTo (mem i)
  simpa using Pair.IsSummand.zht summand.1 (pair i) summand.2 .refl

/-- The Hermite basis of a summand. -/
private theorem low_basis : Low Γ fun i => (x i).basis (p i) :=
  have hS := poly_S hx
  have hm := hS.enum_of_matrix.card_bd
  Low.transpose ⟨_, by poly, fun i => (zht_sub pair mem i).ht_zBasis⟩

/-- The Gram matrix of `P` is a product of three matrices. -/
private theorem low_gram : Low Γ fun i => (x i).gram (p i) :=
  have hm := (poly_S hx).enum_of_matrix.card_bd
  ((low_basis hx pair mem).transpose.mul (.of_poly (poly_S hx)) hm).mul (low_basis hx pair mem) hm

omit hx in
/-- The rank of `P ⊆ ℤ^m` is at most `m`. -/
private theorem rank_le (i) : finrank ℤ (act (p i) (integerVectors _)) ≤ (x i).m :=
  have : Module.Finite ℤ (ℤ^(x i).m) := .of_fg (pair i).latL.fg
  (Submodule.finrank_mono ((pair i).levelTwo.summands.mapsTo (mem i)).2).trans_eq
    ((Submodule.IsLattice.finrank_of_pi ℚ _).trans (Fintype.card_fin _))

/-- The basis of `P` has at most `m` indices. -/
private theorem resize_rank (hr : PolyEnum Γ fun i => Fin (finrank ℤ (act (p i) (integerVectors _)))) :
    PolyEnum Γ fun i => Fin (finrank ℤ (act (p i) (integerVectors _))) :=
  hr.resize ((poly_S hx).enum_of_matrix.leafCount.of_le fun i => leafCount_finRange_mono (rank_le pair mem i))

omit hx in
private theorem ht_coords (i) : Ht (200 * (((x i).m + 1) ^ 2 * leafCount (ratM (x i).G))) ((x i).coords (p i)) := by
  have basis : Ht _ ((x i).basis (p i)) := (zht_sub pair mem i).ht_zBasis.transpose
  have form := Ht.of_leafCount (ratM (x i).G)
  have dim : (x i).m ≤ leafCount (ratM (x i).G) :=
    (Nat.le_mul_self _).trans (by simpa using card_mul_card_le (ratM (x i).G))
  refine ((((basis.transpose.mul' form).mul' basis).inv.mul' basis.transpose).mul' form).mono ?_
  grw [Fintype.card_fin, Fintype.card_fin, rank_le pair mem i]
  nlinarith [Nat.mul_le_mul_left (x i).m dim, Nat.mul_le_mul_left ((x i).m * (x i).m) dim]

/-- The height of the matrix of the coordinates; here `m²`, the number of the entries of `G`, is at most its length. -/
private theorem low_coords : Low Γ fun i => (x i).coords (p i) := by
  have size := (poly_S hx).leafCount
  refine ⟨_, ((PBd.const 200).mul (((PBd.const 4).mul size).mul size)), fun i => (ht_coords pair mem i).mono ?_⟩
  have cells : (x i).m * (x i).m ≤ leafCount (ratM (x i).G) := by simpa using card_mul_card_le (ratM (x i).G)
  have pos : 1 ≤ leafCount (ratM (x i).G) := BinaryTree.size_pos _
  have dim := (Nat.le_mul_self _).trans cells
  gcongr
  nlinarith

/-- `P`, its basis, the Gram matrix and the coordinates are computed in turn. -/
private theorem poly_basis_coords (hp : Poly Γ p) :
    Poly Γ fun i => (x i).frame (p i) := by
  have hS := poly_S hx
  have zero := Poly.pi_zero hS.enum_of_matrix (.const (0 : ℚ))
  have hP : Poly Γ fun i => act (p i) (integerVectors _) :=
    .resize_small (by poly) (.subgroup zero (.qdim zero) (by poly) (by poly)) (zht_sub pair mem)
  have hr := resize_rank hx pair mem (hP.enum_zrank zero)
  have hB : Poly Γ fun i => (x i).basis (p i) := (low_basis hx pair mem).resize (.const 1) hS.enum_of_matrix hr
    (.transpose hS.enum_of_matrix hP.zBasis.matrix_of hr)
  have hG : Poly Γ fun i => (x i).gram (p i) := (low_gram hx pair mem).resize (.const 1) hr hr (by poly [gram])
  exact hB.mk (hG.mk ((low_coords hx pair mem).resize (.const 1) hr hS.enum_of_matrix (by poly [coords])))

variable (hb : Poly Γ fun i => (x i).frame (p i))
include hb

/-- The indices of the basis are those of the rows of the matrix of the coordinates. -/
private theorem enum_rank : PolyEnum Γ fun i => Fin (finrank ℤ (act (p i) (integerVectors _))) :=
  resize_rank hx pair mem hb.snd.snd.enum_of_matrix

/-- The matrices of the multiplications on `P` have one height. -/
private theorem small_action : Small Γ (fun i => Fin (x i).n → Matrix (Fin (finrank ℤ (act (p i) (integerVectors _))))
    (Fin (finrank ℤ (act (p i) (integerVectors _)))) ℚ) fun i f =>
      f = fun k => (x i).coords (p i) * ratM ((x i).mul k) * (x i).basis (p i) := by
  obtain ⟨_, ha, left⟩ := low_coords hx pair mem
  obtain ⟨_, ha', right⟩ := low_basis hx pair mem
  have height := (((ha.add (parts hx).snd.snd.snd.snd.snd.leafCount).add (un_m hx).bd).add ha').add (un_m hx).bd
  have hr := enum_rank hx pair mem hb
  refine ((Small.matrix hr hr (.rat height height)).pi (parts hx).snd.fst.enum_of_fun).mono ?_
  rintro i _ rfl k a b
  have factor : Ht (leafCount (x i).mul) (ratM ((x i).mul k)) :=
    (Ht.intCast (abs_entry_le_leafCount _)).mono (leafCount_apply_le (x i).mul k)
  have product := ((left i).mul' factor).mul' (right i)
  exact ⟨product.den_le a b, product.abs_le a b⟩

private theorem poly_action :
    Poly Γ fun i k => (x i).coords (p i) * ratM ((x i).mul k) * (x i).basis (p i) :=
  have left := (Poly.const 1).matrix_mul (poly_S hx).enum_of_matrix.weaken hb.snd.snd.weaken (poly_mul hx)
  have whole := (Poly.const 1).matrix_mul (enum_rank hx pair mem hb).weaken left hb.fst.weaken
  (Poly.lam (parts hx).snd.fst.enum_of_fun whole).resize_small (small_action hx pair mem hb) fun _ => rfl

private theorem poly_part : Poly Γ fun i => (x i).partOf (p i) :=
  have hr := enum_rank hx pair mem hb
  have hmul : Poly Γ fun i => ((x i).partOf (p i)).mul := (poly_action hx pair mem hb).fun_map
    (φ := fun _ (A : Matrix _ _ ℚ) => A.map Rat.num) (Poly.var.matrix_map Poly.var.rat_num)
  ((un_n hx).mk ((parts hx).snd.fst.mk ((parts hx).snd.snd.fst.mk (hr.un.mk
    ((hb.snd.fst.matrix_map Poly.var.rat_num).mk hmul))))).of_enc fun _ => rfl

omit pair mem in
/-- The height of an answer: an isomorphism of `P` onto the standard `A`-lattice is an isometry for the trace form. -/
private theorem exists_ht_answer (valid : ∀ i, lsTask.Valid ((x i).partOf (p i))) :
    ∃ m, PBd Γ m ∧ ∀ i o, lsTask.Ok ((x i).partOf (p i)) o → Ht (m i) (o.getD 0) := by
  have form : Poly Γ fun i => ratM ((x i).partOf (p i)).G :=
    (hb.snd.fst.matrix_map Poly.var.rat_num).matrix_map Poly.var.rat_intCast
  have traceGram : Poly Γ fun i => ratM (LS.gramOf (x i).table (x i).bar) :=
    (LS.poly_gramOf (parts hx).snd.fst (parts hx).snd.snd.fst).matrix_intCast
  refine ⟨_, ((PBd.const 4).mul traceGram.leafCount).add form.leafCount, fun i o ok => ?_⟩
  obtain ⟨A, _, bar, b, ρ, gives⟩ := valid i
  obtain _ | φ := o
  · exact ht_rat.2 ⟨1, one_pos, Nat.one_le_two_pow, fun _ _ => ⟨⟨0, by simp⟩, by simp⟩⟩
  · have iso := ((ok A bar b ρ gives).1 φ rfl).isometry
    obtain ⟨ψ, left, right⟩ := iso.exists_inv gives.lattice.posDef
    have traces : (traceForm bar b).PosDef := (iso.inv left right).form.subst (posDef_conj gives.lattice.posDef right)
    simpa [gives.traceForm_eq] using iso.ht traces .refl .refl

end CMData

open CMData

/-- The steps after the computation of `2𝔯`. -/
private noncomputable def rest (q : CMQuery) (x : HullOut (Fin q.m)) :
    Alg (Gen ⊞ lsSig) (Matrix (Fin q.u × Fin q.n) (Fin q.m) ℚ) :=
  (ask (S := anySig) (q.anyCall x)).inr.inl.bind fun g => (Alg.step [39, 8, 2] (halves g)).bind fun h =>
    (Alg.step [39, 8, 3] (h.scanl splitBy [])).bind fun lists =>
      (mapA (lists.getLastD []) q.component).inr.bind fun f => .step [39, 8, 6] (of fun k j => f.getD k.1 0 k.2 j)

/-- The blocks of the output are zero or outputs for the components. -/
private theorem out_rest {q : CMQuery} (valid : standardTask.Valid q) {x}
    (ok : HullOk (ratM q.G) (integerVectors _) (integerVectors _) x)
    {c c' c'' : ℕ} {M} (out : (rest q x).Out (((hullTask.small c).add (anyTask.small c')).add (lsTask.small c'')) M)
    (k : Fin q.u × Fin q.n) : ∃ A, (A = 0 ∨ ∃ p ∈ BBE (ratM q.G) (integerVectors _) (integerVectors _) (endStr q.lists),
      (q.component p).Out (lsTask.small c'') A) ∧ ∀ j, M k j = A k.2 j := by
  simp only [rest, out_bind, out_step, exists_eq_left] at out
  obtain ⟨g, group, f, found, rfl⟩ := out
  rw [last_scanl] at found
  refine ⟨f.getD k.1 0, ?_, fun _ => rfl⟩
  obtain ⟨same, members⟩ := List.forall₂_iff_get.1 (out_mapA (out_inr.1 found))
  obtain lt | le := lt_or_ge k.1.1 f.length
  · refine .inr ⟨_, (mem_splitProj (hullIn valid).pair (single_lists _)
      (out_inr.1 (out_inl.1 group) (anyIn valid ok)).1 _ (List.get_mem _ ⟨k.1, same ▸ lt⟩)).1, ?_⟩
    exact List.getD_eq_getElem _ _ lt ▸ members _ (same ▸ lt) lt
  · exact .inl (List.getD_eq_default _ _ le)

section
variable {q : Γ.ι → CMQuery} (hq : Poly Γ q) (valid : ∀ i, standardTask.Valid (q i))
include hq

private theorem poly_data : Poly Γ fun i => (q i).toCMData := by poly

private theorem poly_half : Poly Γ fun i => (q i).ε / 2 := by poly

private theorem enum_rows : PolyEnum Γ fun i => Fin (q i).u × Fin (q i).n := by poly

include valid

private theorem feas_component (c : ℕ) {p : ∀ i, Matrix (Fin (q i).m) (Fin (q i).m) ℚ} (hp : Poly Γ p)
    (mem : ∀ i, p i ∈ BBE (ratM (q i).G) (integerVectors _) (integerVectors _) (endStr (q i).lists)) :
    Feas Γ (fun _ => lsTask.small c) fun i => (q i).component (p i) := by
  have hx := poly_data hq
  have pair i := (hullIn (valid i)).pair
  have hn := (CMData.parts hx).snd.fst.enum_of_fun
  have hm := (poly_S hx).enum_of_matrix
  have good i := valid_part (valid i) (mem i)
  unfold component
  keep basis := poly_basis_coords hx pair (mem · |>.1) hp
  keep call := poly_part hx pair (mem · |>.1) basis
  have hr := enum_rank hx pair (mem · |>.1) basis
  obtain ⟨_, height, ht⟩ := exists_ht_answer hx basis good
  refine .bind (Task.feas_ask call good) (.step _ ?_)
  let Δ := Γ.ext _ fun i => (ask (S := lsSig) ((q i).partOf (p i))).Out (lsTask.small c)
  have answer : Poly Δ fun y => y.2.1.getD 0 := Poly.var.option_getD (Poly.matrix_zero hn hr (.const (0 : ℚ))).weaken
  have lowAnswer : Low Δ fun y => y.2.1.getD 0 := ⟨_, height.weaken, fun y => ht _ _ (y.2.2 (good _)).1⟩
  have lowCoords := (low_coords hx pair (mem · |>.1)).le (Δ := Δ) Ctx.Le.refl.ext
  exact (lowAnswer.mul lowCoords hr.card_bd.weaken).resize (.const 1) hn.weaken hm.weaken
    ((Poly.const 1).matrix_mul hm.weaken answer basis.snd.snd.weaken)

private theorem small_component (c : ℕ) : Small Γ (fun i => Matrix (Fin (q i).n) (Fin (q i).m) ℚ) fun i A =>
    ∃ p ∈ BBE (ratM (q i).G) (integerVectors _) (integerVectors _) (endStr (q i).lists), ((q i).component p).Out
      (lsTask.small c) A := by
  have hS := poly_S (poly_data hq)
  have projections := (small_BB hS (poly_std_like hS).leafCount fun i => (hullIn (valid i)).pair).mono
    (P' := fun i p => p ∈ BBE (ratM (q i).G) (integerVectors _) (integerVectors _)
    (endStr (q i).lists)) fun _ _ h => h.1
  have outputs := (feas_component
    (Γ := Γ.ext _ fun i p => p ∈ BBE (ratM (q i).G) (integerVectors _) (integerVectors _) (endStr (q i).lists))
    (q := fun y => q y.1) hq.weaken (fun y => valid y.1) c .var fun y => y.2.2).small
  exact (projections.bind outputs).mono fun _ _ ⟨p, hp, out⟩ => ⟨p, hp, out⟩

private theorem poly_twoRing : Poly Γ fun i => (2 : ℤ) • rr (integerVectors _) (integerVectors _)
    (endStr (q i).lists) := by
  have hd := poly_data hq
  have hL := poly_std_like (poly_S hd)
  have hΩ := lists.poly hd
  have h0 := poly_zero_like (poly_S hd)
  have lat i : (ℤ^(q i).m).IsLattice ℚ := inferInstance
  exact (poly_zsmul (.const 2) (poly_rr h0 hL hL hΩ lat lat) fun i => (hullIn (valid i)).pair.fg_rr).resize_small
    (small_between_rr h0 hL hL hΩ lat lat) fun _ => ⟨le_rfl, Submodule.smul_le_self_of_tower ..⟩

private theorem feas_rest (c c' c'' : ℕ) {x : ∀ i, HullOut (Fin (q i).m)} (hx : Poly Γ x)
    (hr : Poly Γ fun i => (2 : ℤ) • rr (integerVectors _) (integerVectors _) (endStr (q i).lists))
    (ok : ∀ i, HullOk (ratM (q i).G) (integerVectors _) (integerVectors _) (x i)) :
    Feas Γ (fun _ => ((hullTask.small c).add (anyTask.small c')).add (lsTask.small c'')) fun i => rest (q i) (x i) := by
  have hd := poly_data hq
  have hm : PolyEnum Γ fun i => Fin (q i).m := .fin (un_m hd)
  have hL := poly_std_like (poly_S hd)
  have hΩ := lists.poly hd
  have any i := anyIn (valid i) (ok i)
  have call :=
    AnyQuery.poly_of (x := fun i => (q i).anyCall (x i)) (poly_S hd) hL hΩ (hr.cons .nil) hx.fst hx.snd.snd
      (poly_half hq)
  have group i g (o : (ask (S := anySig) ((q i).anyCall (x i))).inr.inl.Out
    (((hullTask.small c).add (anyTask.small c')).add (lsTask.small c'')) g) := (out_inr.1 (out_inl.1 o) (any i)).1
  have pair i := (hullIn (valid i)).pair
  have zero := Poly.matrix_zero (.fin (un_n hd)) hm (.const (0 : ℚ))
  obtain ⟨_, size, block⟩ := zero.small.or (small_component hq valid c'')
  refine .resize_sure ?_ (.matrix (enum_rows hq) hm (.of_le size fun _ _ => id)) fun i M out k j =>
    have ⟨A, cases, entry⟩ := out_rest (valid i) (ok i) out k
    entry j ▸ (leafCount_entry_le A k.2 j).trans (block i A cases)
  refine .bind (.inl (.inr (Task.feas_ask call any))) (.step_share (poly_halves (poly_S hd).weaken hL.weaken .var
    (fun _ => pair _) (fun _ => single_lists _) fun y => group _ _ y.2.2) fun half => .step_share
    (poly_scanl_splitBy (poly_S hd).weaken⁺ hL.weaken⁺ half (fun _ => pair _) (fun _ => single_lists _)
      fun y => group _ _ y.1.2.2) fun lists => .bind (.inr (.mapA (lists.list_getLastD .nil) ?_)) ?_)
  · refine feas_component hq.weaken⁺ (fun _ => valid _) c'' .var ?_
    rintro ⟨⟨⟨⟨i, g, out⟩, _⟩, _⟩, p, hp⟩
    exact (mem_splitProj (pair i) (single_lists _) (group i g out) p (last_scanl ▸ hp)).1
  · exact .step _ (.matrix_of (.lam (enum_rows hq).weaken⁺
      ((Poly.var.weaken.list_getD Poly.var.fst.fin_val zero.weaken⁺).matrix_app Poly.var.snd)))

set_option linter.auxLemma false in
end

@[poly] theorem feas_standard (c c' c'' : ℕ) {q : Γ.ι → CMQuery} (hq : Poly Γ q)
    (valid : ∀ i, standardTask.Valid (q i)) :
    Feas Γ (fun _ => ((hullTask.small c).add (anyTask.small c')).add (lsTask.small c'')) fun i => standard (q i) := by
  have hd := poly_data hq
  have hm : PolyEnum Γ fun i => Fin (q i).m := .fin (un_m hd)
  have lattice := poly_std_like (poly_S hd)
  have call : Poly Γ fun i => (q i).hullCall := HullQuery.poly_of (poly_S hd) lattice lattice (poly_half hq)
  refine .bind (.inl (.inl (Task.feas_ask call fun i => hullIn (valid i)))) ?_
  delta standard.match_1
  refine .optionCases .var (.pure (Poly.matrix_zero (enum_rows hq) hm (.const (0 : ℚ))).weaken⁺)
    (.step_share (poly_twoRing hq valid).weaken⁺ fun ring => ?_)
  exact feas_rest hq.weaken⁺ (fun _ => valid _) c c' c'' (.weaken .var) ring
    fun ⟨⟨⟨i, _, out⟩, x, e⟩, _⟩ => (out_inl.1 (out_inl.1 out) (hullIn (valid i))).1 x e

end QL.Eight
