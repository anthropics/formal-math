/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Prepare.Copy
public import QL.P01.Adjoint.Decomposition.Circuit
public import QLStatement.P01.Text.Five.Group
public import QL.P01.Adjoint.Poly.Adapted
public import QL.P01.Stab.Sieve
import QL.Poly.Tactic.Enc.Derive
import QL.P01.Adjoint.Poly.Series
import QL.P01.Adjoint.Poly.Params
import QL.P01.Adjoint.Decomposition.Split
import QL.Quantum.Staged.Long.Nested
import QL.Quantum.Staged.Long.LAlong
import QL.P01.Pair.Prepare.Plain
import QL.Quantum.Staged.Long.CTrial
import QL.Quantum.Staged.Long.Held
import QL.P01.Adjoint.Chains.Params

/-! # The circuit of Theorem 36.3: it is uniform; its stages -/

public section

/-! ## The circuit of Theorem 36.3 is uniform (Step 3 of the proof) -/


namespace QL.Pair

open Matrix Adjoint
open F2 (V)
open scoped Pointwise

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The matrix `1 + X` for the element with the string `a` induces this element. -/
theorem Setup.induces_ofBits {S : Matrix ι ι ℚ} {L N Ω 𝔮} {κ D n : ℕ} (setup : Setup S L N Ω 𝔮 κ)
    {x : Fin D → Matrix ι ι ℚ} {ε : Fin D → ℕ} (adapted : Adapted (rr L N Ω) 𝔮 x ε)
    (len : n = κ * D - dimTwo (rr L N Ω) 𝔮) {a : V n} {g} (e : (setup.code adapted len).symm a = g) :
    1 + ofBits κ x ε a ∈ nn L L ∧ Induces (quot L ((2 : ℤ) ^ κ • N)) (1 + ofBits κ x ε a) (Gam.toAut _ _ _ g) :=
  have mem := adapted.ofBits_mem (κ := κ) a
  ⟨add_mem (fun _ hy => by rwa [one_mulVec]) (setup.mem_L mem),
    fun y y' e' => e ▸ (setup.of_smul_mk mem y y' (by rw [e', add_mulVec, one_mulVec])).symm⟩

private theorem GenQuery.vectors_eq [Enumeration ι] {r D n : ℕ} (q : GenQuery r ι) (x : Fin D → Matrix ι ι ℚ)
    (ε : Fin D → ℕ) (l : List (V n)) :
    q.vectors x ε l = (l.map (ofBits (kap q.Rsq) x ε)).map (vectorsOf q.S q.toInput.e q.toInput.e') := by
  rw [List.map_map]; rfl

private theorem GenQuery.Valid.leafCount_term_le [Enumeration ι] [Enc ι] {r : ℕ} {q : GenQuery r ι} (h : q.Valid)
    {j : ℕ}
    (hj : j ≤ q.μ.length) :
    leafCount (q.term j) ≤ leafCount q.chain := by
  rw [term, ← List.getElem_eq_getD (h := h.length ▸ Nat.lt_succ_of_le hj)]
  exact leafCount_le_of_mem (List.getElem_mem _)

end

section
variable {Γ : Ctx} {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)]
  [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] {r : Γ.ι → ℕ} {q : ∀ i, GenQuery (r i) (ι i)} (hq : Poly Γ q)
  (h : ∀ i, (q i).Valid)
include hq h

/-- Proof of 36.3, Step 3: a basis of `𝔯` is computed; the last term `2𝔯` of the chain bounds its size. -/
theorem GenQuery.poly_ring : Poly Γ fun i => (q i).ring := by
  refine .resize (by poly [poly_zero_like (poly_S hq)]) (((poly_chain hq).leafCount.mul (.const _)).of_le fun i =>
    (leafCount_le_two_smul (h i).pair.fg_rr).trans (Nat.mul_le_mul_right _ ?_))
  rw [← (h i).chain.last]
  exact (h i).leafCount_term_le le_rfl

section
omit [∀ i, Enc.Injective (ι i)]

private theorem GenQuery.poly_term : Poly Γ fun i => (q i).term 0 :=
  ((poly_chain hq).list_getD (.const 0) (poly_zero_like (poly_S hq)).zbot).resize
    ((poly_chain hq).leafCount.of_le fun i => (h i).leafCount_term_le (Nat.zero_le _))

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] hq in
private theorem GenQuery.fg_term (i) : ((q i).term 0).FG := (h i).pair.fg_rr.of_le (h i).chain.le

omit [∀ i, DecidableEq (ι i)] h in
/-- The parts of the input of `Prep` that are not given. -/
private theorem GenQuery.poly_scaled : Poly Γ fun i => ((q i).toInput.Ω, (q i).toInput.v', (q i).toInput.b') := by
  have hκ := kap.polyU (poly_Rsq hq)
  have scaled {c : Γ.ι → ℚ} (hc : Poly Γ c) {y : ∀ i, Fin (r i) → ι i → ℚ} (hy : Poly Γ y) :
      Poly Γ fun i k => c i • y i k :=
    (hy.matrix_of.matrix_smul (c := c) (hc.weaken.rat_mul .var)).rows
  exact ((poly_Ω hq).list_map (f := fun _ => List.toFinset) Poly.var.list_toFinset).mk
    ((scaled (by poly) (poly_v' hq)).mk (scaled (by poly) (poly_b' hq)))

omit [∀ i, DecidableEq (ι i)] h in
private theorem GenQuery.poly_toInput
    (scaled : Poly Γ fun i => ((q i).toInput.Ω, (q i).toInput.v', (q i).toInput.b') := poly_scaled hq) :
    Poly Γ fun i => (q i).toInput :=
  Input.poly_of (poly_S hq) (poly_b hq) scaled.snd.snd scaled.fst (poly_v hq) scaled.snd.fst

end

/-- The Smith normal form for `𝔮₀ ⊆ 𝔯`. -/
theorem GenQuery.poly_smith (ring : Poly Γ fun i => (q i).ring) :
    Poly Γ fun i => smithOf (q i).D (q i).ring ((q i).term 0) :=
  .smithOf (polyU_D hq) ring (poly_term hq h) (fun i => (h i).adaptable)
    ((poly_term hq h).leafCount.of_le fun _ => min_le_left ..)

private theorem GenQuery.bd_height :
    PBd Γ fun i => adaptedHt (q i).D (leafCount (q i).ring + leafCount (q i).chain) := by
  poly [adaptedHt, poly_ring hq h]

omit hq in
private theorem GenQuery.ht_x (i) :
    Ht (adaptedHt (q i).D (leafCount (q i).ring + leafCount (q i).chain)) (flat (q i).x) :=
  (Adaptable.ht_adaptedBasis (ι := ι) (h i).adaptable).mono (adaptedHt_mono (Nat.le_add_right ..))

theorem GenQuery.low_x : Low Γ fun i => flat (q i).x := ⟨_, bd_height hq h, ht_x h⟩

private theorem GenQuery.poly_spans : Poly Γ fun i => (q i).spans := by
  have h0 := poly_zero_like (poly_S hq)
  have index : Poly (Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range (q i).μ.length) fun p => p.2.1 := .var
  have next := (poly_chain hq).weaken.list_getD index.nat_succ h0.zbot.weaken
  exact (poly_μ hq).un_length.list_range.list_map (Poly.spanGens (polyU_D hq).weaken (by poly [term]) next
    (fun p => (h p.1).chain.adaptable (h p.1).pair (h p.1).rank (List.mem_range.1 p.2.2))
    (next.leafCount.of_le fun _ => min_le_left ..) (polyU_D hq).weaken).ofFn_fun

/-! The steps of part 2, for strings that refer to a basis `(x_t)` of `𝔯`; each reads the result of the one before. -/

variable {D n : Γ.ι → ℕ} {x : ∀ i, Fin (D i) → Matrix (ι i) (ι i) ℚ} {ε : ∀ i, Fin (D i) → ℕ}
  (adapted : ∀ i, Adapted (q i).ring ((q i).term 0) (x i) (ε i)) {l : ∀ i, List (V (n i))}
include adapted

omit [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)] [∀ i, Enc.Injective (ι i)] hq in
private theorem GenQuery.ofBits_mem_nn (i) :
    ∀ X ∈ (l i).map (ofBits (kap (q i).Rsq) (x i) (ε i)), X ∈ nn (q i).L (q i).L :=
  List.forall_mem_map.2 fun b _ => (h i).setup.mem_L ((adapted i).ofBits_mem b)

open Classical in
theorem GenQuery.poly_retained (given : Poly Γ fun i => (q i).maps ((q i).vectors (x i) (ε i) (l i)))
    (count : PBd Γ fun i => (l i).length) :
    Poly Γ fun i => ((q i).maps ((q i).vectors (x i) (ε i) (l i))).filter
      (Retains (q i).S (q i).L (endStr (q i).Ω) ((q i).term 0)) := by
  have same i : (q i).maps ((q i).vectors (x i) (ε i) (l i)) = candidates (q i).S (q i).toInput.e (q i).toInput.e'
      ((l i).map (ofBits (kap (q i).Rsq) (x i) (ε i))) := congrArg (q i).maps (vectors_eq ..)
  simp only [same] at given ⊢
  have ok i := (h i).ok
  have : ∀ i, (q i).L.IsLattice ℚ := fun i => (ok i).latL
  have : ∀ i, (q i).M.IsLattice ℚ := fun i => (ok i).latM
  have input := poly_toInput hq
  have retained := Pair.poly_retained (M := fun i => (q i).M) (poly_S hq) (poly_v hq) (low_e input ok)
    (ok · |>.posDef) (low_e' input ok) (poly_L hq) (ok · |>.le_L) (ok · |>.isBasis_e) (ok · |>.isShortBasis_e.reduced)
    (ok · |>.isBasis_e') (ofBits_mem_nn h adapted) (poly_Ω hq) (poly_term hq h) (fg_term h) given
  have isometry := small_isometry (poly_S hq) (h · |>.pair.posDef) (poly_L hq).leafCount (h · |>.pair.latL)
  refine retained.resize_small (isometry.list count) fun i =>
    ⟨(List.length_filter_le ..).trans_eq (by simp [candidates]), fun X hX => ?_⟩
  obtain ⟨g, hg, rfl⟩ := (h i).allIn_partTwo _ X hX
  exact hg.1.1

theorem GenQuery.poly_maps (coords : Poly Γ fun i => coordMap (q i).S (q i).toInput.e)
    (given : Poly Γ fun i => (q i).vectors (x i) (ε i) (l i)) :
    Poly Γ fun i => (q i).maps ((q i).vectors (x i) (ε i) (l i)) := by
  simp only [vectors_eq] at given ⊢
  have ok i := (h i).ok
  have : ∀ i, (q i).L.IsLattice ℚ := fun i => (ok i).latL
  have : ∀ i, (q i).M.IsLattice ℚ := fun i => (ok i).latM
  have input := poly_toInput hq
  exact poly_candidates (M := fun i => (q i).M) (poly_S hq) (poly_v hq) (low_e input ok)
    (ok · |>.posDef) (low_e' input ok) (poly_L hq) (ok · |>.le_L) (ok · |>.isBasis_e) (ok · |>.isShortBasis_e.reduced)
    (ok · |>.isBasis_e') (ofBits_mem_nn h adapted) coords given

theorem GenQuery.poly_vectors (bases : Poly Γ fun i => (q i).bases)
    (coefficients : Poly Γ fun i => gsCoeffs (q i).S (q i).toInput.e) (hD : PBd Γ D) (hx : Poly Γ x) (hε : Poly Γ ε)
    (low : Low Γ fun i => flat (x i)) (len : ∀ i, n i = kap (q i).Rsq * D i - dimTwo (q i).ring ((q i).term 0))
    (hl : Poly Γ l) : Poly Γ fun i => (q i).vectors (x i) (ε i) (l i) := by
  simp only [vectors_eq]
  have ok i := (h i).ok
  have : ∀ i, (q i).L.IsLattice ℚ := fun i => (ok i).latL
  have : ∀ i, (q i).M.IsLattice ℚ := fun i => (ok i).latM
  have input := poly_toInput hq
  have hκ := kap.polyU (poly_Rsq hq)
  have width : PBd Γ n := (hκ.bd.mul hD).of_le fun i => (len i).trans_le (Nat.sub_le ..)
  have element := poly_ofBits (Γ := Γ.ext _ fun i a => a ∈ l i) (poly_zero_like (poly_S hq)).weaken hκ.weaken
    hD.weaken hx.weaken hε.weaken (Poly.var.resize_small (Small.bits width).weaken fun _ => trivial)
    (low.le Ctx.Le.refl.ext) (fun _ => adapted _) (fun p => le_of_lt (h p.1).setup.two_le) fun _ => len _
  obtain ⟨m, hm, height⟩ := low
  exact Pair.poly_vectors (M := fun i => (q i).M) (poly_S hq) (poly_v hq) (Bases.poly_e bases.snd) (low_e input ok)
    (ok · |>.posDef) (low_e' input ok) (poly_L hq) (ok · |>.le_L) (ok · |>.isBasis_e) (ok · |>.isShortBasis_e.reduced)
    (ok · |>.isBasis_e') (ofBits_mem_nn h adapted) coefficients (Bases.poly_planes bases.snd) (hl.list_map element.1)
    ((hκ.bd.add hm).add hD) fun i => List.forall_mem_map.2 fun b _ =>
      (adapted i).ht_ofBits (le_of_lt (h i).setup.two_le) (len i) (height i) b

end

attribute [fields] encGenPar

/-- The input of `q`, with the parameters `P`. -/
abbrev GenPar.on (P : GenPar) {r : ℕ} {ι : Type} (q : GenQuery r ι) : GenQuery r ι :=
  { q with D := P.D, D₂ := P.D₂, μ := P.μ, R₁sq := P.R₁sq, Rsq := P.Rsq }

theorem GenQuery.poly_par {Γ : Ctx} {r : Γ.ι → ℕ} {ι : Γ.ι → Type} [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
    {q : ∀ i, GenQuery (r i) (ι i)} (h : Poly Γ q) : Poly Γ fun i => (q i).par := by poly

/-- Step 3 of the proof: the length `κ D - D₂` of the strings depends only on the parameters. -/
theorem GenPar.un_n {Γ : Ctx} {P : Γ.ι → GenPar} (hP : Poly Γ P) :
    PolyU Γ fun i => kap (P i).Rsq * (P i).D - (P i).D₂ := by poly

theorem GenPar.un_width {Γ : Ctx} {P : Γ.ι → GenPar} (hP : Poly Γ P) {r : Γ.ι → ℕ} (hr : PolyU Γ r) :
    PolyU Γ fun i => if (P i).μ.length = 0 then 1 else dd (r i) (P i).Rsq :=
  .of_le (by poly) (Adjoint.dd.polyU hr (poly_Rsq hP)).un_succ fun i => by split <;> omega

variable {Q : QCtx} {r β : Q.par.ι → ℕ} {P : Q.par.ι → GenPar} {ι : Q.all.ι → Type} [∀ j, Fintype (ι j)]
  [∀ j, DecidableEq (ι j)] [∀ j, Enumeration (ι j)] [∀ j, Enc (ι j)] {q : ∀ j, GenQuery (r (Q.π j)) (ι j)}

/-- A family of inputs `q j` of Theorem 36.3 with the parameters `r`, `β`, `P`. -/
structure GenFamily (β : Q.par.ι → ℕ) (P : Q.par.ι → GenPar) (q : ∀ j, GenQuery (r (Q.π j)) (ι j)) : Prop where
  fine : Q.Fine
  rank : PolyU Q.par r
  bound : PolyU Q.par β
  par : Poly Q.par P
  params : ∀ i, Params (r i) (P i).D (P i).μ (P i).R₁sq (P i).Rsq
  data : Poly Q.all fun j => ((q j).S, (q j).b, (q j).b', (q j).Ω, (q j).v, (q j).v')
  L : Poly Q.all fun j => (q j).L
  N : Poly Q.all fun j => (q j).N
  chain : Poly Q.all fun j => (q j).chain
  valid : ∀ j, ((P (Q.π j)).on (q j)).Valid
  bits : ∀ j, ((P (Q.π j)).on (q j)).Bits (β (Q.π j))

namespace GenFamily

open GenQuery

variable (h : GenFamily β P q)
include h

private theorem short : Poly Q.all fun j => ((q j).S, (q j).b, (q j).b', (q j).Ω, (q j).v, (q j).v') :=
  h.data.resize ((h.fine.ok.pbd h.bound.bd).of_le fun j => (h.bits j).data)

theorem form : Poly Q.all fun j => (q j).S := h.short.fst

theorem basis : Poly Q.all fun j => (q j).b := h.short.snd.fst

theorem query : Poly Q.all fun j => (P (Q.π j)).on (q j) :=
  have rest := h.short.snd.snd
  (((h.fine.ok.poly h.rank).mk (h.fine.ok.poly h.par)).mk (h.form.mk (h.L.mk (h.N.mk (rest.snd.fst.mk (h.chain.mk
    (rest.snd.snd.fst.mk (rest.snd.snd.snd.mk (h.basis.mk rest.fst))))))))).of_enc fun _ => rfl

/-- A further part of the input. -/
theorem weaken {α : Q.all.ι → Type} [∀ j, Enc (α j)] {T : ∀ j, α j → Prop} (small : Small Q.all α T) :
    GenFamily (Q := Q.ext α T) β P fun p => q p.1 :=
  ⟨h.fine.ext small, h.rank, h.bound, h.par, h.params, h.data.weaken, h.L.weaken, h.N.weaken, h.chain.weaken,
    (h.valid ·.1), (h.bits ·.1)⟩

/-- The Hermite forms are read from where they are held. -/
theorem reading [∀ j, Enc.Injective (ι j)]
    (forms : Poly Q.all fun j => (hermiteBasis (q j).L, hermiteBasis (q j).N, (q j).chain.map hermiteBasis)) :
    GenFamily β P q := by
  have zero : Poly Q.all fun j => (0 : ι j → ℚ) := .pi_zero h.form.enum_of_matrix (.const 0)
  have terms := forms.snd.snd.list_map (f := fun j B => ((0 : Matrix (ι j) (ι j) ℚ), B))
    ((poly_zero_like h.form).weaken.mk .var)
  have chain : Poly Q.all fun j => (q j).chain := terms.of_enc fun j => by
    rw [List.map_map, ← congrArg enc (List.map_id (q j).chain)]
    exact enc_map_congr fun _ _ => rfl
  exact { h with
    L := (zero.mk forms.fst).of_enc fun _ => rfl, N := (zero.mk forms.snd.fst).of_enc fun _ => rfl, chain := chain }

/-- The inputs whose parameters have the property `C`. -/
theorem restrict (C : Q.par.ι → Prop) : GenFamily (Q := Q.extPar (fun _ => Unit) fun i _ => C i) (r := fun p => r p.1)
    (fun p => β p.1) (fun p => P p.1) fun p => q p.1 :=
  ⟨h.fine.extPar .., h.rank.weaken, h.bound.weaken, h.par.weaken, (h.params ·.1), h.data.weaken, h.L.weaken,
    h.N.weaken, h.chain.weaken, (h.valid ·.1), (h.bits ·.1)⟩

variable [∀ j, Enc.Injective (ι j)]

/-- The basis `(x_t)` and the numbers `ε_t` are computed from `𝔯` and the Smith normal form, the `X_(j,t)` from the
chain. -/
theorem series (ring : Poly Q.all fun j => ((P (Q.π j)).on (q j)).ring) (form : Poly Q.all fun j =>
      smithOf (P (Q.π j)).D ((P (Q.π j)).on (q j)).ring (((P (Q.π j)).on (q j)).term 0)) : Poly Q.all fun j =>
    (((P (Q.π j)).on (q j)).x, ((P (Q.π j)).on (q j)).ε, ((P (Q.π j)).on (q j)).spans) :=
  have rank := polyU_D h.query
  (Poly.adaptedBasis rank ring (fun j => (h.valid j).adaptable) form).mk
    ((Poly.adaptedEps rank (fun j => (h.valid j).adaptable) form).mk (poly_spans h.query h.valid))

/-- The series associated with the chain is computable in time `poly(β)`, from the basis and the `X_(j,t)`. -/
theorem computable (data : Poly Q.all fun j =>
      (((P (Q.π j)).on (q j)).x, ((P (Q.π j)).on (q j)).ε, ((P (Q.π j)).on (q j)).spans)) :
    Stab.Computable Q (n := fun i => kap (P i).Rsq * (P i).D - (P i).D₂)
    (G := fun j => ((P (Q.π j)).on (q j)).Γ) (fun j => (h.valid j).code) (fun i => Adjoint.len (P i).μ (P i).Rsq)
    (μ := fun i => gens (P i).D (P i).μ) fun j => ((P (Q.π j)).on (q j)).φ := by
  have hq := h.query
  have v := h.valid
  have hY : Poly (Q.all.ext (fun _ => UnaryNumber × UnaryNumber) fun j p => p.1.n < (P (Q.π j)).μ.length ∧ p.2.n <
      (P (Q.π j)).D) fun p =>
      chainGens (P (Q.π p.1)).D ((P (Q.π p.1)).on (q p.1)).term p.2.1.1.n p.2.1.2.n :=
    ((data.snd.snd.weaken.list_getD (PolyU.toPoly (.fst .var)) .nil).list_getD (PolyU.toPoly (.snd .var))
      (poly_zero_like (poly_S hq)).weaken).congr fun p => by simp [GenQuery.spans, chainGens, GenPar.on, p.2.2.1]
  have htY j a (ha : a < (P (Q.π j)).μ.length) := (Adaptable.ht_spanGens (ι := ι)
    ((v j).chain.adaptable (v j).pair (v j).rank ha) (P (Q.π j)).D).mono
      (adaptedHt_mono (((v j).leafCount_term_le ha.le).trans
        (Nat.le_add_left _ (leafCount ((P (Q.π j)).on (q j)).ring))))
  exact computable_chain (κ := fun i => kap (P i).Rsq) (D := fun i => (P i).D) (μ := fun i => (P i).μ)
    (n := fun i => kap (P i).Rsq * (P i).D - (P i).D₂) (fun j => (v j).setup) (fun j => (v j).chain)
    (fun j => (v j).isGens)
    (fun j => (v j).adapted) (fun j => (v j).n_eq) h.fine.ok (poly_zero_like (poly_S hq))
    (kap.polyU (GenPar.poly_Rsq h.par)) (GenPar.polyU_D h.par) (GenPar.un_n h.par) data.fst data.snd.fst
    (GenPar.poly_μ h.par) (fun i m hm => ((h.params i).mem m hm).2) hY
    (bd_height hq v) (ht_x v) fun j a ha => funext (chainGens_eq (c := ((P (Q.π j)).on (q j)).term)) ▸ htY j a ha

end GenFamily

end QL.Pair

/-! ## The circuit of Theorem 36.3 and the decomposition circuit, stage by stage -/

namespace QL

namespace Pair

open Adjoint Stab
open F2 (V)
open scoped Pointwise

section
variable {r D n κ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}
  {Ω : EndStr ι} {𝔮 : Submodule ℤ (Matrix ι ι ℚ)} {x : Fin D → Matrix ι ι ℚ} {ε : Fin D → ℕ}

/-- The operations on the strings are those of `Γ(𝔮)`. -/
theorem Setup.strings_eq (h : Setup S L N Ω 𝔮 κ) (adapted : Adapted (rr L N Ω) 𝔮 x ε)
    (len : n = κ * D - dimTwo (rr L N Ω) 𝔮) : strings κ x ε n = .of (h.code adapted len) := by
  refine congr (congr (congrArg Strings.mk ?_) (funext₂ fun a b => (h.code_mul adapted len a b).symm))
    (funext fun a => (h.code_inv adapted len a).symm)
  rw [← h.of_zero, h.code_of _ _ (zero_mem _)]

variable [Enumeration ι] [Enc ι]

private theorem flatten_places {α β : Type} {l : List α} {M : ℕ} (few : l.length ≤ M) (f : α → β) (p : β → Bool) :
    ((List.range M).map fun k => (l[k]?.toList.map f).filter p).flatten = (l.map f).filter p := by
  conv_rhs => rw [← List.flatMap_range_getElem? few, List.map_flatMap, List.filter_flatMap, List.flatMap_def]

theorem GenQuery.hasLaw_readOut (q : GenQuery r ι) {l : List (V n)} (few : l.length ≤ muSum q.D q.μ q.Rsq) :
    (q.readOut q.bases.2 x ε l).HasLaw (.pure (q.partTwo (l.map (ofBits (kap q.Rsq) x ε)))) := by
  rw [partTwo, isometries, candidates, List.map_map, List.map_map, ← flatten_places few]
  refine (Staged.Yields.given (.givenBy (.appending (fun _ => .given (.given ?_)) _) (.value _))).hasLaw
  rw [List.map_map]
  exact .value _

theorem GenQuery.count_readOut (q : GenQuery r ι) (b) (l : List (V n)) (a : ℕ) :
    (q.readOut b x ε l).circuit.count a = 0 := by
  simp [readOut, Trial.keeping, Trial.leaving, Trial.born, Staged.count, Staged.givenBy, Staged.count_appending_eq_zero]

omit [DecidableEq ι] in
theorem GenQuery.count_prep [Means] [Sines] (q : GenQuery r ι) (β) (D : Input ι r) (a : ℕ) : (q.prep β D).count a = 0 :=
  Input.count_prep ..

theorem GenQuery.count_action (q : GenQuery r ι) (β b) (g : V n) (a : ℕ) : (q.action β b x ε n g).count a = 0 :=
  b.1.count_move ..

omit [Enc ι] in
/-- The lattices are those that their Hermite forms span. -/
private theorem GenQuery.Valid.spannedBy_hermiteBasis {q : GenQuery r ι} (h : q.Valid) : { q with
    L := spannedBy (hermiteBasis q.L), N := spannedBy (hermiteBasis q.N)
    chain := (q.chain.map hermiteBasis).map spannedBy } = q := by
  have terms : (q.chain.map hermiteBasis).map spannedBy = q.chain :=
    List.map_map.trans ((List.map_congr_left fun a ha => span_ofFn_zgen (h.fg_chain a ha)).trans (List.map_id' _))
  rw [terms, spannedBy, spannedBy, span_ofFn_zgen h.pair.latL.fg, span_ofFn_zgen h.pair.latN.fg]

theorem GenQuery.Valid.hasLaw_withBases {q : GenQuery r ι} (valid : q.Valid) {Y : Type} {R} {μ : PMF Y}
    (h : (R q q.bases q.ring).HasLaw μ) : (q.withBases R).HasLaw μ := by
  refine .knowing ?_
  simp only [valid.spannedBy_hermiteBasis]
  refine .knowing (.knowing (.knowing (.knowing (.knowing (.knowing (.knowing (.knowing (.knowing ?_))))))))
  rwa [spannedBy, span_ofFn_zgen valid.pair.fg_rr, Input.bases_reductions]

omit [DecidableEq ι] in
/-- The computation of the bases applies no named circuit. -/
theorem GenQuery.applies_withBases {q : GenQuery r ι} {Y : Type} {R : _ → _ → _ → Trial Y} {a low high : ℕ}
    (h : ∀ L N chain b 𝔯, (R { q with L, N, chain } b 𝔯).circuit.Applies a low high) :
    (q.withBases R).circuit.Applies a low high :=
  Trial.applies_knowing fun (_, _, _) => Trial.applies_knowing fun (_, _, _) =>
    Trial.applies_knowing fun _ => Trial.applies_knowing fun _ =>
    Trial.applies_knowing fun _ => Trial.applies_knowing fun _ => Trial.applies_knowing fun _ =>
    Trial.applies_knowing fun _ => Trial.applies_knowing fun _ => Trial.applies_knowing fun _ => h ..

omit [DecidableEq ι] [Enc ι] in
private theorem GenQuery.chainSum_spans (q : GenQuery r ι) (j : ℕ) {m : ℕ} (z : V m) :
    chainSum q.x (fun j t => (q.spans.getD j []).getD t 0) q.μ.length j z =
      chainSum q.x (chainGens q.D q.term) q.μ.length j z := by
  refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
  unfold chainGen
  split
  · simp [spans, chainGens, *]
  · rfl

open Classical in
/-- What part 2 writes in the place `k`. -/
private noncomputable def GenQuery.place (q : GenQuery r ι) (x : Fin D → Matrix ι ι ℚ) (ε : Fin D → ℕ) (l : List (V n))
    (k : ℕ) : List (Matrix ι ι ℚ) :=
  (q.maps (q.vectors x ε l[k]?.toList)).filter (Retains q.S q.L (endStr q.Ω) (q.term 0))

/-- The circuit of Theorem 32.16 for `Γ(𝔮₀)`, and part 2. -/
private noncomputable def GenQuery.Valid.afterSeries {q : GenQuery r ι} (h : q.Valid) (β : ℕ) :
    Trial (List (Matrix ι ι ℚ)) :=
  ((Strings.of h.code).stabilizer (Adjoint.len q.μ q.Rsq) (fun l z => h.code (q.φ l z)) (decide (q.μ.length = 0))
    (if q.μ.length = 0 then 1 else dd r q.Rsq) (q.action β q.bases q.x q.ε q.n) (q.prep β q.toInput)).bind
    (q.readOut q.bases.2 q.x q.ε)

/-- This is what follows when the bases and the series have been computed. -/
private theorem GenQuery.Valid.generatorsTrial_eq {q : GenQuery r ι} (h : q.Valid) (β : ℕ) :
    ∃ R rest rest', q.generatorsTrial β = q.withBases R ∧
      R q q.bases q.ring = .knowing (smithOf q.D q.ring (q.term 0)) rest ∧
      rest (smithOf q.D q.ring (q.term 0)) = .knowing (q.x, q.ε, q.spans) rest' ∧
      rest' (q.x, q.ε, q.spans) = h.afterSeries β :=
  ⟨_, _, _, rfl, rfl, rfl, by
    simp only [h.setup.strings_eq h.adapted h.n_eq, chainSum_spans, afterSeries, h.code_φ]
    rfl⟩

/-- The circuit of Theorem 36.3 applies `Prep` as often as that of Theorem 32.16, whatever the outcomes are. -/
theorem GenQuery.copies_generatorsTrial [Means] [Sines] [∀ r ν, (smithTask r ν).Method] (q : GenQuery r ι) (β : ℕ) :
    let copies := prepCount (Adjoint.len q.μ q.Rsq) (gens q.D q.μ) (if q.μ.length = 0 then 1 else dd r q.Rsq)
    (q.generatorsTrial β).circuit.Applies prepName copies copies :=
  applies_withBases fun _ _ _ _ _ =>
    Trial.applies_knowing fun _ => Trial.applies_knowing fun (_, _, _) => Trial.applies_before
      (Strings.copies_stabilizer (count_prep ..) (fun _ => count_action ..) ..)
      fun _ => .never (GenQuery.count_readOut ..)

end

variable [Extra] {Q : QCtx} {r β : Q.par.ι → ℕ} {P : Q.par.ι → GenPar} {ι : Q.all.ι → Type} [∀ j, Fintype (ι j)]
  [∀ j, DecidableEq (ι j)] [∀ j, Enumeration (ι j)] [∀ j, Enc (ι j)] [∀ j, Enc.Injective (ι j)]
  {q : ∀ j, GenQuery (r (Q.π j)) (ι j)}

omit [Extra] [∀ j, Enc.Injective (ι j)] in
theorem GenFamily.un_muSum (h : GenFamily β P q) : PolyU Q.par fun i => muSum (P i).D (P i).μ (P i).Rsq :=
  muSum.polyU (GenPar.polyU_D h.par) (GenPar.poly_μ h.par) (fun i x hx => ((h.params i).mem x hx).2)
    (GenPar.poly_Rsq h.par)

omit [Extra] in
theorem GenFamily.bases (h : GenFamily β P q) : Poly Q.all fun j => ((P (Q.π j)).on (q j)).bases :=
  have input := GenQuery.poly_toInput h.query
  input.mk (poly_bases input fun j => (h.valid j).ok)

section
variable (h : GenFamily β P q) {N : Q.par.ι → ℕ} {Y : Q.all.ι → Type} [∀ j, Enc (Y j)] [∀ j, Enc.Injective (Y j)]
  {R : ∀ j, GenQuery (r (Q.π j)) (ι j) → Input (ι j) (r (Q.π j)) × Bases (ι j) (r (Q.π j)) →
    Submodule ℤ (Matrix (ι j) (ι j) ℚ) → Trial (Y j)}
  (rest : ∀ {Γ : Ctx} (j : Γ.ι → Q.all.ι),
    let Q' : QCtx := { par := Q.par, all := Γ, π p := Q.π (j p) }
    let x p := (P (Q.π (j p))).on (q (j p))
    GenFamily (Q := Q') β P (fun p => q (j p)) → Poly Γ (fun p => (x p).bases) → Poly Γ (fun p => (x p).ring) →
    CTrial Q' N (fun _ => 0) fun p => R (j p) (x p) (x p).bases (x p).ring)
include h rest

section
omit [∀ j, Enc.Injective (Y j)]

/-- The records from `(e_i)` and `(e'_i)` on. -/
private theorem GenFamily.fromBases (input : Poly Q.all fun j => ((P (Q.π j)).on (q j)).toInput)
    (bases : Poly Q.all fun j => let x := (P (Q.π j)).on (q j); (x.toInput.e, x.toInput.e')) :
    CTrial Q N (fun _ => 0) fun j => let x := (P (Q.π j)).on (q j)
      .knowing (x.toInput.e, x.toInput.e') fun b => .knowing (planes x.S b.2) fun p =>
        .knowing (forms x.S b.1) fun G => .knowing (hermiteBasis x.ring) fun 𝔯 =>
          R j x (x.toInput, ⟨b.1, p, G⟩) (spannedBy 𝔯) := by
  refine .knowing_share h.fine bases fun small bases => ?_
  have first := h.weaken small
  have planes := poly_planes_e' input.weaken (fun j => (first.valid j).ok) bases.snd
  have matrices := poly_forms_e input.weaken (fun j => (first.valid j).ok) bases.fst
  refine .knowing_share first.fine planes fun small planes => ?_
  have second := first.weaken small
  refine .knowing_share second.fine matrices.weaken fun small matrices => ?_
  have third := second.weaken small
  have held := input.weaken.weaken.weaken.mk (bases.fst.weaken.weaken.mk (planes.weaken.mk matrices))
  have ring := (GenQuery.poly_ring third.query third.valid).zgen_list
  refine .knowing_share third.fine ring fun small ring => ?_
  have last := third.weaken small
  exact (rest _ last (held.weaken.of_enc fun _ => rfl)
    (((poly_zero_like (GenQuery.poly_S last.query)).mk ring).of_enc fun _ => rfl)).congr fun p =>
    congrArg (R _ _ _) (span_ofFn_zgen (last.valid p).pair.fg_rr).symm

/-- The records from the dual of the basis of `M` on. -/
private theorem GenFamily.fromInput (input : Poly Q.all fun j => ((P (Q.π j)).on (q j)).toInput) :
    CTrial Q N (fun _ => 0) fun j => let x := (P (Q.π j)).on (q j); let D := x.toInput
      .knowing D.dual fun u => .knowing (D.flags u) fun F => .knowing (D.coefficients u F) fun μ =>
        .knowing (μ.map reducingRows reducingRows) fun N => .knowing (D.bases u F N) fun b =>
          .knowing (planes x.S b.2) fun p => .knowing (forms x.S b.1) fun G =>
            .knowing (hermiteBasis x.ring) fun 𝔯 => R j x (D, ⟨b.1, p, G⟩) (spannedBy 𝔯) := by
  have ok j := (h.valid j).ok
  refine .knowing_share h.fine (poly_dual input) fun small dual => ?_
  have second := h.weaken small
  refine .knowing_share second.fine (poly_flags input.weaken (ok ·.1) dual) fun small flags => ?_
  have third := second.weaken small
  refine .knowing_share third.fine (poly_coefficients input.weaken⁺ (ok ·.1.1) dual.weaken flags)
    fun small coefficients => ?_
  have fourth := third.weaken small
  refine .knowing_share fourth.fine
    (poly_reductions input.weaken⁺ (ok ·.1.1.1) dual.weaken⁺ flags.weaken coefficients) fun small reductions => ?_
  have fifth := fourth.weaken small
  simp only [Input.bases_reductions]
  exact fifth.fromBases (R := fun p => R p.1.1.1.1) (fun j => rest fun p => (j p).1.1.1.1) input.weaken⁺
    (poly_reduced input.weaken⁺ (ok ·.1.1.1.1) dual.weaken⁺ flags.weaken⁺ reductions)

/-- The Hermite forms, the input of `Prep`, the bases and `𝔯` are computed once; the circuit `R` reads them. -/
theorem GenFamily.withBases : CTrial Q N (fun _ => 0) fun j => ((P (Q.π j)).on (q j)).withBases (R j) := by
  have forms := h.L.zgen_list.mk (h.N.zgen_list.mk (h.chain.list_map (f := fun _ => hermiteBasis) Poly.var.zgen_list))
  refine .knowing_share h.fine forms fun small forms => ?_
  simp only [fun j => (h.valid j).spannedBy_hermiteBasis]
  have first := (h.weaken small).reading forms
  refine .knowing_share first.fine (GenQuery.poly_scaled first.query) fun small scaled => ?_
  have second := first.weaken small
  exact second.fromInput (R := fun p => R p.1.1) (fun j => rest fun p => (j p).1.1)
    (GenQuery.poly_toInput second.query scaled)

end

end

/-- `Prep` and `U`, for strings that refer to a basis `(x_t)` of `𝔯`: Theorem 34.3 applies, and by 35.3 (c) the class
state hides `H`. -/
theorem GenFamily.source [Extra.Had] (h : GenFamily β P q) (bases : Poly Q.all fun j => ((P (Q.π j)).on (q j)).bases)
    {𝔮 : ∀ j, Submodule ℤ (Matrix (ι j) (ι j) ℚ)}
    (setup : ∀ j, Setup (q j).S (q j).L (q j).N (endStr (q j).Ω) (𝔮 j) (kap (P (Q.π j)).Rsq)) {D n : Q.par.ι → ℕ}
    {x : ∀ j, Fin (D (Q.π j)) → Matrix (ι j) (ι j) ℚ} {ε : ∀ j, Fin (D (Q.π j)) → ℕ}
    (adapted : ∀ j, Adapted (rr (q j).L (q j).N (endStr (q j).Ω)) (𝔮 j) (x j) (ε j))
    (len : ∀ j, n (Q.π j) = kap (P (Q.π j)).Rsq * D (Q.π j) - dimTwo (rr (q j).L (q j).N (endStr (q j).Ω)) (𝔮 j))
    (hD : PBd Q.par D) (hx : Poly Q.all x) (hε : Poly Q.all ε)
    (low : Low Q.all fun j => flat (x j)) (he : Stab.Coded Q fun j => (setup j).code (adapted j) (len j)) :
    Source Q (fun j => (setup j).code (adapted j) (len j))
      (fun j => ((P (Q.π j)).on (q j)).action (β (Q.π j)) ((P (Q.π j)).on (q j)).bases (x j) (ε j) (n (Q.π j)))
      (fun j => ((P (Q.π j)).on (q j)).prep (β (Q.π j)) ((P (Q.π j)).on (q j)).toInput)
      (fun j => (setup j).barHom.range)
      fun j => eps₁ (r (Q.π j)) (P (Q.π j)).Rsq := by
  have hQ := h.fine.ok
  have hq := h.query
  have hr := h.rank
  have hR := GenPar.poly_Rsq h.par
  let code j := (setup j).code (adapted j) (len j)
  have input j := (h.valid j).copyInput (h.bits j)
  have bits : PolyU Q.par fun i => prepBits (β i) (P i).Rsq := by unfold prepBits; poly
  have width : Poly Q.par fun i => (aSq (r i) (P i).Rsq : ℚ) := by poly
  have error : Poly Q.par fun i => eps₁ (r i) (P i).Rsq / 2 := by poly
  obtain ⟨state, near⟩ := copy_staged hQ hr bits (Adjoint.dd.polyU hr hR).toPoly (Poly.un_nu hr hR) width
    (GenPar.poly_R₁sq h.par) error bases.fst input
  have one : Poly Q.all fun j => (1 : Matrix (ι j) (ι j) ℚ) := (Poly.const 1).matrix_one
    (GenQuery.poly_S hq).enum_of_matrix
  have mat {a : ∀ p : (Q.on fun j => V (n (Q.π j))).ι, V (n (Q.π p.1))} (ha : Poly _ a) :
      Poly (Q.on _) fun p => 1 + ofBits (kap (P (Q.π p.1)).Rsq) (x p.1) (ε p.1) (a p) :=
    one.weaken.matrix_add (poly_ofBits (poly_zero_like (GenQuery.poly_S hq)).weaken (hQ.poly (kap.polyU hR)).weaken
      (hQ.pbd hD).weaken hx.weaken hε.weaken ha (low.le Ctx.Le.refl.ext) (fun _ => adapted _)
      (fun p => le_of_lt (setup p.1).two_le) fun _ => len _).1
  have induces j {a g} := (setup j).induces_ofBits (adapted j) (len j) (a := a) (g := g)
  have action :=
    acting_move hQ hr bits (Adjoint.dd.polyU hr hR).toPoly (Poly.un_nu hr hR) width (GenPar.poly_R₁sq h.par)
    error bases.fst input bases.snd (C := fun j => V (n (Q.π j)))
    (γ := fun j a => Gam.toAut _ _ _ ((code j).symm a))
    (X := fun j a => 1 + ofBits (kap (P (Q.π j)).Rsq) (x j) (ε j) a)
    (X' := fun j a => 1 + ofBits (kap (P (Q.π j)).Rsq) (x j) (ε j) (code j ((code j).symm a)⁻¹))
    (.bits (hQ.pbd he.len.bd)) (mat .var) (mat he.inv) (fun j a => ⟨(induces j rfl).1, (induces j rfl).1⟩)
    fun j a => ⟨(induces j rfl).2,
      map_inv (Gam.toAut _ _ _) ((code j).symm a) ▸ (induces j (Equiv.symm_apply_apply ..)).2⟩
  refine ⟨⟨_, action, .small h.fine state⟩,
    fun j => ⟨_, _, _, (input j).toReg, (h.valid j).rep (h.bits j) (𝔮 j), (input j).state,
    fun g => ?_, fun a => (near j).1.eq a (), fun l hl => (near j).1.out l () hl,
    (h.valid j).within (h.bits j) (setup j) (near j).2⟩,
    fun j => ⟨GenQuery.count_prep .., fun _ => GenQuery.count_action ..⟩⟩
  have := induces j ((code j).symm_apply_apply g)
  exact (input j).restricts_move this.1 this.2

open Classical in
/-- Part 2, after the `𝗆_ij` have been computed. -/
private theorem GenFamily.places (h : GenFamily β P q) (bases : Poly Q.all fun j => ((P (Q.π j)).on (q j)).bases)
    (data : Poly Q.all fun j => let X := (P (Q.π j)).on (q j); gsCoeffs X.S X.toInput.e)
    {D n : Q.par.ι → ℕ} {x : ∀ j, Fin (D (Q.π j)) → Matrix (ι j) (ι j) ℚ} {ε : ∀ j, Fin (D (Q.π j)) → ℕ}
    (adapted : ∀ j, let X := (P (Q.π j)).on (q j); Adapted X.ring (X.term 0) (x j) (ε j))
    (len : ∀ j, let X := (P (Q.π j)).on (q j); n (Q.π j) = kap X.Rsq * D (Q.π j) - dimTwo X.ring (X.term 0))
    (hD : PBd Q.par D) (hx : Poly Q.all x) (hε : Poly Q.all ε) (low : Low Q.all fun j => flat (x j))
    {l : ∀ j, List (V (n (Q.π j)))} (hl : Poly Q.all l) :
    let X j := (P (Q.π j)).on (q j)
    let test j := Retains (X j).S (X j).L (endStr (X j).Ω) ((X j).term 0)
    let result j := (X j).place (x j) (ε j) (l j)
    let count j := muSum (X j).D (X j).μ (X j).Rsq
    QStg Q False ⊤ (fun j o => o = ((List.range (count j)).map (result j)).flatten) fun j =>
      .givenBy (.appending (fun k _ => .given ((X j).vectors (x j) (ε j) (l j)[k]?.toList) fun v =>
        .given ((X j).maps v) fun h => .writes (fun _ => h.filter (test j)) id) (count j))
        fun retained => .writes (fun _ : Unit => retained.flatten) id := by
  intro X test result count
  let Q' := Q.round fun i => muSum (P i).D (P i).μ (P i).Rsq
  let γ (p : Q'.all.ι) := (l p.1)[p.2.1.n]?.toList
  have ok : Q'.Ok := h.fine.ok.round _
  have member : Poly Q'.all γ := (hl.weaken.list_getElem?_un Poly.var.un_n).option_toList
  have query : Poly Q'.all fun p => X p.1 := h.query.weaken
  have vectors := GenQuery.poly_vectors query (fun p => h.valid _) (fun p => adapted p.1) bases.weaken data.weaken
    (h.fine.ok.pbd hD).weaken hx.weaken hε.weaken (low.le Ctx.Le.refl.ext) (fun p => len p.1) member
  have maps {Γ : Ctx} {ψ} (le : Γ.Le Q'.all ψ) := GenQuery.poly_maps (query.le le) (fun p => h.valid _)
    (fun p => adapted _) ((Bases.poly_forms bases.snd).snd.weaken.le le) (l := fun p => γ (ψ p))
  have kept {Γ : Ctx} {ψ} (le : Γ.Le Q'.all ψ) given := GenQuery.poly_retained (query.le le) (fun p => h.valid _)
    (fun p => adapted _) (l := fun p => γ (ψ p)) given ((PBd.const 1).of_le fun _ => Option.length_toList_le ..)
  have place := QStg.given_share (Q := Q') (rev := True) (P := ⊤) (P' := fun p l => l = result p.1 p.2.1.n)
    (C := fun p v => .given ((X p.1).maps v) fun h => .writes (fun _ : Unit => h.filter (test p.1)) id)
    ok vectors fun held => .given_share (ok.ext vectors.small) (maps Ctx.Le.refl.ext held) fun held' =>
      .value ((ok.ext vectors.small).ext (maps Ctx.Le.refl.ext held).small) (kept Ctx.Le.refl.ext⁺ held')
  have rounds : Small Q.all (fun _ => UnaryNumber) fun j l => l.n < count j :=
    .of_le (h.fine.ok.pbd h.un_muSum.bd) fun _ l hl => (BinaryTree.size_ofUnary l.n).trans_le hl
  have places := QStg.appending (v := result) (D := fun j k _ =>
    .given ((X j).vectors (x j) (ε j) (l j)[k]?.toList) fun v =>
      .given ((X j).maps v) fun h => .writes (fun _ => h.filter (test j)) id) h.fine.ok h.un_muSum
    ((rounds.bind place.tgt.small).mono fun _ _ ⟨l, hl, e⟩ => ⟨⟨l⟩, hl, e⟩) place.weaken
  exact .givenBy places fun held => .value (h.fine.ok.ext places.tgt.small) held.list_flatten

/-- Parts 1 and 2 together: generators of `H`, as strings for a basis `(x_t)` of `𝔯`, become generators of
`O(L; 𝔮₀)`. -/
theorem GenFamily.readOut (h : GenFamily β P q) (bases : Poly Q.all fun j => ((P (Q.π j)).on (q j)).bases)
    {𝔮 : ∀ j, Submodule ℤ (Matrix (ι j) (ι j) ℚ)} (first : ∀ j, 𝔮 j = ((P (Q.π j)).on (q j)).term 0)
    (setup : ∀ j, Setup (q j).S (q j).L (q j).N (endStr (q j).Ω) (𝔮 j) (kap (P (Q.π j)).Rsq)) {D n N : Q.par.ι → ℕ}
    {x : ∀ j, Fin (D (Q.π j)) → Matrix (ι j) (ι j) ℚ} {ε : ∀ j, Fin (D (Q.π j)) → ℕ}
    (adapted : ∀ j, Adapted (rr (q j).L (q j).N (endStr (q j).Ω)) (𝔮 j) (x j) (ε j))
    (len : ∀ j, n (Q.π j) = kap (P (Q.π j)).Rsq * D (Q.π j) - dimTwo (rr (q j).L (q j).N (endStr (q j).Ω)) (𝔮 j))
    (hD : PBd Q.par D) (hx : Poly Q.all x) (hε : Poly Q.all ε) (low : Low Q.all fun j => flat (x j))
    {R : ∀ j, Trial (List (V (n (Q.π j))))} (partOne : CTrial Q N (fun _ => 0) R) {m : Q.all.ι → ℕ} {err : Q.all.ι → ℝ}
    (found : ∀ j, ∃ K, (R j).HasLaw K ∧
      FindsGenerators ((setup j).code (adapted j) (len j)) K (setup j).barHom.range (m j) (err j))
    (small : ∀ j, err j < 1 / 4) (few : ∀ j, m j ≤ muSum (P (Q.π j)).D (P (Q.π j)).μ (P (Q.π j)).Rsq) :
    let whole j := (R j).bind (((P (Q.π j)).on (q j)).readOut ((P (Q.π j)).on (q j)).bases.2 (x j) (ε j))
    CTrial Q N (fun _ => 0) whole ∧ ∀ j, ∃ K, (whole j).HasLaw K ∧ ((P (Q.π j)).on (q j)).ReturnsFew K := by
  refine ⟨partOne.bind ?_, fun j => ?_⟩
  · have known := h.weaken partOne.small
    have ok j := (known.valid j).ok
    have data := poly_gsCoeffs (GenQuery.poly_S known.query) (GenQuery.poly_v known.query)
      (Bases.poly_e bases.snd).weaken (low_e bases.fst.weaken ok) (ok · |>.posDef)
    obtain rfl := funext first
    let X (p : (Q.ext _ fun j => (R j).Occurs).all.ι) := (P (Q.π p.1)).on (q p.1)
    refine CTrial.register (P := fun p o => o = ((List.range (muSum (X p).D (X p).μ (X p).Rsq)).map
      ((X p).place (x p.1) (ε p.1) p.2.1)).flatten) known.fine (.const 0)
      (.given_share known.fine.ok data fun held => ?_)
    exact (known.weaken data.small).places bases.weaken⁺ held (adapted ·.1.1) (len ·.1.1) hD hx.weaken⁺ hε.weaken⁺
      (low.le Ctx.Le.refl.ext⁺) (.weaken .var)
  · obtain ⟨K, law, finds⟩ := found j
    exact ⟨_, law.bind fun l hl => GenQuery.hasLaw_readOut _ ((finds.length l (law.mem_support.2 hl)).trans (few j)),
      (h.valid j).returns (first j) (setup j) (adapted j) (len j) finds (small j) (few j)⟩

private theorem GenFamily.afterSeries [Extra.Had] (h : GenFamily β P q)
    (bases : Poly Q.all fun j => ((P (Q.π j)).on (q j)).bases) (data : Poly Q.all fun j =>
      (((P (Q.π j)).on (q j)).x, ((P (Q.π j)).on (q j)).ε, ((P (Q.π j)).on (q j)).spans)) :
    (CTrial Q (fun i => sz (r i) (P i).D (P i).μ (P i).Rsq) (fun _ => 0)
      fun j => (h.valid j).afterSeries (β (Q.π j))) ∧
    ∀ j, ∃ K, ((h.valid j).afterSeries (β (Q.π j))).HasLaw K ∧ ((P (Q.π j)).on (q j)).ReturnsFew K := by
  have v := h.valid
  have hP := h.par
  have hr := h.rank
  have hx := data.fst
  have hε := data.snd.fst
  have low := GenQuery.low_x h.query v
  have gens_pos i l : 1 ≤ gens (P i).D (P i).μ l := by
    rw [gens, List.getD_eq_getElem?_getD]
    cases e : (P i).μ[l]?
    exacts [(h.params i).one_le_D, ((h.params i).mem _ (List.mem_of_getElem? e)).1]
  have source := h.source bases (D := fun i => (P i).D) (n := fun i => kap (P i).Rsq * (P i).D - (P i).D₂)
    (x := fun j => ((P (Q.π j)).on (q j)).x) (ε := fun j => ((P (Q.π j)).on (q j)).ε) (fun j => (v j).setup)
    (fun j => (v j).adapted) (fun j => (v j).n_eq) (GenPar.polyU_D hP).bd hx hε low (h.computable data).coded
  obtain ⟨-, partOne, output⟩ := sieve_circuit (c := fun i => (P i).μ.length = 0)
    (d := fun i => if (P i).μ.length = 0 then 1 else dd (r i) (P i).Rsq) h.fine (h.computable data) (by poly)
    (GenPar.un_width hP hr)
    (fun i => by have := nine_le_dd (h.params i).one_le_r (h.params i).one_le_R; split <;> omega)
    (fun i l _ => gens_pos i l) source (fun j => (v j).series.1) fun j => (v j).case
  obtain ⟨whole, returns⟩ := h.readOut bases (D := fun i => (P i).D)
    (n := fun i => kap (P i).Rsq * (P i).D - (P i).D₂)
    (x := fun j => ((P (Q.π j)).on (q j)).x) (ε := fun j => ((P (Q.π j)).on (q j)).ε) (fun _ => rfl)
    (fun j => (v j).setup) (fun j => (v j).adapted) (fun j => (v j).n_eq) (GenPar.polyU_D hP).bd hx hε low partOne
    output (fun j => (sz_eq_copies ..) ▸ (v j).error_lt) fun _ => le_rfl
  exact ⟨whole.mono (fun i => (sz_eq_copies ..).ge) (.const 0) fun _ => le_rfl, returns⟩

/-- Theorem 36.3 for staged circuits, as later proofs use it (written out: `GeneratorsCircuit`). The size is at most
`𝖲 poly(β)`, the space at most `poly(β)`. -/
theorem circuit [Extra.Had] (h : GenFamily β P q) :
    (CTrial Q (fun i => sz (r i) (P i).D (P i).μ (P i).Rsq) (fun _ => 0)
      fun j => ((P (Q.π j)).on (q j)).generatorsTrial (β (Q.π j))) ∧
    ∀ j, ∃ K, (((P (Q.π j)).on (q j)).generatorsTrial (β (Q.π j))).HasLaw K ∧
      ((P (Q.π j)).on (q j)).ReturnsFew K := by
  choose R rest rest' text inner series parts using fun j => (h.valid j).generatorsTrial_eq (β (Q.π j))
  have ring := GenQuery.poly_ring h.query h.valid
  have data := h.series ring (GenQuery.poly_smith h.query h.valid ring)
  refine ⟨(h.withBases (R := R) fun _ known bases ring => ?_).congr fun j => (text j).symm,
    fun j => ((h.afterSeries h.bases data).2 j).imp fun K hK => ⟨?_, hK.2⟩⟩
  · refine (CTrial.knowing_share known.fine (GenQuery.poly_smith known.query known.valid ring)
      fun small form => ?_).congr fun p => (inner _).symm
    have next := known.weaken small
    exact (CTrial.knowing_share next.fine (next.series ring.weaken form) fun small held =>
      ((next.weaken small).afterSeries bases.weaken⁺ held).1.congr fun p => (parts _).symm).congr
      fun p => (series _).symm
  · rw [text]
    exact (h.valid j).hasLaw_withBases (inner j ▸ .knowing (series j ▸ .knowing ((parts j).symm ▸ hK.1)))

omit [Extra] in
/-- Proof of Corollary 36.5: the output. The size and the space are bounded in `splitting_circuit` and
`splitting_over`, according to the form in which `𝒢` is given. -/
theorem splitting_law {ι : Type} [Fintype ι] [DecidableEq ι] [Enumeration ι] [Enc ι] {S : Matrix ι ι ℚ}
    {L N : Submodule ℤ (ι → ℚ)} {Ω : EndStr ι} {𝒢 : Trial (List (Matrix ι ι ℚ))} {K} {n : ℕ} (hP : IsPair S N L)
    (hΩ : Ω.Single) (law : 𝒢.HasLaw K) (ok : ∀ l ∈ K.support, AllIn l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω)))
    (gen : 3 / 4 ≤ K.prob {l | Generates l (OrthQ S L Ω ((2 : ℤ) • rr L N Ω))}) (few : ∀ l ∈ K.support, l.length ≤ n) :
    ∃ K', (splittingTrial n L 𝒢).HasLaw K' ∧ Splits S L N Ω (K'.map spans) := by
  refine ⟨_, law.bind (ν := fun l => .pure ((splitOut L l).map hermiteBasis)) fun l hl => ?_, ?_⟩
  · have rounds := Trial.HasLaw.fold l splitRound (0, []) n fun s => (sortedImages L s.2).map hermiteBasis
    rw [List.take_of_length_le (few l (law.mem_support.2 hl))] at rounds
    simpa only [snd_foldl_splitRound, splitOut] using rounds
  · have read l : spans ((splitOut L l).map hermiteBasis) = splitOut L l := by
      refine List.map_map.trans ((List.map_congr_left fun P mem => ?_).trans (List.map_id' _))
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ((List.mem_insertionSort _).1 mem)
      exact span_ofFn_zgen (hP.latL.fg.map _)
    convert splitting_spec hP hΩ ok gen using 1
    rw [PMF.map_bind]
    exact congrArg K.bind (funext fun l => (PMF.pure_map ..).trans (congrArg PMF.pure (read l)))

/-- Corollary 36.5, as later proofs use it: for a staged circuit `𝒢` of any size and space and any bound `n` for the
number of matrices that it returns. For a circuit that is given by its gates see `splitting_over`. -/
theorem splitting_circuit {s w n : Q.par.ι → ℕ} {S : ∀ j, Matrix (ι j) (ι j) ℚ} {L N : ∀ j, Submodule ℤ (ι j → ℚ)}
    {Ω : ∀ j, EndStr (ι j)} {𝒢 : ∀ j, Trial (List (Matrix (ι j) (ι j) ℚ))} (h : CTrial Q s w 𝒢) (hn : PolyU Q.par n)
    (hS : Poly Q.all S) (hL : PBd Q.all fun j => leafCount (L j)) {b : ∀ j, Fin (r (Q.π j)) → ι j → ℚ}
    (hb : Poly Q.all b) (basis : ∀ j, IsBasis (b j) (L j) ℚ) (hP : ∀ j, IsPair (S j) (N j) (L j))
    (hΩ : ∀ j, (Ω j).Single)
    (output : ∀ j, ∃ K, (𝒢 j).HasLaw K ∧
      (∀ l ∈ K.support, AllIn l (OrthQ (S j) (L j) (Ω j) ((2 : ℤ) • rr (L j) (N j) (Ω j)))) ∧
      3 / 4 ≤ K.prob {l | Generates l (OrthQ (S j) (L j) (Ω j) ((2 : ℤ) • rr (L j) (N j) (Ω j)))} ∧
      ∀ l ∈ K.support, l.length ≤ n (Q.π j)) :
    (CTrial Q s w fun j => splittingTrial (n (Q.π j)) (L j) (𝒢 j)) ∧
    ∀ j, ∃ K, (splittingTrial (n (Q.π j)) (L j) (𝒢 j)).HasLaw K ∧ Splits (S j) (L j) (N j) (Ω j) (K.map spans) := by
  choose K law ok gen few using output
  refine ⟨h.bind ?_, fun j => splitting_law (hP j) (hΩ j) (law j) (ok j) (gen j) (few j)⟩
  have inside (p : (Q.ext _ fun j => (𝒢 j).Occurs).all.ι) := ok p.1 _ ((law p.1).mem_support.2 p.2.2)
  have state (p : (Q.ext _ fun j => (𝒢 j).Occurs).all.ι) {u v} (e : p.2.1 = u ++ v) :
      SplitState (S p.1) (L p.1) (N p.1) (Ω p.1) (u.foldl splitRound (0, [])) :=
    ⟨u, fun x hx => inside p x (e ▸ List.mem_append_left v hx), rfl⟩
  have pair (p : (Q.ext _ fun j => (𝒢 j).Occurs).all.ι) := hP p.1
  have single (p : (Q.ext _ fun j => (𝒢 j).Occurs).all.ι) := hΩ p.1
  refine CTrial.fold (Q := Q.ext _ fun j => (𝒢 j).Occurs) hn .var ((poly_zero_like hS.weaken).mk .nil)
    (poly_splitRound hS.weaken.weaken hL.weaken.weaken (pair ·.1) (single ·.1) Poly.var.fst ?_ Poly.var.snd ?_)
    ((small_splitState hS.weaken hL.weaken pair single).mono ?_) (h.fine.ext h.small) h.space fun last =>
      poly_splitResult hS.weaken.weaken hL.weaken.weaken (pair ·.1) (single ·.1) last
        (fun p => state p.1 (List.take_append_drop ..).symm) hb.weaken.weaken fun _ => basis _
  · rintro ⟨p, _, _, _, e, reached⟩
    exact (state p e).imp fun _ h => ⟨h.1, reached.trans h.2⟩
  · rintro ⟨p, _, _, _, e, -⟩
    exact List.forall_mem_singleton.2 (inside p _ (by simp [e]))
  · rintro p _ ⟨_, _, e, rfl⟩
    exact state p e

end Pair

end QL
