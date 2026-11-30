/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Stab.Conversion.Find
public import QL.P01.Stab.Conversion.Normal
public import QL.P01.Stab.Conversion.Blocks
import QL.Data.Matrix.Basic
import QL.Quantum.Uniform.Staged.QAll
import QL.Quantum.Stages.Rules.Forms

/-! # The preparation circuits and their uniformity (Sections 32.3 to 32.5) -/

public section

namespace QL.Stab

section

open Crypto Crypto.Quantum Matrix QL.Ket QL.Sieve F2

/-! ## The preparation circuits of Theorem 32.16

A prepared state lives on `R × Z`: the distinguished register `R`, and the qubits `Z` that are not used again. -/

/-! ### One step: copies, and an operation on their distinguished registers -/

section
variable {G G' R R' C Z J : Type} [Group G] [Group G'] [Fintype R] [DecidableEq R] [Fintype R'] [DecidableEq R']
  [Fintype C] [DecidableEq C] [Fintype Z] [DecidableEq Z] [Fintype J] [DecidableEq J]

set_option linter.unusedSectionVars false

/-- The product of the `ψ j`, the distinguished registers first. -/
@[expose] def gather (ψ : J → R × Z → ℂ) : (J → R) × (J → Z) → ℂ := fun x => ∏ j, ψ j (x.1 j, x.2 j)

/-- `S` is applied to the distinguished register; of its result, `R'` is the new distinguished register. -/
@[expose] def onFirst (S : Matrix (R' × C) R ℂ) (ψ : R × Z → ℂ) : R' × (C × Z) → ℂ :=
  fun x => (S *ᵥ fun a => ψ (a, x.2.2)) (x.1, x.2.1)

omit [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z] [DecidableEq J] in
theorem gather_eq (ψ : J → R × Z → ℂ) :
    gather ψ = tensorOfFamily ψ ∘ (Equiv.arrowProdEquivProdArrow J (fun _ => R) fun _ => Z).symm := rfl

theorem nsq_gather {ψ : J → R × Z → ℂ} (h : ∀ j, nsq (ψ j) = 1) : nsq (gather ψ) = 1 := by
  simp [gather_eq, nsq_comp_equiv, h]

/-- The distances of the copies add up. -/
theorem knorm_gather_sub_le {ψ Φ : J → R × Z → ℂ} (hψ : ∀ j, nsq (ψ j) = 1) (hΦ : ∀ j, nsq (Φ j) = 1) :
    knorm (gather ψ - gather Φ) ≤ ∑ j, knorm (ψ j - Φ j) := by
  refine le_trans (le_of_eq ?_) (knorm_tensorOfFamily_sub_le (fun j => (hψ j).le) fun j => (hΦ j).le)
  rw [knorm_eq_sqrt, knorm_eq_sqrt, ← nsq_comp_equiv (Equiv.arrowProdEquivProdArrow ..).symm]; rfl

/-- The errors of the copies add up. -/
theorem Within.gather {G : J → Type} [∀ j, Group (G j)] {Δ : ∀ j, Representation (G j) R} {K : ∀ j, Subgroup (G j)}
    {δ : J → ℝ} {ψ : J → R × Z → ℂ} (h : ∀ j, Within ((Δ j).beside Z) (K j) (δ j) (ψ j)) :
    nsq (gather ψ) = 1 ∧ ∃ Φ : J → R × Z → ℂ, (∀ j, Hides ((Δ j).beside Z) (K j) (Φ j)) ∧
      knorm (gather ψ - gather Φ) ≤ ∑ j, δ j := by
  choose Φ hΦ le using fun j => (h j).near
  exact ⟨nsq_gather fun j => (h j).unit, Φ, hΦ,
    (knorm_gather_sub_le (fun j => (h j).unit) fun j => (hΦ j).nsq_eq).trans (Finset.sum_le_sum fun j _ => le j)⟩

theorem nsq_onFirst {S : Matrix (R' × C) R ℂ} (hS : Sᴴ * S = 1) (ψ : R × Z → ℂ) : nsq (onFirst S ψ) = nsq ψ := by
  calc _ = ∑ z, nsq (S *ᵥ fun a => ψ (a, z)) := by
        simp only [nsq, onFirst, Fintype.sum_prod_type]
        exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    _ = _ := by simp only [nsq_mulVec_of_isometry _ hS]; simp only [nsq, Fintype.sum_prod_type_right]

theorem knorm_onFirst_sub {S : Matrix (R' × C) R ℂ} (hS : Sᴴ * S = 1) (ψ ψ' : R × Z → ℂ) :
    knorm (onFirst S ψ - onFirst S ψ') = knorm (ψ - ψ') := by
  rw [show onFirst S ψ - onFirst S ψ' = onFirst S (ψ - ψ') from funext fun _ => (congrFun (mulVec_sub ..) _).symm,
    knorm_eq_sqrt, nsq_onFirst hS, ← knorm_eq_sqrt]

/-- Two isometries that are within `η` of each other. -/
structure Close (S S' : Matrix R' R ℂ) (η : ℝ) : Prop where
  left : Sᴴ * S = 1
  right : S'ᴴ * S' = 1
  nonneg : 0 ≤ η
  near : ∀ φ, knorm (S *ᵥ φ - S' *ᵥ φ) ≤ η * knorm φ

theorem Close.refl {S : Matrix R' R ℂ} (hS : Sᴴ * S = 1) : Close S S 0 := ⟨hS, hS, le_rfl, by simp [knorm, nsq]⟩

theorem Close.mono {S S' : Matrix R' R ℂ} {η η' : ℝ} (h : Close S S' η) (le : η ≤ η') : Close S S' η' :=
  ⟨h.left, h.right, h.nonneg.trans le, fun φ => (h.near φ).trans (mul_le_mul_of_nonneg_right le (knorm_nonneg φ))⟩

theorem Close.knorm_onFirst_sub_le {S S' : Matrix (R' × C) R ℂ} {η : ℝ} (h : Close S S' η) (ψ : R × Z → ℂ) :
    knorm (onFirst S ψ - onFirst S' ψ) ≤ η * knorm ψ := by
  rw [← knorm_comp_equiv ((Equiv.prodComm ..).trans (Equiv.prodAssoc ..)), ← knorm_comp_equiv (Equiv.prodComm Z R)]
  exact knorm_le_of_slices h.nonneg fun z => h.near fun a => ψ (a, z)

/-- The error of one step: if `S` takes exact copies to within `δ'` of a state that hides `K'`, then it takes the given
copies to within `∑ δ_j + δ'`. -/
theorem Within.step {G : J → Type} [∀ j, Group (G j)] {Δ : ∀ j, Representation (G j) R} {K : ∀ j, Subgroup (G j)}
    {δ : J → ℝ} {ψ : J → R × Z → ℂ} (h : ∀ j, Within ((Δ j).beside Z) (K j) (δ j) (ψ j)) {S : Matrix (R' × C) (J → R) ℂ}
    (hS : Sᴴ * S = 1) {Δ' : Representation G' R'} {K' : Subgroup G'} {δ' : ℝ}
    (conv : ∀ Φ : J → R × Z → ℂ, (∀ j, Hides ((Δ j).beside Z) (K j) (Φ j)) →
      Within (Δ'.beside _) K' δ' (onFirst S (Stab.gather Φ))) :
    Within (Δ'.beside _) K' (∑ j, δ j + δ') (onFirst S (Stab.gather ψ)) := by
  obtain ⟨unit, Φ, hΦ, le⟩ := Within.gather h
  obtain ⟨Φ', hΦ', le'⟩ := (conv Φ hΦ).near
  exact ⟨(nsq_onFirst hS _).trans unit, Φ', hΦ',
    (knorm_sub_le _ (onFirst S (Stab.gather Φ)) _).trans (add_le_add ((knorm_onFirst_sub hS ..).trans_le le) le')⟩

/-- An operation `T` on the distinguished register and then the embedding: it is enough to look at the state before the
embedding (Lemma 32.11). -/
theorem Within.embed {n : ℕ} (e : G ≃ V n) {Δ : Representation G C} {T : Matrix C R ℂ} {ψ : R × Z → ℂ}
    {K : Subgroup G} {δ : ℝ} (h : Within (Δ.beside Z) K δ fun x => (T *ᵥ fun a => ψ (a, x.2)) x.1) :
    Prepares e K δ (onFirst (Stab.embed e Δ * T) ψ) := by
  convert h.map (embed_isometry e _) fun Φ hΦ => (hides_embed e hΦ).within using 1
  · exact (add_zero δ).symm
  ext x
  rw [onFirst, ← mulVec_mulVec, embed_mulVec_apply, embed_mulVec_apply]
  simp [Representation.beside, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

end

/-! ### Conversion along an elementary abelian subquotient -/

variable {G R Z : Type} [Group G] [Fintype R] [DecidableEq R] [Fintype Z] [DecidableEq Z] {n m d : ℕ}

/-- The operations of Proposition 32.9 on `w = m + d` registers with the representation `Δ`, (a) in case (Central) and
(b) in case (General), and the embedding of the controlled representation. -/
@[expose] noncomputable def convertOp (e : G ≃ V n) (central : Bool) (d : ℕ) (φ : V m → G) (Δ : Representation G R) :
    Matrix (V n × Node (m + d) m R) (Fin (m + d) → R) ℂ :=
  embed e (nodeRep m fun _ => Δ) *
    ((if central then centralOp leastRel φ fun _ => Δ else normalOp φ fun _ => Δ) * funMatrix (fresh m))

/-- The state `ψ` is prepared on `m + d` sets of fresh qubits; then `convertOp` is applied. -/
@[expose] noncomputable def convert (e : G ≃ V n) (central : Bool) (d : ℕ) (φ : V m → G) (Δ : Representation G R)
    (ψ : R × Z → ℂ) :
    V n × (Node (m + d) m R × (Fin (m + d) → Z)) → ℂ :=
  onFirst (convertOp e central d φ Δ) (gather fun _ => ψ)

theorem convertOp_isometry (e : G ≃ V n) (central : Bool) (d : ℕ) (φ : V m → G) (Δ : Representation G R) :
    (convertOp e central d φ Δ)ᴴ * convertOp e central d φ Δ = 1 := by
  have u : IsUnitary (if central then centralOp leastRel φ fun _ : Fin (m + d) => Δ else normalOp φ fun _ => Δ) := by
    split
    exacts [isUnitary_centralOp .., isUnitary_normalOp ..]
  exact mul_isometry (embed_isometry ..) (mul_isometry u (funMatrix_isometry fresh_injective))

/-- The further qubits are put beside their registers. -/
private def mix (w m : ℕ) (R Z : Type) : Node w m R × (Fin w → Z) ≃ Node w m (R × Z) where
  toFun x := (x.1.1, fun j => ((x.1.2 j).1, (x.1.2 j).2, x.2 j))
  invFun y := ((y.1, fun j => ((y.2 j).1, (y.2 j).2.1)), fun j => (y.2 j).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem stepError_nonneg {central : Bool} : 0 ≤ stepError central d := by unfold stepError; split <;> positivity

/-- Proof of 32.16, Step 1: the `w` copies are within `w δ_(i+1)` of states that hide `K`, and by Proposition 32.9 the
further operations map these to within `δ` of a state that hides `K A`. -/
theorem Within.convert (e : G ≃ V n) {central : Bool} (hd : 1 ≤ d) {A A' K : Subgroup G} {φ : V m → G}
    (h : IsLayer A A' φ) (hK : A' ≤ K) (hc : central → Central A A' ∧ d = 1) {Δ : Representation G R} {ψ : R × Z → ℂ}
    {δ : ℝ} (hψ : Within (Δ.beside Z) K δ ψ) :
    Prepares e (K ⊔ A) ((m + d : ℕ) * δ + stepError central d) (convert e central d φ Δ ψ) := by
  have : Finite G := .of_equiv _ e.symm
  have := Within.step (G := fun _ : Fin (m + d) => G) (fun _ => hψ) (convertOp_isometry e central d φ Δ)
    (Δ' := regular e) (K' := K ⊔ A) (δ' := stepError central d) fun Φ hΦ => Within.embed e ?_
  · simpa [Stab.convert] using this
  have key : Within (nodeRep m fun _ => Δ.beside Z) (K ⊔ A) (stepError central d) ((if central then
      centralOp leastRel φ fun _ => Δ.beside Z else normalOp φ fun _ => Δ.beside Z) *ᵥ funMatrix (fresh m)
        *ᵥ tensorOfFamily Φ) := by
    unfold stepError
    split
    · obtain ⟨commutes, rfl⟩ := hc ‹_›
      exact (h.hides_centralOp hK commutes (fun _ => (leastRel_eq_iff.1 rfl).1) hΦ).within
    · exact h.within_normalOp hK hd hΦ
  have acts (z : Fin (m + d) → Z) j g : Embeds (·, z j) ((Δ.beside Z).act g) (Δ.act g) := .beside ..
  convert key.regroup (Δ' := (nodeRep m fun _ => Δ).beside _) (mix _ m R Z)
    fun g => Intertwines.submatrix_eq fun z => embeds_nodeRep (acts z) g using 1
  funext x
  have seen : Embeds (padNodes m fun j => (·, x.2 j)) (if central then centralOp leastRel φ fun _ => Δ.beside Z
      else normalOp φ fun _ => Δ.beside Z)ᴴ (if central then centralOp leastRel φ fun _ => Δ
      else normalOp φ fun _ => Δ)ᴴ := by
    split
    exacts [(embeds_centralOp (acts x.2) _ φ).inv (isUnitary_centralOp ..) (isUnitary_centralOp ..),
      (embeds_normalOp (acts x.2) φ).inv (isUnitary_normalOp ..) (isUnitary_normalOp ..)]
  refine .trans ?_ (congrFun (seen.pull _) x.1).symm
  rw [← mulVec_mulVec]
  refine congrFun (congrArg _ ((fresh_mulVec fun j r => Φ j (r, x.2 j)).trans ?_)) _
  exact funext fun a => (congrFun (fresh_mulVec Φ) (mix _ m R Z (a, x.2))).symm

/-! ### The numbers for the circuits `𝒰_ℓ, …, 𝒰_1`, at the height `h = ℓ - i` -/

variable {ℓ d : ℕ} {μ : ℕ → ℕ}

/-- The number of applications of `Prep` in `𝒰_(ℓ-h)`. -/
@[expose] def towerCount (ℓ : ℕ) (μ : ℕ → ℕ) (d h : ℕ) : ℕ := ∏ t ∈ Finset.range h, (μ (ℓ - 1 - t) + d)

/-- The number of applications of `Prep` in the circuit, whose lists have fixed lengths. -/
@[expose] def prepCount (ℓ : ℕ) (μ : ℕ → ℕ) (d : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ℓ, muBar ℓ μ * (1 + muBelow μ j) * towerCount ℓ μ d (ℓ - 1 - j)

/-- `h_i = w_(i+1) h_(i+1)` -/
theorem widths_succ {h : ℕ} (hh : h < ℓ) : widths ℓ μ d (ℓ - (h + 1)) = (μ (ℓ - 1 - h) + d) * widths ℓ μ d (ℓ - h) := by
  rw [widths, Finset.prod_eq_prod_Ico_succ_bot (by omega), show ℓ - (h + 1) + 1 = ℓ - h by omega,
    show ℓ - (h + 1) = ℓ - 1 - h by omega, widths]

theorem widths_anti (hd : 1 ≤ d) {i i' : ℕ} (h : i ≤ i') : widths ℓ μ d i' ≤ widths ℓ μ d i :=
  Finset.prod_le_prod_of_subset_of_one_le (Finset.Ico_subset_Ico_left h) fun _ _ _ => by omega

theorem copies_pos (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) : 0 < copies ℓ μ d := by
  have : 0 < muBar ℓ μ := muBar_pos hℓ
  have : 0 < widths ℓ μ d 1 := Finset.prod_pos fun _ _ => Nat.add_pos_right _ hd
  unfold copies
  positivity

/-- Proof of 32.16, Step 2: `μ̄ ∑ (1 + μ_(<i)) h_i ≤ 𝖲`, as `h_i ≤ h_1`. -/
theorem sum_le_copies (hd : 1 ≤ d) :
    ∑ j ∈ Finset.range ℓ, muBar ℓ μ * (1 + muBelow μ j) * widths ℓ μ d (j + 1) ≤ copies ℓ μ d :=
  sum_lists_le fun _ _ => widths_anti hd (by omega)

theorem towerCount_eq {h : ℕ} (hh : h < ℓ) : towerCount ℓ μ d h = widths ℓ μ d (ℓ - h) := by
  induction h with
  | zero => simp [towerCount, widths]
  | succ h ih => rw [widths_succ (by omega), ← ih (by omega), towerCount, Finset.prod_range_succ_comm, towerCount]

theorem prepCount_le (hd : 1 ≤ d) : prepCount ℓ μ d ≤ copies ℓ μ d :=
  (Finset.sum_congr rfl fun j hj => by
    have := Finset.mem_range.1 hj
    rw [towerCount_eq (by omega), show ℓ - (ℓ - 1 - j) = j + 1 by omega]).trans_le (sum_le_copies hd)

end

/-! ## The operator of `conversion`; the circuits of Sections 32.1 to 32.4 are uniform -/

open Matrix Ket Sieve F2 Staged

section
variable {n μ : ℕ} {G Y : Type} [Group G] [Fintype Y] [DecidableEq Y]
  {e : G ≃ V n} {T : Action (V n) Y} {Δ : Representation G Y}

theorem Action.Is.mat_conversion (h : T.Is e Δ) (c : Bool) (d : ℕ) (φ : V μ → G) :
    (conversion (e 1) c d (fun z => e (φ z)) T).mat = convertOp e c d φ Δ := by
  rw [conversion, mat_seq, mat_seq, mat_seq, mat_cleanBut, Matrix.one_mul,
    (Action.Is.onNode fun _ => h).mat_embedding, mat_map, apply_ite mat, Action.Is.mat_central fun _ => h,
    Action.Is.mat_normal fun _ => h, convertOp, Matrix.mul_assoc]

end

/-! ### The circuits are uniform -/

variable [Extra] {Q Q' : QCtx} {rev : Prop} {Γ R Z : Q.all.ι → Type} [∀ j, Enc (Γ j)] [∀ j, Enc (R j)]
  [∀ j, Enc (Z j)] {P : ∀ j, R j → Prop} {P' : ∀ j, Z j → Prop} {T : ∀ j, Action (Γ j) (R j)} {m w n d : Q.par.ι → ℕ}

/-- The qubits of `y` and the `η_j` are set apart from the registers. -/
private theorem stg_swept [∀ j, Enc.Injective (R j)] (hQ : Q.Ok) (hm : PolyU Q.par m) (hw : PolyU Q.par w)
    (hR : Q.Reg R) :
    QStg Q rev ⊤ ⊤ fun j => swept (w := w (Q.π j)) (μ := m (Q.π j)) (R := R j) :=
  .cleanBut (R := ⊤) (S := ⊤) hQ (by staged) (by staged) (by staged) (fun _ y => (y.2.1, fun k => (y.2.2 k, y.1 k)))
    (by staged) (by staged) (fun _ _ _ => rfl) (by simp)

variable (Q rev P T) in
/-- The circuit for `Δ(g)` is uniform and takes `g` as input; the basis states with `P` occur. -/
structure Acting : Prop where
  ok : Q.Ok
  elt : Q.Reg Γ
  occ : Q.Occ R P
  stg : QStg (Q.reg Γ) rev (fun p => P p.1) (fun p => P p.1) fun p => T p.1 p.2.1

namespace Acting

theorem via (h : Acting Q rev P T) (hQ : Q'.Ok) {φ₀ φ} (H : Q'.Hom Q φ₀ φ) :
    Acting Q' rev (fun j => P (φ j)) fun j => T (φ j) :=
  ⟨hQ, h.elt.le H.all, h.occ.le H.all, h.stg.via (hQ.ext (h.elt.le H.all)) (φ := fun p => ⟨φ p.1, p.2⟩)
    ⟨fun p => H.comm p.1, H.par, H.all.all⟩⟩

theorem weaken (h : Acting Q rev P T) (hZ : Small Q.all Z P') :
    Acting (Q.ext Z P') rev (fun p => P p.1) fun p => T p.1 := h.via (h.ok.ext hZ) (.weaken ..)

theorem weakenPar (h : Acting Q rev P T) {α : Q.par.ι → Type} [∀ i, Enc (α i)] {S : ∀ i, α i → Prop} :
    Acting (Q.extPar α S) rev (fun p => P p.1) fun p => T p.1 := h.via (h.ok.extPar ..) (.weakenPar ..)

theorem oneWay (h : Acting Q True P T) : Acting Q rev P T := ⟨h.ok, h.elt, h.occ, h.stg.oneWay⟩

theorem regular {S : ∀ j, Strings (n (Q.π j))} (h : Strings.Fast Q S) : Acting Q rev ⊤ fun j => (S j).regular := by
  have ⟨hQ, hn, _, mul, inv, undo⟩ := h
  exact ⟨hQ, h.reg, .of_small h.reg, .tidy <| .writes (.bijection (fun p b => (S p.1).mul b p.2.1)
    (fun _ _ => (undo ..).1) fun _ _ => (undo ..).2) [] fun _ _ _ => rfl⟩

variable [∀ j, Enc.Injective (Γ j)]

/-- The element that acts is computed, and uncomputed afterward. -/
theorem given (h : Acting Q rev P T) {g : ∀ j, Γ j} (hg : Poly Q.all g) :
    QStg Q rev P P fun j => given (g j) (T j) := by
  staged

theorem embedding {T : ∀ j, Action (V (n (Q.π j))) (R j)} (h : Acting Q rev P T) (hn : PolyU Q.par n) :
    QStg Q False P (fun j x => P j x.2) fun j => embedding (T j) :=
  have first := ((QStg.step (.walsh h.ok hn)).cleaned.first h.occ).iff (P₁ := fun j x => P j x.2)
    (P₁' := fun j x => P j x.2) (by simp) (by simp)
  have controlled := (QStg.onSnd (P := fun j _ => P j) (P' := fun j _ => P j) h.ok (.of_small h.elt) h.stg).iff
    (P₁ := fun j x => P j x.2) (P₁' := fun j x => P j x.2) (by simp) (by simp)
  (QStg.map h.ok h.occ first.src (fun _ => Prod.snd) ((Poly.zeros (h.ok.poly hn).weaken).mk .var) Poly.var.snd
    (fun _ _ _ => rfl) (fun _ _ => id) nofun).seq (first.seq (controlled.drop.seq
      (((QStg.clean h.ok (.of_small h.elt) fun _ _ _ => rfl).first h.occ).iff (by simp) (by simp))))

variable [∀ j, Enc.Injective (R j)]

omit [∀ j, Enc.Injective (Γ j)] in
theorem beside [∀ j, Enc.Injective (Z j)] (h : Acting Q rev ⊤ T) (hZ : Q.Reg Z) :
    Acting Q rev ⊤ fun j => (T j).beside (Z j) :=
  ⟨h.ok, h.elt, by staged, by staged [Action.beside]⟩

theorem onNode (h : Acting Q rev ⊤ T) (hm : PolyU Q.par m) (hw : PolyU Q.par w) {one : ∀ j, Γ j} (h1 : Poly Q.all one) :
    Acting Q rev ⊤ fun j => .onNode (one j) (m (Q.π j)) fun _ : Fin (w (Q.π j)) => T j :=
  ⟨h.ok, h.elt, by staged, by staged [Action.onNode, Action.byBits, Action.after, stg_swept]⟩

variable (hm : PolyU Q.par m) {φ : ∀ j, V (m (Q.π j)) → Γ j}
  (hφ : Poly (Q.on fun j => V (m (Q.π j))) fun p => φ p.1 p.2.1)

section
variable (h : Acting Q rev ⊤ T)
include h hm hφ

theorem estimate : QStg Q rev ⊤ ⊤ fun j => estimate (T j) (φ j) := by
  staged [Stab.estimate]
  all_goals exact fun _ => mul_eq_one_comm.1 isUnitary_walsh

variable (hw : PolyU Q.par w)
include hw

theorem estimates : QStg Q rev ⊤ ⊤ fun j => estimates (φ j) fun _ : Fin (w (Q.π j)) => T j := by
  have one := h.estimate hm hφ
  staged [Stab.estimates]

theorem central : QStg Q rev ⊤ ⊤ fun j => central (φ j) fun _ : Fin (w (Q.π j)) => T j := by
  have first := h.estimates hm hφ hw
  have relation := QStg.involution (rev := rev) h.ok first.tgt.small
    (f := fun _ x => (x.1 + leastRel fun k => (x.2 k).1, x.2))
    (by staged [Poly.leastRel])
    fun _ _ => by simp [add_assoc, ZModModule.add_self]
  have erased := stg_swept (rev := rev) h.ok hm hw h.occ.small
  exact first.seq (erased.seq ((relation.writes (v := fun _ x => x.1) [false] fun _ _ _ => rfl).seq erased))

end

include hm hφ in
theorem normal [Extra.Had] (h : Acting Q True ⊤ T) (hw : PolyU Q.par w) :
    QStg Q rev ⊤ ⊤ fun j => normal (φ j) fun _ : Fin (w (Q.π j)) => T j := by
  have first := h.estimates hm hφ hw
  staged [Stab.normal, stg_swept, stg_solveIf]

theorem conversion [Extra.Had] {T : ∀ j, Action (V (n (Q.π j))) (R j)} (h : Acting Q True ⊤ T) (hn : PolyU Q.par n)
    (hm : PolyU Q.par m) (hd : PolyU Q.par d) {one : ∀ j, V (n (Q.π j))} (h1 : Poly Q.all one) {c : Q.par.ι → Bool}
    (hc : Poly Q.par c) {φ : ∀ j, V (m (Q.π j)) → V (n (Q.π j))}
    (hφ : Poly (Q.on fun j => V (m (Q.π j))) fun p => φ p.1 p.2.1) :
    QStg Q False ⊤ ⊤ fun j => conversion (one j) (c (Q.π j)) (d (Q.π j)) (φ j) (T j) :=
  have hw := hm.un_add hd
  have middle := QStg.ite hc.eq_true (h.oneWay.central hm hφ hw) (h.normal (rev := False) hm hφ hw)
  have last := (h.onNode hm hw h1).embedding hn
  have erased := QStg.cleanBut (rev := False) (v := fun _ x => (x.1, x.2.1, fun k => (x.2.2 k).1))
    (rest := fun _ x k => (x.2.2 k).2) (R := ⊤) (S := ⊤) h.ok last.tgt (by staged) (by staged)
    (fun _ y => (y.2.1, y.2.2.1, fun k => (y.2.2.2 k, y.1 k))) (by staged) (by staged) (fun _ _ _ => rfl) (by simp)
  (QStg.injection (fun _ x k => (x.2 k).2) (hf := by staged [fresh])).seq (middle.seq (last.seq erased))

end Acting

end QL.Stab
