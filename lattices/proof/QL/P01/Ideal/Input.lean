/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Ideal.Sampling
public import QL.Quantum.Long.Closings.Given
import QL.Data.ZModule.Vectors
import QL.Poly.Tactic.Reuse.Hold

/-! # Inputs and outputs of `QLStatement/P01/Ideals` -/

public section

namespace QL.NumberFields

open Matrix Machine Long NumberField Module Sampler

/-! ## The field -/

section
variable {n k : ℕ} {K : Type} [Field K] [NumberField K]

theorem eq_conjCount (c : Fin k ≃ Conjugation K) :
    k = conjugationCount K := by simpa [conjCount_eq] using Fintype.card_congr c

namespace IsGiven

variable [GaloisOverReal K] {o : Basis (Fin n) ℤ (𝓞 K)} {c : Fin k ≃ Conjugation K} {x : Tables n k}

theorem count_pos (_ : x.Gives o c) : 1 ≤ k := eq_conjCount c ▸ one_le_conjCount

theorem count_le (_ : x.Gives o c) : k ≤ n := by
  rw [eq_conjCount c, ← Fintype.card_fin n, ← finrank_eq_card_basis o, RingOfIntegers.rank]
  exact conjCount_le

theorem degree_pos (h : x.Gives o c) : 1 ≤ n := h.count_pos.trans h.count_le

end IsGiven

end

section
variable {Γ : Ctx} {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, NumberField (K i)] {k : Γ.ι → ℕ}
  {o : ∀ i, Basis (Fin (finrank ℚ (K i))) ℤ (𝓞 (K i))} {c : ∀ i, Fin (k i) ≃ Conjugation (K i)}
  {tab : ∀ i, Fin (finrank ℚ (K i)) → Matrix (Fin _) (Fin _) ℤ}
  {conj : ∀ i, Fin (k i) → Matrix (Fin _) (Fin _) ℤ} (h : ∀ i, IsGiven (o i) (c i) (tab i) (conj i))
include h

/-- The multiplication table gives the field. -/
private theorem poly_one_of_isGiven (ht : Poly Γ tab) :
    letI := fun i => based (o i); Poly Γ fun i => (1 : K i) := by
  let _ i := based (o i)
  have table (i) : (fun a b l => (o i).repr (o i a * o i b) l) = fun a b l => tab i a l b := by
    ext a b l
    simp [(h i).mul a b, Finsupp.single_apply, -zsmul_eq_mul]
  have dim := ht.enum_of_fun
  exact poly_one_based (Poly.congr (a := fun i a b l => tab i a l b) (.resize (by poly)
    ((ht.leafCount.mul (.const 2)).of_le fun i => leafCount_fun_le_mul (k := 1) fun a =>
      (leafCount_transpose_sq_le (tab i a)).trans_eq (mul_two _).symm)) fun i => (table i).symm)

/-- The matrices give the complex conjugations. -/
private theorem poly_conj_of_isGiven (hc : Poly Γ conj) (hk : PolyU Γ k) :
    letI := fun i => based (o i); (Poly Γ fun i => (1 : K i)) → Poly Γ fun i a => c i a := by
  let _ i := based (o i)
  intro one
  have image (i a j) : (element (o i) fun l => conj i a l j) = (c i a).1 (basisQ (K i) j) := by
    rw [basisQ_apply]
    exact .trans (by simp [element, Int.cast_smul_eq_zsmul]) ((h i).conj a j).symm
  have images : Poly Γ fun i a j => element (o i) fun l => conj i a l j :=
    .lam (by poly) (.lam (by poly) (poly_elt one.weaken⁺ (by poly)))
  refine .resize_small
    (images.share fun images => .lam (.fin hk.weaken) ((images.weaken.app .var).of_enc fun p => ?_))
    (.finPi hk.bd (.of_le (P := fun _ _ => True) (by poly) fun _ c _ => c.leafCount_le)) fun _ _ => trivial
  exact congrArg enc (funext (image p.1.1 p.2.1))

end

@[reducible] noncomputable instance : Presents := ⟨based, fun _ => rfl⟩

namespace FieldInp

variable (F : FieldInp)

theorem family_coords (θ : Conjugation F.K → F.K) : F.family (F.coords θ) = θ := by
  ext1 c
  rw [family, coords, F.c.apply_symm_apply]
  exact elt_coordQ _

theorem aux_auxCoords (x : Aux F.K) : F.aux (F.auxCoords x) = x := by simp [aux, auxCoords, family_coords]

/-- The program holds the field and its complex conjugations. -/
structure Known (Γ : Ctx) (F : Γ.ι → FieldInp) : Prop where
  n : PolyU Γ fun i => (F i).n
  k : PolyU Γ fun i => (F i).k
  one : Poly Γ fun i => (1 : (F i).K)
  conj : Poly Γ fun i a => (F i).c a

local_rules [le, weaken] Known

namespace Known

variable {Γ : Ctx} {F : Γ.ι → FieldInp} (h : Known Γ F)
include h

theorem enum : PolyEnum Γ fun i => Conjugation (F i).K := h.conj.values

theorem rows {m : Γ.ι → ℕ} {B : ∀ i, Matrix (Fin (m i)) (Fin (F i).n) ℚ} (hm : PBd Γ m) (hB : Poly Γ B) :
    Poly Γ fun i => (F i).rows (B i) := by
  refine hB.share ?_
  keep hB
  have row : Poly (Γ.all fun i => Fin (m i)) fun p => (F p.1).rows (B p.1) p.2.1 := poly_elt h.one.weaken (by poly)
  exact .resize_small (.lam hB.enum_of_matrix row) (.finPi hm (hB.enum_of_matrix.small.bind row.small))
    fun _ j => ⟨j, trivial, rfl⟩

@[poly] private theorem coords {θ : ∀ i, Conjugation (F i).K → (F i).K} (hθ : Poly Γ θ) :
    Poly Γ fun i => (F i).coords (θ i) := by
  obtain ⟨hn, hk, -, conj⟩ := h
  poly [FieldInp.coords]

@[poly] private theorem family {v : ∀ i, Fin (F i).k → Fin (F i).n → ℚ} (hv : Poly Γ v) :
    Poly Γ fun i => (F i).family (v i) := by
  have graph : Poly Γ fun i => (List.finRange (F i).k).map fun a => ((F i).c a, NumberFields.element (F i).o (v i a)) :=
    hv.share fun hv => (PolyEnum.fin h.k.weaken).list_map
      ((h.conj.weaken.weaken.app .var).mk (poly_elt h.one.weaken.weaken (hv.weaken.app .var)))
  exact Poly.pairs.1 (graph.congr fun i => by simp [Enumeration.list, FieldInp.family])

derive_poly formCoords

@[poly] theorem auxCoords {x : ∀ i, Aux (F i).K} (hx : Poly Γ x) : Poly Γ fun i => (F i).auxCoords (x i) :=
  (hx.fst.fst.mk (h.coords hx.fst.snd)).mk (hx.snd.fst.mk (h.coords hx.snd.snd))

@[poly] theorem aux {χ : ∀ i, AuxCoords (F i).n (F i).k} (hχ : Poly Γ χ) : Poly Γ fun i => (F i).aux (χ i) :=
  (hχ.fst.fst.mk (h.family hχ.fst.snd)).mk (hχ.snd.fst.mk (h.family hχ.snd.snd))

end Known

end FieldInp

section
variable {ι : Type} (F : ι → FieldInp) {ρ : ι → Type} [∀ i, Enc (ρ i)] (rest : ∀ i, ρ i)

/-- The degree is the length of the multiplication table. -/
theorem degree_of_tables : PolyU (.given fun i => ((F i).x, rest i)) fun i => (F i).n :=
  (Poly.given (x := fun i => ((F i).x, rest i))).fst.fst.enum_of_fun.un

/-- The numbers `n` and `k`, the field and its complex conjugations are formed from the tables once, at the start of the
program. -/
theorem known_of_tables : let Γ := Ctx.given fun i => ((F i).x, rest i)
    Γ.After fun w => FieldInp.Known (Γ.on w) F ∧ Poly (Γ.on w) rest := by
  intro Γ
  have input : Poly Γ fun i => ((F i).x, rest i) := .given
  hold degree := degree_of_tables F rest
  hold count := input.fst.snd.enum_of_fun.un
  hold one := poly_one_of_isGiven (fun i => (F i).gives) input.fst.fst
  hold conj := poly_conj_of_isGiven (fun i => (F i).gives) input.fst.snd count one
  exact .now ⟨⟨degree, count, one, conj⟩, input.snd⟩

end

/-! ## The inputs of the four Las Vegas programs; that of `𝓘₁` is in `QL/P01/Ideal/Long` -/

variable (C₂ : ℕ)

/-- A field for which `C₂` is as in Lemma 29.11 and an ideal. -/
structure IdealInp : Type extends FieldInp where
  B : Matrix (Fin toFieldInp.n) (Fin toFieldInp.n) ℚ
  I : FractionalIdealOf K
  basis : IsIdealBasis I (toFieldInp.rows B)
  dev : Deviation K C₂

/-- Such a field and an ideal of a subfield. -/
structure SubInp : Type extends FieldInp where
  m : ℕ
  (A B : Matrix (Fin m) (Fin toFieldInp.n) ℚ)
  basis : IsSubBasis (toFieldInp.rows B)
  dev : Deviation K C₂

/-- The input of `𝓘₀`. -/
structure AuxInp : Type extends IdealInp C₂ where
  ε : ℚ

variable {C₂}

theorem IdealInp.isSubBasis (p : IdealInp C₂) : IsSubBasis (p.rows p.B) := ⟨_, _, p.number, _, _, p.basis.basisIn⟩

theorem read_idealInp : let Γ := Ctx.given fun p : IdealInp C₂ => (p.x, p.B)
    Γ.After fun w => FieldInp.Known (Γ.on w) IdealInp.toFieldInp ∧ Poly (Γ.on w) fun p => p.rows p.B :=
  (known_of_tables (IdealInp.toFieldInp (C₂ := C₂)) (·.B)).bind fun _ ⟨known, hB⟩ => by
    hold basis := known.rows known.n.bd hB
    exact .now ⟨known, basis⟩

theorem read_subInp : let Γ := Ctx.given fun p : SubInp C₂ => (p.x, p.A, p.B)
    Γ.After fun w => FieldInp.Known (Γ.on w) SubInp.toFieldInp ∧ Poly (Γ.on w) fun p => p.rows p.B :=
  (known_of_tables (SubInp.toFieldInp (C₂ := C₂)) fun p => (p.A, p.B)).bind fun _ ⟨known, hB⟩ => by
    hold basis := known.rows (known.n.bd.of_le fun p => have ⟨_, _, _, _, _, h⟩ := p.basis; h.le) hB.snd
    exact .now ⟨known, basis⟩

theorem read_auxInp : let Γ := Ctx.given fun p : AuxInp C₂ => (p.x, p.B, p.ε)
    Γ.After fun w => FieldInp.Known (Γ.on w) (fun p => p.toFieldInp) ∧ (Poly (Γ.on w) fun p => p.rows p.B) ∧
      Poly (Γ.on w) fun p => p.ε :=
  (known_of_tables (fun p : AuxInp C₂ => p.toFieldInp) fun p => (p.B, p.ε)).bind fun _ ⟨known, rest⟩ => by
    hold basis := known.rows known.n.bd rest.fst
    exact .now ⟨known, basis, rest.snd⟩

end QL.NumberFields
