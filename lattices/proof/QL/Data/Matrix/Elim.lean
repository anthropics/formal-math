/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.ZMod
import QL.Data.Matrix.Det
public import QL.LinAlg.Echelon.Elimination

/-! # Polynomial time: elimination over finite fields, inverses modulo `q` -/

public section

namespace QL.Poly

open Matrix

variable {Γ : Ctx} {m D h q : Γ.ι → ℕ}

section
variable {K : Γ.ι → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, Enc (K i)] [PField K]
  {o : ∀ i, List (Fin (D i) → K i)} {y z : ∀ i, Fin (D i) → K i}
  (h1 : Poly Γ fun i => (1 : K i)) (hK : Small Γ K fun _ _ => True)
include h1 hK

omit [∀ i, DecidableEq (K i)] in
/-- The product of two vectors is as small as any element. -/
private theorem dot_small (hy : Poly Γ y) (hz : Poly Γ z) : Poly Γ fun i => y i ⬝ᵥ z i :=
  (dotProduct h1 hy hz).resize_small hK fun _ => trivial

private theorem eliminate (hV : Small Γ (fun i => Fin (D i) → K i) fun _ _ => True) (ho : Poly Γ o) (hz : Poly Γ z) :
    Poly Γ fun i => Echelon.eliminate (o i) (z i) := by
  have : ∀ i, Enc.Injective (K i) := PRing.inj
  have member : Poly (Γ.ext _ fun i b => b ∈ o i) fun p => p.2.1 := hV.var fun _ _ _ => trivial
  have zero : Poly Γ fun i => (0 : Fin (D i) → K i) := pi_zero hz.enum_of_fun h1.ring_zero
  have pivot : Poly Γ fun i => Echelon.pivot (o i) (z i) := resize_small
    ((ho.list_find? ((dot_small h1.weaken hK.weaken hz.weaken member).ne h1.ring_zero.weaken).decide).option_getD zero)
    hV fun _ => trivial
  have factor := ((dot_small h1.weaken hK.weaken hz.weaken member).ring_mul
    (dot_small h1 hK hz pivot).field_inv.weaken h1.weaken).resize_small hK.weaken fun _ => trivial
  exact list_filter (list_map ho (resize_small (by poly) hV.weaken fun _ => trivial)) (var.ne zero.weaken).decide

/-- Over a field whose elements are small. -/
theorem orthList_field (hD : PolyU Γ D) (ho : Poly Γ o) : Poly Γ fun i => Echelon.orthList (D i) (o i) := by
  have hV : Small Γ (fun i => Fin (D i) → K i) fun _ _ => True := (hK.finPi hD.bd).mono fun _ _ _ _ => trivial
  refine list_reverse <| foldl ho (by poly)
    (eliminate h1.weaken hK.weaken hV.weaken var.fst (var.snd.resize_small hV.weaken fun _ => trivial))
    ((hV.list hD.bd).mono ?_)
  rintro i _ ⟨u, _, _, rfl⟩
  exact ⟨List.length_reverse.ge.trans ((Echelon.isReducedList_orthList u).length_le.trans_eq (Fintype.card_fin _)),
    fun _ _ => trivial⟩

end

section
variable [∀ i, Fact (q i).Prime] {A : ∀ i, Matrix (Fin (m i)) (Fin (D i)) (ZMod (q i))} (hq : Poly Γ q)
  (hD : PolyU Γ D) (hA : Poly Γ A)
include hq hD hA

private theorem orthList_rows : Poly Γ fun i => Echelon.orthList (D i) (List.ofFn (A i)) :=
  orthList_field hq.zmod_one (.zmod hq) hD hA.rows.ofFn_fun

@[poly] theorem zmod_rank : Poly Γ fun i => (A i).rank :=
  (hD.toPoly.nat_sub (orthList_rows hq hD hA).list_length).congr fun i =>
    Nat.sub_eq_of_eq_add' (Echelon.length_orthList_add_rank (A i)).symm

@[poly] theorem kerRows (hh : PolyU Γ h) : Poly Γ fun i => Echelon.kerRows (h i) (A i) := by
  have zero : Poly Γ fun i => (0 : Fin (D i) → ZMod (q i)) := pi_zero (.fin hD) hq.zmod_zero
  have basis := orthList_rows hq hD hA
  refine matrix_of (lam (.fin hh) ?_)
  exact basis.weaken.list_getD var.fin_val zero.weaken⁺

end

variable {ι : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Enumeration (ι i)] [∀ i, Enc (ι i)]
  [∀ i, Enc.Injective (ι i)] {A : ∀ i, Matrix (ι i) (ι i) (ZMod (q i))}

@[poly] theorem zmod_matrix_inv (hq : Poly Γ q) (hA : Poly Γ A) : Poly Γ fun i => (A i)⁻¹ :=
  hA.matrix_inv_of (det hq.zmod_one hA).zmod_inverse

end QL.Poly
