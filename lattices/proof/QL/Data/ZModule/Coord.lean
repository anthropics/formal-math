/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Ring.Basic
public import QL.LinAlg.Canonical.Relations

/-! # Rational vector spaces whose coordinates are computed in polynomial time -/

public section

namespace QL

variable {ι : Type}

/-- The sum of the sizes of the coordinates. -/
@[expose] noncomputable def vals {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] (x : V) : ℕ :=
  ∑ j, leafCount (qcoord x j)

theorem leafCount_qcoord {V : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] (x : V) :
    leafCount (qcoord x) = leafCount (List.finRange (QCoord.dim V)) + vals x := by
  rw [leafCount_fun, vals, Fin.sum_univ_def]
  rfl

private theorem vals_pi {V J : Type} [AddCommGroup V] [Module ℚ V] [QCoord V] [Enumeration J] (x : J → V) :
    vals x = ((Enumeration.list : List J).map fun j => vals (x j)).sum := by
  have by_pairs :=
    (finProdFinEquiv (m := Enumeration.card J) (n := QCoord.dim V)).sum_comp fun p => leafCount (qcoord x p)
  rw [Fintype.sum_prod_type] at by_pairs
  refine by_pairs.symm.trans ?_
  rw [← List.ofFn_get Enumeration.list, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg leafCount (qcoord_pi x a b)

/-- The coordinates of a vector, and the vector from its coordinates, are computed in polynomial time; any vector `x`
shows the space. -/
class PCoord (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (V i)] :
    Prop where
  inj : ∀ i, Enc.Injective (V i)
  coord : Poly (.fam V) fun p => qcoord p.2
  symm : Poly ((Ctx.fam V).all fun p => Fin (QCoord.dim (V p.1)) → ℚ) fun p => (qcoord.symm p.2.1 : V p.1.1)
  vals_le : ∀ i (x : V i), QCoord.dim (V i) ≤ leafCount x ∧ vals x ≤ leafCount x
  le_vals : ∀ i (x y : V i), leafCount y ≤ leafCount x + vals y

section
variable {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (V i)]

instance (priority := low) PCoord.comap {κ : Type} (π : κ → ι) [h : PCoord V] : PCoord fun k => V (π k) where
  inj _ := h.inj _
  coord := (h.coord.comapFam π :)
  symm := (h.symm.comapFam₂ π :)
  vals_le _ := h.vals_le _
  le_vals _ := h.le_vals _

instance : PCoord fun _ : ι => ℚ where
  inj _ := inferInstance
  coord := Poly.fun_const (J := fun _ => Fin 1) .const .famVar
  symm := (Poly.var (α := fun _ => Fin 1 → ℚ)).app (j := fun _ => 0) (.const _)
  vals_le _ y := ⟨BinaryTree.size_pos (enc y), (Fin.sum_univ_one _).le⟩
  le_vals _ _ y := le_add_left (Fin.sum_univ_one fun j => leafCount (qcoord y j)).ge

end

variable {Γ : Ctx} {V : Γ.ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)]
  [∀ i, Enc (V i)] [PCoord V] {x y : ∀ i, V i}

namespace Poly

@[poly] theorem qcoord (hx : Poly Γ x) : Poly Γ fun i => qcoord (x i) :=
  PCoord.coord.callFam (f := fun _ x => QL.qcoord x) (π := id) hx

/-- The coordinates are no longer than their indices and the vector. -/
theorem qcoord_of (hx : Poly Γ x) (hν : PolyEnum Γ fun i => Fin (QCoord.dim (V i))) : Poly Γ fun i => QL.qcoord (x i) :=
  hx.qcoord.resize ((hν.leafCount.add hx.leafCount).of_le fun i =>
    (leafCount_qcoord _).trans_le (Nat.add_le_add_left (PCoord.vals_le i _).2 _))

@[poly] theorem enum_dim (h0 : Poly Γ fun i => (0 : V i)) : PolyEnum Γ fun i => Fin (QCoord.dim (V i)) :=
  h0.qcoord.enum_of_fun

/-- A vector from its coordinates; `x` shows the space. -/
theorem qcoord_symm_of {c : ∀ i, Fin (QCoord.dim (V i)) → ℚ} (hx : Poly Γ x) (hc : Poly Γ c) :
    Poly Γ fun i => (QL.qcoord.symm (c i) : V i) := by
  refine resize ((PCoord.symm (V := V)).callFam₂ (π := id) hx hc) ((hx.leafCount.add hc.leafCount).of_le fun i => ?_)
  refine (PCoord.le_vals i (x i) _).trans (Nat.add_le_add_left ?_ _)
  simpa using (Nat.le_add_left ..).trans_eq (leafCount_qcoord (QL.qcoord.symm (c i) : V i)).symm

@[poly] theorem qcoord_symm {c : ∀ i, Fin (QCoord.dim (V i)) → ℚ} (h0 : Poly Γ fun i => (0 : V i)) (hc : Poly Γ c) :
    Poly Γ fun i => (QL.qcoord.symm (c i) : V i) := h0.qcoord_symm_of hc

theorem of_qcoord (hx : Poly Γ x) (hy : Poly Γ fun i => QL.qcoord (y i)) : Poly Γ y :=
  ((hx.qcoord_symm_of hy).congr fun _ => LinearEquiv.symm_apply_apply ..).resize
    ((hx.leafCount.add hy.leafCount).of_le fun i => (PCoord.le_vals i ..).trans
      (Nat.add_le_add_left ((Nat.le_add_left ..).trans_eq (leafCount_qcoord _).symm) _))

@[poly low] theorem vec_qsmul {q : Γ.ι → ℚ} (hq : Poly Γ q) (hx : Poly Γ x) : Poly Γ fun i => q i • x i :=
  hx.of_qcoord ((hx.qcoord.pi_smul (c := q) (hq.weaken.rat_mul var)).congr fun _ => (map_smul ..).symm)

theorem zNum {d : Γ.ι → ℕ} (hd : Poly Γ d) (hx : Poly Γ x) (hν : Known hx.qcoord.enum_of_fun := by poly) :
    Poly Γ fun i => QL.zNum (d i) (x i) :=
  ((hx.qcoord_of hν).fun_map (φ := fun i q => ((d i : ℚ) * q).num) (by poly) :)

@[poly] theorem zDiv {d : Γ.ι → ℕ} {z : ∀ i, Fin (QCoord.dim (V i)) → ℤ} (h0 : Poly Γ fun i => (0 : V i))
    (hd : Poly Γ d) (hz : Poly Γ z) : Poly Γ fun i => zDiv (V i) (d i) (z i) :=
  h0.qcoord_symm (c := fun i j => (d i : ℚ)⁻¹ * z i j) (hz.fun_map (φ := fun i (a : ℤ) => (d i : ℚ)⁻¹ * a) (by poly))

private theorem qcoord_symm_pi {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)]
    {x : ∀ i, J i → V i} {c : ∀ i, Fin (QCoord.dim (J i → V i)) → ℚ} (hx : Poly Γ x) (hc : Poly Γ c) :
    Poly Γ fun i => (QL.qcoord.symm (c i) : J i → V i) := by
  have entry : Poly (Γ.all J) fun p => x p.1 p.2.1 := by poly
  have indices : PolyEnum (Γ.all J) fun p => Fin (QCoord.dim (V p.1)) := entry.qcoord.enum_of_fun
  have offset : Poly (Γ.all J) fun p => QCoord.dim (V p.1) * ((Enumeration.equiv (J p.1)).symm p.2.1).1 :=
    indices.un.toPoly.nat_mul (enumEquiv_symm hx.enum_of_fun.weaken var)
  have block : Poly (Γ.all J) fun p k => c p.1 (finProdFinEquiv ((Enumeration.equiv _).symm p.2.1, k)) :=
    lam indices (hc.weaken.weaken.app (nat_add var offset.weaken))
  exact lam hx.enum_of_fun (entry.qcoord_symm_of block)

end Poly

instance {V J : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)] [∀ i, QCoord (V i)] [∀ i, Enc (V i)]
    [PCoord V] [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] : PCoord fun i => J i → V i where
  inj i := have := PCoord.inj (V := V) i; inferInstance
  coord := by
    have blocks := (Poly.famVar (β := fun i => J i → V i)).values.list_map (f := fun _ v => List.ofFn (qcoord v))
      (Poly.qcoord .var).ofFn_fun
    refine .of_ofFn (blocks.list_flatten.congr fun p => .symm ?_)
    rw [List.ofFn_mul, List.map_map, ← List.ofFn_get Enumeration.list, List.map_ofFn]
    refine congrArg _ (congrArg _ (funext fun a => congrArg List.ofFn (funext fun b => ?_)))
    exact (congrArg (qcoord p.2) (Fin.ext (by simp [mul_comm, add_comm]))).trans (qcoord_pi p.2 a b)
  symm := Poly.famVar.weaken.qcoord_symm_pi .var
  vals_le i x := by
    rw [vals_pi, leafCount_fun]
    refine ⟨le_add_left ?_, le_add_left (List.sum_le_sum fun j _ => (PCoord.vals_le i _).2)⟩
    change Enumeration.card (J i) * QCoord.dim (V i) ≤ _
    simpa [Enumeration.card] using List.sum_le_sum (l := Enumeration.list) fun j _ => (PCoord.vals_le i (x j)).1
  le_vals i x y := by
    rw [vals_pi, leafCount_fun, leafCount_fun, add_assoc, ← List.sum_map_add]
    exact Nat.add_le_add_left (List.sum_le_sum fun j _ => PCoord.le_vals i _ _) _

end QL
