/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Side.NTRU.Trapdoors
public import QL.Close.Short.FP
import QL.P01.NTRU.Text
import QL.Algebra.Negacyclic.PowerOfTwo
public import QL.Algebra.Negacyclic.Mod

/-! # The line of the trapdoors and the element `g/f` are computed from each other (text after Corollary 13.8) -/

public section

namespace QL.NTRU

open Negacyclic

section
variable {n : ℕ} [NeZero n]

/-- The first member of the pair with the coefficients `z`. -/
private noncomputable def left (z : Fin (n + n) → ℤ) : Negacyclic ℤ n := ofCoefficients fun j => z (j.castAdd n)

/-- The second member. -/
private noncomputable def right (z : Fin (n + n) → ℤ) : Negacyclic ℤ n := ofCoefficients fun j => z (j.natAdd n)

private theorem append_coef (z : Fin (n + n) → ℤ) : Fin.append (left z).coefficients (right z).coefficients = z := by
  rw [left, right, coefficients_ofCoefficients, coefficients_ofCoefficients, Fin.append_castAdd_natAdd]

/-- `(u, v) ↦ v - u y`, by coefficients, over `S`. -/
private noncomputable def defect {S : Type} [CommRing S] (y : Negacyclic S n) : (Fin (n + n) → ℤ) →ₗ[ℤ] Fin n → S :=
  AddMonoidHom.toIntLinearMap (.mk'
    (fun z => (map (Int.castRingHom S) (right z) - map (Int.castRingHom S) (left z) * y).coefficients) fun z z' => by
      have add (c : Fin n → Fin (n + n)) : (ofCoefficients fun j => (z + z') (c j) : Negacyclic ℤ n) =
          ofCoefficients (fun j => z (c j)) + ofCoefficients fun j => z' (c j) := Negacyclic.ext fun _ => by simp
      rw [← map_add, left, right, add, add, map_add, map_add, left, left, right, right]
      congr 1
      ring)

end

namespace ModuleInstance

variable (i : ModuleInstance)

/-- The line consists of the `(u, v) ∈ M_h` with `u g = v f`. -/
private theorem exists_trapdoor : ∃ γ f g, √2 < γ ∧ IsTrapdoor γ i.h f g ∧
    i.x * map (Int.castRingHom ℚ) f = map (Int.castRingHom ℚ) g ∧
    ∀ u v : Negacyclic ℤ (2 ^ i.a), Fin.append u.coefficients v.coefficients ∈ i.L ↔ pair u v ∈ ntru i.h ∧
      u * g = v * f := by
  obtain ⟨γ, f, g, X, hγ, trapdoor, quotient, isLine, mem, coords⟩ := i.trapdoor
  have q_ne := (two_pos.trans_le i.two_le).ne'
  obtain rfl := (eq_line_iff q_ne trapdoor.mem trapdoor.ne_zero).2 ⟨isLine, mem⟩
  exact ⟨γ, f, g, hγ, trapdoor, quotient,
    fun u v => (coords u v).trans (vec_mem_line q_ne trapdoor.mem trapdoor.ne_zero)⟩

private theorem mem_iff (z) : z ∈ i.L ↔ pair (left z) (right z) ∈ ntru i.h ∧
    map (Int.castRingHom ℚ) (right z) = map (Int.castRingHom ℚ) (left z) * i.x := by
  obtain ⟨γ, f, g, hγ, trapdoor, quotient, line⟩ := i.exists_trapdoor
  have inj := map_injective (N := 2 ^ i.a) (f := Int.castRingHom ℚ) Int.cast_injective
  have := (isField_rat (N := 2 ^ i.a) ⟨_, rfl⟩).isDomain
  have f_ne := (map_ne_zero_iff _ inj).2 (trapdoor.left_ne_zero (two_pos.trans_le i.two_le).ne' hγ)
  rw [← append_coef z, line, append_coef, ← inj.eq_iff, map_mul, map_mul, ← quotient, ← mul_assoc,
    mul_left_inj' f_ne, eq_comm]

/-- `x = v/u` for the first vector `(u, v)` of the basis of `L`. -/
private theorem x_eq : let z := (List.ofFn (zgen i.L)).headD 0
    i.x = map (Int.castRingHom ℚ) (right z) * Ring.inverse (map (Int.castRingHom ℚ) (left z)) := by
  intro z
  have inj := map_injective (N := 2 ^ i.a) (f := Int.castRingHom ℚ) Int.cast_injective
  have pos : 0 < Module.finrank ℤ i.L := by
    obtain ⟨γ, f, g, -, trapdoor, -, line⟩ := i.exists_trapdoor
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, (line f g).2 ⟨trapdoor.mem, mul_comm ..⟩⟩, fun zero => ?_⟩
    have both := congrFun (congrArg Subtype.val zero)
    refine trapdoor.ne_zero (funext ?_)
    rintro (_ | _)
    · exact coefficients_eq_zero.1 (funext fun j => (Fin.append_left ..).symm.trans (both (j.castAdd _)))
    · exact coefficients_eq_zero.1 (funext fun j => (Fin.append_right ..).symm.trans (both (j.natAdd _)))
  have first : z = zgen i.L ⟨0, pos⟩ := by simp [z, List.headD_eq_head?_getD, List.head?_eq_getElem?, pos]
  have mem : z ∈ i.L := first ▸ (isBasis_zgen .of_finite).mem _
  have quotient := ((i.mem_iff z).1 mem).2
  have unit : IsUnit (map (Int.castRingHom ℚ) (left z)) := by
    refine ((isField_rat ⟨_, rfl⟩).mul_inv_cancel fun zero => ?_).elim fun _ => .of_mul_eq_one _
    rw [zero, zero_mul] at quotient
    refine (isBasis_zgen (Submodule.FG.of_finite)).indep.ne_zero ⟨0, pos⟩ ?_
    rw [← first, ← append_coef z, (map_eq_zero_iff _ inj).1 zero, (map_eq_zero_iff _ inj).1 quotient]
    exact funext (Fin.addCases (fun _ => (Fin.append_left ..).trans (congrFun (map_zero coefficients) _))
      fun _ => (Fin.append_right ..).trans (congrFun (map_zero coefficients) _))
  rw [quotient, mul_right_comm, Ring.mul_inverse_cancel _ unit, one_mul]

/-- `L` consists of the `(u, v)` with `v - u h ∈ q R` and `v = u x`. -/
private theorem L_eq : i.L = (Submodule.span ℤ (.range fun j => Pi.single j (i.q : ℤ))).comap (defect (lift i.h)) ⊓
    LinearMap.ker (defect i.x) := by
  ext z
  have multiple (w : Fin (2 ^ i.a) → ℤ) :
      w ∈ Submodule.span ℤ (.range fun j => Pi.single j (i.q : ℤ)) ↔ ∀ j, (i.q : ℤ) ∣ w j := by
    simp [Submodule.mem_span_range_iff_exists_fun, funext_iff, Pi.single_apply, Dvd.dvd, Classical.skolem, eq_comm,
      mul_comm]
  have same (u : Negacyclic ℤ (2 ^ i.a)) : map (Int.castRingHom ℤ) u = u := Negacyclic.ext fun _ => by simp
  rw [mem_iff, Submodule.mem_inf, Submodule.mem_comap, multiple, LinearMap.mem_ker]
  refine and_congr ?_ (sub_eq_zero.symm.trans coefficients_eq_zero.symm)
  refine .trans ?_ (reduce_eq_zero_iff _)
  rw [same, same, map_sub, map_mul, reduce_lift, sub_eq_zero]
  rfl

end ModuleInstance

section
variable {Γ : Ctx} {n : Γ.ι → ℕ} [∀ i, NeZero (n i)] {z : ∀ i, Fin (n i + n i) → ℤ} (hn : PolyU Γ n) (hz : Poly Γ z)
include hn hz

private theorem poly_left : Poly Γ fun i => left (z i) := by poly [left]

private theorem poly_right : Poly Γ fun i => right (z i) := by poly [right]

private theorem poly_defect {S : Type} [CommRing S] [Enc S] [PRing fun _ : Γ.ι => S] {y : ∀ i, Negacyclic S (n i)}
    (cast : Poly (Γ.all fun _ => ℤ) fun p => Int.castRingHom S p.2.1) (hy : Poly Γ y) :
    Poly Γ fun i => defect (y i) (z i) :=
  (((poly_right hn hz).cyc_map cast).cyc_add (((poly_left hn hz).cyc_map cast).cyc_mul hy).cyc_neg).cyc_coef.congr
    fun _ => congrArg coefficients (sub_eq_add_neg ..).symm

end

/-- Text after Corollary 13.8: the computation of the line is equivalent to the search NTRU module problem. -/
theorem exists_lineAndElement :
    ∃ᵈ (s : Machine.Source) (s' : Machine.Source) (C : ℕ), LineAndElement s.plain s'.plain C := by
  have element : Poly (.given fun i : ModuleInstance => (i.h, i.L)) (·.x) := by
    have given := Poly.given (x := fun i : ModuleInstance => (i.h, i.L))
    have hn := given.fst.cyc_degree
    have first := given.snd.zgen_list.list_headD given.snd.zsub_zero
    refine first.share fun first => .congr ?_ fun p => p.1.x_eq.symm
    exact (poly_right hn.weaken first).cyc_intCast_rat.cyc_mul
      (poly_left hn.weaken first).cyc_intCast_rat.cyc_rat_inverse
  have line : Poly (.given fun i : ModuleInstance => (i.h, i.x)) (·.L) := by
    have given := Poly.given (x := fun i : ModuleInstance => (i.h, i.x))
    have hn := given.fst.cyc_degree
    have zero := Poly.pi_zero (.fin hn) (.const (0 : ℤ))
    have multiples := zero.zspan_range (g := fun (i : ModuleInstance) j => Pi.single j (i.q : ℤ)) (by poly)
    let Δ := (Ctx.given fun i : ModuleInstance => (i.h, i.x)).all fun i => Fin (2 ^ i.a + 2 ^ i.a) → ℤ
    have modulo : Poly Δ fun p => defect (lift p.1.h) p.2.1 := poly_defect hn.weaken .var .var given.fst.cyc_lift.weaken
    have equal : Poly Δ fun p => defect p.1.x p.2.1 := poly_defect hn.weaken .var Poly.var.rat_intCast given.snd.weaken
    have lattice := Poly.zcomap_int (f := fun i : ModuleInstance => defect (lift i.h)) (PolyEnum.fin (hn.un_add hn))
      multiples modulo fun _ => Submodule.FG.of_finite
    have zero' := Poly.pi_zero (.fin hn) (.const (0 : ℚ))
    have both := Poly.zinf_ker (M' := fun i : ModuleInstance => Fin (2 ^ i.a) → ℚ)
      (f := fun i : ModuleInstance => defect i.x) zero' lattice equal fun _ => Submodule.FG.of_finite
    exact both.congr fun i => i.L_eq.symm
  obtain ⟨s, C, computes⟩ := element.exists_fp
  obtain ⟨s', C', computes'⟩ := line.exists_fp
  exact ⟨s, s', max C C', computes _ (le_max_left ..), computes' _ (le_max_right ..)⟩

end QL.NTRU
