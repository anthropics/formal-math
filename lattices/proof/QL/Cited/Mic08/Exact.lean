/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.Mic08.Minima
public import QL.Cited.MV13.Time
import QL.Algo.Lattice.Basis.Solve
import QL.Algo.Lattice.Data.Size
import QL.Algo.Lattice.Rat.Frame
import QL.Algo.Lattice.Basis.Babai
import QL.Lattice.Euclid.Short.Minima

/-! # The exact problems in time polynomial in `2^n` and the input length ([MV13]; [Mic08], Theorem 3, Corollaries 4, 5)
-/

public section

namespace QL.Common.Mic08

open Matrix Alg Euclid

variable {d n : ℕ} {B : RatMatrix d n}

/-- A shortest nonzero vector. -/
@[expose] noncomputable def exactSVP (B : RatMatrix d n) : RatVector d := B *ᵥ ratV (Voronoi.shortest (colGram B))

/-- A closest vector. -/
@[expose] noncomputable def exactCVP (B : RatMatrix d n) (t : RatVector d) : RatVector d :=
  B *ᵥ ratV (Voronoi.closest (colGram B) (coords B t))

/-- The oracle that answers with a closest vector. -/
@[expose] noncomputable def cvpOracle (q : RatMatrix d n × RatVector d) : Option (RatVector d) :=
  some (exactCVP q.1 q.2)

/-- Independent vectors that attain the successive minima. -/
@[expose] noncomputable def exactSMP (B : RatMatrix d n) : Fin n → RatVector d := ((smpCvp B).value cvpOracle).getD 0

/-- Independent vectors of norm at most `λ_n`. -/
noncomputable abbrev exactSIVP (B : RatMatrix d n) : Fin n → RatVector d := exactSMP B

/-- A shortest lattice vector outside the span of `G`. -/
@[expose] noncomputable def exactSAP (B : RatMatrix d n) (G : List (RatVector d)) : RatVector d :=
  ((sapCvp (B, G)).value cvpOracle).getD 0

/-! ## Correctness -/

/-- From the coordinates of a shortest vector to the vector. -/
theorem svp_sol_of_isShortest (hB : HasIndependentColumns B) (hn : 1 ≤ n) {x : Fin n → ℤ}
    (h : Voronoi.IsShortest (colGram B) x) :
    (SVPIn n 1 d).IsSolution B (B *ᵥ ratV x) := by
  obtain ⟨ne, least⟩ := h
  refine ⟨mulVec_mem_latP _ _, mt hB.mulVec_ratV_eq_zero.1 ne, ?_⟩
  rw [one_mul]
  refine (hB.le_lam_one_iff hn).2 fun z hz => le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_pt_mulVec_sq, norm_pt_mulVec_sq, Rat.cast_le]
  exact least z hz

theorem exactSVP_sol (hB : HasIndependentColumns B) (hn : 1 ≤ n) : (SVPIn n 1 d).IsSolution B (exactSVP B) :=
  svp_sol_of_isShortest hB hn (Voronoi.shortest_spec hB.posDef (Nat.ne_zero_of_lt hn))

/-- Pythagoras: the distance inside the span of the lattice, and the distance of `t` from the span. -/
private theorem norm_sub_sq_eq (hB : HasIndependentColumns B) (t : RatVector d) (z : Fin n → ℤ) :
    ‖toSpace (B *ᵥ ratV z) - toSpace t‖ ^ 2 =
    (Voronoi.far (colGram B) (coords B t) z : ℚ) +
      ‖toSpace t - rationalPoint (fun j => toSpace (B.col j)) (coords B t)‖ ^ 2 := by
  rw [norm_sub_rev, ← latPoint_col_eq]
  exact hB.isGram.norm_sub_latPoint_sq (hB.sub_coords_mem_orthogonal t) z

theorem exactCVP_sol (hB : HasIndependentColumns B) (t : RatVector d) :
    (CVPIn n 1 d).IsSolution (B, t) (exactCVP B t) := by
  refine ⟨mulVec_mem_latP _ _, ?_⟩
  rw [one_mul]
  refine le_distanceTo_iff.2 fun y hy => le_of_sq_le_sq ?_ (norm_nonneg _)
  obtain ⟨z, rfl⟩ := mem_latP_iff.1 hy
  rw [exactCVP, norm_sub_sq_eq hB, norm_sub_sq_eq hB, add_le_add_iff_right, Rat.cast_le]
  exact Voronoi.closest_spec hB.posDef _ z

private theorem short_cvpOracle {Γ : Ctx} {d n : Γ.ι → ℕ} :
    Short Γ (fun _ q => HasIndependentColumns q.1) fun i => graph (S := Cvp (d i) (n i)) cvpOracle := by
  have bounded :
      Short Γ (O := fun i (_ : RatMatrix (d i) (n i) × RatVector (d i)) => RatVector (d i))
        (fun _ q => HasIndependentColumns q.1)
      fun _ => Common.shortAns (solBd 0) := .of_bd (polyU_solBd (.un_const 0) .var).bd
  refine Small.mono bounded ?_
  rintro ⟨_, q, basis⟩ _ rfl _ ⟨⟩
  exact fits_CVP (γ := 1) (by simp) q _ basis (exactCVP_sol basis _)

private theorem solves_cvpOracle (q o) (answer : graph (S := Cvp d n) cvpOracle q o) : (CVPIn n 1 d).ans q o :=
  fun basis => ⟨_, graph_iff.1 answer, exactCVP_sol basis q.2⟩

/-- A reduction to CVP that halts, run with the exact oracle. -/
private theorem value_spec {α : Type} [Enc α] {t : Alg (Cvp d n) (Option α)} {P : α → Prop}
    (h : t.Sure (CVPIn n 1 d).ans fun o => ∃ y ∈ o, P y)
    (halts : Brisk ⟨Unit, fun _ => .nil, fun _ => 0⟩ (fun _ => graph cvpOracle) fun _ => t) (a : α) :
    P ((t.value cvpOracle).getD a) := by
  have out : t.Out (graph cvpOracle) (t.value cvpOracle) :=
    (Alg.value_spec (fun _ _ => graph_iff.2 rfl) (halts.events_ne_top ())).1
  obtain ⟨y, value_eq, hy⟩ := h _ (out.mono solves_cvpOracle)
  rwa [Option.mem_def.1 value_eq]

private theorem brisk_exactSMP {Γ : Ctx} {d n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)} (hn : PolyU Γ n)
    (hB : Poly Γ B) (b : ∀ i, HasIndependentColumns (B i)) : Brisk Γ (fun _ => graph cvpOracle) fun i => smpCvp (B i) :=
  brisk_smpCvp short_cvpOracle hn (.const 0) (fun _ => le_rfl) (fun _ => (pow_zero _).ge) hB b fun _ => solves_cvpOracle

theorem exactSMP_sol (hB : HasIndependentColumns B) : (SMPIn n 1 d).IsSolution B (exactSMP B) :=
  value_spec (sure_smpCvp le_rfl hB) (brisk_exactSMP (.un_const n) (.const B) fun _ => hB) 0

theorem exactSIVP_sol (hB : HasIndependentColumns B) : (SIVP n 1 d).IsSolution B (exactSIVP B) :=
  (sub_SIVP_SMP zero_le_one B hB).2 _ (exactSMP_sol hB)

theorem exactSAP_sol {G : List (RatVector d)} (h : (SAPIn n 1 d).IsInstance (B, G)) :
    (SAPIn n 1 d).IsSolution (B, G) (exactSAP B G) :=
  value_spec (sure_sapCvp le_rfl h) (sapCvp.brisk short_cvpOracle (.un_const n) (.const (B, G)) fun _ => h.1) 0

/-! ## The exact problems as tasks -/

noncomputable instance [NeZero n] : (SVP n 1).Method := ⟨exactSVP, fun _ hB => exactSVP_sol hB NeZero.one_le⟩
noncomputable instance : (SMPIn n 1 d).Method := ⟨exactSMP, fun _ => exactSMP_sol⟩
noncomputable instance : (SIVP n 1 d).Method := ⟨exactSIVP, fun _ => exactSIVP_sol⟩

/-! ## Time -/

variable {Γ : Ctx} {d n : Γ.ι → ℕ} {B : ∀ i, RatMatrix (d i) (n i)} (hd : PolyU Γ d) (hn : PolyU Γ n)
  (h2 : PBd Γ fun i => 2 ^ n i)
include hd hn h2

theorem poly_exactSVP (hB : Poly Γ B) (b : ∀ i, HasIndependentColumns (B i)) : Poly Γ fun i => exactSVP (B i) := by
  poly [exactSVP, fun i => (b i).posDef]

theorem poly_exactCVP (hB : Poly Γ B) (b : ∀ i, HasIndependentColumns (B i)) {t : ∀ i, RatVector (d i)}
    (ht : Poly Γ t) :
    Poly Γ fun i => exactCVP (B i) (t i) := by
  have gram : Poly Γ fun i => colGram (B i) := by poly
  have point : Poly Γ fun i => coords (B i) (t i) := by
    unfold coords
    poly
  poly [exactCVP, fun i => (b i).posDef]

private theorem poly_value {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg (Cvp (d i) (n i)) (Option (α i))}
    (h : Brisk Γ (fun _ => graph cvpOracle) t) (asks : ∀ i, (t i).Asks ⊤ fun q => HasIndependentColumns q.1) :
    Poly Γ fun i => (t i).value cvpOracle := by
  have oracle : Poly (Γ.ext (fun i => RatMatrix (d i) (n i) × RatVector (d i)) fun _ q => HasIndependentColumns q.1)
      fun p => cvpOracle p.2.1 :=
    (poly_exactCVP hd.weaken hn.weaken h2.weaken Poly.var.fst (fun p => p.2.2) Poly.var.snd).some
  obtain ⟨_, bound, events⟩ := h.events
  exact h.feas.poly_value (fun i => (asks i).of_top) (fun _ _ _ => rfl) oracle bound events

theorem poly_exactSMP (hB : Poly Γ B) (b : ∀ i, HasIndependentColumns (B i)) : Poly Γ fun i => exactSMP (B i) :=
  (poly_value hd hn h2 (brisk_exactSMP hn hB b) fun i => (asks_smpCvp (b i)).mono fun _ => And.left).option_getD
    (by poly)

theorem poly_exactSAP (hB : Poly Γ B) (b : ∀ i, HasIndependentColumns (B i)) {G : ∀ i, List (RatVector (d i))}
    (hG : Poly Γ G) :
    Poly Γ fun i => exactSAP (B i) (G i) :=
  (poly_value hd hn h2 (sapCvp.brisk short_cvpOracle hn (hB.mk hG) b)
    fun i => (asks_sapCvp (x := (B i, G i)) (b i)).mono fun _ => And.left).option_getD (by poly)

end QL.Common.Mic08
