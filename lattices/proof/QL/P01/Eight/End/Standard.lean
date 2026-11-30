/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Applications
public import QL.P01.Eight.Isometry.SharpTexts
import QL.P01.Eight.Solver.Solver
public import QL.P01.Eight.Solver.Methods
import QL.P01.SharpEnds.Close
import QL.P01.LongCircuits.Bridge
import QL.Data.ZModule.Vectors
import QL.Machine.Runs.Halting
import QL.P01.Eight.Isometry.Solved

/-! # Corollary 39.8 on the trusted machine -/

public section

namespace QL.Iso

open Matrix QL.Pair QL.Eight QL.Sharp QL.Long Module Alg Machine

section
variable {A : Type} [CommRing A] {bar : A ≃+* A} {n u m : ℕ} {b : Basis (Fin n) ℤ A} {G : Matrix (Fin m) (Fin m) ℤ}
  {ρ : A →+* Matrix (Fin m) (Fin m) ℤ}

private theorem coords : Coords (ratHom ρ) (ρ · *ᵥ ·) ((Int.castAddHom ℚ).compLeft _) :=
  ⟨ratV_injective, mem_integerVectors_iff_ratV, fun _ _ => (castVec_mulVec (Int.castRingHom ℚ) ..).symm⟩

private theorem isIsoOnto_iff {φ : _ → Fin u → A} :
    IsIsoOnto bar (ratM G) (ρ · *ᵥ ·) ((Int.castAddHom ℚ).compLeft _) φ ↔ IsStandardIsometry bar G ρ φ :=
  and_congr_right' <| and_congr_right' <| and_congr_right' <| forall₂_congr fun x y =>
    (bilin_map (Int.castRingHom ℚ) G x y).congr_right.trans Int.cast_inj

theorem isStdIso_iff (hG : Matrix.PosDef G) {Φ : Matrix (Fin u × Fin n) (Fin m) ℤ} :
    IsStdIso bar b u (ratM G) (integerVectors _) (ratHom ρ) (ratM Φ) ↔
      IsStandardIsometry bar G ρ fun x i => ∑ k, (Φ *ᵥ x) (i, k) • b k := by
  have image (x) : intCoord b (fun i => ∑ k, (Φ *ᵥ x) (i, k) • b k) = ratM Φ *ᵥ ratV x := by
    ext p
    simp [intCoord, ← castVec_mulVec, Finsupp.single_apply, -zsmul_eq_mul]
  rw [coords.iso_iff hG.map_intCast, ← isIsoOnto_iff]
  exact ⟨fun ⟨e, iso, he⟩ => (funext fun x => intCoord_injective ((he x).trans (image x).symm) : e = _) ▸ iso,
    fun iso => ⟨_, iso, image⟩⟩

theorem exists_isStdIso (hG : Matrix.PosDef G) {φ : _ → Fin u → A} (hφ : IsStandardIsometry bar G ρ φ) :
    ∃ φ, IsStdIso bar b u (ratM G) (integerVectors _) (ratHom ρ) φ :=
  coords.exists_isStdIso hG.map_intCast (isIsoOnto_iff.2 hφ)

end

theorem _root_.QL.Sharp.Circuits.via_standard [Lagrange.Program] {𝒞 : Circuits} :
    𝒞.Via Five.calls.standard 𝒞.standard :=
  ((Circuits.via_hull.either Circuits.via_any).either (Circuits.Via.answeredBy (S := noInterface) nofun _)).answeredBy _

theorem _root_.QL.Sharp.Circuits.Good.solves_standard [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) :
    standardTask.Solves 𝒞.standard (fun q => Iso.T 0 q.u q.m 1) fun q => Iso.T 0 1 q.m 1 :=
  have ⟨_, any⟩ := h.solves_any
  Eight.solves_standard h.solves_hull any LS.solves_isomorphism

open scoped Function in
/-- Corollary 39.8 on the trusted machine. -/
theorem exists_standardIsometries [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) :
    ∃ᵈ (s : Long.Source) (C₀ : ℕ), ∀ C ≥ C₀, StandardIsometries s.prog C := by
  let ι := {q // standardTask.Valid q}
  let x (q : ι) := (q.1.table, q.1.bar, q.1.G, q.1.mul, q.1.ε)
  have input := Poly.given (x := x)
  have rest := input.snd.snd
  have hq : Poly (.given x) (·.1) := ((input.snd.fst.enum_of_matrix.un.mk (input.fst.mk (input.snd.fst.mk
    (rest.fst.enum_of_matrix.un.mk (rest.fst.mk rest.snd.fst))))).mk rest.snd.snd).of_enc fun _ => rfl
  obtain ⟨steps, space, le⟩ := gauges_front (Γ := .given x)
    (k := (·.1.u)) (m := (·.1.m)) (by poly) (by poly)
    (fun q => ⟨q.2.2.1, q.2.2.1.trans (Nat.div_le_self ..)⟩) (same := Eq on fun q => (q.1.u, q.1.m)) fun _ _ => id
  have solves := h.solves_standard
  have same (q : ι) : ((·.map Rat.num) <$> Five.calls.standard q.1).subst 𝒞.run =
      (𝒞.standard q.1).bind fun Y => .pure (Y.map Rat.num) := Circuits.via_standard _ ▸ rfl
  obtain ⟨s, C₀, books, H⟩ := h.exists_solves _ .now
    (funext same ▸ (solves.served.call hq (·.2)).map (Poly.var.matrix_map Poly.var.rat_num)) steps space le
    (fun q => (solves.eps _ q.2).1) (ok := ⊤) (good := fun q Φ => ∃ Y, standardTask.Good q.1 Y ∧ Y.map Rat.num = Φ)
    (fun _ _ _ => trivial) fun q => same q ▸ (prob_bind_pure _).trans_le
      ((prob_mono fun Y _ => mt fun good => ⟨Y, good, rfl⟩).trans (solves.implements.prob _ q.2))
  refine ⟨s, C₀, fun C hC => ⟨books, fun q hu A _ bar b ρ gives connected ⟨φ, hφ⟩ hε => ?_⟩⟩
  have hG : q.G.PosDef := posDef_map_intCast_iff.1 gives.lattice.posDef
  refine (H C hC ⟨q, hε, hu, A, _, bar, b, _, gives, connected, exists_isStdIso hG hφ⟩).mono
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => id) ?_
  rintro _ ⟨Y, good, rfl⟩
  have isometry := good A bar b _ gives
  exact (isStdIso_iff hG).1 ((ratM_num fun _ => isometry.isometry.mulVec_mem).symm ▸ isometry)

end QL.Iso
