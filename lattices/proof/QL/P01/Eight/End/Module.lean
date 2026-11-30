/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.End.Standard
public import QLStatement.P01.Side.RankOne
import QL.Close.Short.FP
import QL.P01.Eight.Isometry.ModuleLIP
import QL.P01.SharpEnds.Close
import QL.Data.ZModule.Vectors
import QL.Machine.Runs.Halting
public import QL.Host.Stacks.Plain

/-! # Remark 39.9 on the trusted machine -/

public section

namespace QL.Iso

open Matrix QL.Pair QL.Eight QL.Sharp QL.Long Module Alg NumberField

private theorem coords_sum {K : Type} [Field K] [NumberField K] {n : ℕ} (b : Basis (Fin n) ℤ (𝓞 K)) (c : Fin n → ℚ) :
    (fieldBasis b).equivFun (∑ l, c l • (b l : K)) = c := by
  rw [← LinearEquiv.eq_symm_apply, Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun l _ => congrArg _ (fieldBasis_apply l).symm

private theorem table_eq {K : Type} [Field K] [NumberField K] {n : ℕ} {b : Basis (Fin n) ℤ (𝓞 K)}
    {table : Fin n → Matrix (Fin n) (Fin n) ℤ} (h : ∀ s t, b s * b t = ∑ i, table s i t • b i) : table = LS.tab b :=
  funext fun s => Matrix.ext fun i t => by
    simp [LS.tab, Algebra.leftMulMatrix_eq_repr_mul, h, Finsupp.single_apply, -zsmul_eq_mul]

/-- Remark 39.9, last sentence: generators from a pseudo-basis. -/
theorem exists_pseudoGenerators : ∃ᵈ (s : Machine.Source) (C : ℕ), PseudoGenerators s.plain C := by
  have hx := Poly.given (x := fun x : PseudoBasis => x)
  have gens := poly_pseudoGens (PseudoBasis.poly_table hx) (PseudoBasis.polyU_u hx) (.fin (PseudoBasis.polyU_k hx))
    (PseudoBasis.poly_a hx) (PseudoBasis.poly_e hx)
  have text : Brisk (.given fun x : PseudoBasis => x) (fun _ => ⊤) fun x =>
      Alg.step (S := noInterface) [39, 9, 0] (pseudoGens x.table x.a x.e) := .step _ gens
  obtain ⟨s, C, runs⟩ := text.exists_fp fun _ => .step rfl
  refine ⟨s, C, _, runs C le_rfl, fun x K _ _ b => ?_⟩
  intro elem vec hM y
  have coords (y : Fin x.u × Fin x.n → ℚ) : vecCoord b (vec y) = y :=
    funext fun p => congrFun (coords_sum b fun l => y (p.1, l)) p.2
  obtain ⟨values, span⟩ := span_pseudoGens (b := b) (fun i j => elem (x.a i j)) fun i => vec (x.e i)
  simp only [elem, coords_sum, coords, ← table_eq hM] at values
  have found (p : Fin x.u × Fin x.k) : vec (pseudoGens x.table x.a x.e p) = elem (x.a p.1 p.2) • vec (x.e p.1) :=
    (vecCoord b).injective ((coords _).trans (congrFun values p))
  simp only [found, span]
  refine ⟨fun mem => ?_, fun ⟨c, mem, sum⟩ => sum ▸ sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨c i, mem i, rfl⟩⟩
  obtain ⟨terms, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) _ y).1 (by simpa using mem)
  choose c mem value using fun i => (terms i).2
  exact ⟨c, mem, Finset.sum_congr rfl fun i _ => (value i).symm⟩

private theorem gives_of_describes {q : ModuleQuery} {K : Type} [Field K] [NumberField K] [IsCMField K]
    {b : Basis (Fin q.n) ℤ (𝓞 K)} (h : q.Describes b) : q.Gives b (q.H.map (q.elem b)) (q.gen b) := by
  refine ⟨table_eq h.table, Matrix.ext fun l t => ?_,
    Matrix.ext fun i j => (coords_sum b _).symm, funext fun t => funext fun p => ?_, h.full, h.posDef⟩
  · have conj : conjInt K (b t) = ∑ i, q.bar i t • b i := RingOfIntegers.ext ((h.bar t).trans (by simp))
    rw [LS.conjM, of_apply, conj]
    simp [Finsupp.single_apply, -zsmul_eq_mul]
  · exact (congrFun (coords_sum b fun l => q.g t (p.1, l)) p.2).symm

/-- Remark 39.9, last sentence: the Gram matrix and the action from generators. -/
theorem exists_convertsModules : ∃ᵈ (s : Machine.Source) (C : ℕ), ConvertsModules s.plain C :=
  have ⟨s, C, runs⟩ := Feas.exists_fp (t := ModuleQuery.convert) (f := ModuleQuery.call)
    (brisk_convert (.given (x := fun q : ModuleQuery => q))) fun _ => .step_bind (.step rfl)
  ⟨s, C, runs C le_rfl, fun _ _ _ _ _ _ describes => (gives_of_describes describes).exists_coords⟩

open scoped Function in
/-- Remark 39.9 on the trusted machine. -/
theorem exists_moduleLatticeIsometries [Lagrange.Program] {𝒞 : Circuits} (h : 𝒞.Good) :
    ∃ᵈ (P : Long.Source) (C₀ : ℕ), ∀ C ≥ C₀, ModuleLatticeIsometries P.prog C := by
  have hq := Poly.given (x := fun q : {q // moduleTask.Valid q} => q.1)
  have hu := ModuleQuery.polyU_u hq
  have degree q (valid : moduleTask.Valid q) : 1 ≤ q.n :=
    have ⟨_, _, _, _, _, _, b, _⟩ := valid; Fin.pos_iff_nonempty.2 b.index_nonempty
  obtain ⟨steps, space, le⟩ := gauges_front hu (hu.un_mul (ModuleQuery.polyU_n hq))
    (fun q => ⟨q.2.2.1, Nat.mul_pos q.2.2.1 (degree _ q.2)⟩) (same := Eq on fun q => (q.1.u, q.1.u * q.1.n))
    fun _ _ => id
  obtain ⟨P, C₀, books, H⟩ := h.solvesTask _ (Circuits.via_standard.answeredBy (S' := moduleSig) moduleLip)
    (solves_moduleLip h.solves_standard) hq (·.2) steps space le
  refine ⟨P, C₀, fun C hC => ⟨books, fun q hu K _ _ _ b => ?_⟩⟩
  intro IsIso describes ⟨φ, iso⟩ hε
  have gives := gives_of_describes describes
  have valid : moduleTask.Valid q := ⟨hε, hu, K, _, _, _, b, _, _, gives, φ, iso⟩
  refine ⟨(valid_call valid).2.1, (H C hC ⟨q, valid⟩).mono (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ => id)
    fun Y good => ?_⟩
  obtain ⟨ψ, isoψ, image⟩ := good K b _ _ gives (IsModuleIso.isTraceInt iso)
  refine ⟨ψ, isoψ, fun t i => (fieldBasis b).equivFun.injective (funext fun l => ?_)⟩
  exact (congrFun (image t) (i, l)).trans (congrFun (coords_sum b fun l => Y (i, l) t) l).symm

end QL.Iso
