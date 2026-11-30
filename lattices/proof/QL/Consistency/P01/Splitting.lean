/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.SharpEnds.WrittenGroups
import QL.P01.Witness.Circuits
import QL.Quantum.Built.Applied
import QL.P01.Four.Groups.Given
import QL.P01.Written.Chained
import QL.Comb.List.Blocks

/-! # Paper 1: the written circuits of Theorems 36.3 and 37.14 are circuits `𝒢` for Corollary 36.5 -/

public section

namespace QL.Pair

open Crypto IntLat Common

/-- Identities in front of the list change neither assertion. -/
private theorem GenQuery.Returns.pad {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ℕ} {q : GenQuery r ι} {K}
    (h : q.Returns K) : q.Returns (K.map fun l => .replicate (n - l.length) 1 ++ l) := by
  refine ⟨fun _ mem => ?_, h.complete.trans ?_⟩
  · obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 mem
    exact List.forall_mem_append.2
      ⟨fun x hx => ⟨1, ⟨(OrthE ..).one_mem, by simp⟩, (List.eq_of_mem_replicate hx).symm⟩, h.sound l hl⟩
  · rw [PMF.pr_map]
    refine PMF.pr_le_of_support fun l _ (generates : Generates l q.group) => Eq.trans (congrArg _ ?_) generates
    refine le_antisymm ((Subgroup.closure_le _).2 fun g mem => ?_)
      (Subgroup.closure_mono fun g mem => List.mem_append_right _ mem)
    obtain one | member := List.mem_append.1 mem
    · exact Units.val_eq_one.1 (List.eq_of_mem_replicate one) ▸ one_mem _
    · exact Subgroup.subset_closure member

/-- The entries are read off the register; the empty ones are read as the identity. -/
private theorem entries_eq {ι : Type} [DecidableEq ι] {n κ : ℕ} {l : List (Matrix ι ι ℚ)} [Enumeration ι] [Enc ι]
    (fits : FitsIn n κ l) {w a o : ℕ} {z : BitVec w}
    (begins : inCells κ (slots n l) <+: .ofFn fun k : Fin o => z.getLsbD (a + k)) :
    entries a n κ z = .replicate (n - l.length) 1 ++ l := by
  have count : (slots n l).length = n := by simp [slots, fits.1]
  have cell k (hk : k < n) :
      ((List.range κ).map fun i => z.getLsbD (a + k * κ + i)) = (slots n l)[k].takeD κ false := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi : i < κ := by simpa using hi
    have bit : (inCells κ (slots n l))[k * κ + i]? = ((slots n l)[k].takeD κ false)[i]? := by
      rw [inCells, List.getElem?_flatMap_of_forall (fun _ _ => List.takeD_length ..) hi,
        List.getElem?_eq_getElem (count.symm ▸ hk), Option.bind_some]
    rw [List.getElem?_eq_getElem (i := i) (by simpa)] at bit
    obtain ⟨inside, same⟩ := List.getElem?_eq_some_iff.1 bit
    simpa [same, add_assoc] using (begins.getElem inside).symm
  refine List.ext_getElem (by simp [entries, fits.1]) fun k hk _ => ?_
  have hk : k < n := by simpa [entries] using hk
  simp only [entries, List.getElem_map, List.getElem_range, cell k hk, slots, List.getElem_append,
    List.length_replicate, List.getElem_replicate]
  split
  · refine congrArg (Option.getD · 1) (Option.eq_none_iff_forall_ne_some.2 fun y spelt => ?_)
    simpa using (prefix_of_reading spelt).subset List.mem_cons_self
  · rw [List.takeD_of_length_le (l := true :: _) (fits.2 _ (List.getElem_mem _)),
      reading_eq_some.2 (List.prefix_append ..), Option.getD_some]

variable {𝒢 : GateSet} {P : Prog Empty Empty} {C : ℕ} {I : Ix} {r β n : ℕ} {p : GenPar}

/-- A uniform circuit that writes the list in `n` entries is a circuit `𝒢`, for any set `ok` of inputs that it
serves. -/
private theorem generating {α : Type} [Enc α] {told : α} {size : ℝ} {ok ok' : GenQuery r I.T → Prop}
    {R : GenData I r β p ok' → Trial (List (Matrix I.T I.T ℚ))}
    (written : UniformList 𝒢 P C r β told size ((β + 2) ^ C) n R)
    (returns : ∀ x, ∃ K, (R x).HasLaw K ∧ (x.1.query p).Returns K) (pos : 0 < n) (sub : ∀ q, ok q → ok' q)
    (valid : ∀ q, ok q → q.ValidSplit) (x₀ : GenData I r β p ok) {d : ProgramTable.Table × ℕ}
    (described : ProgramTable.DescribesAt d.1 nofun P d.2) :
    ∃ (𝒞 : Common.QuantumCircuit 𝒢.Gate) (b : ℕ), 𝒞.size ≤ size ∧ 𝒞.SpaceAtMost ((β + 2) ^ C) ∧ ∀ T,
      (β + 2) ^ C ≤ T → r ≤ T → leafCount (d, enc (UnaryNumber.mk r, UnaryNumber.mk β, told), n) ≤ T →
      Generating 𝒞 n b I r β p ok T d (enc (UnaryNumber.mk r, UnaryNumber.mk β, told)) := by
  let up (x : GenData I r β p ok) : GenData I r β p ok' := ⟨x.1, x.2.1, sub _ x.2.2⟩
  obtain ⟨b, wide, fits, uniform⟩ := written
  obtain ⟨𝒞, -, listed, (cells : 𝒞.outputQubits = n * b), small, space, carries⟩ := uniform ⟨up x₀⟩
  have registers : 𝒞.inputQubits + 𝒞.outputQubits ≤ (β + 2) ^ C := mod_cast space.registers_le
  have entry : b ≤ 𝒞.outputQubits := (Nat.le_mul_of_pos_left _ pos).trans cells.ge
  refine ⟨𝒞, b, small, space, fun T time rank bits => ⟨valid, ⟨P, described, InTurn.mono listed (mod_cast time)⟩,
    ⟨bits, rank, by omega, by omega⟩, ⟨wide, cells.ge⟩, carries.1, fun x => ?_⟩⟩
  obtain ⟨K, law, returned⟩ := returns (up x)
  refine ⟨carries.2.1 (up x), _, fun v => ?_, returned.pad (n := n)⟩
  rw [Consistency.sum_normSq_of_written carries law (read := entries 𝒞.inputQubits n b)
    fun l mem _ => entries_eq (fits _ _ law l mem), Finset.sum_filter,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine (tsum_fintype (L := .unconditional _) _).symm.trans (tsum_congr fun z => ?_)
  rw [← 𝒞.amp_measured (bitsOf (up x)) z]
  by_cases same : entries 𝒞.inputQubits n b z = v
  · exact (congrArg _ (ite_eq_left same)).trans (ite_eq_left same.symm).symm
  · exact ((congrArg _ (ite_eq_right same)).trans ENNReal.ofReal_zero).trans (ite_eq_right (Ne.symm same)).symm

private theorem muSum_pos {x : GenInput r I.T} (valid : (x.query p).Valid) : 0 < Adjoint.muSum p.D p.μ p.Rsq :=
  Finset.sum_pos (fun j mem => valid.series.1.mu_pos j (Finset.mem_range.1 mem))
    (Finset.nonempty_range_iff.2 (Nat.ne_of_gt valid.series.1.pos))

section
variable [Means] [Sines] [∀ r ν, (smithTask r ν).Method] {d : ProgramTable.Table × ℕ}

/-- The circuit of Theorem 36.3 is a circuit `𝒢` of Construction 36.4. -/
theorem GeneratorsCircuit.generating (h : GeneratorsCircuit 𝒢 P C)
    (described : ProgramTable.DescribesAt d.1 nofun P d.2) (within : p.Within r β)
    (x : GenData I r β p (·.ValidSplit)) :
    ∃ (𝒞 : Common.QuantumCircuit 𝒢.Gate) (b : ℕ), 𝒞.size ≤ Adjoint.sz r p.D p.μ p.Rsq * (β + 2 : ℝ) ^ C ∧
      𝒞.SpaceAtMost ((β + 2) ^ C) ∧ ∀ T, (β + 2) ^ C ≤ T → r ≤ T →
      leafCount (d, enc (UnaryNumber.mk r, UnaryNumber.mk β, p), Adjoint.muSum p.D p.μ p.Rsq) ≤ T →
      Generating 𝒞 (Adjoint.muSum p.D p.μ p.Rsq) b I r β p (·.ValidSplit) T d
        (enc (UnaryNumber.mk r, UnaryNumber.mk β, p)) :=
  Pair.generating (h I r β p within).1 (h I r β p within).2 (muSum_pos x.2.2.toValid) (fun _ h => h.toValid)
    (fun _ => id) x described

/-- So is the circuit of Theorem 37.14, on its inputs. -/
theorem SecondCircuit.generating (h : SecondCircuit 𝒢 P C) (described : ProgramTable.DescribesAt d.1 nofun P d.2)
    (within : p.Within r β) {k : ℕ} (x : GenData I r β p (·.ValidTwo k)) :
    ∃ (𝒞 : Common.QuantumCircuit 𝒢.Gate) (b : ℕ), 𝒞.size ≤ Four.szK k r p.Rsq * (β + 2 : ℝ) ^ C ∧
      𝒞.SpaceAtMost ((β + 2) ^ C) ∧ ∀ T, (β + 2) ^ C ≤ T → r ≤ T →
      leafCount (d, enc (UnaryNumber.mk r, UnaryNumber.mk β, UnaryNumber.mk k, p), Adjoint.muSum p.D p.μ p.Rsq) ≤ T →
      Generating 𝒞 (Adjoint.muSum p.D p.μ p.Rsq) b I r β p (·.ValidTwo k) T d
        (enc (UnaryNumber.mk r, UnaryNumber.mk β, UnaryNumber.mk k, p)) :=
  Pair.generating (h I r β k p within).1 (h I r β k p within).2 (muSum_pos x.2.2.toValid) (fun _ => id)
    (fun _ h => h.toValidSplit) x described

end

/-- The hypothesis of `SplittingOver` is met, with an input, in every rank. -/
theorem exists_generating {table : BinaryTree} (words : 𝒢.Worded table) (hr : 1 ≤ r) :
    ∃ (β n b T : ℕ) (p : GenPar) (d : ProgramTable.Table × ℕ) (q : BinaryTree) (𝒞 : Common.QuantumCircuit 𝒢.Gate),
      Nonempty (GenData (.fin r) r β p (·.ValidTwo r)) ∧ Generating 𝒞 n b (.fin r) r β p (·.ValidTwo r) T d q := by
  obtain ⟨s, C, second⟩ := second_circuit words
  obtain ⟨p, inputs⟩ := Consistency.eventually_exists_genData hr
  obtain ⟨β, within, ⟨x⟩⟩ := inputs.exists
  obtain ⟨table, k, described⟩ := ProgramTable.exists_at nofun s.det
  obtain ⟨𝒞, b, -, -, serves⟩ := SecondCircuit.generating (d := (table, k)) second described within x
  exact ⟨β, _, b, max _ (max r _), p, _, _, 𝒞, ⟨x⟩,
    serves _ (le_max_left ..) (le_max_of_le_right (le_max_left ..)) (le_max_of_le_right (le_max_right ..))⟩

end QL.Pair
