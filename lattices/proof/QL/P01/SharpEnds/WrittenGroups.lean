/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Circuits.Groups
import QL.P01.Sharp.Circuit.Written
import QL.P01.Adjoint.Poly.Params
import QL.Data.Sizes.Rules
import QL.Quantum.Staged.Long.CTrial
import QL.P01.Ball.Written
public import QL.Close.Long.Basic
public import QL.Quantum.GateSets.Wording
public import QL.P01.Four.Groups.Steps

/-! # The circuits of Theorems 36.3 and 37.14 are written out -/

public section

namespace QL.Pair

open IntLat Adjoint

variable {𝒢 : GateSet} {table : BinaryTree}

/-- The rank `r`. -/
private abbrev ToldPar.r (i : ToldPar) : ℕ := i.1.1.1

/-- The bound `β`. -/
private abbrev ToldPar.β (i : ToldPar) : ℕ := i.1.1.2.1

/-- The other parameters. -/
private abbrev ToldPar.par (i : ToldPar) : GenPar := i.1.1.2.2

/-- `exists_uniformList` for the inputs of Theorem 36.3. -/
private theorem exists_written {ι α : Type} [Enc α] {φ : ι → ToldPar} {p : ι → α}
    {ok : ∀ i, GenQuery (φ i).r (φ i).2.T → Prop}
    (short : PBd (Tape.bare fun i => (φ i).β) fun i => leafCount (UnaryNumber.mk (φ i).r, UnaryNumber.mk (φ i).β, p i))
    [Extra] [Extra.In 𝒢] (words : 𝒢.Worded table) {Y : ι → Type} [∀ i, Enc (Y i)] [∀ i, Enc.Injective (Y i)]
    {N n : ι → ℕ} {R : ∀ i, GenData (φ i).2 (φ i).r (φ i).β (φ i).par (ok i) → Trial (List (Y i))}
    (h : CTrial (toldInputs φ p ok) N (fun _ => 0) fun j => R j.1 j.2.1) (hN : Poly (toldPars φ p) N)
    (pos : ∀ i, 0 < N i) (hn : PolyU (toldPars φ p) n)
    (few : ∀ i x, ∃ K, (R i x).HasLaw K ∧ ∀ l ∈ K.support, l.length ≤ n i) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i, UniformList 𝒢 s.det C (φ i).r (φ i).β (p i)
      (N i * ((φ i).β + 2) ^ C) (((φ i).β + 2) ^ C) (n i) (R i) :=
  exists_uniformList words (fun i => (φ i).1.2.1.one_le_r.trans (φ i).1.2.2.2.1) short h hN pos hn few

/-! ## The circuit of Theorem 36.3 -/

private theorem poly_sz :
    Poly (toldPars id ToldPar.par) fun i : ToldPar => sz i.r i.par.D i.par.μ i.par.Rsq :=
  have all := poly_told (φ := id) short_one
  sz.poly all.fst (GenPar.polyU_D all.snd.snd) (GenPar.poly_μ all.snd.snd) (GenPar.poly_Rsq all.snd.snd)

/-- One program writes the circuits of Theorem 36.3. -/
theorem generators_circuit (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), GeneratorsCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  have all := family_told (φ := id) (ok := fun _ q => q.Valid) short_one (poly_told short_one).snd.snd fun _ _ => id
  obtain ⟨staged, output⟩ := circuit all
  obtain ⟨s, C, uniform⟩ := exists_written (R := fun (i : ToldPar) x => (x.1.query i.par).generatorsTrial i.β) short_one
    words staged poly_sz (fun i => i.1.2.1.one_le_sz) all.un_muSum
    fun i x => (output ⟨i, x, trivial⟩).imp fun _ => And.imp_right (·.length)
  exact ⟨s, C, fun _ _ _ _ h =>
    ⟨.of_input fun x => uniform (x.1.pars x.2.2 h), fun x => (output ⟨x.1.pars x.2.2 h, x, trivial⟩).imp
      fun _ => And.imp_right (·.toReturns)⟩⟩

/-! ## The circuit of Theorem 37.14 -/

attribute [local instance] Four.Sixteenth.printed

/-- One program writes the circuits of Theorem 37.14. -/
theorem second_circuit (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), SecondCircuit 𝒢 s.det C := by
  let := 𝒢.extra
  have := words.had
  have := Four.Sixteenth.ok_printed words.isPhase16
  have all := poly_told short_two
  obtain ⟨staged, ⟨c, hc, size⟩, output⟩ := circuit₂ two_family all.snd.snd.fst (·.2.1) (·.2.2) fun j => j.2.1.2.2
  have bounds (i : TwoPar) := Iso.szNat_bounds i.2.2.1 i.1.1.1.2.1.one_le_r i.1.1.1.2.1.one_le_R
  have hR := GenPar.poly_Rsq all.snd.snd.snd
  have paid := staged.absorb (N' := fun i : TwoPar => Iso.szNat i.1.2 i.1.1.r i.1.1.par.Rsq) hc fun i => by
    refine Nat.cast_le.1 ((size i).trans ?_)
    push_cast
    gcongr
    linarith [(bounds i).1]
  obtain ⟨s, C, uniform⟩ := exists_written
    (R := fun (i : TwoPar) x => (x.1.query i.1.1.par).generators₂Trial i.1.1.β i.1.2) short_two words paid
    (by poly [Iso.szNat, ToldPar.r, ToldPar.par]) (fun _ => Iso.szNat_pos) two_family.un_muSum
    fun i x => (output ⟨i, x, trivial⟩).imp fun _ => And.imp_right (·.length)
  refine ⟨s, C + 1, fun I r β k p h => ⟨.of_input fun x => ?_,
    fun x => (output ⟨twoPar x h, x, trivial⟩).imp fun _ => And.imp_right (·.toReturns)⟩⟩
  have more : (Iso.szNat k r p.Rsq : ℝ) * (β + 2) ^ C ≤ Four.szK k r p.Rsq * (β + 2) ^ (C + 1) := by
    have ok := x.2.2.params
    have le := Iso.szNat_le_mul (Rsq := p.Rsq) x.2.2.one_le ok.one_le_r ok.one_le_R (ok.one_le_r.trans h.1)
    exact (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq (by ring)
  exact (uniform (twoPar x h)).imp fun _ => And.imp_right <| And.imp_right fun written =>
    written.mono C.le_succ more (mod_cast Nat.pow_le_pow_right (Nat.succ_pos _) C.le_succ)

end QL.Pair
