/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Four.Stage.Apx
public import QL.P01.Four.Groups.Rows

/-! # Proposition 37.12 for the circuit `W_i` -/

public section

namespace QL.Four

open Crypto Crypto.Quantum Matrix QL.Ket QL.Sieve F2 QL.Stab QL.Pair Staged
open scoped Kronecker

/-- An empty register of ancillas does not count. -/
private theorem within_of_nearlyHides {G X : Type} [Group G] [Fintype X] [DecidableEq X] {Δ : Representation G X}
    {K : Subgroup G} {δ : ℝ} {ψ : X → ℂ} (unit : nsq ψ = 1)
    (near : NearlyHides (Δ.beside Unit).act K δ (tensorOfTwo ψ (ket 0))) :
    Stab.Within Δ K δ ψ := by
  have state : tensorOfTwo ψ (ket 0) = ψ ∘ Equiv.prodUnique X Unit := funext fun _ => by simp [tensorOfTwo_apply]
  obtain ⟨Ψ, ⟨Δ', act, hides⟩, near⟩ := state ▸ near
  have beside : Stab.Within Δ' K δ (ψ ∘ Equiv.prodUnique X Unit) := ⟨(nsq_comp_equiv ..).trans unit, Ψ, hides, near⟩
  exact beside.regroup (Equiv.prodUnique X Unit).symm fun g => by
    rw [act]
    ext
    simp [Representation.beside]

private theorem nearlyHides_unit {G X : Type} [Group G] [Fintype X] [DecidableEq X] {K : Subgroup G} {δ : ℝ}
    {act : G → Matrix (X × Unit) (X × Unit) ℂ} {ψ : X × Unit → ℂ}
    (near : NearlyHides (fun g => (act g).submatrix (·, ()) (·, ())) K δ (ψ ∘ (·, ()))) : NearlyHides act K δ ψ := by
  obtain ⟨Ψ, ⟨Δ, same, hides⟩, near⟩ := near
  refine ⟨Ψ ∘ Equiv.prodUnique X Unit, ⟨Δ.beside Unit, ?_, hides.regroup _ fun g => ?_⟩, ?_⟩
  · ext
    simp [Representation.beside, same]
  · ext
    simp [Representation.beside]
  · simpa [stateDistance, stateNorm, Fintype.sum_prod_type] using near

section
variable {Γ R : Type} [Group Γ] [Fintype R] [DecidableEq R] {c b d n : ℕ} {e : Γ ≃ V n}
  {Δ : Regs c b d → Representation (Γ × Γ) R} {T : Regs c b d → Action (V (n + n)) R}

/-- With the gate of order `16` the circuit has the operator `stageOp`. -/
theorem stageCircuit_mulVec (acts : ∀ p, (T p).Is (pairCode e e) (Δ p)) (φ : Sg (Fin c) (Fin b) → Γ)
    {S : Type} [Fintype S] (start : S → Regs c b d → R) (Φ : S → ℂ) :
    (map (fun y => ((0, 0, start y), ())) ⨾
      stageCircuit (fourierS (phaseGate Unit) _ _) (fun u => e (φ u)) T).mat *ᵥ Φ =
      tensorOfTwo (stageOp d φ (Representation.pi Δ) *ᵥ funMatrix (fun y => pad (0, start y)) *ᵥ Φ) (ket 0) := by
  have exact := (good_fourierS (J := (Regs c b d × ZMod 2) × Fin c) (J' := (Regs c b d × ZMod 2) × Fin b)
    (isGate_phaseGate (N := Unit))).mono (mul_zero _).le
  have state := ((Action.Is.good_stage acts exact φ).near.mono (mul_zero 2).le).eq
    (funMatrix (fun y => pad (0, start y)) *ᵥ Φ)
  rw [tensorOfTwo_ket, mulVec_mulVec Φ, funMatrix_mul] at state
  rw [mat_seq, mat_map, ← mulVec_mulVec]
  exact state

private theorem act_stageAction (acts : ∀ p, (T p).Is (pairCode e e) (Δ p)) :
    (fun g : Γ × Γ => ((stageAction (e 1) T).beside Unit (Fin.append (e g.1) (e g.2))).mat) =
      ((stageRep (Representation.pi Δ)).beside Unit).act :=
  funext ((Action.Is.stageAction acts).beside ·)

end

/-! ## Registers of different kinds -/

section
variable {G O A X Y Y' : Type} [Group G] [Fintype O] [DecidableEq O] [Fintype A] [DecidableEq A]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype Y'] [DecidableEq Y'] {pad : Y → Y'}

private theorem embeds_associated {F' F} (h : Embeds (Prod.map id pad) F' F) (hF' : IsUnitary F') (hF : IsUnitary F)
    (U : X → Matrix (O × A × ZMod 2) (O × A × ZMod 2) ℂ) :
    Embeds (Prod.map id (Prod.map id pad)) (associated F' U) (associated F U) :=
  (((Intertwines.one id).kronecker (h.inv hF' hF)).mul (.ctl_swap ..)).mul ((Intertwines.one id).kronecker h)

private theorem embeds_phaseOp {Δ' : Representation G Y'} {Δ : Representation G Y}
    (h : ∀ g, Embeds pad (Δ'.act g) (Δ.act g)) (φ : Sg O A → G) :
    Embeds (Prod.map id pad) (phaseOp Δ' φ) (phaseOp Δ φ) :=
  ((Intertwines.refl _).kronecker (.one pad)).mul
    (.mul (.ctl fun _ => h _) ((Intertwines.refl _).kronecker (.one pad)))

variable {Γ : Type} [Group Γ] {c b d : ℕ} {Δ' : Representation (Regs c b d → Γ × Γ) Y'}
  {Δ : Representation (Regs c b d → Γ × Γ) Y} (h : ∀ g, Embeds pad (Δ'.act g) (Δ.act g))
include h

theorem embeds_stageOp (φ : Sg (Fin c) (Fin b) → Γ) :
    Embeds (Prod.map id (Prod.map id pad)) (stageOp d φ Δ') (stageOp d φ Δ) :=
  embeds_associated (embeds_phaseOp (fun _ => h _) _) (isUnitary_phaseOp ..) (isUnitary_phaseOp ..) _

theorem embeds_stageRep (g : Γ × Γ) :
    Embeds (Prod.map id (Prod.map id pad)) ((stageRep Δ').act g) ((stageRep Δ).act g) := by
  simp only [stageRep, drawnRep, Representation.ctl, Representation.after, Representation.comp]
  exact .ctl fun _ => .ctl fun _ => h _

end

/-- The circuit `W_i` with the gate of order `16`, given the estimate for its operator on the given registers. -/
private theorem nearlyHidesOn_stage {Γ R : Type} [Group Γ] [Fintype R] [DecidableEq R] {c b d n : ℕ} {e : Γ ≃ V n}
    {Y : Regs c b d → Type} [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)] {pad : ∀ p, Y p ↪ R}
    {Δ : ∀ p, Representation (Γ × Γ) (Y p)} {T : Regs c b d → Action (V (n + n)) R}
    (acts : ∀ p, (T p).IsOn (pairCode e e) (pad p) (Δ p)) {φ K δ} {Φ : (∀ p, Y p) → ℂ}
    (near : Stab.Within (stageRep (Representation.pi Δ)) K δ
      (stageOp d φ (Representation.pi Δ) *ᵥ funMatrix (fun y => Four.pad (0, y)) *ᵥ Φ)) :
    NearlyHidesOn (fun y : StageReg c b d (∀ p, Y p) => ((y.1, y.2.1, fun p => pad p (y.2.2 p)), ()))
      (fun g => ((stageAction (e 1) T).beside Unit (pairCode e e g)).mat) K δ
      ((map (fun y => ((0, 0, fun p => pad p (y p)), ())) ⨾
        stageCircuit (fourierS (phaseGate Unit) _ _) (fun u => e (φ u)) T).mat *ᵥ Φ) := by
  choose Δ' is acts using fun p => (acts p).exists_embeds
  have all g : Embeds _ ((Representation.pi Δ').act g) ((Representation.pi Δ).act g) := .piKron fun p => acts p _
  obtain ⟨off, near⟩ := nearlyHidesOn_of_embeds
    (Function.injective_id.prodMap (Function.injective_id.prodMap (.piMap fun p => (pad p).injective)))
    (embeds_stageOp all φ) (embeds_stageRep all) near.nearlyHides
  rw [stageCircuit_mulVec is φ (fun (y : ∀ p, Y p) p => pad p (y p)), funext ((Action.Is.stageAction is).beside ·)]
  refine ⟨fun x hx => mul_eq_zero_of_left (off _ fun ⟨y, same⟩ => hx ⟨y, Prod.ext same rfl⟩) _, ?_⟩
  convert near using 1
  · ext
    simp [Representation.beside]
    rfl
  · ext
    simp [tensorOfTwo_apply]
    rfl

/-- PAPER. Proposition 37.12, for the circuit `stageCircuit` with the gate of order `16`. The string `e γ` represents
`γ`. The registers `Y p` are padded to registers `R` by idle qubits (`Stab.padding`). -/
theorem conversionOfKinds :
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (c b : ℕ) (S : Matrix ι ι ℚ) L N Ω κ (x : Fin c → Matrix ι ι ℚ)
      (x' : Fin b → Matrix ι ι ℚ) i, Rows S L N Ω κ x x' → 3 ≤ i → i + 4 ≤ κ →
      let Γ := GamTwo L N Ω κ
      let H := gamH S L N Ω κ
      let q := quad L N Ω κ x x' i
      ∀ (v : q.Valid H) (n d : ℕ) (e : Γ ≃ V n) (R : Type) [Fintype R] [DecidableEq R] (Y : Regs c b d → Type)
        [∀ p, Fintype (Y p)] [∀ p, DecidableEq (Y p)] (pad : ∀ p, Y p ↪ R) (Δ : ∀ p, Representation (Γ × Γ) (Y p))
        (T : Regs c b d → Action (V (n + n)) R) (Φ : ∀ p, Y p → ℂ),
      let code (g : Γ × Γ) : V (n + n) := Fin.append (e g.1) (e g.2)
      let W := stageCircuit (fourierS (phaseGate Unit) _ _) (fun u => e (q.φ u)) T
      1 ≤ d → (∀ p, (T p).IsOn code (pad p) (Δ p)) →
      ((∀ p, Hides (Δ p) (H.prod H ⊔ nabla v.lower) (Φ p)) ∨ ∀ p, Hides (Δ p) ((H ⊔ q.V₂).prod (H ⊔ q.V₂)) (Φ p)) →
      NearlyHidesOn (fun y : StageReg c b d (∀ p, Y p) => ((y.1, y.2.1, fun p => pad p (y.2.2 p)), ()))
        (fun g => ((stageAction (e 1) T).beside Unit (code g)).mat) (H.prod H ⊔ nabla v.upper) (4 * 2 ^ (-(d : ℝ) / 2))
        ((map (fun y => ((0, 0, fun p => pad p (y p)), ())) ⨾ W).mat *ᵥ fun y : ∀ p, Y p => ∏ p, Φ p (y p)) := by
  intro ι _ _ c b S L N Ω κ x x' i h hi hi' Γ H q v n d e R _ _ Y _ _ pad Δ T Φ code W hd acts
  exact fun hΦ => nearlyHidesOn_stage acts (h.within_stageOp hi hi' hd hΦ)

/-! ## Registers with the same basis states -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {c b κ i n d : ℕ} {S : Matrix ι ι ℚ} {L N : Submodule ℤ (ι → ℚ)}
  {Ω : EndStr ι} {x : Fin c → Matrix ι ι ℚ} {x' : Fin b → Matrix ι ι ℚ} {R : Type} [Fintype R] [DecidableEq R]
  {Δ : Regs c b d → Representation (GamTwo L N Ω κ × GamTwo L N Ω κ) R} {T : Regs c b d → Action (V (n + n)) R}
  {Φ : Regs c b d → R → ℂ}

/-- PAPER. Proposition 37.12, `conversionOfKinds`, if no register is padded. -/
theorem stageConversion (h : Rows S L N Ω κ x x') (hi : 3 ≤ i) (hi' : i + 4 ≤ κ) (hd : 1 ≤ d) (e : GamTwo L N Ω κ ≃ V n)
    (acts : ∀ p, (T p).Is (fun g => Fin.append (e g.1) (e g.2)) (Δ p)) :
    let H := gamH S L N Ω κ
    let q := quad L N Ω κ x x' i
    let W := stageCircuit (fourierS (phaseGate Unit) _ _) (fun u => e (q.φ u)) T
    ((∀ p, Hides (Δ p) (H.prod H ⊔ nabla (h.valid_quad hi hi').lower) (Φ p)) ∨
      ∀ p, Hides (Δ p) ((H ⊔ q.V₂).prod (H ⊔ q.V₂)) (Φ p)) →
    NearlyHides (fun g => ((stageAction (e 1) T).beside Unit (Fin.append (e g.1) (e g.2))).mat)
      (H.prod H ⊔ nabla (h.valid_quad hi hi').upper) (4 * 2 ^ (-(d : ℝ) / 2))
      ((map (fun y => ((0, 0, y), ())) ⨾ W).mat *ᵥ fun y => ∏ p, Φ p (y p)) := by
  intro H q W hΦ
  exact nearlyHides_unit (conversionOfKinds ι c b S L N Ω κ x x' i h hi hi' (h.valid_quad hi hi') n d e R _
    (fun _ => .refl R) Δ T Φ hd (fun p => ⟨Δ p, acts p, fun _ => rfl⟩) hΦ).2

/-- Proposition 37.12, read for the operator of the circuit. -/
theorem Rows.within_of_conversion (h : Rows S L N Ω κ x x') (hi : 3 ≤ i) (hi' : i + 4 ≤ κ) (hd : 1 ≤ d)
    {e : GamTwo L N Ω κ ≃ V n} (acts : ∀ p, (T p).Is (pairCode e e) (Δ p))
    (hΦ : (∀ p, Hides (Δ p) (h.H.prod h.H ⊔ nabla (h.valid_quad hi hi').lower) (Φ p)) ∨
      ∀ p, Hides (Δ p) ((h.H ⊔ (quad L N Ω κ x x' i).V₂).prod (h.H ⊔ (quad L N Ω κ x x' i).V₂)) (Φ p)) :
    Stab.Within (stageRep (Representation.pi Δ)) (h.H.prod h.H ⊔ nabla (h.valid_quad hi hi').upper) (delta d)
      (stageOp d (quad L N Ω κ x x' i).φ (Representation.pi Δ) *ᵥ funMatrix (fun y => pad (0, y)) *ᵥ
        tensorOfFamily Φ) := by
  have near := stageConversion h hi hi' hd e acts hΦ
  rw [stageCircuit_mulVec acts, act_stageAction acts] at near
  have given : nsq (tensorOfFamily Φ) = 1 := hΦ.elim (fun all => (Hides.pi all).nsq_eq) fun all => (Hides.pi all).nsq_eq
  refine within_of_nearlyHides ?_ near
  rw [nsq_mulVec_of_isometry _ (Fam.isUnitary_stageOp ..),
    nsq_mulVec_of_isometry _ (funMatrix_isometry fun _ _ same => congrArg (·.2.2) same)]
  exact given

end QL.Four
