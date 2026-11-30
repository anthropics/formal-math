/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Stack.InFrame
import QL.Text.Alg.Value.Output

/-! # Deterministic programs in a frame

Elementary errands are proved without a bound for the memory; `Errand.within` gets it from the time. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape

/-- One program takes the stacks from `L i` to `L' i` and returns `b i`, in time `(N i + 1) · poly`. -/
@[expose] def Errand (Γ : Ctx) (V : Γ.ι → List BinaryTree) (M : Γ.ι → ℕ∞) (L L' : Γ.ι → St) (N : Γ.ι → ℕ)
    {β : Γ.ι → Type} [∀ i, Enc (β i)] (b : ∀ i, β i) : Prop :=
  InFrame Γ V M L (S := fun _ => noInterface) (fun _ => ⊤) (fun i _ => L' i) fun i => charge (N i) (b i)

variable {Γ Δ : Ctx} {V W : Γ.ι → List BinaryTree} {M M' : Γ.ι → ℕ∞} {L L₁ L₂ : Γ.ι → St} {N N' n : Γ.ι → ℕ}
  {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] [∀ i, InterfaceCode (S' i)]
  [∀ i, SigBig (S' i)] {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
  {ans : ∀ i, AllowedAnswers (S i)} {ans' : ∀ i, AllowedAnswers (S' i)} {L' : ∀ i, β i → St} {t : ∀ i, Alg (S i) (β i)}
  {R R' : Γ.ι → Prop} {a : ∀ i, α i} {b : ∀ i, β i}

/-- A run of at most `B` steps does not raise the stacks by more than `B`. -/
private theorem Tape.SimB.within {α : Type} [Enc α] {a : α} {c x : BinaryTree} {σ σ' : St} {w n K Z : ℕ} {h H : ℕ∞}
    (sim : SimB (S := noInterface) ⊤ c x σ w ⊤ (fun _ => σ') (charge n a) K Z) (low : σ.Le h)
    (room : h + (K * (n + 2) : ℕ) ≤ H) :
    SimB (S := noInterface) ⊤ c x σ w H (fun _ => σ') (charge n a) K Z := by
  intro ω W κ E ρ _ hw hH _ m k₀ μ r
  let Enough (m d : ℕ) (v k : BinaryTree) (s : St) : Prop :=
    ∀ g : ℕ∞, s.Le g → g + d ≤ H → ∀ j ≤ m, W.T j v k s μ ≤ d * W.τ + W.T j (enc a) k₀ σ' μ
  have next {m v k s v' k' s'}
      (step : ∀ g : ℕ∞, s.Le g → g + 1 ≤ H → s'.Le (g + 1) ∧ ∀ j, W.T (j + 1) v k s μ ≤ W.τ + W.T j v' k' s' μ) :
      ⨅ (d : ℕ) (_ : Enough (m + 1) d v k s), (d : ℝ≥0∞) ≤ 1 + ⨅ (d : ℕ) (_ : Enough m d v' k' s'), (d : ℝ≥0∞) := by
    simp only [ENNReal.add_iInf]
    refine le_iInf₂ fun d hd => (iInf₂_le (d + 1) fun g hg le j hj => ?_).trans_eq (by rw [Nat.cast_succ, add_comm])
    rw [Nat.cast_succ, add_comm (d : ℕ∞), ← add_assoc] at le
    obtain ⟨hs', run⟩ := step g hg (le_self_add.trans le)
    obtain _ | j := j
    · simp [W.zero]
    · grw [run j, hd _ hs' le j (by omega), W.mono j (enc a), Nat.cast_succ, add_one_mul, add_left_comm, add_assoc]
  let steps : World Unit :=
    { T m v k s _ := ⨅ (d : ℕ) (_ : Enough m d v k s), (d : ℝ≥0∞)
      τ := 1, cap := W.cap, width := W.width, height := ⊤, most := W.most, marking := .forbid
      note _ _ _ _ _ _ _ := le_top.trans_eq (add_top _).symm
      stamp _ _ _ _ _ _ _ := le_top.trans_eq (add_top _).symm
      zero v k s _ :=
        le_antisymm ((iInf₂_le 0 fun _ _ _ j hj => by simp [Nat.le_zero.1 hj, W.zero]).trans_eq Nat.cast_zero) zero_le
      mono m v k s _ := iInf_mono fun d => iInf_const_mono fun hd g hg le j hj => hd g hg le j (hj.trans m.le_succ)
      step m v c k s _ hc e hd := next fun g hg _ => ⟨hg.mono le_self_add, fun j => W.step j v c k s μ hc e hd⟩
      push m j y k s _ hj _ hd := next fun g hg le => ⟨hg.put le_rfl, fun i => W.push i j y k s μ hj
        ((ENat.add_one_le_iff (ENat.natCast_ne_top _)).1 ((add_le_add_left (hg j) 1).trans (le.trans hH))) hd⟩
      pop m j k s _ hj hd := next fun g hg _ => ⟨hg.pop.mono le_self_add, fun i => W.pop i j k s μ hj hd⟩ }
  have count := sim Unit steps κ nofun ρ ⟨nofun⟩ hw le_rfl nofun m k₀ () r
  have goal : steps.T m (enc a) k₀ σ' () = 0 :=
    le_antisymm ((iInf₂_le 0 fun _ _ _ _ _ => le_add_self).trans_eq Nat.cast_zero) zero_le
  rw [wp_charge_apply, goal] at count
  have lt : steps.T m (κ ⫶ x) (c ⫶ k₀) σ () < (K * (n + 2) + 1 : ℕ) :=
    count.trans_lt (by simp only [steps]; norm_cast; nlinarith)
  obtain ⟨d, hd, lt⟩ : ∃ d, Enough m d (κ ⫶ x) (c ⫶ k₀) σ ∧ d < K * (n + 2) + 1 := by
    simpa [steps, iInf_lt_iff, -Nat.cast_add] using lt
  have le : (d : ℝ≥0∞) ≤ K + (n + 1) * K := by norm_cast; nlinarith
  grw [hd h low (le_trans (by gcongr; omega) room) m le_rfl, le, wp_charge_apply, add_mul, mul_assoc, add_assoc]

namespace Errand

private theorem same_charge {S S' : Interface} {α ω : Type} {n : ℕ} {a : α} (_ : Marking (ω → ℝ≥0∞)) (E : FnT S ω)
    (E' : FnT S' ω) (y f μ) :
    (charge n a).wp E' y f μ ≤ (charge n a).wp E y f μ := by simp only [wp_charge_apply, le_refl]

theorem work (h : Errand Γ V M L L₁ N b) : InFrame Γ V M L ans (fun i _ => L₁ i) fun i => charge (N i) (b i) :=
  InFrame.lift h (fun _ _ => same_charge) fun _ _ o => out_charge.2 (out_charge.1 o)

theorem of_work (h : InFrame Γ V M L ans L' fun i => charge (N i) (b i)) :
    Errand Γ V M L (fun i => L' i (b i)) N b := by
  refine (h.lift (fun _ _ => same_charge) fun _ _ o => out_charge.2 (out_charge.1 o)).ends fun _ _ o => ?_
  rw [out_charge.1 o]

theorem cond {c : Γ.ι → BinaryTree} (hc : Computes Γ c) (hR : TellsApart c R R')
    (h : Errand (Γ.sub R) (fun p => V p.1) (fun p => M p.1) (fun p => L p.1) (fun p => L₁ p.1) (fun p => N p.1)
      fun p => b p.1)
    (h' : Errand (Γ.sub R') (fun p => V p.1) (fun p => M p.1) (fun p => L p.1) (fun p => L₁ p.1) (fun p => N p.1)
      fun p => b p.1) : Errand Γ V M L L₁ N b := InFrame.cond hc hR h h'

theorem starts (h : Errand Γ V M L₁ L₂ N b) (e : ∀ i, L₁ i = L i) : Errand Γ V M L L₂ N b := funext e ▸ h

theorem ends (h : Errand Γ V M L L₁ N b) (e : ∀ i, L₁ i = L₂ i) : Errand Γ V M L L₂ N b := funext e ▸ h

/-- Another result with the same encoding. -/
theorem of_enc (h : Errand Γ V M L L₁ N b) (e : ∀ i, enc (b i) = enc (a i)) : Errand Γ V M L L₁ N a := by
  refine InFrame.refine h (fun i _ => b i) (.const 1) (fun _ => .of_le fun _ _ _ _ _ _ _ => ?_)
    (fun i _ o => ⟨out_charge.1 o ▸ e i, rfl⟩) fun _ _ _ => out_charge.2 rfl
  simp only [wp_charge_apply, le_refl]

theorem fit (h : Errand Γ V M L L₁ N b) (hN : Fit Γ (fun i => N' i) N) : Errand Γ V M L L₁ N' b := by
  obtain ⟨_, hK, le⟩ := hN.exists_nat
  exact InFrame.refine h (fun _ x => x) (hK.add (.const 1)) (fun i => .charge (φ := fun x => x) (le i))
    (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ o => out_charge.2 (out_charge.1 o)

theorem of_pure (h : InFrame Γ V M L (S := fun _ => noInterface) (fun _ => ⊤) (fun i _ => L₁ i) fun i => .pure (b i)) :
    Errand Γ V M L L₁ N b :=
  h.refine (fun _ x => x) (.const 0) (fun _ => .pure_charge (φ := fun x => x)) (fun _ _ _ => ⟨rfl, rfl⟩)
    fun _ _ => out_charge.1

theorem give (h : Poly Γ b) : Errand Γ V M L L N b := of_pure (.pure h fun _ => rfl)

/-- Nothing is left to do; `v` is the encoding of the result. -/
theorem finish {v : Γ.ι → BinaryTree} (h : PolyT Γ v) (e : ∀ i, v i = enc (b i)) (same : ∀ i, L i = L₁ i) :
    Errand Γ V M L L₁ N b := ((give (β := fun _ => BinaryTree) h).of_enc e).ends same

end Errand

local_rules Errand

namespace InFrame

/-- An errand, then an algorithm that is given its result. -/
theorem afterGiven (h : Errand Γ V M L L₁ N a)
    (h' : InFrame (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => M p.1) (fun p => L₁ p.1) (fun p => ans p.1)
      (fun p => L' p.1) fun p => t p.1) : InFrame Γ V M L ans L' fun i => after (N i) (t i) := by
  have both := h.work.bind (k := fun i _ => t i) (h'.le (Ctx.Le.refl.ext.cut .var fun p => out_charge.1 p.2.2))
  exact both.refine (fun _ x => x) (.const 1) (fun _ => .charge_bind) (fun _ _ _ => ⟨rfl, rfl⟩)
    fun _ _ o => ⟨_, out_charge.2 rfl, out_after.1 o⟩

theorem after (h : Errand Γ V M L L₁ N a) (h' : InFrame Γ V M L₁ ans L' t) :
    InFrame Γ V M L ans L' fun i => after (N i) (t i) := afterGiven h (h'.le Ctx.Le.refl.ext)

/-- A short errand, then an algorithm. -/
theorem first (h : Errand Γ V M L L₁ (fun _ => 0) a) (h' : InFrame Γ V M L₁ ans L' t) : InFrame Γ V M L ans L' t :=
  (after h h').refine (fun _ x => x) (.const 2) (fun _ => Refines.refl.after_left) (fun _ _ _ => ⟨rfl, rfl⟩)
    fun _ _ => out_after.2

/-- An algorithm, then an errand. -/
theorem andThen {n : ∀ i, β i → ℕ} {f : ∀ i, β i → γ i} {L'' : ∀ i, γ i → St} (h : InFrame Γ V M L ans L' t)
    (h' : Errand (Γ.ext β fun i => (t i).Out (ans i)) (fun p => V p.1) (fun p => M p.1) (fun p => L' p.1 p.2.1)
      (fun p => L'' p.1 (f p.1 p.2.1)) (fun p => n p.1 p.2.1) fun p => f p.1 p.2.1) :
    InFrame Γ V M L ans L'' fun i => (t i).bind fun x => charge (n i x) (f i x) :=
  h.bind (h'.work.ends fun _ _ o => by rw [out_charge.1 o])

end InFrame

namespace Errand

/-- The result of the first errand is given to the second. -/
theorem bind (h : Errand Γ V M L L₁ N a)
    (h' : Errand (Γ.ext α fun i x => x = a i) (fun p => V p.1) (fun p => M p.1) (fun p => L₁ p.1) (fun p => L₂ p.1)
      (fun p => N p.1) fun p => b p.1) : Errand Γ V M L L₂ N b := by
  have both := InFrame.afterGiven (S := fun _ => noInterface) (ans := fun _ => ⊤) (t := fun i => charge (N i) (b i))
    (L' := fun i _ => L₂ i) h h'.work
  refine both.refine (fun _ x => x) (.const 2) (fun i _ _ _ x _ _ _ => ?_) (fun _ _ _ => ⟨rfl, rfl⟩)
    fun _ _ => out_after.2
  simp only [wp_after_apply, wp_charge_apply]
  exact le_add_left (le_of_eq (by push_cast; ring))

theorem seq (h : Errand Γ V M L L₁ N a) (h' : Errand Γ V M L₁ L₂ N b) : Errand Γ V M L L₂ N b :=
  h.bind (h'.le Ctx.Le.refl.ext)

theorem cases (hR : Poly Γ R)
    (h : Errand (Γ.sub R) (fun p => V p.1) (fun p => M p.1) (fun p => L p.1) (fun p => L₁ p.1) (fun p => N p.1)
      fun p => b p.1)
    (h' : Errand (Γ.sub fun i => ¬R i) (fun p => V p.1) (fun p => M p.1) (fun p => L p.1) (fun p => L₁ p.1)
      (fun p => N p.1) fun p => b p.1) : Errand Γ V M L L₁ N b := by
  refine cond hR.1 (fun i => ?_) h h'
  by_cases R i <;> simp [enc_prop, *]

/-- A loop on states `x` with `I i x`, in which the stacks hold `La i x`; the potential `Φ` pays the cost `c i x` of a
round. -/
theorem loop {x₀ : ∀ i, α i} (I : ∀ i, α i → Prop) (La Lb : ∀ i, α i → St) (step : ∀ i, α i → α i ⊕ β i)
    (c Φ : ∀ i, α i → ℕ) (hx : Poly Γ x₀) (h₀ : ∀ i, I i (x₀ i) ∧ La i (x₀ i) = L i ∧ Φ i (x₀ i) ≤ N i)
    (small : Small Γ α I)
    (body : Errand (Γ.ext α I) (fun p => V p.1) (fun p => M p.1) (fun p => La p.1 p.2.1) (fun p => Lb p.1 p.2.1)
      (fun p => c p.1 p.2.1) fun p => step p.1 p.2.1)
    (more : ∀ i x y, I i x → step i x = .inl y → I i y ∧ Lb i x = La i y ∧ c i x + Φ i y < Φ i x)
    (stop : ∀ i x r, I i x → step i x = .inr r → r = b i ∧ Lb i x = L₁ i ∧ c i x ≤ Φ i x) : Errand Γ V M L L₁ N b := by
  have inv i x (r : Reach (S := noInterface) ⊤ (fun x => charge (c i x) (step i x)) (x₀ i) x) : I i x :=
    r.inv (h₀ i).1 fun x y hx o => (more i x y hx (out_charge.1 o).symm).1
  have run i := loop_of_steps (b := fun x => charge (c i x) (step i x)) (a := b i) (I i) (c i) (Φ i) (h₀ i).1
    (fun _ _ => out_charge.1) (fun _ => by simp [events]) (fun x y hx e => (more i x y hx e).imp_right (·.2))
    fun x r hx e => (stop i x r hx e).imp_right (·.2)
  have rounds := InFrame.loop (V := V) (M := M) (S := fun _ => noInterface) (ans := fun _ => ⊤) (L' := fun i _ => L₁ i)
    (La := La) (r := fun i x => charge (c i x) (step i x)) hx (fun i => (h₀ i).2.1)
    ((InFrame.le body (.extMono inv)).ends ?_) (small.mono inv)
  · refine rounds.refine (fun i _ => b i) (.const 2) (fun i => (run i).1.refines_charge ((run i).2.trans ?_)
      (Unmarked.silent (by simp))) (fun _ _ o => ⟨out_charge.1 o ▸ rfl, rfl⟩)
      fun i _ _ => (Halts.of_events (run i).2).out.elim fun x o => (run i).1 x o ▸ o
    exact_mod_cast (by have := (h₀ i).2.2; omega)
  · rintro p (y | r) o
    exacts [(more _ _ y (inv _ _ p.2.2) (out_charge.1 o).symm).2.1,
      (stop _ _ r (inv _ _ p.2.2) (out_charge.1 o).symm).2.1]

/-- The stacks grow by no more than the time. -/
theorem within (h : Errand Γ (fun _ => []) (fun _ => ⊤) L L₁ N b) (low : Shallow Γ M L) (hN : Fit Γ M N) :
    Errand Γ V M L L₁ N b := by
  obtain ⟨n, hn, low⟩ := low
  obtain ⟨w, A, -, run⟩ := InFrame.dropVars (V := V) h
  obtain ⟨c, K, Z, hK, hZ, sim⟩ := run.sim
  refine ⟨w, _, FitM.add hn.weaken (hN.succ.succ.weaken.mul hK), .intro (c := c) hK hK hZ (fun p => ?_) run.small⟩
  exact SimB.within ((sim p).wide le_rfl le_top) (p.2.2.over_le (low p.1)) (add_assoc ..).le

end Errand

end QL
