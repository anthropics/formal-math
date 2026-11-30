/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Uniform.Template.Stg
import QL.Quantum.Uniform.Rules

/-! # What a uniform template does to the states

`HActs Q a o r L`: one uniform template without calls, on `r` registers, carries out a circuit that acts as `L 𝓑 j` on
the states that the text knows. The rules build the universal templates. -/

public section

namespace QL

open Crypto Matrix Hole Staged

/-- A uniform template of polynomial size and without calls acts on the states as `L 𝓑 j`. -/
@[expose]
def HActs [HMode] [Phase] (Q : QCtx) (a o r : Q.par.ι → ℕ) {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)]
    [∀ j, Fintype (A j)]
    (L : ∀ (𝓑 : Plug) j, (A j × 𝓑.Regs (r (Q.π j)) → ℂ) → B j × 𝓑.Regs (r (Q.π j)) → ℂ) : Prop :=
  ∃ C, HStg Q False a o (fun _ => 1) (fun _ => 0) r (.when ⊤) (.when ⊤) C ∧
    ∀ (𝓑 : Plug) [Fintype 𝓑.T] j Φ, (C 𝓑 j).mat *ᵥ Φ = L 𝓑 j Φ

namespace HActs

variable [HMode] [Phase] {Q : QCtx} {a o r n : Q.par.ι → ℕ} {A B C : Q.all.ι → Type} [∀ j, Enc (A j)]
  [∀ j, Enc (B j)] [∀ j, Enc (C j)] [∀ j, Fintype (A j)]
  {L L' : ∀ (𝓑 : Plug) j, (A j × 𝓑.Regs (r (Q.π j)) → ℂ) → B j × 𝓑.Regs (r (Q.π j)) → ℂ}

theorem congr (h : HActs Q a o r L) (e : ∀ 𝓑 j Φ, L 𝓑 j Φ = L' 𝓑 j Φ) : HActs Q a o r L' := funext₃ e ▸ h

/-- The template as one step. -/
theorem step (h : HActs Q a o r L) : HStg Q False a o (fun _ => 1) (fun _ => 0) r (.when ⊤) (.when ⊤)
    fun 𝓑 j => .step (.of fun q p => L 𝓑 j (Amp.ket p) q) :=
  have ⟨_, h, e⟩ := h
  h.fused.congr fun 𝓑 j => congrArg Staged.step <| Matrix.ext fun q p => by
    classical
    have := Fintype.ofInjective _ 𝓑.emb.injective
    exact .trans (by simp [mulVec, dotProduct, Amp.ket_apply]) (congrFun (e 𝓑 j (Amp.ket p)) q)

omit [HMode] [Phase] in
private theorem beside_mulVec {A B H : Type} [Fintype A] [Fintype H] (E : Staged A B) (Φ : A × H → ℂ) :
    (beside E).mat *ᵥ Φ = fun p => (E.mat *ᵥ fun x => Φ (x, p.2)) p.1 := by
  classical exact funext fun p => mat_beside (H := H) E ▸ Ket.kronecker_one_mulVec_apply ..

theorem small {U : ∀ j, Matrix (B j) (A j) ℂ} (h : QOp Q U) (hr : PolyU Q.par r) :
    HActs Q a o r fun _ j Φ p => (U j *ᵥ fun x => Φ (x, p.2)) p.1 :=
  ⟨_, .small h hr, fun _ _ _ => beside_mulVec _⟩

theorem comp [∀ j, Fintype (B j)]
    {M : ∀ (𝓑 : Plug) j, (B j × 𝓑.Regs (r (Q.π j)) → ℂ) → C j × 𝓑.Regs (r (Q.π j)) → ℂ}
    (h : HActs Q a o r L) (h' : HActs Q a o r M) : HActs Q a o r fun 𝓑 j Φ => M 𝓑 j (L 𝓑 j Φ) :=
  have ⟨_, h, e⟩ := h; have ⟨_, h', e'⟩ := h'
  ⟨_, (h.seq h').mono (.const 2) (fun _ => le_rfl) fun _ => le_rfl, fun 𝓑 _ j Φ => by
    rw [mat_seq, ← mulVec_mulVec, e, e']⟩

/-- A classical injection `f` with the left inverse `g`. -/
theorem inject [∀ j, Enc.Injective (B j)] [∀ j, Enc.Injective (A j)] [∀ j, DecidableEq (B j)] (hQ : Q.Ok) (hA : Q.Reg A)
    (hB : Q.Reg B) (hr : PolyU Q.par r)
    {f : ∀ j, A j → B j} {g : ∀ j, B j → A j} (hf : Poly (Q.on A) fun p => f p.1 p.2.1)
    (hg : Poly (Q.on B) fun p => g p.1 p.2.1) (inv : ∀ j, (g j).LeftInverse (f j)) :
    HActs Q a o r fun _ j Φ p => if f j (g j p.1) = p.1 then Φ (g j p.1, p.2) else 0 :=
  (small (QOp.funMatrix hQ hA hB g hf (hg.extMono fun _ _ _ => trivial) inv) hr).congr
    fun _ j Φ => funext fun p => by
      split_ifs with h
      exacts [(congrArg _ h.symm).trans (funMatrix_mulVec_apply (inv j).injective ..),
        funMatrix_mulVec_of_ne (fun x e => h (by rw [e, inv j])) _]

/-- A classical involution. -/
theorem perm [∀ j, Enc.Injective (A j)] [∀ j, DecidableEq (A j)] (hQ : Q.Ok) (hA : Q.Reg A) (hr : PolyU Q.par r)
    {f : ∀ j, A j → A j} (hf : Poly (Q.on A) fun p => f p.1 p.2.1) (inv : ∀ j, (f j).Involutive) :
    HActs Q a o r fun _ j Φ p => Φ (f j p.1, p.2) :=
  (inject hQ hA hA hr hf hf inv).congr fun _ j _ => funext fun _ => ite_eq_left (inv j _)

variable [∀ j, Fintype (C j)] [∀ j, Enc.Injective (C j)] [∀ j, DecidableEq (C j)]

theorem ctl {L : ∀ (𝓑 : Plug) j (_ : C j), (A j × 𝓑.Regs (r (Q.π j)) → ℂ) → B j × 𝓑.Regs (r (Q.π j)) → ℂ} (hQ : Q.Ok)
    (hC : Q.Reg C) (h : HActs (Q.reg C) a o r fun 𝓑 p => L 𝓑 p.1 p.2.1) :
    HActs Q a o r (A := fun j => C j × A j) (B := fun j => C j × B j)
      fun 𝓑 j Φ p => L 𝓑 j p.1.1 (fun q => Φ ((p.1.1, q.1), q.2)) (p.1.2, p.2) :=
  have ⟨E, h, e⟩ := h
  ⟨_, ((HStg.guided (C := fun 𝓑 j x => E 𝓑 ⟨j, x, trivial⟩) (P := ⊤) (P' := ⊤) hQ (.of_small hC) h).mono (.const 2)
      (fun _ => le_rfl) fun _ => le_rfl).codes (by simp [Codes.when]) (by simp [Codes.when]),
    fun 𝓑 _ j _ => funext fun p => by
      rw [mat_guided, ctl_mulVec_apply]
      exact congrFun (e 𝓑 ⟨j, p.1.1, trivial⟩ _) _⟩

theorem idle (hQ : Q.Ok) (hC : Q.Reg C) (h : HActs Q a o r L) :
    HActs Q a o r (A := fun j => C j × A j) (B := fun j => C j × B j)
      fun 𝓑 j Φ p => L 𝓑 j (fun q => Φ ((p.1.1, q.1), q.2)) (p.1.2, p.2) :=
  have ⟨_, h, e⟩ := h
  ctl (L := fun 𝓑 j _ => L 𝓑 j) hQ hC
    ⟨_, (h.weaken hC).mono (.const 2) (fun _ => le_rfl) fun _ => le_rfl, fun 𝓑 _ p => e 𝓑 p.1⟩

/-- An ancilla register holds `f x` before and after. -/
theorem anc [∀ j, Enc.Injective (A j)] [∀ j, DecidableEq (A j)] (hQ : Q.Ok) (hA : Q.Reg A) (hC : Q.Reg C)
    (hr : PolyU Q.par r) {f : ∀ j, A j → C j} (hf : Poly (Q.on A) fun p => f p.1 p.2.1)
    {L : ∀ (𝓑 : Plug) j, ((A j × C j) × 𝓑.Regs (r (Q.π j)) → ℂ) → (A j × C j) × 𝓑.Regs (r (Q.π j)) → ℂ}
    (h : HActs Q a o r L)
    (supp : ∀ 𝓑 j Φ, (∀ p, Φ p ≠ 0 → p.1.2 = f j p.1.1) → ∀ p, L 𝓑 j Φ p ≠ 0 → p.1.2 = f j p.1.1) :
    HActs Q a o r fun 𝓑 j Φ p =>
      L 𝓑 j (fun q => if q.1.2 = f j q.1.1 then Φ (q.1.1, q.2) else 0) ((p.1, f j p.1), p.2) := by
  classical
  have put : HActs Q a o r fun _ j Φ (q : (A j × C j) × _) =>
      if q.1.2 = f j q.1.1 then Φ (q.1.1, q.2) else 0 :=
    (small (QOp.compute hQ hA hC hf) hr).congr fun _ j Φ => funext fun ⟨⟨x, b⟩, h⟩ => by
      simp [mulVec, dotProduct, funMatrix_apply, ite_and]
  obtain ⟨E, hE, e⟩ := put.comp h
  have kept (𝓑 : Plug) [Fintype 𝓑.T] j Φ q (ne : ((E 𝓑 j).mat *ᵥ Φ) q ≠ 0) : q.1.2 = f j q.1.1 :=
    supp 𝓑 j _ (fun _ h => not_not.1 fun n => h (ite_eq_right n)) q (e 𝓑 j Φ ▸ ne)
  have held := hE.settled (β₁ := .when fun j z => z.2 = f j z.1)
    (fun _ _ _ => by simp [Codes.when, em]) fun 𝓑 j p q ne _ => by
      have := Fintype.ofInjective _ 𝓑.emb.injective
      simpa [Codes.when] using kept 𝓑 j (Pi.single p 1) q (by simpa using ne)
  have drop := QStg.map (rev := False) (P := fun j z => z.2 = f j z.1) (P' := ⊤) hQ
    ((QCtx.Occ.of_small (hA.prod hC)).mono fun _ _ _ => trivial) (.of_small hA) (f := fun _ => Prod.fst)
    (fun j x => (x, f j x)) Poly.var.fst (Poly.var.mk (hf.extMono fun _ _ _ => trivial))
    (fun _ _ same => Prod.ext rfl same.symm) (fun _ _ _ => trivial) nofun
  refine ⟨_, (held.seq (.small drop hr)).mono (.const 2) (fun _ => le_rfl) fun _ => le_rfl,
    fun 𝓑 _ j Φ => funext fun p => ?_⟩
  rw [mat_seq, ← mulVec_mulVec, beside_mulVec, mat_settled]
  refine (Finset.sum_eq_single (p.1, f j p.1) (fun z _ ne => ?_) (by simp)).trans (by simp [funMatrix_apply, e])
  by_cases same : p.1 = z.1
  · exact mul_eq_zero_of_right _ (not_not.1 fun h => ne (Prod.ext same.symm (same ▸ kept 𝓑 j Φ _ h)))
  · simp [funMatrix_apply, same]

/-- `n` templates in turn; `M j l` is the action of the first `l`. -/
theorem iter [∀ j, Enc.Injective (A j)] (hQ : Q.Ok) (hA : Q.Reg A) (hr : PolyU Q.par r)
    (hn : PolyU Q.par n) {L : ∀ (𝓑 : Plug) (p : (Q.round n).all.ι),
      (A p.1 × 𝓑.Regs (r (Q.π p.1)) → ℂ) → A p.1 × 𝓑.Regs (r (Q.π p.1)) → ℂ}
    (h : HActs (Q.round n) (fun p => a p.1) (fun p => o p.1) (fun p => r p.1) L)
    {M : ∀ (𝓑 : Plug) j (_ : ℕ), (A j × 𝓑.Regs (r (Q.π j)) → ℂ) → A j × 𝓑.Regs (r (Q.π j)) → ℂ}
    (h₀ : ∀ 𝓑 j Φ, M 𝓑 j 0 Φ = Φ) (hM : ∀ 𝓑 j l hl Φ, M 𝓑 j (l + 1) Φ = L 𝓑 ⟨j, ⟨l⟩, hl⟩ (M 𝓑 j l Φ)) :
    HActs Q a o r fun 𝓑 j => M 𝓑 j (n (Q.π j)) := by
  classical
  obtain ⟨E, h, e⟩ := h
  let V (𝓑 : Plug) j l : Staged (A j × 𝓑.Regs (r (Q.π j))) (A j × 𝓑.Regs (r (Q.π j))) :=
    if hl : l < n (Q.π j) then E 𝓑 ⟨j, ⟨l⟩, hl⟩ else .step 0
  let P (𝓑 : Plug) j l : Staged (A j × 𝓑.Regs (r (Q.π j))) _ := Nat.rec (beside (.map id)) (fun l P => P ⨾ V 𝓑 j l) l
  have all := HStg.chain (S := fun _ j _ => A j) (σ := fun 𝓑 j _ => Codes.when ⊤ 𝓑 j) (E := P) (V := V)
    (M := fun _ _ => 1) (d := fun _ _ => 0) hn (fun _ _ _ => rfl) (.idle hQ (QCtx.Occ.of_small hA).when hr)
    (h.congr fun _ p => .symm (dite_eq_left (show p.2.1.n < n (Q.π p.1) from p.2.2))) fun _ _ _ => Tally.add_sum_mem
  refine ⟨_, all.mono (hn.bd.mul (.const 2)) (fun _ => by simp) fun _ => by simp, fun 𝓑 _ j Φ => ?_⟩
  suffices ∀ l ≤ n (Q.π j), (P 𝓑 j l).mat *ᵥ Φ = M 𝓑 j l Φ from this _ le_rfl
  intro l hl
  induction l with
  | zero =>
    exact (beside_mulVec ..).trans
      (.trans (funext fun _ => by simp [mulVec, dotProduct, funMatrix_apply]) (h₀ ..).symm)
  | succ l ih =>
    rw [hM 𝓑 j l hl, ← ih (by omega), ← e, mulVec_mulVec, ← mat_seq]
    simp only [P, V, show l < n (Q.π j) from hl, dite_true]

end HActs

end QL
