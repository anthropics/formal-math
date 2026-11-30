/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Four.Stage
public import QL.P01.Four.System.PolySystem
import QL.Data.Matrix.Basic

/-! # The selection circuit of Construction 37.11: registers and classical computations -/

public section

namespace QL

open Sieve F2 Stab Four Four.Pos

namespace Four

/-! Short cuts for the search of instances. -/

instance (n m : ℕ) : Enc.Injective (Pos n m) := inferInstance
instance (c b d : ℕ) : Enc.Injective (Fam c b d) := inferInstance
instance (c b d : ℕ) : Enc.Injective ((Regs c b d → ZMod 2) × Anc c b d × ZMod 2) := inferInstance

end Four

section
variable {Γ : Ctx} {c b d : Γ.ι → ℕ}

derive_poly unary n₀

theorem PolyEnum.bit : PolyEnum Γ fun _ => ZMod 2 := .const

theorem PolyEnum.regs (hc : PolyU Γ c) (hb : PolyU Γ b) (hd : PolyU Γ d) :
    PolyEnum Γ fun i => Regs (c i) (b i) (d i) := by
  poly

namespace Poly

derive_poly inA inB given each result
derive_poly Pos.glue

section
variable {I J J' : Γ.ι → Type} [∀ i, Enumeration (I i)] [∀ i, Enc (I i)] [∀ i, Enc.Injective (I i)]
  [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] [∀ i, Enumeration (J' i)] [∀ i, Enc (J' i)]
  [∀ i, Enc.Injective (J' i)]

@[poly] theorem sgAt (hJ : PolyEnum Γ J) (hJ' : PolyEnum Γ J') {η : ∀ i, Sg (I i × J i) (I i × J' i)} {x : ∀ i, I i}
    (hη : Poly Γ η) (hx : Poly Γ x) : Poly Γ fun i => (η i).at (x i) := by poly [Sg.at]

omit [∀ i, Enc.Injective (J i)]

@[poly] theorem low {v : ∀ i, J i → ZMod 16} (hv : Poly Γ v) : Poly Γ fun i => low (v i) :=
  fun_map (φ := fun _ (x : ZMod 16) => (x.val : ZMod 4)) hv (zmod_natCast (const 4) (zmod_val (q := fun _ => 16) var))

@[poly] theorem quarter {v : ∀ i, J i → ZMod 16} (hv : Poly Γ v) : Poly Γ fun i => quarter (v i) :=
  fun_map (φ := fun _ (x : ZMod 16) => ((x.val / 4 : ℕ) : ZMod 4)) hv (by poly)

end

section
variable (hc : PolyU Γ c) (hb : PolyU Γ b) (hd : PolyU Γ d) {η : ∀ i, Fam (c i) (b i) (d i)} (hη : Poly Γ η)
  {a₁ a₂ b₁ b₂ : ∀ i, V (c i + d i)} {y : ∀ i, V (Four.n₀ (c i) (b i) (d i))}
include hc hb hη

@[poly] private theorem famAt {x : ∀ i, Regs (c i) (b i) (d i) × ZMod 2} (hx : Poly Γ x) :
    Poly Γ fun i => (η i).at (x i) :=
  have family := sgAt (.fin hc) (.fin hb) hη hx
  (fitVec hc family.fst).mk (fitVec hb family.snd)

include hd

/-- The `τ_p`, `δ_p`, `v_p` are computed from `η`. -/
private theorem famData : Poly Γ fun i => ((η i).τ, (η i).δ, (η i).v) :=
  have hJ := PolyEnum.regs hc hb hd
  .mk (.lam hJ (fitVec hc.weaken (by poly [Fam.τ]))) (.mk (.lam hJ (fitVec hc.weaken (by poly [Fam.δ])))
    (.lam hJ (fitVec hb.weaken (by poly [Fam.v]))))

private derive_poly Fam.Matched

private theorem famSum {W : ∀ i, Regs (c i) (b i) (d i) × ZMod 2 → Bool}
    (hW : Poly (Γ.all fun i => Regs (c i) (b i) (d i) × ZMod 2) fun p => W p.1 p.2.1) :
    Poly Γ fun i => (η i).sum (W i) := by
  have hs := (finset_univ ((PolyEnum.regs hc hb hd).prod .bit)).finset_filter (P := fun i x => W i x) hW.ofAll.eq_true
  have h := famAt (Γ := Γ.ext _ fun i x => x ∈ Finset.univ.filter fun x => W i x) hc.weaken hb.weaken hη.weaken var
  exact ((fitVec hc (finset_sum_pi (.fin hc) hs h.fst (by poly))).mk
    (fitVec hb (finset_sum_pi (.fin hb) hs h.snd (by poly)))).congr fun _ =>
      Prod.ext Prod.fst_sum.symm Prod.snd_sum.symm

section
variable {τ : ∀ i, Regs (c i) (b i) (d i) → Fin (c i) → ZMod 4} (hτ : Poly Γ τ)
omit hη
include hτ

omit hb in
private theorem famCols {f : ∀ i, Fin (c i + d i) → Regs (c i) (b i) (d i)}
    (hf : Poly (Γ.all fun i => Fin (c i + d i)) fun p => f p.1 p.2.1) : Poly Γ fun i => Fam.cols (τ i) (f i) :=
  fitMatrix hc (hc.un_add hd) (by poly [Fam.cols])

@[poly] private theorem rhsA₁ : Poly Γ fun i => Fam.rhsA₁ (τ i) := fitVec hc (by poly [Fam.rhsA₁])

@[poly] private theorem rhsB₁ : Poly Γ fun i => Fam.rhsB₁ (τ i) := fitVec hc (by poly [Fam.rhsB₁])

@[poly] private theorem numA₂ (ha₁ : Poly Γ a₁) : Poly Γ fun i => Fam.numA₂ (τ i) (a₁ i) :=
  fitVec hc (by poly [Fam.numA₂])

@[poly] private theorem numB₂ (hb₁ : Poly Γ b₁) : Poly Γ fun i => Fam.numB₂ (τ i) (b₁ i) :=
  fitVec hc (by poly [Fam.numB₂])

end

/-- `η(A₀)` and `η(B₀)`. -/
private theorem famSums (ha₁ : Poly Γ a₁) (ha₂ : Poly Γ a₂) (hb₁ : Poly Γ b₁) (hb₂ : Poly Γ b₂) :
    Poly Γ fun i => ((η i).sumA₀ (a₁ i) (a₂ i) (b₁ i) (b₂ i), (η i).sumB₀ (a₁ i) (a₂ i) (b₁ i) (b₂ i)) := by
  poly [Fam.sumA₀, Fam.sumB₀, famSum]

variable {δ : ∀ i, Regs (c i) (b i) (d i) → Fin (c i) → ZMod 4} {v : ∀ i, Regs (c i) (b i) (d i) → Fin (b i) → ZMod 4}
  {A₀ B₀ : ∀ i, Sg (Fin (c i)) (Fin (b i))} {d₀ nA nB nX : ∀ i, Fin (c i) → ZMod 4} {f₀ : ∀ i, Fin (b i) → ZMod 4}
  {f f' : Γ.ι → ZMod 2}
omit hη

omit hd in
/-- `d₀` and `f₀`. -/
private theorem famOffsets (hA : Poly Γ A₀) (hB : Poly Γ B₀) :
    Poly Γ fun i => (Fam.d₀ (A₀ i) (B₀ i), Fam.f₀ (A₀ i) (B₀ i)) :=
  (fitVec hc (by poly [Fam.d₀])).mk (fitVec hb (by poly [Fam.f₀]))

private theorem sysY (hδ : Poly Γ δ) (hv : Poly Γ v) (hd₀ : Poly Γ d₀) (hf₀ : Poly Γ f₀) :
    Poly Γ fun i => Fam.sysY (δ i) (v i) (d₀ i) (f₀ i) := by poly [Fam.sysY]

private theorem numX (hδ : Poly Γ δ) (hd₀ : Poly Γ d₀) (hy : Poly Γ y) : Poly Γ fun i => Fam.numX (δ i) (d₀ i) (y i) :=
  fitVec hc (by poly [Fam.numX])

private theorem sysX (hδ : Poly Γ δ) (hv : Poly Γ v) (hB : Poly Γ B₀) (hX : Poly Γ nX) :
    Poly Γ fun i => Fam.sysX (δ i) (v i) (B₀ i) (nX i) := by poly [Fam.sysX]

omit hb in
private theorem bad {s : ∀ i, Sg (Fin (c i)) (Fin (b i)) × Sg (Fin (c i)) (Fin (b i))}
    {M : ∀ i, let X := Matrix (Fin (c i)) (Fin (c i + d i)) (ZMod 2); X × X × X × X} {r : ∀ i, V (c i) × V (c i)}
    (hs : Poly Γ s) (hM : Poly Γ M) (hr : Poly Γ r) (hA : Poly Γ nA) (hB : Poly Γ nB) (hX : Poly Γ nX) (hf : Poly Γ f)
    (hf' : Poly Γ f') : Poly Γ fun i =>
      Fam.Bad (s i).1 (s i).2 (M i).1 (M i).2.1 (M i).2.2.1 (M i).2.2.2 (r i).1 (r i).2 (nA i) (nB i) (nX i) (f i)
        (f' i) := by
  poly [Fam.Bad]

end

theorem arrange (hc : PolyU Γ c) (hb : PolyU Γ b) (hd : PolyU Γ d)
    {x : ∀ i, (Regs (c i) (b i) (d i) → ZMod 2) × Anc (c i) (b i) (d i) × ZMod 2} (hx : Poly Γ x) :
    Poly Γ fun i => arrange (x i) := by poly [Four.arrange]

theorem arrange_symm {x : ∀ i, Raw (c i) (b i) (d i)} (hx : Poly Γ x) :
    Poly Γ fun i => Four.arrangement.symm (x i) := by
  change Poly Γ fun i => Four.arrangement.invFun (x i)
  dsimp only [Four.arrangement]
  poly

end Poly

end

variable [Extra]

/-- The circuit of Lemma 37.10 reads its system from the qubits into which it has been computed. -/
private theorem QStg.givenSystem [Extra.Had] {Q : QCtx} {c b d : Q.par.ι → ℕ} (hQ : Q.Ok) (hc : PolyU Q.par c)
    (hb : PolyU Q.par b) (hd : PolyU Q.par d) {R : Q.all.ι → Prop} (hR : Poly Q.all R)
    {s : ∀ j, System (n₀ (c (Q.π j)) (b (Q.π j)) (d (Q.π j))) (c (Q.π j)) (b (Q.π j))} (hs : Poly Q.all s) :
    QStg Q True ⊤ ⊤ fun j => .given (s j) (System.circuit (R j) (d (Q.π j))) := by
  staged [system.size]

/-! The selection circuit from its end: each part reads what the parts before it have computed. -/

section Parts
variable {c b d : ℕ} (η : Fam c b d) (run : Prop) (τ δ : Regs c b d → Fin c → ZMod 4) (v : Regs c b d → Fin b → ZMod 4)
  (M : let X := Matrix (Fin c) (Fin (c + d)) (ZMod 2); X × X × X × X) (r : V c × V c) (nA nB : Fin c → ZMod 4)
  (s : Sg (Fin c) (Fin b) × Sg (Fin c) (Fin b))

/-- The preparation on `X` and the flag. -/
private noncomputable abbrev fromX (d₀ : Fin c → ZMod 4) (y : V (n₀ c b d) × V (n₀ c b d) × ZMod 2) :=
  Staged.given (Fam.numX δ d₀ y.1) fun nX => Staged.andThen (.given (Fam.sysX δ v s.2 nX) (System.circuit run d))
    fun x => Four.flag (run ∧ Fam.Bad s.1 s.2 M.1 M.2.1 M.2.2.1 M.2.2.2 r.1 r.2 nA nB nX y.2.2 x.2.2)

/-- From the preparation on `Y` on. -/
private noncomputable abbrev fromY :=
  Staged.given (Fam.d₀ s.1 s.2, Fam.f₀ s.1 s.2) fun o =>
    Staged.andThen (.given (Fam.sysY δ v o.1 o.2) (System.circuit run d)) (fromX run δ v M r nA nB s o.1)

/-- From the preparation on `B₂` on. -/
private noncomputable abbrev fromB₂ (a₁ a₂ b₁ : V (c + d)) :=
  Staged.given (Fam.numB₂ τ b₁) fun nB => (solveIf run M.2.2.2 (msb nB)).andThen fun b₂ =>
    .given (η.sumA₀ a₁ a₂ b₁ b₂, η.sumB₀ a₁ a₂ b₁ b₂) (fromY run δ v M r nA nB)

/-- From the preparation on `A₂` on. -/
private noncomputable abbrev fromA₂ (a₁ : V (c + d)) :=
  Staged.given (Fam.numA₂ τ a₁) fun nA => (solveIf run M.2.1 (msb nA)).andThen fun a₂ =>
    (solveIf run M.2.2.1 r.2).andThen (fromB₂ η run τ δ v M r nA a₁ a₂)

/-- The six preparations and the flag. -/
private noncomputable abbrev fromA₁ :=
  Staged.given (Fam.cols τ A₁, Fam.cols τ A₂, Fam.cols τ B₁, Fam.cols τ B₂) fun M =>
    .given (Fam.rhsA₁ τ, Fam.rhsB₁ τ) fun r => (solveIf run M.1 r.1).andThen (fromA₂ η run τ δ v M r)

omit [Extra] in
open Classical Staged in
private theorem Four.Fam.selection_eq : η.selection = given (decide η.Matched) fun run =>
    (onSnd fun _ => onSnd fun _ => onSnd fun _ => onSnd fun _ => onSnd fun _ => onSnd fun _ => flag (¬run)) ⨾
      given (η.τ, η.δ, η.v) fun x => fromA₁ η run x.1 x.2.1 x.2.2 := rfl

end Parts

section
variable [Extra.Had] {Q : QCtx} {c b d : Q.par.ι → ℕ} {η : ∀ j, Fam (c (Q.π j)) (b (Q.π j)) (d (Q.π j))}
  {run : Q.all.ι → Prop} {τ δ : ∀ j, Regs (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) → Fin (c (Q.π j)) → ZMod 4}
  {v : ∀ j, Regs (c (Q.π j)) (b (Q.π j)) (d (Q.π j)) → Fin (b (Q.π j)) → ZMod 4}
  {M : ∀ j, let X := Matrix (Fin (c (Q.π j))) (Fin (c (Q.π j) + d (Q.π j))) (ZMod 2); X × X × X × X}
  {r : ∀ j, V (c (Q.π j)) × V (c (Q.π j))} {nA nB d₀ : ∀ j, Fin (c (Q.π j)) → ZMod 4}
  {s : ∀ j, Sg (Fin (c (Q.π j))) (Fin (b (Q.π j))) × Sg (Fin (c (Q.π j))) (Fin (b (Q.π j)))}
  {a₁ a₂ b₁ : ∀ j, V (c (Q.π j) + d (Q.π j))}
  (hQ : Q.Ok) (hc : PolyU Q.par c) (hb : PolyU Q.par b) (hd : PolyU Q.par d)
include hQ hc hb hd

section
variable (hrun : Poly Q.all run) (hδ : Poly Q.all δ) (hv : Poly Q.all v) (hM : Poly Q.all M) (hr : Poly Q.all r)
include hrun hδ hv hM hr

private theorem QStg.fromX (hA : Poly Q.all nA) (hB : Poly Q.all nB) (hs : Poly Q.all s) (hd₀ : Poly Q.all d₀)
    {y : ∀ j, V (n₀ (c (Q.π j)) (b (Q.π j)) (d (Q.π j))) × V (n₀ (c (Q.π j)) (b (Q.π j)) (d (Q.π j))) × ZMod 2}
    (hy : Poly Q.all y) :
    QStg Q True ⊤ ⊤ fun j => QL.fromX (run j) (δ j) (v j) (M j) (r j) (nA j) (nB j) (s j) (d₀ j) (y j) := by
  have twice := Poly.numX (hQ.poly hc) (hQ.poly hb) (hQ.poly hd) hδ hd₀ hy.fst
  refine given_share hQ twice fun nX => ?_
  have held := hQ.ext twice.small
  have onX := givenSystem held hc hb hd hrun.weaken
    (Poly.sysX (held.poly hc) (held.poly hb) (held.poly hd) hδ.weaken hv.weaken hs.snd.weaken nX)
  have solved := held.ext onX.tgt.small
  have bad := Poly.bad (solved.poly hc) (solved.poly hd) hs.weaken.weaken hM.weaken.weaken hr.weaken.weaken
    hA.weaken.weaken hB.weaken.weaken nX.weaken hy.snd.snd.weaken.weaken Poly.var.snd.snd
  exact andThen (by staged) onX (flag solved (hrun.weaken.weaken.and' bad))

private theorem QStg.fromY (hA : Poly Q.all nA) (hB : Poly Q.all nB) (hs : Poly Q.all s) :
    QStg Q True ⊤ ⊤ fun j => QL.fromY (run j) (δ j) (v j) (M j) (r j) (nA j) (nB j) (s j) := by
  have offsets := Poly.famOffsets (hQ.poly hc) (hQ.poly hb) hs.fst hs.snd
  refine given_share hQ offsets fun o => ?_
  have held := hQ.ext offsets.small
  have onY := givenSystem held hc hb hd hrun.weaken
    (Poly.sysY (held.poly hc) (held.poly hb) (held.poly hd) hδ.weaken hv.weaken o.fst o.snd)
  have rest := fromX (held.ext onY.tgt.small) hc hb hd hrun.weaken.weaken hδ.weaken.weaken hv.weaken.weaken
    hM.weaken.weaken hr.weaken.weaken hA.weaken.weaken hB.weaken.weaken hs.weaken.weaken o.fst.weaken .var
  exact andThen (by staged) onY rest

variable (hη : Poly Q.all η) (hτ : Poly Q.all τ)
include hη hτ

private theorem QStg.fromB₂ (hA : Poly Q.all nA) (ha₁ : Poly Q.all a₁) (ha₂ : Poly Q.all a₂) (hb₁ : Poly Q.all b₁) :
    QStg Q True ⊤ ⊤ fun j => QL.fromB₂ (η j) (run j) (τ j) (δ j) (v j) (M j) (r j) (nA j) (a₁ j) (a₂ j) (b₁ j) := by
  have twice := Poly.numB₂ (hQ.poly hc) (hQ.poly hb) (hQ.poly hd) hτ hb₁
  refine given_share hQ twice fun nB => ?_
  have held := hQ.ext twice.small
  have onB₂ := stg_solveIf (rev := True) held hc (hc.un_add hd) hrun.weaken hM.snd.snd.snd.weaken nB.msb
  have solved := held.ext onB₂.tgt.small
  have sums := Poly.famSums (solved.poly hc) (solved.poly hb) (solved.poly hd) hη.weaken.weaken ha₁.weaken.weaken
    ha₂.weaken.weaken hb₁.weaken.weaken .var
  exact andThen (by staged) onB₂ (given_share solved sums fun s => fromY (solved.ext sums.small) hc hb hd
    hrun.weaken⁺ hδ.weaken⁺ hv.weaken⁺ hM.weaken⁺ hr.weaken⁺ hA.weaken⁺ nB.weaken⁺ s)

private theorem QStg.fromA₂ (ha₁ : Poly Q.all a₁) :
    QStg Q True ⊤ ⊤ fun j => QL.fromA₂ (η j) (run j) (τ j) (δ j) (v j) (M j) (r j) (a₁ j) := by
  have twice := Poly.numA₂ (hQ.poly hc) (hQ.poly hb) (hQ.poly hd) hτ ha₁
  refine given_share hQ twice fun nA => ?_
  have held := hQ.ext twice.small
  have onA₂ := stg_solveIf (rev := True) held hc (hc.un_add hd) hrun.weaken hM.snd.fst.weaken nA.msb
  have solved := held.ext onA₂.tgt.small
  have onB₁ := stg_solveIf (rev := True) solved hc (hc.un_add hd) hrun.weaken.weaken hM.snd.snd.fst.weaken.weaken
    hr.snd.weaken.weaken
  exact andThen (by staged) onA₂ (andThen (by staged) onB₁ (fromB₂ (solved.ext onB₁.tgt.small) hc hb hd hrun.weaken⁺
    hδ.weaken⁺ hv.weaken⁺ hM.weaken⁺ hr.weaken⁺ hη.weaken⁺ hτ.weaken⁺ nA.weaken⁺ ha₁.weaken⁺ Poly.var.weaken .var))

omit hM hr in
private theorem QStg.fromA₁ : QStg Q True ⊤ ⊤ fun j => QL.fromA₁ (η j) (run j) (τ j) (δ j) (v j) := by
  have columns {f} := Poly.famCols (hQ.poly hc) (hQ.poly hd) hτ (f := f)
  have matrices := (columns (f := fun _ => A₁) (by poly)).mk <| (columns (f := fun _ => A₂) (by poly)).mk <|
    (columns (f := fun _ => B₁) (by poly)).mk (columns (f := fun _ => B₂) (by poly))
  refine given_share hQ matrices fun M => ?_
  have formed := hQ.ext matrices.small
  have sides := (Poly.rhsA₁ (formed.poly hc) (formed.poly hb) (formed.poly hd) hτ.weaken).mk
    (Poly.rhsB₁ (formed.poly hc) (formed.poly hb) (formed.poly hd) hτ.weaken)
  refine given_share formed sides fun r => ?_
  have held := formed.ext sides.small
  have onA₁ := stg_solveIf (rev := True) held hc (hc.un_add hd) hrun.weaken.weaken M.fst.weaken r.fst
  exact andThen (by staged) onA₁ (fromA₂ (held.ext onA₁.tgt.small) hc hb hd hrun.weaken⁺ hδ.weaken⁺ hv.weaken⁺
    M.weaken⁺ r.weaken hη.weaken⁺ hτ.weaken⁺ .var)

end

/-- The selection circuit of Construction 37.11. -/
theorem QStg.selection (hη : Poly Q.all η) : QStg Q True ⊤ ⊤ fun j => (η j).selection := by
  classical
  have test := (Fam.Matched.poly (hQ.poly hc) (hQ.poly hb) (hQ.poly hd) hη).decide
  simp only [Fam.selection_eq]
  refine given_share hQ test fun run => ?_
  have tested := hQ.ext test.small
  have data := Poly.famData (tested.poly hc) (tested.poly hb) (tested.poly hd) hη.weaken
  exact .seq (by staged) (given_share tested data fun held => fromA₁ (tested.ext data.small) hc hb hd
    run.eq_true.weaken held.snd.fst held.snd.snd hη.weaken.weaken held.fst)

end

end QL
