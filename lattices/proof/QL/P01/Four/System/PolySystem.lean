/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P01.FourSystems.Op
import QL.Data.Matrix.F2
import QL.Data.Matrix.Basic
public import QL.Quantum.Uniform.Staged.QAll
import QL.Quantum.Uniform.Calls.GivenBy
import QL.LinAlg.Field.Rank
public import QL.P01.FourSystems.Random
public import QL.P01.FourSystems.Draw

/-! # Systems modulo two and four: the computations in the circuit of Lemma 37.10 -/

public section

namespace QL

open Matrix Ket Sieve F2 Stab Four

namespace Poly

variable {Γ : Ctx}

section
variable {J : Γ.ι → Type} [∀ i, Enumeration (J i)] [∀ i, Enc (J i)] {v : ∀ i, J i → ZMod 4}

@[poly] theorem lsb (hv : Poly Γ v) : Poly Γ fun i => lsb (v i) :=
  fun_map (φ := fun _ (x : ZMod 4) => (x.val : ZMod 2)) hv (zmod_natCast (const 2) (zmod_val (q := fun _ => 4) var))

@[poly] theorem msb (hv : Poly Γ v) : Poly Γ fun i => msb (v i) :=
  fun_map (φ := fun _ (x : ZMod 4) => ((x.val / 2 : ℕ) : ZMod 2)) hv (by poly)

end

variable {a b n : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (a i)) (Fin (n i)) (ZMod 2)}
  {E : ∀ i, Matrix (Fin (b i)) (Fin (n i)) (ZMod 2)}

/-- The size of a vector of residues is bounded through its length, … -/
theorem fitVec {q : ℕ} [NeZero q] {v : ∀ i, Fin (n i) → ZMod q} (hn : PolyU Γ n) (hv : Poly Γ v) : Poly Γ v :=
  hv.resize_small (.finPi hn.bd (.zmod (const q))) fun _ _ => trivial

/-- … and that of a matrix through its format. -/
theorem fitMatrix (ha : PolyU Γ a) (hn : PolyU Γ n) (hA : Poly Γ A) : Poly Γ A :=
  hA.resize_small (.finPi ha.bd (.bits hn.bd)) fun _ _ => trivial

/-- Whether a linear system over `𝔽₂` has a solution. -/
@[poly] theorem solvable {r : ∀ i, V (a i)} (hn : PolyU Γ n) (hA : Poly Γ A) (hr : Poly Γ r) :
    Poly Γ fun i => ∃ z, A i *ᵥ z = r i :=
  (mem_span_f2 (list_map (f := fun i => (A i)ᵀ) (PolyEnum.fin hn) (by poly)) hr).congr fun i => propext <| by
      have cols : {u | u ∈ List.map (A i).col Enumeration.list} = Set.range (A i).col := by
        ext; simp [Enumeration.list]
      refine (congrArg (r i ∈ Submodule.span _ ·) cols).to_iff.trans ?_
      rw [← Matrix.range_mulVecLin]
      rfl

theorem linearIndependent_f2 (hn : PolyU Γ n) (ha : PolyU Γ a) (hA : Poly Γ A) :
    Poly Γ fun i => LinearIndependent (ZMod 2) (A i).row :=
  ((zmod_rank (q := fun _ => 2) (const 2) hn hA).eq ha.toPoly).congr fun _ => propext (by simp [← rank_eq_card_iff_row])

private theorem pairEqs {l : ∀ i, List (V (n i))} {m : Γ.ι → ℕ} (hn : PolyU Γ n) (hb : PolyU Γ b) (hm : PolyU Γ m)
    (hE : Poly Γ E) (hl : Poly Γ l) (len : ∀ i, (l i).length ≤ m i) : Poly Γ fun i => pairEqs (E i) (l i) :=
  resize_small (by poly [Four.pairEqs]) ((Small.bits hn.bd).list (hm.bd.mul hb.bd)) fun i =>
    ⟨by simpa [Four.pairEqs, List.length_flatMap] using Nat.mul_le_mul_right _ (len i), fun _ _ => trivial⟩

/-- A list of vectors as a family of given length. -/
private theorem rowsOf {o : ∀ i, List (V (n i))} (ha : PolyU Γ a) (hn : PolyU Γ n) (ho : Poly Γ o) :
    Poly Γ fun i (k : Fin (a i)) => (o i).getD k 0 :=
  fitMatrix ha hn (lam (.fin ha) (ho.weaken.list_getD var.fin_val (pi_zero (.fin hn) (const (0 : ZMod 2))).weaken))

private theorem spanEqs {o : ∀ i, List (V (n i))} (hn : PolyU Γ n) (ho : Poly Γ o) : Poly Γ fun i => spanEqs (o i) :=
  (Poly.perpBasis_list hn ho).share fun basis => rowsOf hn.weaken hn.weaken basis

private theorem pairBasis {l : ∀ i, List (V (n i))} {m : Γ.ι → ℕ} (hn : PolyU Γ n) (hb : PolyU Γ b) (hm : PolyU Γ m)
    (hA : Poly Γ A) (hE : Poly Γ E) (hl : Poly Γ l) (len : ∀ i, (l i).length ≤ m i) :
    Poly Γ fun i => pairBasis (A i) (E i) (l i) :=
  perpBasis_list hn ((ofFn_fun (f := A) hA).list_append (pairEqs hn hb hm hE hl len))

private theorem firstOutside {l o : ∀ i, List (V (n i))} (hn : PolyU Γ n) (ho : Poly Γ o) (hl : Poly Γ l) :
    Poly Γ fun i => firstOutside (o i) (l i) := by
  classical
  exact fitVec hn ((ho.list_find? (mem_span_f2 hl.weaken var).not.decide).option_getD
    (pi_zero (.fin hn) (const (0 : ZMod 2))))

end Poly

namespace Poly

variable {Γ : Ctx} {n n' n'' m : Γ.ι → ℕ} {s : ∀ i, System (n i) (n' i) (n'' i)} {y : ∀ i, V (n i)}

/-- The size of a system is bounded through its type. -/
private theorem sysFit (hn : PolyU Γ n) (hn' : PolyU Γ n') (hn'' : PolyU Γ n'') (hs : Poly Γ s) : Poly Γ s := by
  have four : Small Γ (fun i => Fin (n'' i) → ZMod 4) fun _ _ => True :=
    (Small.finPi hn''.bd (.zmod (const 4))).mono fun _ _ _ _ => trivial
  obtain ⟨_, bound, le⟩ :=
    (Small.finPi hn'.bd (.bits hn.bd)).prod ((Small.bits hn'.bd).prod ((Small.finPi hn.bd four).prod four))
  exact hs.resize (bound.of_le fun i => le i ((s i).L, (s i).l₀, (s i).v, (s i).f₀) (by simp))

variable (hn : PolyU Γ n) (hn'' : PolyU Γ n'') (hs : Poly Γ s)
include hn hn'' hs

private theorem sysG (hy : Poly Γ y) : Poly Γ fun i => (s i).g (y i) :=
  fitVec hn'' (by poly [System.g])

private theorem sysF (hy : Poly Γ y) : Poly Γ fun i => (s i).f (y i) :=
  fitVec hn'' (by poly [System.f, sysG hn hn'' hs hy])

private theorem sysE : Poly Γ fun i => (s i).E := fitMatrix hn'' hn (by poly [System.E])

omit hs in
private theorem sysB {z : ∀ i, V (n i)} (columns : Poly Γ fun i => (s i).E) (hy : Poly Γ y) (hz : Poly Γ z) :
    Poly Γ fun i => (s i).B (y i) (z i) := fitVec hn'' (by poly [System.B])

variable (hn' : PolyU Γ n')
include hn'

private theorem sysLE (columns : Poly Γ fun i => (s i).E) : Poly Γ fun i => (s i).LE :=
  fitMatrix (hn'.un_add hn'') hn
    (fin_append (f := fun i => (s i).L) (g := fun i => (s i).E) (matrix_of_symm (by poly)) columns)

omit hn in
private theorem sysRhs : Poly Γ fun i => (s i).rhs := fitVec (hn'.un_add hn'') (by poly [System.rhs])

omit hn'

variable (hm : PolyU Γ m) {u : ∀ i, Fin (m i) → V (n i)} (hu : Poly Γ u)
include hm hu

private theorem sysM (columns : Poly Γ fun i => (s i).E) (hy : Poly Γ y) : Poly Γ fun i => (s i).M (u i) (y i) := by
  refine fitMatrix hn'' hm (transpose (.fin hn'') (A := fun i => ((s i).M (u i) (y i))ᵀ) (lam (.fin hm) ?_))
  have basis : Poly (Γ.all fun i => Fin (m i)) fun p => u p.1 p.2.1 := fitVec hn.weaken (hu.weaken.app var)
  exact pi_add (sysG hn.weaken hn''.weaken hs.weaken basis).msb
    (sysB hn.weaken hn''.weaken columns.weaken hy.weaken basis) (var.fst.bit_small.zmod_add var.snd.bit_small)

omit hs in
private theorem graphEqs {M : ∀ i, Matrix (Fin (n'' i)) (Fin (m i)) (ZMod 2)} (hM : Poly Γ M) :
    Poly Γ fun i => graphEqs (u i) (M i) := by
  have basis : Poly (Γ.all fun i => Fin (m i)) fun p => u p.1 p.2.1 := fitVec hn.weaken (hu.weaken.app var)
  have image : Poly (Γ.all fun i => Fin (m i)) fun p => (M p.1).col p.2.1 := (transpose (.fin hm) hM).weaken.app var
  exact spanEqs (hn.un_add hn'') (ofFn_fun (lam (.fin hm) (fitVec (hn.un_add hn'').weaken (fin_append basis image))))

end Poly

instance {n n' n'' : ℕ} : Enc.Injective (System n n' n'') :=
  ⟨fun ⟨L, l, v, f⟩ ⟨L', l', v', f'⟩ same => by
    simpa using Enc.Injective.inj (show enc (L, l, v, f) = enc (L', l', v', f') from same)⟩

variable [Extra]

namespace QStg

variable {Q : QCtx} {rev : Prop} {A B : Q.all.ι → Type} [∀ j, Enc (A j)] [∀ j, Enc (B j)] [∀ j, Enc.Injective (B j)]
  {C : ∀ j, Staged (A j) (A j)}

@[staged] theorem andThen {D : ∀ j, A j → Staged (B j) (B j)} (hB : Q.Reg B) (h : QStg Q rev ⊤ ⊤ C)
    (h' : QStg (Q.reg A) rev ⊤ ⊤ fun p => D p.1 p.2.1) : QStg Q rev ⊤ ⊤ fun j => (C j).andThen (D j) :=
  (h.cleaned.before_all hB).seq (((onSnd (P := fun _ _ => ⊤) (P' := fun _ _ => ⊤) h.ok h.tgt h').released h.tgt
    (.of_small hB)).iff (by simp) (by simp))

variable (hQ : Q.Ok) {R : Q.all.ι → Prop} (hR : Poly Q.all R)
include hQ hR

@[staged] theorem flag : QStg Q rev ⊤ ⊤ fun j => Four.flag (R j) := by
  classical
  refine (involution (f := fun j b => if R j then b + 1 else b) hQ (.zmod (q := fun _ => 2) (.const 2))
    (.ite' hR.weaken (Poly.var.bit_small.zmod_add (.const 1)) .var) fun j b => ?_).writes [] fun _ _ _ => rfl
  by_cases h : R j <;> simp [h, add_assoc, CharTwo.add_self_eq_zero]

variable {n n' n'' m d : Q.par.ι → ℕ} (hn : PolyU Q.par n) (hn'' : PolyU Q.par n'')
include hn hn''

/-- The superposition of the `z ∈ U` with `M z = r`, or the flag; `G` are the equations for the graph of `M`. -/
private theorem shifts [Extra.Had]
    {G : ∀ j, Matrix (Fin (n (Q.π j) + n'' (Q.π j))) (Fin (n (Q.π j) + n'' (Q.π j))) (ZMod 2)} (graph : Poly Q.all G)
    {f : ∀ j, V (n'' (Q.π j))} (hf : Poly Q.all f) :
    QStg Q True ⊤ ⊤ fun j =>
      .given ((G j).submatrix id (Fin.castAdd _), (G j).submatrix id (Fin.natAdd _) *ᵥ f j) fun e =>
        .given (decide (∃ z, e.1 *ᵥ z = e.2)) fun solvable =>
          .tensor (solveIf (R j ∧ solvable) e.1 e.2) (Four.flag (R j ∧ ¬solvable)) := by
  have N : PolyU Q.all _ := hQ.poly hn
  have N'' : PolyU Q.all _ := hQ.poly hn''
  have matrix : Poly Q.all fun j => (G j).submatrix id (Fin.castAdd _) :=
    .fitMatrix (N.un_add N'') N (.submatrix_cols (.fin N) graph Poly.var.fin_castAdd)
  have last : Poly Q.all fun j => (G j).submatrix id (Fin.natAdd _) :=
    .fitMatrix (N.un_add N'') N'' (.submatrix_cols (.fin N'') graph (.fin_natAdd N.toPoly.weaken .var))
  have rhs := Poly.fitVec (N.un_add N'') (.mulVec (.const 1) last (.fitVec N'' hf))
  staged [stg_solveIf]

variable (hn' : PolyU Q.par n') {s : ∀ j, System (n (Q.π j)) (n' (Q.π j)) (n'' (Q.π j))} (hs : Poly Q.all s)
include hn' hs

omit hR hn' hs in
/-- Step 2 of the proof of Lemma 37.10: each round reads the vectors that have been chosen. -/
private theorem choose (hE : Poly Q.all fun j => (s j).E) (hLE : Poly Q.all fun j => (s j).LE) (hm : PolyU Q.par m) :
    QStg Q True ⊤ (fun j us => us = picks (s j).LE (s j).E (m (Q.π j)))
      fun j => System.choose (s j).LE (s j).E (m (Q.π j)) := by
  have N : PolyU Q.all _ := hQ.poly hn
  have N'' : PolyU Q.all _ := hQ.poly hn''
  let v j k := firstOutside (pairBasis (s j).LE (s j).E (picks (s j).LE (s j).E k)) (picks (s j).LE (s j).E k)
  have rounds := appending (rev := True) (v := v) (D := fun j _ us =>
      .given (pairBasis (s j).LE (s j).E us) fun basis => .writes (fun _ => firstOutside basis us) id)
    hQ hm ((Small.bits N.bd).mono fun _ _ _ => trivial) fun small => by
      have ok := (hQ.round m).ext small
      have held := Poly.var (Γ := (Q.round m).all) (P := fun p e => e = (List.range p.2.1.n).map (v p.1))
      have chosen := held.resize_small ((Small.bits N.bd).list (hQ.pbd hm.bd)).weaken⁺
        fun p => ⟨by simpa [p.2.2] using p.1.2.2.le, fun _ _ => trivial⟩
      have basis := Poly.pairBasis N.weaken⁺ N''.weaken⁺ (hQ.poly hm).weaken⁺ hLE.weaken⁺ hE.weaken⁺ chosen
        fun p => by simpa [p.2.2] using p.1.2.2.le
      refine .given_share ok basis fun echelon => ?_
      refine (value (ok.ext basis.small) (.firstOutside N.weaken⁺ echelon chosen.weaken)).iff (by simp) fun p _ => ?_
      rw [p.1.2.2, map_range_eq_picks]
  simpa only [v, map_range_eq_picks, System.choose] using rounds

open Staged in
/-- The part of the circuit that reads the basis `u` of `U`. -/
private theorem afterBasis [Extra.Had] [∀ j, Decidable (R j)] (hE : Poly Q.all fun j => (s j).E)
    (hLE : Poly Q.all fun j => (s j).LE) (hm : PolyU Q.par m)
    {u : ∀ j, Fin (m (Q.π j)) → V (n (Q.π j))} (hu : Poly Q.all u) :
    QStg Q True ⊤ ⊤ fun j =>
      ((solveIf (R j) (s j).LE (s j).rhs).andThen fun y₁ => .given ((s j).M (u j) y₁, msb ((s j).f y₁)) fun M =>
        .given (graphEqs (u j) M.1) fun G =>
          .given (G.submatrix id (Fin.castAdd _), G.submatrix id (Fin.natAdd _) *ᵥ M.2) fun e =>
          .given (decide (∃ z, e.1 *ᵥ z = e.2)) fun solvable =>
            .tensor (solveIf (R j ∧ solvable) e.1 e.2) (Four.flag (R j ∧ ¬solvable))) ⨾
      .tidy (.writes (fun x => if R j then (x.1 + x.2.1, x.2) else x) (·.1)) ⨾
      .onSnd fun _ => .onFst fun _ => (solveIf (R j) (spanEqs (.ofFn (u j))) 0).adj := by
  have N : PolyU Q.all _ := hQ.poly hn
  have N' : PolyU Q.all _ := hQ.poly hn'
  have N'' : PolyU Q.all _ := hQ.poly hn''
  have add := involution (rev := True) hQ (B := fun j => V (n (Q.π j)) × V (n (Q.π j)) × ZMod 2) (by staged)
    (f := fun j x => if R j then (x.1 + x.2.1, x.2) else x)
    (.ite' hR.weaken (.mk (Poly.var.fst.pi_add Poly.var.snd.fst
      (Poly.var.fst.bit_small.zmod_add Poly.var.snd.bit_small)) Poly.var.snd) .var) fun j x => by
      by_cases h : R j <;> simp [h, add_assoc, ZModModule.add_self]
  have solutions := stg_solveIf (rev := True) hQ (hn'.un_add hn'') hn hR hLE (.sysRhs N'' hs N')
  have back := (stg_solveIf hQ hn hn hR (.spanEqs N hu.ofFn_fun) (b := fun _ => 0)
    (.pi_zero (.fin N) (.const _))).adj (rev := True)
  have withPoint := hQ.ext solutions.tgt.small
  have linear := (Poly.sysM N.weaken N''.weaken hs.weaken (withPoint.poly hm) hu.weaken hE.weaken .var).mk
    (Poly.sysF N.weaken N''.weaken hs.weaken .var).msb
  have withMap := withPoint.ext linear.small
  have held : Poly _ _ := Poly.var (P := fun p M => M = ((s p.1).M (u p.1) p.2.1, msb ((s p.1).f p.2.1)))
    (Γ := (Q.reg fun j => V (n (Q.π j))).all)
  have graph := Poly.graphEqs N.weaken⁺ N''.weaken⁺ (withMap.poly hm) hu.weaken⁺
    (.fitMatrix N''.weaken⁺ (withMap.poly hm) held.fst)
  have shifted := shifts (withMap.ext graph.small) hR.weaken⁺ hn hn'' .var held.snd.weaken
  have added := add.writes (v := fun _ x => x.1) [false] fun _ _ _ => rfl
  staged

omit hR in
private theorem system [Extra.Had] (hR : Poly Q.all R) (hd : PolyU Q.par d) :
    QStg Q True ⊤ ⊤ fun j => (s j).circuit (R j) (d (Q.π j)) := by
  classical
  have hm := hn''.un_add hd
  have N : PolyU Q.all _ := hQ.poly hn
  have N' : PolyU Q.all _ := hQ.poly hn'
  have N'' : PolyU Q.all _ := hQ.poly hn''
  replace hs := Poly.sysFit N N' N'' hs
  have matrices : Poly Q.all fun j => ((s j).E, (s j).LE) := (Poly.sysE N N'' hs).share fun columns =>
    columns.mk (.sysLE N.weaken N''.weaken hs.weaken N'.weaken columns)
  have formed := hQ.ext matrices.small
  refine .given_share hQ matrices fun held => ?_
  have hE := Poly.fitMatrix N''.weaken N.weaken held.fst
  have hLE := Poly.fitMatrix (N'.un_add N'').weaken N.weaken held.snd
  have test := (Poly.linearIndependent_f2 N.weaken (N'.un_add N'').weaken hLE).decide
  have tested := formed.ext test.small
  refine .given_share formed test fun full => ?_
  have flagged := flag (rev := True) tested (hR.weaken.weaken.and' full.eq_true.not)
  refine .seq (P' := ⊤) (by staged) ?_
  have basis := choose tested hn hn'' hE.weaken hLE.weaken hm
  refine .givenBy basis fun us => ?_
  have chosen := tested.ext basis.tgt.small
  exact afterBasis chosen (hR.weaken.weaken.and' full.eq_true).weaken hn hn'' hn' hs.weaken⁺ hE.weaken⁺ hLE.weaken⁺ hm
    (.rowsOf (chosen.poly hm) N.weaken⁺ us)

end QStg

/-- The assertions of Lemma 37.10 on the circuits `System.circuit` and the numbers `System.r`. -/
structure Four.SolvesSystems : Prop where
  /-- The size is polynomial, also under the control of a bit `R`. The system is a part of the input, hence may be the
  content of a register. -/
  size : ∀ {Q : QCtx} {R : Q.all.ι → Prop}, Q.Ok → Poly Q.all R →
    ∀ {n n' n'' d : Q.par.ι → ℕ}, PolyU Q.par n → PolyU Q.par n' → PolyU Q.par n'' → PolyU Q.par d →
    ∀ {s : ∀ j, System (n (Q.π j)) (n' (Q.π j)) (n'' (Q.π j))}, Poly Q.all s →
      QStg Q True ⊤ ⊤ fun j => (s j).circuit (R j) (d (Q.π j))
  state : ∀ {n n' n'' d : ℕ}, 1 ≤ d → n' + n'' + (n'' + 1) * (n'' + d) ≤ n → ∀ s : System n n' n'',
    IsUnitary (s.circuit True d).mat ∧ Flagged ((s.circuit True d).mat *ᵥ ket 0) fun y => √(s.r d y)
  /-- (a) -/
  bound : ∀ {n n' n'' d : ℕ}, 1 ≤ d → n' + n'' + (n'' + 1) * (n'' + d) ≤ n → ∀ (s : System n n' n'') (y),
    (s.IsSol y → 0 ≤ s.r d y ∧ s.r d y ≤ 2 ^ ((n' + 2 * n'' : ℤ) - n)) ∧ (¬ s.IsSol y → s.r d y = 0)
  /-- (b); `μ` is the law of `(l₀, f₀)` -/
  flag : ∀ {n n' n'' d : ℕ}, 1 ≤ d → n' + n'' + (n'' + 1) * (n'' + d) ≤ n →
    ∀ μ : PMF (V n' × (Fin n'' → ZMod 4)), (System.random n μ).expectation (fun s => 1 - ∑ y, s.r d y) ≤
      2 * (2 ^ d : ℝ)⁻¹

/-- Lemma 37.10 as Construction 37.11 uses it; `Iso.SystemCircuit` is read off it. -/
theorem Four.system [Extra.Had] : SolvesSystems where
  size hQ hR _ _ _ _ hn hn' hn'' hd _ hs := QStg.system hQ hn hn'' hn' hs hR hd
  state _ hn s := (s.mat_circuit True).symm ▸ ⟨s.isUnitary_op _, s.flagged_op hn⟩
  bound _ hn _ _ := ⟨System.r_bound hn, System.r_eq_zero⟩
  flag := System.ex_flag

end QL
