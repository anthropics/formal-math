/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Counts.Elementary.Maps
public import QL.Close.Long.Hosted
import QL.P01.Maps.Root
import QL.Data.Sizes.Rules
import QL.P01.Square.Theorem
import QL.P01.Maps.Proj

/-! # Lemma D.1 on the trusted machine: one program for all parts, in time `((1 + l)^(δ²) β)^C` -/

public section

namespace QL

open Matrix Shape Square Tape

section Closing

variable {I : Type} {α β : I → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i} {X b : I → ℕ}
  {t : ∀ i, Alg noInterface (β i)} {a : ∀ i, β i}

/-- CLOSING: a text without calls and loops, in time polynomial in `X` times a bound for `b`. -/
theorem Computed.exists_runsTextIn (h : Computed (shown x fun i => X i * b i) (fun _ => ⊤) t a)
    (hx : Poly (shown x fun i => X i * b i) x) (two : ∀ i, 2 ≤ X i * b i) :
    ∃ᵈ (s : Tape.Source) (C₀ : ℕ), ∀ C, C₀ ≤ C → ∀ i B, b i ≤ B →
      RunsTextIn s.det ((X i * B) ^ C) (x i) (t i) (a i) := by
  obtain ⟨s, c, run⟩ :=
    Brisk.exists_dtime (h.feas.brisk ⟨_, .const 0, fun i => ((h.plain i).wp ..).trans_le zero_le⟩) hx.2
  refine ⟨s, 2 * c, fun C hC i B hB => ⟨(run i).2, ?_⟩⟩
  have large : 2 ≤ X i * B := (two i).trans (Nat.mul_le_mul_left _ hB)
  have bound : (X i * b i + 2) ^ c ≤ (X i * B) ^ C :=
    calc _ ≤ ((X i * B) ^ 2) ^ c := Nat.pow_le_pow_left (by nlinarith [Nat.mul_le_mul_left (X i) hB]) c
      _ ≤ _ := (pow_mul ..).ge.trans (Nat.pow_le_pow_right (by omega) hC)
  exact (run i).1.mono (Nat.cast_le.2 bound) (Nat.cast_le.2 bound) fun _ => ((h.plain i).out ..).1

end Closing

/-- Inputs `x i`, each with the number of a part, texts without calls and loops, and their values; time is measured by
`X i * b i`. -/
private structure Jobs : Type 1 where
  I : Type
  part : I → ℕ
  x : I → BinaryTree
  (X b : I → ℕ)
  β : I → Type
  [code : ∀ i, Enc (β i)]
  t : ∀ i, Alg noInterface (β i)
  a : ∀ i, β i

namespace Jobs

attribute [local instance] code

/-- The number of the part and the input are given. -/
private abbrev ctx (A : Jobs) : Ctx := shown (fun i => (A.part i, A.x i)) fun i => A.X i * A.b i

/-- One program carries out all texts. -/
private structure Done (A : Jobs) : Prop where
  computed : Computed A.ctx (fun _ => ⊤) A.t A.a
  given : Poly A.ctx fun i => (A.part i, A.x i)
  two i : 2 ≤ A.X i * A.b i

/-- The part with the number `n`. -/
private def one (n : ℕ) {I : Type} {α β : I → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] (x : ∀ i, α i) (X b : I → ℕ)
    (t : ∀ i, Alg noInterface (β i)) (a : ∀ i, β i) : Jobs := ⟨I, fun _ => n, fun i => enc (x i), X, b, β, t, a⟩

private theorem Done.one (n : ℕ) {I : Type} {α β : I → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {x : ∀ i, α i}
    {X b : I → ℕ} {t : ∀ i, Alg noInterface (β i)} {a : ∀ i, β i}
    (h : Computed (shown x fun i => X i * b i) (fun _ => ⊤) t a) (hx : Poly (shown x fun i => X i * b i) x)
    (two : ∀ i, 2 ≤ X i * b i) : (one n x X b t a).Done :=
  have read : (Jobs.one n x X b t a).ctx.Le (shown x fun i => X i * b i) fun i => i :=
    .of_parts Computes.inp.tl fun _ => List.forall₂_refl _
  ⟨⟨h.feas.le read, h.plain⟩, (Poly.const n).mk (hx.le read), two⟩

/-- The inputs of both. -/
private def or (A B : Jobs) : Jobs where
  I := A.I ⊕ B.I
  part := Sum.elim A.part B.part
  x := Sum.elim A.x B.x
  X := Sum.elim A.X B.X
  b := Sum.elim A.b B.b
  β := Sum.elim A.β B.β
  code := Sum.rec A.code B.code
  t := Sum.rec A.t B.t
  a := Sum.rec A.a B.a

/-- The program looks at the number of the part. -/
private theorem Done.or {A B : Jobs} (n : ℕ) (hA : A.Done) (hB : B.Done) (first : ∀ i, A.part i = n := by intro; rfl)
    (other : ∀ i, B.part i ≠ n := by simp [Jobs.or, Jobs.one]) : (A.or B).Done := by
  obtain ⟨d, short⟩ := hA.given.leafCount.exists_le
  obtain ⟨d', short'⟩ := hB.given.leafCount.exists_le
  have given : Poly (A.or B).ctx fun i => ((A.or B).part i, (A.or B).x i) := by
    refine ⟨.inp, (((PBd.sz.add (.const 2)).pow d).add ((PBd.sz.add (.const 2)).pow d')).of_le ?_⟩
    rintro (i | i)
    exacts [(short i).trans (Nat.le_add_right ..), (short' i).trans (Nat.le_add_left ..)]
  refine ⟨⟨.cond (R := fun i : A.I ⊕ B.I => i.isLeft) (R' := fun i : A.I ⊕ B.I => i.isRight)
    (given.fst.eq (.const n)).1 ?_ (.of_surjective (fun i => ⟨.inl i, rfl⟩) ?_ hA.computed.feas)
    (.of_surjective (fun i => ⟨.inr i, rfl⟩) ?_ hB.computed.feas), Sum.rec hA.computed.plain hB.computed.plain⟩,
    given, Sum.rec hA.two hB.two⟩
  · rintro (i | i) <;> simp [Jobs.or, enc_prop, first, other]
  · rintro ⟨i | _, ⟨⟩⟩
    exact ⟨i, rfl⟩
  · rintro ⟨_ | i, ⟨⟩⟩
    exact ⟨i, rfl⟩

private theorem Done.exists_runsTextIn {A : Jobs} (h : A.Done) : ∃ᵈ (s : Tape.Source) (C₀ : ℕ), ∀ C, C₀ ≤ C →
    ∀ i B, A.b i ≤ B → RunsTextIn s.det ((A.X i * B) ^ C) (A.part i, A.x i) (A.t i) (A.a i) :=
  h.computed.exists_runsTextIn h.given h.two

end Jobs

namespace Maps

section Input

variable {I : Type} {k δ l b : I → ℕ} {U : ∀ i, LatData (EN (k i)) (Fin (δ i))} {α : I → Type} [∀ i, Enc (α i)]
  {x : ∀ i, α i} (pos : ∀ i, 0 < δ i) (le : ∀ i, bits (U i) ≤ b i)
include pos le

/-- The measure `(1 + l)^(δ²) β` is at least 2. -/
private theorem two_le (i) : 2 ≤ (1 + l i) ^ δ i ^ 2 * b i :=
  (((U i).le_bits (pos i)).2.2.trans (le i)).trans (Nat.le_mul_of_pos_left _ (by positivity))

/-- It bounds both factors, and `l`. -/
private theorem factors : let Γ := shown x fun i => (1 + l i) ^ δ i ^ 2 * b i
    PBd Γ (fun i => (1 + l i) ^ δ i ^ 2) ∧ PBd Γ b ∧ PBd Γ l :=
  have scale := PBd.sz.of_le fun i => Nat.le_mul_of_pos_right _
    ((two_pos.trans_le ((U i).le_bits (pos i)).2.2).trans_le (le i))
  ⟨scale, PBd.sz.of_le fun _ => Nat.le_mul_of_pos_left _ (by positivity),
    scale.of_le fun i => (Nat.le_add_left _ 1).trans (Nat.le_self_pow (pow_pos (pos i) 2).ne' _)⟩

end Input

private theorem done_paths : (Jobs.one 1 (fun x : GivenShape => (x.U, x.ν)) (fun x => (1 + x.ν.cols) ^ x.δ ^ 2)
    (fun x => bits x.U) (fun x => partA x.k x.ν) fun x => pathEntries x.U x.ν).Done := by
  have pos (x : GivenShape) := rank_pos x.ne
  obtain ⟨hX, hb, hl⟩ := factors (U := fun x : GivenShape => x.U) (l := fun x => x.ν.cols) (x := fun x => (x.U, x.ν))
    pos fun _ => le_rfl
  have hU := Ctx.Has.poly ⟨Computes.inp.hd, hb⟩
  have hν : Poly _ fun x : GivenShape => x.ν := ⟨Computes.inp.tl, hU.lat_rank.bd.leafCount_shape hl⟩
  exact .one 1 (.partA hν (·.ne) hX hU) (hU.mk hν) (two_le pos fun _ => le_rfl)

/-- A lattice and numbers `0 < g < δ`, `m ≥ 1`. -/
private structure Power : Type extends GivenLat where
  (g m : ℕ)
  hg : g ∈ Set.Ioo 0 δ
  hm : 1 ≤ m

private theorem Power.pos (x : Power) : 0 < x.δ := x.hg.1.trans x.hg.2

/-- The input `(U, g, m)`, if time is measured with `l ≥ m`. -/
private theorem Power.given {l : Power → ℕ} (le : ∀ x, x.m ≤ l x) :
    let Γ := shown (fun x : Power => (x.U, x.g, x.m)) fun x => (1 + l x) ^ x.δ ^ 2 * bits x.U
    Poly Γ (·.U) ∧ Poly Γ (fun x => (x.g, x.m)) ∧ PBd Γ fun x => (1 + l x) ^ x.δ ^ 2 := by
  obtain ⟨hX, hb, hl⟩ := factors (U := fun x : Power => x.U) (l := l) (x := fun x => (x.U, x.g, x.m))
    Power.pos fun _ => le_rfl
  have hU := Ctx.Has.poly ⟨Computes.inp.hd, hb⟩
  have hg := hU.lat_rank.bd.of_le fun x : Power => x.hg.2.le
  exact ⟨hU, ⟨Computes.inp.tl, by size⟩, hX⟩

private theorem done_maps : (Jobs.one 2 (fun x : Power => (x.U, x.g, x.m)) (fun x => (1 + x.m) ^ x.δ ^ 2)
    (fun x => bits x.U) (fun x => partB x.k x.hg x.m) fun x => powerEntries x.U x.hg x.m).Done :=
  have ⟨hU, numbers, hX⟩ := Power.given (l := (·.m)) fun _ => le_rfl
  .one 2 (.partB hU numbers.fst numbers.snd (·.hm) hX) (hU.mk numbers) (two_le Power.pos fun _ => le_rfl)

private theorem done_even : (Jobs.one 3 (fun x : Power => (x.U, x.g, x.m)) (fun x => (1 + 2 * x.m) ^ x.δ ^ 2)
    (fun x => bits x.U) (fun x => partEven x.U x.hg x.m)
    fun x => (iota0 (EN x.k) x.δ x.g x.m, (calculus x.U x.hg x.m).psi₀)).Done :=
  have ⟨hU, numbers, hX⟩ := Power.given (l := (2 * ·.m)) fun _ => by omega
  .one 3 (.partEven hU numbers.fst numbers.snd (·.hm) hX) (hU.mk numbers) (two_le Power.pos fun _ => le_rfl)

/-- Forms on the `V_μ` with at most `l` columns are read off the input. -/
private theorem poly_forms {Γ : Ctx} {k δ l : Γ.ι → ℕ} {F : ∀ i, List (ShapeForm (δ i) (EN (k i)))} (hF : Γ.Has F)
    (hδ : PBd Γ δ) (hX : PBd Γ fun i => (1 + l i) ^ δ i ^ 2) (hl : PBd Γ l) (pos : ∀ i, 1 ≤ l i)
    (cols : ∀ i, ∀ a ∈ F i, a.1.cols ≤ l i) : Poly Γ F := by
  have shape := Small.shape_of_bd hδ hl
  have index : PolyEnum (Γ.ext (fun i => Shape (δ i)) fun i μ => μ.cols ≤ l i) fun p => SST p.2.1 :=
    (Flags.ofShape .var (hX.weaken.of_le fun p => work_le_pow p.2.2 (pos _))).enum
  have entry := Small.of_bits (α := fun i => EN (k i)) hF.bits
  have form : Small Γ (fun i => ShapeForm (δ i) (EN (k i))) fun i a =>
      a.1.cols ≤ l i ∧ ∀ Q Q', bits (a.2 Q Q') ≤ bits (F i) :=
    shape.sigma (τ := fun i μ => Matrix (SST μ) (SST μ) (EN (k i)))
      (Q := fun i _ A => ∀ Q Q', bits (A Q Q') ≤ bits (F i)) (Small.matrix index index entry.weaken)
  obtain ⟨_, hm, le⟩ := form.list hF.bits
  refine ⟨hF.computes, hm.of_le fun i => le i _ ⟨?_, fun a ha => ⟨cols i a ha, fun Q Q' => ?_⟩⟩⟩
  · rw [← List.length_map (f := HasBits.bits)]
    exact List.length_le_sum_of_one_le _ (List.forall_mem_map.2 fun a _ =>
      (BitsPos.pos _).trans_le (bits_entry_le a.2 (ssTop _) (ssTop _)))
  · exact (bits_entry_le a.2 Q Q').trans (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ha))

/-- A lattice and forms on the `V_μ`, where the sum of the shapes is not zero. -/
private structure Forms : Type extends GivenLat where
  F : List (ShapeForm δ (EN k))
  ne : (F.map (·.1)).sum ≠ 0

private theorem done_products : (Jobs.one 4 (fun x : Forms => (x.U, x.F))
    (fun x => (1 + cols (x.F.map (·.1)).sum) ^ x.δ ^ 2) (fun x => bits (x.U, x.F)) (fun x => factorsText x.F)
    fun x => formProd x.F).Done := by
  have pos (x : Forms) := rank_pos x.ne
  have le (x : Forms) : bits x.U ≤ bits (x.U, x.F) := Nat.le_add_right ..
  obtain ⟨hX, hb, hl⟩ := factors (l := fun x : Forms => cols (x.F.map (·.1)).sum) (x := fun x => (x.U, x.F)) pos le
  let Γ := shown (fun x : Forms => (x.U, x.F)) fun x => (1 + cols (x.F.map (·.1)).sum) ^ x.δ ^ 2 * bits (x.U, x.F)
  have both : Γ.Has fun x => (x.U, x.F) := ⟨.inp, hb⟩
  have hU := both.fst.poly
  have hF : Poly Γ fun x => x.F := poly_forms both.snd hU.lat_rank.bd hX hl (fun x => cols_pos.2 x.ne) fun x a ha => by
    obtain ⟨u, v, e : x.F = _⟩ := List.append_of_mem ha
    rw [e, List.map_append, List.map_cons, List.sum_append, List.sum_cons, cols_add, cols_add]
    omega
  exact .one 4 (.factorsText hU hF (·.ne) hX) (hU.mk hF) (two_le pos le)

private theorem done_powers :
    (Jobs.one 5 (fun x : Σ x : GivenShape, Matrix (Fin x.δ) (Fin x.δ) (EN x.k) => ((x.1.U, x.2), x.1.ν))
      (fun x => (1 + x.1.ν.cols) ^ x.1.δ ^ 2) (fun x => bits (x.1.U, x.2)) (fun x => powersText x.1.ν x.2)
      fun x => ssForm x.1.ν x.2).Done := by
  let I := Σ x : GivenShape, Matrix (Fin x.δ) (Fin x.δ) (EN x.k)
  have pos (x : I) := rank_pos x.1.ne
  have le (x : I) : bits x.1.U ≤ bits (x.1.U, x.2) := Nat.le_add_right ..
  obtain ⟨hX, hb, hl⟩ := factors (l := fun x : I => x.1.ν.cols) (x := fun x => ((x.1.U, x.2), x.1.ν)) pos le
  let Γ := shown (fun x : I => ((x.1.U, x.2), x.1.ν)) fun x => (1 + x.1.ν.cols) ^ x.1.δ ^ 2 * bits (x.1.U, x.2)
  have both : Γ.Has fun x => (x.1.U, x.2) := ⟨Computes.inp.hd, hb⟩
  have hν : Poly Γ fun x => x.1.ν := ⟨Computes.inp.tl, both.fst.poly.lat_rank.bd.leafCount_shape hl⟩
  exact .one 5 (.powersText hν (·.1.ne) hX both.snd.poly) (both.poly.mk hν) (two_le pos le)

/-- A nonzero vector `y` of the span of the line `(∧^g W)^(⊗ m)` of `L_{m,g}`. -/
private structure Line : Type extends GivenLat where
  (g m : ℕ)
  hg : 0 < g
  le : g ≤ δ
  hm : 1 ≤ m
  W : U.lat.Saturated
  rk : moduleRank W.1 = g
  y : SST (m • ω δ g) → EN k
  ne : y ≠ 0
  mem : yM _ _ *ᵥ y ∈ Submodule.span (EN k) (flagLine (m • ω δ g) fun _ => W : Set (Tab (m • ω δ g) → EN k))

private theorem done_submodule : (Jobs.one 6 (fun x : Line => (x.U, x.y)) (fun x => (1 + x.m) ^ x.δ ^ 2)
    (fun x => bits (x.U, x.y)) (fun x => submoduleText x.U x.le x.y)
    fun x => List.ofFn fun a => List.ofFn (LatData.relHNF x.W a)).Done := by
  have pos (x : Line) := x.hg.trans_le x.le
  have le (x : Line) : bits x.U ≤ bits (x.U, x.y) := Nat.le_add_right ..
  obtain ⟨hX, hb, -⟩ := factors (l := fun x : Line => x.m) (x := fun x => (x.U, x.y)) pos le
  let Γ := shown (fun x : Line => (x.U, x.y)) fun x => (1 + x.m) ^ x.δ ^ 2 * bits (x.U, x.y)
  have both : Γ.Has fun x => (x.U, x.y) := ⟨.inp, hb⟩
  have hU := both.fst.poly
  have tableaux := hU.lat_rank.bd.leafCount_sst (ν := fun x : Line => x.m • ω x.δ x.g)
    (hX.of_le fun x => work_le_pow (by rw [cols_smul, cols_ω x.hg x.le, mul_one]) x.hm)
  have hy := both.snd.pi (by exact tableaux)
  exact .one 6 (.submoduleText hU hy (fun x => ⟨x.hg, x.hm⟩) (·.rk) (·.ne) (·.mem) hX) (hU.mk hy) (two_le pos le)

/-- Lemma D.1, for a program of the trusted machine. -/
theorem exists_computedBy : ∃ᵈ (P : Tape.Source) (C : ℕ), ComputedBy P.det C := by
  have all := done_paths.or 1 <| done_maps.or 2 <| done_even.or 3 <| done_products.or 4 <|
    done_powers.or 5 done_submodule
  obtain ⟨P, C, run⟩ := all.exists_runsTextIn
  replace run := run C le_rfl
  refine ⟨P, C,
    { paths k δ U ν β hν := run (.inl ⟨⟨k, δ, U⟩, ν, cols_pos.1 hν⟩) β
      pathsMean δ ν α := ⟨?_, ?_⟩
      maps k δ U g hg m β hm := run (.inr (.inl ⟨⟨k, δ, U⟩, g, m, hg, hm⟩)) β
      mapsMean δ g hg m α := ?_
      even k δ U g hg j β hj := run (.inr (.inr (.inl ⟨⟨k, δ, U⟩, g, j, hg, hj⟩))) β
      products k δ U F β hF := run (.inr (.inr (.inr (.inl ⟨⟨k, δ, U⟩, F, cols_pos.1 hF⟩)))) β
      powers k δ U G ν β hν := run (.inr (.inr (.inr (.inr (.inl ⟨⟨⟨k, δ, U⟩, ν, cols_pos.1 hν⟩, G⟩))))) β
      submodule k δ U S g hg m y β pos hm rank ne mem := run (.inr (.inr (.inr (.inr (.inr
        ⟨⟨k, δ, U⟩, g, m, pos, hg, hm, U.lat.saturatedCut S, rank, y, ne, mem⟩))))) β }⟩
  · rw [← sqrt_epsRootSq, Real.sq_sqrt (mod_cast (epsRootSq_pos α).le)]
  · exact have ⟨into, onto, weights⟩ := varpiZ_spec (decompHyp_path ν ν).hom α; ⟨into, onto, weights⟩
  · exact have ⟨into, onto, weights⟩ := varpiZ_spec (decompHyp hg m).hom α; ⟨into, onto, weights⟩

end Maps

end QL
