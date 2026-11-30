/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Majorized
public import QL.Close.Short.FP
public import QL.P01.Counts.Steps.Round
import QL.P01.Counts.Steps.Quadric
import QL.P01.Counts.Elementary.Digits
import QL.P01.Weyl.Dim

/-! # Lemmas 17.4, 22.18 and D.3 in the bit length of Definition C.2 -/

public section

namespace QL

open Alg Real Shape Square

/-! ## Lemma 17.4 -/

/-- A lattice with norming sets as in Lemma 17.4. -/
private structure Normed where
  (k r : ℕ)
  pos : 0 < r
  S : NLat (EN k) (Fin r)
  orbits : S.Orbits

/-- The bit length of `(φ, G', s')`. -/
private theorem exists_bits_le : ∃ᵈ C : ℕ, ∀ k r (S : NLat (EN k) (Fin r)) (c : MForm (EN k) (Fin r)) (s' : ℚ) (β : ℕ),
    0 < r → S.IsMajorized c → S.Orbits → bits S.data ≤ β → IsPow2 s' → 4 * c.s ≤ s' →
      (bits (c.φ, (c.normalize S.T s').G, s') : ℝ) ≤ (β + |log c.s| + |log s'|) ^ C := by
  let Γ := (Ctx.ofBits fun p : Normed => p.S.data).all fun _ => UnaryNumber
  have (p : Γ.ι) : Nonempty (Fin p.1.r) := ⟨⟨0, p.1.pos⟩⟩
  have hU : Poly Γ fun p => p.1.S.data := Ctx.Has.self.poly.weaken
  have hk := hU.lat_degree fun p => p.1.pos
  have hn : PBd Γ fun p => 2 * p.2.1.n := (PBd.const 2).mul (PolyU.bd .var)
  obtain ⟨m, hm, forms⟩ := (Small.normalize hk (S := fun p => p.1.S) hU (fun p => p.1.orbits)
    (LatData.poly_T hU).enum_of_matrix hn).exists_bits_le
  obtain ⟨C, hC⟩ := PBd.exists_le_add_pow (fun p : Normed => (p.S.data.le_bits p.pos).2.2)
    (hm.add (hn.add (.const 2)))
  refine ⟨C, fun k r S c s' β hr h ho hβ hp hs => ?_⟩
  set G := |log c.s| + |log s'|
  have digits {x : ℚ} (hx : |log x| ≤ G) : |logb 2 x| ≤ (2 * ⌈G⌉₊ : ℕ) := by
    push_cast
    linarith [Approx.abs_logb_two_le x, Nat.le_ceil G]
  have forms_le := forms ⟨⟨k, r, hr, S, ho⟩, ⟨⌈G⌉₊⟩, trivial⟩ _
    ⟨c, s', h, hs, digits (le_add_of_nonneg_right (abs_nonneg _)), rfl⟩
  have bound_le : bits s' ≤ 2 * ⌈G⌉₊ + 2 :=
    mod_cast hp.bits_eq.trans_le (add_le_add_left (digits (le_add_of_nonneg_left (abs_nonneg _))) 2)
  calc _ = ((bits (c.φ, (c.normalize S.T s').G) + bits s' : ℕ) : ℝ) := congrArg _ (add_assoc ..).symm
    _ ≤ (bits S.data + G) ^ C :=
      (Nat.cast_le.2 (add_le_add forms_le bound_le)).trans (hC ⟨k, r, hr, S, ho⟩ G (by positivity))
    _ ≤ _ := by rw [add_assoc]; gcongr

private theorem ToNormalize.pos (x : ToNormalize) : 0 < x.r := Fin.pos_iff_nonempty.2 x.orbits.nonempty

open Machine in
/-- Lemma 17.4. -/
theorem normal_printed : ∃ᵈ (s : Source) (C : ℕ), LemNormal s.plain C := by
  have input := Poly.given (x := fun x : ToNormalize => (x.S.data, x.c, x.s'))
  have hT := LatData.poly_T input.fst
  obtain ⟨s, C, runs⟩ := Feas.exists_fp (f := fun x => x.c.normalize x.S.T x.s')
    (.normalText (input.fst.lat_degree (·.pos)) hT.enum_of_matrix input.snd.fst hT input.snd.snd)
    fun x _ => ((x.c.plain_normalText ..).out ..).1
  obtain ⟨d, length⟩ := exists_bits_le
  refine ⟨s, C + d, fun x => (x.c.normalize x.S.T x.s').G, runs _ (Nat.le_add_right ..), fun x => ?_⟩
  have := x.orbits.nonempty
  refine ⟨x.majorized.normalize x.le, normalized_iff.2 ⟨_, x.majorized, x.pow, x.le, rfl⟩, fun β hβ => ?_⟩
  have one_le : (1 : ℝ) ≤ β := mod_cast (one_le_two.trans (x.S.data.le_bits x.pos).2.2).trans hβ
  exact (length _ _ _ _ _ β x.pos x.majorized x.orbits hβ x.pow x.le).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg (log x.c.s), abs_nonneg (log x.s')]) (Nat.le_add_left ..))

/-! ## Lemma 22.18: the functionals -/

private theorem prod_one_add_inv {a g δ : ℕ} (ha : a < g) (hg : g ≤ δ) :
    ∏ b ∈ Finset.Ico g δ, (1 + 1 / ((b : ℚ) - a)) = ((δ : ℚ) - a) / (g - a) := by
  have pos {b : ℕ} (hb : g ≤ b) : (b : ℚ) - a ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (ha.trans_le hb).ne')
  induction δ, hg using Nat.le_induction with
  | base => simp [pos le_rfl]
  | succ d hd ih =>
    have := pos hd
    rw [Finset.prod_Ico_succ_top hd, ih]
    push_cast
    field_simp
    ring

/-- Proof of Lemma 22.18, Step 1: `(δ choose g) ≤ rk L_{m,g}` by (20.2); the product for `m = 1` is `(δ choose g)`. -/
theorem choose_le_dimV {δ g m : ℕ} (hg : g ∈ Set.Ioo 0 δ) (hm : 0 < m) : δ.choose g ≤ dimV (m • ω δ g) := by
  have pos {a b : ℕ} (ha : a < g) (hb : g ≤ b) : (0 : ℚ) < (b : ℚ) - a := sub_pos.2 (by exact_mod_cast ha.trans_le hb)
  have fin (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (e : s = (Finset.range δ).filter p) (f : ℕ → ℚ) :
      ∏ a : Fin δ with p a.1, f a.1 = ∏ a ∈ s, f a := by
    rw [e, Finset.prod_filter, Finset.prod_filter, Finset.prod_range]
  have e : (δ.choose g : ℚ) = ∏ a ∈ Finset.range g, ((δ : ℚ) - a) / (g - a) := by
    have (n : ℕ) (hn : g ≤ n) : (n.descFactorial g : ℚ) = ∏ a ∈ Finset.range g, ((n : ℚ) - a) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      exact Finset.prod_congr rfl fun a ha => Nat.cast_sub ((Finset.mem_range.1 ha).le.trans hn)
    rw [Finset.prod_div_distrib, ← this δ hg.2.le, ← this g le_rfl, Nat.descFactorial_self,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ (by positivity)]
  rw [← Nat.cast_le (α := ℚ), dimV_smul_ω, e,
    fin (Finset.range g) (· < g) (by have := hg.2; ext; simp; omega) fun a => ∏ b : Fin δ with g ≤ b.1,
    (1 + m / ((b : ℚ) - a))]
  refine Finset.prod_le_prod₀ (fun a ha => ?_) fun a ha => ?_ <;> rw [Finset.mem_range] at ha
  · exact (div_pos (pos ha hg.2.le) (pos ha le_rfl)).le
  rw [fin (Finset.Ico g δ) (g ≤ ·) (by ext; simp [and_comm]) fun b => 1 + m / ((b : ℚ) - a),
    ← prod_one_add_inv ha hg.2.le]
  refine Finset.prod_le_prod₀ (fun b hb => ?_) fun b hb => ?_ <;> have := pos ha (Finset.mem_Ico.1 hb).1
  · positivity
  · gcongr
    exact_mod_cast hm

/-- Proof of Lemma 22.18, Step 1: `δ ≤ (δ choose g)`. -/
private theorem le_choose {δ g : ℕ} (hg : g ∈ Set.Ioo 0 δ) : δ ≤ δ.choose g := by
  induction δ generalizing g with
  | zero => simp
  | succ d ih =>
    obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hg.1.ne'
    have h := Nat.lt_of_succ_lt_succ hg.2
    rw [Nat.choose_succ_succ']
    obtain rfl | h0 := g.eq_zero_or_pos
    · simp [add_comm]
    · exact add_le_add (ih ⟨h0, h⟩) (Nat.choose_pos h)

private theorem exists_bits_short_le {Γ : Ctx} {k : Γ.ι → ℕ} {ι ι' υ 𝒜 : Γ.ι → Type} {κ : ∀ i, 𝒜 i → Type}
    [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)] [∀ i, Nonempty (ι i)] [∀ i, Fintype (ι' i)] [∀ i, Fintype (υ i)]
    [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] [∀ i, OrderBot (𝒜 i)] [∀ i α, Fintype (κ i α)]
    {C : ∀ i, Descent.Calculus (EN (k i)) (ι i) (ι' i) (υ i) (𝒜 i) (κ i)} {b : Γ.ι → ℚ}
    (hT : PBd Γ fun i => bits (C i).L.T) (hc : PBd Γ fun i => leafCount (C i).cStar) (hb : PBd Γ fun i => bits (b i)) :
    ∃ m, PBd Γ m ∧ ∀ i f, (C i).Short (b i) f → bits f ≤ m i := by
  classical
  let eι i : Enumeration (ι i) := .ofList Finset.univ.toList (by simp)
  let eι' i : Enumeration (ι' i) := .ofList Finset.univ.toList (by simp)
  let e𝒜 i : Enumeration (𝒜 i) := .ofList Finset.univ.toList (by simp)
  let eκ i α : Enumeration (κ i α) := .ofList Finset.univ.toList (by simp)
  let cι' i := Enc.pos (ι' i)
  let c𝒜 i := Enc.pos (𝒜 i)
  let cκ i α := Enc.pos (κ i α)
  have iι' i := Enc.inj_pos (ι' i)
  have i𝒜 i := Enc.inj_pos (𝒜 i)
  have iκ i α := Enc.inj_pos (κ i α)
  let cι i := Enc.pos (ι i)
  have iι i := Enc.inj_pos (ι i)
  have := Labels.pos ι
  let Δ : Ctx := @Ctx.mk Γ.ι (fun i => enc ((C i).cStar, (C i).L.T, b i)) Γ.sz Γ.parts
  have h : Poly Δ fun i => ((C i).L.T, b i) := Ctx.Has.poly ⟨Computes.inp.tl, hT.add hb⟩
  have hι := h.fst.enum_of_matrix
  have hj := hι.list_head (h := fun i => List.ne_nil_of_mem (Enumeration.complete (Classical.arbitrary _)))
  exact (Small.short_of (Γ := Δ) (h.fst.mapp hj hj).en_degree hι h.fst ⟨Computes.inp.hd, hc⟩ h.snd).exists_bits_le

/-- The situations of Lemma 22.18: `N`, `U`, `0 < g < δ`, `m = 2 j ≥ 4` (Convention 22.3) and `b`. -/
private structure Case : Type where
  k : ℕ
  δ : ℕ
  g : ℕ
  j : ℕ
  U : LatData (EN k) (Fin δ)
  hg : g ∈ Set.Ioo 0 δ
  hj : 2 ≤ j
  b : ℚ

/-- Lemma 22.18, last sentence, in closed form: the bit length of each `f_i` is bounded by a polynomial in the bit
lengths of `(Σ, T)`, `Σ = L_{2j,g}` (Definition C.7), and of `b` that does not depend on `B`. -/
theorem exists_bits_sketch : ∃ c : ℕ, ∀ [Part3.Apps] [Pow2Rule] [Pow2Rule.Sound] (k δ g j : ℕ)
    (U : LatData (EN k) (Fin δ)) (hg : g ∈ Set.Ioo 0 δ), 2 ≤ j →
    ∀ b : ℚ, 0 < b → ∀ B, TotLe 0 B → TotLe B ((b : EN k) • (calculus U hg j).L.T) → ∀ n, 0 < n →
      Sure ⊤ ((calculus U hg j).sketch n b B) fun o =>
        ∀ i, bits (o.1 i) ≤ bits (U.weyl ((2 * j) • ω δ g), b) ^ c := by
  let Γ : Ctx := ⟨Case, fun _ => .nil, fun x => bits (x.U.weyl ((2 * x.j) • ω x.δ x.g), x.b)⟩
  have hT : PBd Γ fun x => bits (calculus x.U x.hg x.j).L.T :=
    PBd.sz.of_le fun x => (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hδ : PBd Γ fun x => x.δ := hT.of_le fun x =>
    calc x.δ ≤ x.δ.choose x.g := le_choose x.hg
      _ ≤ Fintype.card (SST ((2 * x.j) • ω x.δ x.g)) :=
          (choose_le_dimV x.hg (by have := x.hj; omega)).trans_eq (dimV_eq_card _)
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (Nat.mul_pos Fintype.card_pos (by positivity))).trans
          (card_mul_card_le_bits (calculus x.U x.hg x.j).L.T)
  have hc : PBd Γ fun x => leafCount (cLow x.δ) :=
    (((PBd.const 2).mul ((PBd.const 10).mul (hδ.pow 2))).add (.const 3)).of_le fun x => leafCount_nat_le_of_le le_rfl
  have hb : PBd Γ fun x => bits x.b := PBd.sz.of_le fun _ => Nat.le_add_left ..
  obtain ⟨m, hm, e⟩ := exists_bits_short_le (Γ := Γ) (C := fun x => calculus x.U x.hg x.j) hT hc hb
  obtain ⟨c, hc⟩ := hm.exists_le_pow fun x => (two_le_bits_rat x.b).trans (Nat.le_add_left ..)
  exact ⟨c, fun k δ g j U hg hj b hb B lo hi n hn => ((valid_calculus U hg j hj).sketch_sure hn hb lo hi).mono
    fun f hf i => (e ⟨k, δ, g, j, U, hg, hj, b⟩ _ (hf.2 i)).trans (hc ⟨k, δ, g, j, U, hg, hj, b⟩)⟩

/-! ## Lemma D.3 -/

/-- The indices are written as their positions in a list. -/
private theorem pbd_record {Γ : Ctx} {k : Γ.ι → ℕ} {ι 𝒜 : Γ.ι → Type} [∀ i, Fintype (ι i)] [∀ i, Nonempty (ι i)]
    [∀ i, Fintype (𝒜 i)] [∀ i, LinearOrder (𝒜 i)] {κ : ∀ i, 𝒜 i → Type} [∀ i α, Fintype (κ i α)]
    [∀ i α, DecidableEq (κ i α)] [∀ i α, Nonempty (κ i α)] {C : ∀ i, Filtered (EN (k i)) (ι i) (𝒜 i) (κ i)}
    {F T : ∀ i, Matrix (ι i) (ι i) (EN (k i))} {B : ∀ i, Finset (𝒜 i)} {ρ : ∀ i, 𝒜 i → ℚ}
    {M : ∀ i, HermitianLattice (EN (k i)) (ι i)} {u v : ∀ i, List (𝒜 i)} {χ : ∀ i α, κ i α → EN (k i)}
    (hx : PBd Γ fun i => bits (F i, T i,
      fun α : B i => ((C i).compMat α, (C i).lift α, (C i).theta α, ((C i).L α).data, ρ i α)))
    (valid : ∀ i, (C i).Valid (M i)) (e : ∀ i, (B i).sort (· ≤ ·) = u i ++ v i)
    (inv : ∀ i, (C i).Inv (T i) (ρ i) (B i) (F i) (u i) (χ i)) :
    PBd Γ fun i => bits fun α : B i => (χ i α, (C i).record (B i) (F i) (χ i) α) := by
  classical
  let eι i : Enumeration (ι i) := .ofList Finset.univ.toList (by simp)
  let eB i : Enumeration (B i) := .ofList Finset.univ.toList (by simp)
  let eκ i α : Enumeration (κ i α) := .ofList Finset.univ.toList (by simp)
  let cι i := Enc.pos (ι i)
  let cB i := Enc.pos (B i)
  let cκ i α := Enc.pos (κ i α)
  have iι i := Enc.inj_pos (ι i)
  have iB i := Enc.inj_pos (B i)
  have iκ i α := Enc.inj_pos (κ i α)
  have := Labels.pos ι
  have := Labels.pos fun i => B i
  have := Labels.pos fun p : Σ i, B i => κ p.1 p.2
  let Δ : Ctx := @Ctx.mk Γ.ι (fun i => enc ((fun a b : B i => a ≤ b), F i, T i,
    fun α : B i => ((C i).compMat α, (C i).lift α, (C i).theta α, ((C i).L α).data, ρ i α))) Γ.sz Γ.parts
  have h : Poly Δ fun i => (F i, T i,
      fun α : B i => ((C i).compMat α, (C i).lift α, (C i).theta α, ((C i).L α).data, ρ i α)) :=
    Ctx.Has.poly ⟨Computes.inp.tl, hx⟩
  have hj := h.fst.enum_of_matrix.list_head
    (h := fun i => List.ne_nil_of_mem (Enumeration.complete (Classical.arbitrary _)))
  have hk := (h.fst.mapp hj hj).en_degree
  have hB := h.snd.snd.enum_of_fun
  have hle : PolyLe Δ fun i => B i := by
    refine ⟨Computes.inp.hd,
      (hB.leafCount.add (hB.card_bd.mul (hB.leafCount.add (hB.card_bd.mul (.const 2))))).of_le fun i => ?_⟩
    rw [← Enumeration.card_eq]
    exact leafCount_fun_le _ fun a => leafCount_fun_le _ fun b => by
      rw [leafCount, enc_prop]; cases decide (a ≤ b) <;> simp
  have hD : Poly (Δ.all fun i => B i) fun p => ((C p.1).compMat p.2.1, (C p.1).lift p.2.1, (C p.1).theta p.2.1,
      ((C p.1).L p.2.1).data, ρ p.1 p.2.1) := h.snd.snd.weaken.app .var
  have hι := h.fst.enum_of_matrix
  have hC : Poly Δ fun i => (C i).restrict (B i) :=
    Filtered.poly_of (.lam hB hD.snd.snd.snd.fst) (.lam hB hD.snd.fst) (.lam hB hD.snd.snd.fst)
      (.lam hB hD.fst)
  obtain ⟨functionals, rest⟩ := Small.record (Γ := Δ) (C := C) hk (.filtered_idx hι hC) hle h.fst h.snd.fst hC
    (.lam hB hD.snd.snd.snd.snd) valid
  obtain ⟨m, hm, le⟩ := (functionals.prod rest).exists_bits_le
  refine hm.of_le fun i => le_trans ?_ (le i (_, ((C i).restrict (B i)).record .univ (F i) fun α => χ i α)
    ⟨⟨_, _, _, e i, inv i, rfl⟩, _, ⟨_, _, _, e i, inv i, rfl⟩, rfl⟩)
  simp only [bits_mk, bits_fun (β := fun α : B i => _), Finset.sum_add_distrib, Filtered.record_restrict, le_refl]

namespace Part3

attribute [local instance] Space.fι Space.dι Space.eι Space.cι Space.f𝒜 Space.o𝒜 Space.fκ Space.dκ Space.eκ Space.cκ

/-- A space with an index `α` has positive rank, as `ι_α` is injective. -/
private theorem Space.nonempty {k : ℕ} (X : Space k) (α : X.𝒜) : Nonempty X.ι := by
  by_contra! empty
  exact one_ne_zero (congrFun (X.valid.lift_inj α (Subsingleton.elim (X.C.lift α 1) (X.C.lift α 0)))
    (X.valid.nonempty α).some)

section
variable {k : ℕ} {X : Space k} {ρ : X.𝒜 → ℚ} {B : Finset X.𝒜} {F : Matrix X.ι X.ι (EN k)} {u v : List X.𝒜}

variable (X ρ B F u) in
/-- What has been added up after the rounds at the members of `u` are the bits of the `χ_β` and of their records. -/
private def Space.Counted (p : X.State × ℕ) : Prop :=
  X.C.Carried X.T ρ B F u p.1 ∧ p.2 = ∑ β ∈ B with β ∈ u, bits (p.1.1 β, X.C.record B F p.1.1 β)

private theorem Space.Counted.step {α p} (a) (e : B.sort (· ≤ ·) = u ++ α :: v) (h : X.Counted ρ B F u p) :
    (X.countedStep a ρ F α p).Sure ⊤ (X.Counted ρ B F (u ++ [α])) := by
  rintro _ ⟨s, out, rfl⟩
  have carried := (h.1.step X.C X.T a ρ B F X.over.totPos.isSymm e).sure s out
  obtain ⟨x, updated⟩ : ∃ x, s.1 = Function.update p.1.1 α x := by
    obtain ⟨_, -, x, -, _, -, rfl⟩ := out
    exact ⟨x, rfl⟩
  obtain ⟨mem, before⟩ := Filtered.mem_prefix B e
  have center : X.C.center B F s.1 α = X.C.center B F p.1.1 α :=
    Filtered.center_congr fun γ lt => updated ▸ Function.update_of_ne lt.ne ..
  have sums : s.2 = (X.C.record B F s.1 α).2 :=
    (Prod.ext carried.form carried.sum).trans ((Filtered.sum_prefix e).trans (by rw [Filtered.record_restrict]))
  have formed : (X.halfCenter F α p.1, s.2) = X.C.record B F s.1 α :=
    Prod.ext (congrArg ((2⁻¹ : EN k) • ·) ((h.1.center X.C X.T ρ B F e).trans center.symm)) sums
  have members : B.filter (· ∈ u ++ [α]) = insert α (B.filter (· ∈ u)) := by grind
  refine ⟨carried, ?_⟩
  dsimp only
  rw [members, Finset.sum_insert (by grind), formed, h.2, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun β hβ => ?_)
  have lt : β < α := by grind
  rw [updated, Filtered.record_update lt, Function.update_of_ne lt.ne]

/-- The center of the next round is a part of the record at its index. -/
private theorem Space.Counted.le {p} (e : B.sort (· ≤ ·) = u ++ v) (h : X.Counted ρ B F u p) :
    p.2 + (v.head?.elim 0 fun α => bits (X.halfCenter F α p.1)) ≤
      bits fun α : B => (p.1.1 α, X.C.record B F p.1.1 α) := by
  rw [bits_fun, Finset.sum_coe_sort B fun α => bits (p.1.1 α, X.C.record B F p.1.1 α), h.2]
  obtain _ | ⟨α, v⟩ := v
  · exact Finset.sum_le_sum_of_subset (B.filter_subset _)
  obtain ⟨mem, before⟩ := Filtered.mem_prefix B e
  have center : X.halfCenter F α p.1 = (X.C.record B F p.1.1 α).1 :=
    congrArg ((2⁻¹ : EN k) • ·) (h.1.center X.C X.T ρ B F e)
  have part : bits (X.halfCenter F α p.1) ≤ bits (p.1.1 α, X.C.record B F p.1.1 α) :=
    center ▸ (Nat.le_add_right ..).trans (Nat.le_add_left ..)
  refine (Nat.add_le_add_left part _).trans ?_
  rw [add_comm, ← Finset.sum_insert (f := fun β => bits (p.1.1 β, X.C.record B F p.1.1 β)) (by grind)]
  exact Finset.sum_le_sum_of_subset (by grind)

end

/-- Lemma D.3 (`Small.record`) in the terms of the trusted statement, for a family of situations. The constant is
computed, and it does not depend on the family (`Part3.roundBits_named`). -/
theorem exists_shortRecords {I : Type} {k : I → ℕ} (X : ∀ i, Space (k i)) (index : ∀ i, (X i).𝒜)
    (ρ : ∀ i, (X i).𝒜 → ℚ) (B : ∀ i, Finset (X i).𝒜) (F : ∀ i, Matrix (X i).ι (X i).ι (EN (k i))) :
    ∃ᵈ c : ℕ, ∀ i a, (X i).ShortRecords a (ρ i) (B i) (F i) c := by
  have rank i := (X i).nonempty (index i)
  have pieces i := (X i).valid.nonempty
  let State i := {s : List (X i).𝒜 × List (X i).𝒜 × ∀ α, (X i).κ α → EN (k i) //
    (B i).sort (· ≤ ·) = s.1 ++ s.2.1 ∧ (X i).C.Inv (X i).T (ρ i) (B i) (F i) s.1 s.2.2}
  let x i := bits (F i, (X i).T,
    fun α : B i => ((X i).C.compMat α, (X i).C.lift α, (X i).C.theta α, ((X i).C.L α).data, ρ i α))
  have two i : 2 ≤ x i := by
    have := Fintype.card_pos (α := (X i).ι)
    refine le_trans ?_ ((card_mul_card_le_bits (F i)).trans (Nat.le_add_right ..))
    nlinarith [Nat.mul_pos this this, (k i).two_pow_pos]
  obtain ⟨c, hc⟩ := (pbd_record (Γ := ⟨Σ i, State i, fun _ => .nil, fun p => x p.1⟩) .sz (fun p => (X p.1).valid)
    (fun p => p.2.2.1) fun p => p.2.2.2).exists_le_pow fun p => two p.1
  refine ⟨c, fun i a u v e => (Sure.forEach ((X i).Counted (ρ i) (B i) (F i))
    ⟨(X i).C.carried_nil .., by simp⟩ fun u' α v' p e' h => h.step a (v := v' ++ v) (by simp [e, e'])).mono
      fun p h => (h.le e).trans (hc ⟨i, (u, v, p.1.1), e, h.1.inv⟩)⟩

end Part3

end QL
