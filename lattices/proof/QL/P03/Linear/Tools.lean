/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Ranks.Move
public import QL.P03.Sivp.FromSvp
import QL.P02.PartTwo.Reductions
import QL.Algo.Lattice.Basis.Babai
import QL.Lattice.Geometry.Transference
public import QL.P03.Linear.Lin
public import QLStatement.P03.Text.Two.Improve
import QL.Num.Logs.Basic
import QL.Lattice.Euclid.Minkowski

/-! # Paper 3, Section 21: the algorithms and reductions that are used, as transformations of circuits -/

public section

namespace QL.P03

open QL.Common Alg Real P02.Five Matrix Euclid

variable {G : Type} [Gates G] [Enc G]

/-! ## Parameters that are computed -/

section
variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} (hx : Poly Γ x)

private theorem poly_known : Poly (@Ctx.of Γ.ι ⟨fun i => enc (x i)⟩) x :=
  let _ : Enc Γ.ι := ⟨fun i => enc (x i)⟩
  Poly.self.of_enc fun _ => rfl

include hx

/-- It suffices to treat the case that `x` is the encoding of the parameter. -/
theorem exists_lin_of_known {Pre Post : Γ.ι → QuantumCircuit G → Prop}
    {Φ : (Γ.ι → QuantumCircuit G → QuantumCircuit G) → Prop}
    (h : ∀ [Enc Γ.ι], Poly (.of Γ.ι) x → ∃ U, Lin (.of Γ.ι) Pre Post U ∧ Φ U) : ∃ U, Lin Γ Pre Post U ∧ Φ U :=
  have ⟨_, lin, how⟩ := @h ⟨fun i => enc (x i)⟩ poly_known
  ⟨_, lin.le hx.le_given (fun _ _ h => h) fun _ _ h => h, how⟩

@[inherit_doc exists_lin_of_known]
theorem exists_built_of_known {Post : Γ.ι → QuantumCircuit G → Prop}
    (h : ∀ [Enc Γ.ι], Poly (.of Γ.ι) x → ∃ W, Built (.of Γ.ι) Post W) : ∃ W, Built Γ Post W :=
  have ⟨_, built⟩ := @h ⟨fun i => enc (x i)⟩ poly_known
  ⟨_, built.le hx.le_given fun _ _ h => h⟩

@[inherit_doc exists_lin_of_known]
theorem Yields.of_known [Gates.Matrices G] {I I' : Γ.ι → Type} {O : ∀ i, I i → Type} {O' : ∀ i, I' i → Type}
    [∀ i, Enc (I i)] [∀ i x, Enc (O i x)] [∀ i, Enc (I' i)] [∀ i x, Enc (O' i x)] {A : ∀ i, Search (I i) (O i)}
    {A' : ∀ i, Search (I' i) (O' i)} {b : Γ.ι → ℕ} {Rel}
    (h : ∀ [Enc Γ.ι], Poly (.of Γ.ι) x → Yields G (.of Γ.ι) A b A' Rel) : Yields G Γ A b A' Rel :=
  (@h ⟨fun i => enc (x i)⟩ poly_known).le hx.le_given

end

variable [Gates.Matrices G] [Gates.Lawful G] [Gates.Kitted G]

variable (G) in
/-- The circuits at hand for the rotations and phase shifts are words over `G`, and circuits are written down over
`G`. -/
class TurnsIn [Circuits] : Prop where
  exists_words : ∃ _ : Letters G, Gates.Equipped G ∧ ∃ W,
    P02.Turns.Worded (mode := HMode.plain.gates G) (ph := .none) (Letters.env G) W
  gates : Circuits.gates = .of G

omit [Gates.Kitted G] in
variable (G) in
theorem exists_turnsIn [Gates.Turned G] : ∃ _ : Circuits, TurnsIn G :=
  have ⟨letters, equipped, τ, words⟩ := Gates.Turned.exists_words (G := G)
  ⟨⟨τ, .of G⟩, @TurnsIn.mk _ _ _ _ _ ⟨τ, .of G⟩ ⟨letters, equipped, words⟩ rfl⟩

omit [Gates.Kitted G] in
theorem TurnsIn.quick [Circuits] [TurnsIn G] : P02.Turns.Quick G :=
  have ⟨_, _, _, worded⟩ := exists_words (G := G)
  quick_of_worded worded

/-- A probabilistic reduction. -/
theorem yields_of_rdx {ι : Type} [Enc ι] {I J V W : ι → Type} [∀ i, Enc (I i)] [∀ i, Enc (J i)]
    [∀ i, Enc (V i)] [∀ i, Enc (W i)] [∀ i, Enc.Injective (I i)] [∀ i, Enc.Injective (V i)] [∀ i, Enc.Injective (W i)]
    [∀ i, Dec (W i)] {A : ∀ i, Search (I i) fun _ => V i}
    {B : ∀ i, Search (J i) fun _ => W i} {g b : ι → ℕ} {r} (h : Rdx (.of ι) A B g r) (hg : PolyU (.of ι) g)
    (hd : PolyDec (.of ι) W) (hb : PolyU (.of ι) b) (fits : ∀ i, (B i).Fits (solBd (g i))) (total : ∀ i, (B i).Total) :
    Yields G (.of ι) A b B fun i s V U =>
      MadeOf U V s (g i) (fun x => .asking (solBd (g i)) (r i x)) (A i).IsInstance (b i) :=
  have fast : Fast ((Ctx.of ι).ext I fun i x => (A i).IsInstance x ∧ bitSize x ≤ b i) (fun z => solBd (g z.1))
      fun z => r z.1 z.2.1 :=
    ⟨h.call Ctx.Le.refl.ext .var fun z => z.2.2.1, by poly, hd.weaken.weaken⟩
  (yields_of_fast fast hb hg fits total fun i 𝒪 e x hx => (h.prob i 𝒪 e x hx).trans_eq (by norm_num)).rel
    fun _ _ _ _ => And.left

/-! ## Factors -/

theorem lll_factor_le (n : ℕ) : (2 : ℝ) ^ ((n - 1 : ℝ) / 2) ≤ 2 ^ ((n + 1) / 2) := by
  logs [show n ≤ 2 * ((n + 1) / 2) by omega]

theorem pbd_two_pow {Γ : Ctx} {n : Γ.ι → ℕ} (k : ℕ) (h : ∀ i, n i ≤ k) : PBd Γ fun i => 2 ^ n i :=
  ((PBd.two_pow k).add (.const 1)).of_le fun i => (Nat.pow_le_pow_right two_pos (h i)).trans le_tsub_add

theorem three_quarters_le {n : ℕ} (hn : 2 ≤ n) : (3 / 4 : ℝ) ≤ 1 - 2⁻¹ ^ n := by linarith [half_pow_le (K := ℝ) hn]

theorem hatG_le_pow {n : ℕ} {γ : ℚ} (hn : 1000 ≤ n) : (hatG n γ : ℝ) ≤ n ^ 7 * γ ^ 2 := by
  refine le_of_sq_le_sq ((hatG_sq_le (by omega)).trans ?_) (by positivity)
  rw [mul_pow, ← pow_mul γ.cast]
  gcongr
  logs [logb 2 n ≤ n]

theorem hatG_two_pow_le {r n f : ℕ} (hr : 1000 ≤ r) (le : r ≤ n) :
    (hatG r (2 ^ f) : ℝ) ≤ 2 ^ (2 * f + 30 * Nat.clog 2 n) := (hatG_le_pow hr).trans (by logs)

/-- The LLL algorithm solves `SVP` within `2^⌈n/2⌉`. -/
theorem lllOf_sol_SVP {n : ℕ} {B : RatMatrix n n} (hB : HasIndependentColumns B) (hn : 0 < n) :
    (SVP n (2 ^ ((n + 1) / 2))).IsSolution B ((lllOf B).col ⟨0, hn⟩) := by
  obtain ⟨mem, indep⟩ := hB.isFull_lllOf
  refine ⟨mem _, indep.ne_zero _, (hB.norm_lllOf_le _).trans ?_⟩
  exact mul_le_mul (lll_factor_le _) (by simp) (lam_nonneg ..) (by positivity)

/-! ## Solvers in one rank -/

section
variable {Γ : Ctx} {n N b f : Γ.ι → ℕ} {γ : Γ.ι → ℚ} (hn : PolyU Γ n) (hb : PolyU Γ b)
include hn hb

/-- Theorem 4.7, on circuits. -/
theorem yields_svp (hγ : Poly Γ γ) (one : ∀ i, 1 ≤ γ i) (large : ∀ i, 1000 ≤ n i) :
    Yields G Γ (fun i => SVP (n i) (hatG (n i) (γ i))) b (fun i => SIVP (n i) (γ i)) fun i s V U => MadeOf U V s
      (ceilLog (γ i)) (fun B => .asking (solBd (ceilLog (γ i))) (svpSivp (γ i) B)) (HasIndependentColumns (d := n i))
      (b i) := by
  refine .of_known (hn.mk (hb.mk hγ)) ?_
  intro _ known
  have hn : PolyU (.of Γ.ι) n := known.fst
  have hγ : Poly (.of Γ.ι) γ := known.snd.snd
  exact yields_of_rdx (rdx_svpSivp hn hγ one large) (polyU_ceilLog hγ) (polyDec_vecs (.fin hn) (.fin hn)) known.snd.fst
    (fun _ => fits_SIVP ratCast_le_two_pow_ceilLog) fun i => total_SIVP (mod_cast one i)

/-- The LLL algorithm. -/
theorem built_lll : ∃ W, Built Γ (fun i (V : QuantumCircuit G) =>
    (Implements V (SIVP (n i) (2 ^ ((n i + 1) / 2))) (b i) 1 ∧ V.inputQubits = b i) ∧
      V.Made (implementation (fun B => .alone (lllSivp B))
        fun B : RatMatrix (n i) (n i) => HasIndependentColumns B ∧ bitSize B ≤ b i) ⟨0, 0, 0, []⟩) W := by
  refine exists_built_of_known (hn.mk hb) ?_
  intro _ known
  refine exists_built_text (A := fun i => SIVP (n i) (2 ^ ((n i + 1) / 2))) (r := fun _ => lllSivp) known.snd ?_
    fun _ _ hB => (sure_lllText hB.posDef).bind fun _ e =>
      e ▸ .step_bind (.pure ⟨_, rfl, lllOf_sol_SIVP hB (lll_factor_le _)⟩)
  have hn : PolyU (.of Γ.ι) n := known.fst
  refine .bind (brisk_lllText .var (·.2.2)) (.bind (.step _ ?_) (.pure (.some .var)))
  have rows := PolyEnum.fin hn
  poly

/-- «In ranks below a constant, SIVP and SVP can be solved exactly in polynomial time.» -/
theorem built_exact_sivp {n₁ : ℕ} (small : ∀ i, n i ≤ n₁) :
    ∃ W, Built Γ (fun i (V : QuantumCircuit G) => Implements V (SIVP (n i) 1) (b i) 1) W := by
  refine exists_built_of_known (hn.mk hb) ?_
  intro _ known
  have hn : PolyU (.of Γ.ι) n := known.fst
  exact exists_built (f := fun _ => Mic08.exactSIVP) known.snd
    (Mic08.poly_exactSMP hn.weaken hn.weaken (pbd_two_pow n₁ fun _ => small _) .var fun z => z.2.2)
    fun _ _ => Mic08.exactSIVP_sol

variable [Circuits] [TurnsIn G]

/-- Proposition 20.4; the bound for the instances of the solver does not depend on `b`. -/
theorem lin_move {κ : ℕ} (hκ : 2 ≤ κ) (hN : PolyU Γ N) (hf : PolyU Γ f) (two : ∀ i, 2 ≤ n i)
    (H : ∀ i, MoveRange κ (N i) (n i) (f i) (n i) (f i)) :
    ∃ U, Lin Γ (fun i (V : QuantumCircuit G) => ImplementsSolver V (SIVP (N i) (2 ^ f i)) (N i ^ cMove κ))
      (fun i V => Implements V (SIVP (n i) (2 ^ ((1 + 1 / κ) * (n i / N i) * f i : ℝ))) (b i) (3 / 4) ∧
        V.inputQubits = b i) U ∧ ∀ i V, ImplementsSolver V (SIVP (N i) (2 ^ f i)) (N i ^ cMove κ) → (U i V).Made
        ((moveText (setup κ 0) cB κ (1 / κ) (N i) (n i) (f i) (n i)).box (b i))
        (shorten (f i) (N i ^ cMove κ) V) := by
  refine exists_lin_of_known (hn.mk (hb.mk (hN.mk hf))) ?_
  intro _ known
  have hn : PolyU (.of Γ.ι) n := known.fst
  have hN : PolyU (.of Γ.ι) N := known.snd.snd.fst
  have hf : PolyU (.of Γ.ι) f := known.snd.snd.snd
  obtain ⟨_, _, _, worded⟩ := TurnsIn.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have built := Circuits.built_over worded TurnsIn.gates
  have tests : Fact HMode.allow := ⟨trivial⟩
  have move := sivpBy_move hκ 0 hN hn hf.toPoly hn known.snd.fst H
  obtain ⟨_, _, units⟩ := move.box
  have narrow : Narrow (.of Γ.ι) (fun i => SIVP (N i) (2 ^ (f i : ℝ))) (fun i => N i ^ cMove κ) _ :=
    .of_fits (hN.un_pow _) hf fun _ => fits_SIVP (rpow_natCast ..).le
  obtain ⟨U, lin, made⟩ := units.exists_made_solver (G := G) (p := fun _ => 3 / 4)
    (A := fun i => SIVP (n i) (2 ^ ((1 + 1 / κ) * (n i / N i) * f i : ℝ))) rfl
    (fun w _ wins B hB le => (three_quarters_le (two w.1)).trans (wins.2 B hB le)) narrow
  exact ⟨U, lin.mono (fun _ _ h => by simpa using h.2) fun _ _ h => h, fun i V hV => made i V (by simpa using hV.2)⟩

/-- P03 Corollary 18.9, on circuits. -/
theorem yields_sivp (hγ : Poly Γ γ) (one : ∀ i, 1 ≤ γ i) (large : ∀ i, cSivpSvp ≤ n i) :
    Yields G Γ (fun i => SIVP (n i) (cSivpSvp * n i * √(γ i))) b (fun i => SVP (n i + 1) (γ i)) fun i s =>
      SivpMade cSvp (n i) (γ i) s (b i) := by
  refine .of_known (hn.mk (hb.mk hγ)) ?_
  intro _ known
  have hn : PolyU (.of Γ.ι) n := known.fst
  have hγ : Poly (.of Γ.ι) γ := known.snd.snd
  obtain ⟨_, _, _, worded⟩ := TurnsIn.exists_words (G := G)
  let withGates := HMode.all.gates G
  let withoutT := Phase.none
  let among := Among.only (Letters.env G)
  have built := built_of_worded worded
  obtain ⟨e₁, h₁⟩ := exists_svpSizes
  obtain ⟨e₂, h₂⟩ := SvpDom.exists_sizes
  have red := @toAlg_sivpSvp _ _ h₁ h₂ withGates withoutT among _ built
  set e := e₂ * e₁
  replace red := red.comp (φ := fun i : Γ.ι => ⟨(⟨n i⟩, γ i), large i, one i⟩) (hn.mk hγ) (fun _ _ h => h)
    (fun _ _ h => h) (Goal' := fun i => Wins (SIVP (n i) (cSivpSvp * n i * √(γ i))) fun _ => 1 - 2⁻¹ ^ n i)
    (fun _ _ _ h e B hB => e B hB ▸ h B hB) (by poly) fun _ => le_rfl
  have hs : PolyU (.of Γ.ι) fun i => (n i + bitSize (γ i)) ^ e := (hn.un_add hγ.bitsOf.un_length).un_pow e
  have narrow : Narrow (.of Γ.ι) (fun i => SVP (n i + 1) (γ i)) (fun i => (n i + bitSize (γ i)) ^ e) _ :=
    .of_fits hs (polyU_ceilLog hγ) fun _ => fits_SVP ratCast_le_two_pow_ceilLog
  have two_le i : 2 ≤ n i := le_trans (by decide) (large i)
  obtain ⟨U, lin, made⟩ :=
    red.exists_made_solver (G := G) (A := fun i => SIVP (n i) (cSivpSvp * n i * √(γ i))) known.snd.fst
    (fun i _ wins B hB _ => ⟨hB, (three_quarters_le (two_le i)).trans (wins B hB)⟩) rfl trivial narrow
  exact ⟨_, U, hs, lin.mono (fun _ _ h => h.2) fun _ _ h => h.solver, fun i V hV => made i V hV.2⟩

end

/-! ## One solver for all ranks up to `n`, which determines the rank from its input -/

variable {I V : ℕ → Type}

/-- The problems `A r` for `1 ≤ r ≤ n`. -/
@[expose] def upTo (A : ∀ r, Search (I r) fun _ => V r) (n : ℕ) : Search (AnyRank I) fun z => V z.r where
  IsInstance z := (1 ≤ z.r ∧ z.r ≤ n) ∧ (A z.r).IsInstance z.x
  IsSolution z := (A z.r).IsSolution z.x

omit [Enc G] [Gates.Lawful G] [Gates.Kitted G] in
theorem ImplementsSolver.rank [∀ r, Enc (I r)] [∀ r, Enc (V r)] {A : ∀ r, Search (I r) fun _ => V r}
    {n r b : ℕ} {C : QuantumCircuit G} (h : ImplementsSolver C (upTo A n) b) (hr : 1 ≤ r ∧ r ≤ n) :
    ImplementsSolver C (A r) b :=
  ⟨h.1, h.2.1, fun x hx le => h.2.2 ⟨r, x⟩ ⟨hr, hx⟩ le⟩

theorem rank_eq_of_enc {m n : ℕ} {B : RatMatrix m m} {B' : RatMatrix n n} (h : enc B = enc B') : m = n := by
  have rows {n} (B : RatMatrix n n) :
      enc B = enc ((List.finRange n).map fun i => enc (⟨i, B i⟩ : Σ _ : Fin n, Fin n → ℚ)) := by
    rw [enc_eq_list, List.map_map]
    refine (enc_eq_list _).trans ?_
    rw [List.map_map]
    rfl
  rw [rows B, rows B', enc_inj] at h
  simpa using congrArg List.length h

instance : Enc.Injective (AnyRank fun r => RatMatrix r r) := ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => by
  obtain rfl := rank_eq_of_enc h
  exact congrArg _ (Enc.Injective.inj h)⟩

instance : Enc.Injective (AnyRank fun r => RatMatrix r r × ℚ) := ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => by
  obtain rfl := rank_eq_of_enc (BinaryTree.cons.inj h).1
  exact congrArg _ (Enc.Injective.inj h)⟩

theorem poly_anyRank [∀ r, Enc (I r)] : Poly (.of (AnyRank I)) (·.x) := Poly.self.of_enc fun _ => rfl

theorem polyU_rank_basis : PolyU (.of (AnyRank fun r => RatMatrix r r)) (·.r) := poly_anyRank.enum_of_matrix.un

theorem polyU_rank_gap : PolyU (.of (AnyRank fun r => RatMatrix r r × ℚ)) (·.r) := poly_anyRank.fst.enum_of_matrix.un

/-- A rank up to `n` is given. -/
abbrev Ranked (Γ : Ctx) (n : Γ.ι → ℕ) : Ctx := Γ.ext (fun _ => UnaryNumber) fun i r => 1 ≤ r.n ∧ r.n ≤ n i

variable [∀ r, Enc (I r)] [∀ r, Enc (V r)] [∀ r, Enc.Injective (V r)]

/-- Reductions for the ranks up to `n`, as one algorithm. -/
theorem yields_upTo {ι : Type} [Enc ι] {J W : ι → Type} [∀ i, Enc (J i)] [∀ i, Enc (W i)] [Enc.Injective (AnyRank I)]
    [∀ i, Enc.Injective (W i)] [∀ i, Dec (W i)] {A : ι → ∀ r, Search (I r) fun _ => V r}
    {B : ∀ i, Search (J i) fun _ => W i} {g b n : ι → ℕ} {t}
    (h : Rdx (Ranked (.of ι) n) (fun p => A p.1 p.2.1.n) (fun p => B p.1) (fun p => g p.1) t)
    (rank : PolyU (.of (AnyRank I)) (·.r)) (hg : PolyU (.of ι) g) (hd : PolyDec (.of ι) W) (hb : PolyU (.of ι) b)
    (fits : ∀ i, (B i).Fits (solBd (g i))) (total : ∀ i, (B i).Total) :
    Yields G (.of ι) (fun i => upTo (A i) (n i)) b B fun i s C U =>
      MadeOf U C s (g i) (O := fun z => V z.r) (fun z : AnyRank I => .asking
      (I := J i) (O := fun _ => W i) (solBd (g i)) (if e : 1 ≤ z.r ∧ z.r ≤ n i then t ⟨i, ⟨z.r⟩, e⟩ z.x
        else .pure none)) (upTo (A i) (n i)).IsInstance (b i) := by
  let t' i (z : AnyRank I) : Alg (Ask (J i) fun _ => W i) (Option (V z.r)) :=
    if e : 1 ≤ z.r ∧ z.r ≤ n i then t ⟨i, ⟨z.r⟩, e⟩ z.x else .pure none
  have t'_eq i (z : AnyRank I) (hz : (upTo (A i) (n i)).IsInstance z) : t' i z = t ⟨i, ⟨z.r⟩, hz.1⟩ z.x :=
    dite_eq_left hz.1
  let Γ := (Ctx.of ι).ext (fun _ => AnyRank I) fun i x => (upTo (A i) (n i)).IsInstance x ∧ bitSize x ≤ b i
  have inst (z : Γ.ι) : (upTo (A z.1) (n z.1)).IsInstance z.2.1 := z.2.2.1
  have ranked : Γ.Le (Ranked (.of ι) n) fun z => ⟨z.1, ⟨z.2.1.r⟩, (inst z).1⟩ :=
    Ctx.Le.refl.ext.cut (rank.call .var) _
  have brisk : Brisk Γ (fun z => askAns (solBd (g z.1))) fun z => t' z.1 z.2.1 :=
    (h.call ranked (poly_anyRank.call .var) fun z => (inst z).2).congr fun z => (t'_eq _ _ (inst z)).symm
  refine (yields_of_fast (t := t') ⟨brisk, by poly, hd.weaken.weaken⟩ hb hg fits total
    fun i 𝒪 solves x hx => ?_).rel fun _ _ _ _ => And.left
  rw [t'_eq i x hx]
  exact (h.prob ⟨i, ⟨x.r⟩, hx.1⟩ 𝒪 solves x.x hx.2).trans_eq (by norm_num)

/-- The rank that is written before the input is dropped. -/
theorem yields_all {Γ : Ctx} [∀ r, Enc.Injective (I r)] [∀ r, Dec (V r)] {A : Γ.ι → ∀ r, Search (I r) fun _ => V r}
    {R : Γ.ι → ℕ → Prop} {g b n : Γ.ι → ℕ} (hg : PolyU Γ g) (hb : PolyU Γ b)
    (hd : PolyDec (.of (AnyRank I)) fun z => V z.r) (le : ∀ i r, R i r → 1 ≤ r ∧ r ≤ n i)
    (fits : ∀ i r, (A i r).Fits (solBd (g i))) (total : ∀ i r, 1 ≤ r → (A i r).Total) :
    Yields G Γ (fun i => .all (R i) (A i)) b (fun i => upTo (A i) (n i)) fun i s W U =>
      (∀ z : Σ r, I r, R i z.1 ∧ (A i z.1).IsInstance z.2 → bitSize z ≤ b i → bitSize (AnyRank.mk z.1 z.2) ≤ s) ∧
      MadeOf U W s (g i)
        (fun z : Σ r, I r => .asking (solBd (g i)) (query (O := fun z : AnyRank I => V z.r) ⟨z.1, z.2⟩))
        (fun z => R i z.1 ∧ (A i z.1).IsInstance z.2) (b i) := by
  refine .of_known (hg.mk hb) ?_
  intro _ known
  have hg : PolyU (.of Γ.ι) g := known.fst
  let Δ := (Ctx.of Γ.ι).ext (fun _ => Σ r, I r) fun i x => (Search.all (R i) (A i)).IsInstance x ∧ bitSize x ≤ b i
  have hx : Poly Δ fun z => AnyRank.mk z.2.1.1 z.2.1.2 := PolyT.tl Poly.var
  have read : Readable Δ (fun _ (z : AnyRank I) => V z.r) (fun z => solBd (g z.1)) ⊤ :=
    ⟨by poly,
      hd.feed (Δ := Ctx.ext (Δ.ext (fun _ => AnyRank I) ⊤) _ _) (φ := fun p => p.1.2.1) (.call Poly.var.weaken) .var⟩
  have fits i : (upTo (A i) (n i)).Fits (solBd (g i)) := fun x y hx => fits i x.r x.x y hx.2
  refine (yields_of_fast (A := fun i => .all (R i) (A i))
    (t := fun _ z => query (O := fun z : AnyRank I => V z.r) ⟨z.1, z.2⟩)
    (.of_brisk (by poly) read) known.snd hg fits
    (fun i x hx => total i _ hx.1.1 _ hx.2) fun i 𝒪 solves x hx => ?_).rel
    fun _ _ _ _ h => ⟨fun z hz le => h.2 z _ hz le rfl, h.1⟩
  have inst : (upTo (A i) (n i)).IsInstance ⟨x.1, x.2⟩ := ⟨le _ _ hx.1, hx.2⟩
  refine (wp_mono_laws (askLaws_mono solves.spec_subset) le_rfl le_rfl).trans ?_
  exact (prob_query_le inst fun y => fits i _ y inst).trans_eq (by norm_num)

/-! ## `GapSVP` from `SIVP` on the dual lattice -/

theorem sub_GapSVPAll {n : ℕ} {γ γ' : ℝ} (le : γ ≤ γ') : (GapSVPAll n γ').Sub (GapSVPAll n γ) := by
  refine fun x hx => ⟨hx, fun _ h => ⟨h.1, fun ⟨basis, pos, far⟩ => h.2 ⟨basis, pos, ?_⟩⟩⟩
  exact (mul_le_mul_of_nonneg_right le (mod_cast pos.le)).trans_lt far

/-- Every instance has a solution, so that there are solvers (`exists_solvesUpTo`). -/
theorem total_GapSVPAll {n : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) : (GapSVPAll n γ).Total := by
  refine fun x hx => ⟨decide (successiveMinimum (latticeOf x.1) 1 ≤ x.2), ?_, ?_⟩
  · rintro ⟨-, -, near⟩
    exact decide_eq_true near
  · rintro ⟨-, -, far⟩
    exact decide_eq_false ((le_mul_of_one_le_left (mod_cast hx.2.le) hγ).trans_lt far).not_ge

theorem exists_maxSq {r : ℕ} (hr : 1 ≤ r) (w : Family r) :
    ∃ i, (maxSq w : ℝ) = ‖toSpace (w i)‖ ^ 2 ∧ ∀ j, ‖toSpace (w j)‖ ≤ ‖toSpace (w i)‖ := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun j => ‖toSpace (w j)‖
  refine ⟨i, ?_, hi⟩
  rw [norm_pt_two_sq, Rat.cast_inj]
  refine le_antisymm ((Finset.fold_max_le _).2 ⟨?_, fun j _ => norm_pt_le_iff_dot.1 (hi j)⟩) ?_
  · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  · exact (Finset.le_fold_max _).2 (.inr ⟨i, Finset.mem_univ _, le_rfl⟩)

/-- Proof of P03 Corollary 21.3, item (a): `1/b ≤ λ₁(Λ) ≤ r γ/b`. -/
theorem lam_one_mem {r : ℕ} {γ b : ℝ} (hr : 1 ≤ r) (hγ : 0 ≤ γ) {B : RatMatrix r r} (hB : HasIndependentColumns B) {w}
    (hw : (SIVP r γ).IsSolution (dualOf B) w) {i} (hb : b = ‖toSpace (w i)‖)
    (longest : ∀ j, ‖toSpace (w j)‖ ≤ b) :
    0 < b ∧ successiveMinimum (latticeOf B) 1 ∈ Set.Icc (1 / b) (r * γ / b) := by
  have lattice := isLat_latP B
  have rank := hB.rk_latP
  have up := Euclid.transference lattice (hB.latP_ne_bot hr)
  have low := one_le_lam_mul_lam_dual lattice (i := 1) (j := r) (by omega) rank.ge (by omega)
  have b_le : b ≤ γ * successiveMinimum (latticeOf (dualOf B)) r := hb ▸ hw.2 i
  have le_b : successiveMinimum (latticeOf (dualOf B)) r ≤ b :=
    lam_le_of_linearIndependent hr (Fintype.card_fin r).ge hw.1.1 (linearIndependent_pt.2 hw.1.2) longest
  rw [rank] at up
  rw [hB.lat_dualOf] at b_le le_b
  have b_pos : 0 < b := hb ▸ norm_pos_iff.2 ((linearIndependent_pt.2 hw.1.2).ne_zero i)
  refine ⟨b_pos, (div_le_iff₀ b_pos).2 (low.trans (by gcongr)), (le_div_iff₀ b_pos).2 ?_⟩
  calc successiveMinimum (latticeOf B) 1 * b ≤
    successiveMinimum (latticeOf B) 1 * (γ * successiveMinimum (Euclid.dual (latticeOf B)) r) := by gcongr
    _ = successiveMinimum (latticeOf B) 1 * successiveMinimum (Euclid.dual (latticeOf B)) r * γ := by ring
    _ ≤ r * γ := by gcongr

/-- «so the solver also yields one for `GapSVP_(r γ)`» -/
theorem gapAnswer_sol {r : ℕ} {γ : ℝ} (hr : 1 ≤ r) (hγ : 0 < γ) {x : RatMatrix r r × ℚ}
    (hx : (GapSVPAll r (r * γ)).IsInstance x) {w} (hw : (SIVP r γ).IsSolution (dualOf x.1) w) :
    (GapSVPAll r (r * γ)).IsSolution x (gapAnswer x.2 w) := by
  obtain ⟨hB, hd⟩ := hx
  obtain ⟨i, maxSq_eq, longest⟩ := exists_maxSq hr w
  obtain ⟨b_pos, low, up⟩ := lam_one_mem hr hγ.le hB hw rfl longest
  set b := ‖toSpace (w i)‖
  have answer : gapAnswer x.2 w = true ↔ 1 / b ≤ x.2 := by
    rw [div_le_iff₀ b_pos, gapAnswer, decide_eq_true_iff, ← Rat.cast_le (K := ℝ)]
    push_cast
    rw [maxSq_eq, ← mul_pow, one_le_sq_iff₀ (by positivity)]
  constructor
  · rintro ⟨-, -, near⟩
    exact answer.2 (low.trans near)
  · rintro ⟨-, -, far⟩
    refine Bool.eq_false_iff.2 fun yes => far.not_ge ?_
    calc successiveMinimum (latticeOf x.1) 1 ≤ r * γ * (1 / b) := up.trans_eq (div_eq_mul_one_div ..)
      _ ≤ r * γ * x.2 := by grw [answer.1 yes]

/-! ## The three solvers -/

section
variable {Γ : Ctx} {n r f : Γ.ι → ℕ} (hn : PolyU Γ n) (hr : PolyU Γ r) (hf : PolyU Γ f) (mem : ∀ i, 1 ≤ r i ∧ r i ≤ n i)
/-- No call is made. -/
private theorem rdx_alone {A : ∀ i, Search (RatMatrix (r i) (r i)) fun _ => RatVector (r i)}
    {t : ∀ i, RatMatrix (r i) (r i) → Alg (SivpAsk (n i)) (Option (RatVector (r i)))}
    (brisk : Brisk (Γ.ext _ fun i => (A i).IsInstance) (fun p => askAns (solBd (f p.1))) fun p => t p.1 p.2.1)
    (asks : ∀ i x ans, (t i x).Asks ans (Sum.elim ⊤ HasIndependentColumns))
    (sure : ∀ i x, (A i).IsInstance x → (t i x).Sure ⊤ fun o => ∃ y ∈ o, (A i).IsSolution x y) :
    Rdx Γ A (fun i => SIVP (n i) (2 ^ f i)) f t := by
  refine ⟨brisk, fun i x _ => asks i x, fun i x hx _ _ step _ m => ?_, fun _ _ => id⟩
  obtain ⟨_, -, law⟩ := exists_weights_kernel _ (t i x) m
  exact (wp_mono_apply (g := 0) good_kernel (fun o out _ => (ite_eq_right (not_not.2 (sure i x hx o out))).le)
    m).trans ((law _).trans_le (by simp))

include hn hr hf mem

omit hr in
/-- Lemma 19.2 (b). -/
theorem rdx_lower : Rdx Γ (fun i => SIVP (r i) (2 ^ f i)) (fun i => SIVP (n i) (2 ^ f i)) f fun _ => lower query :=
  (lower_spec hn hf mem fun _ => le_rfl).1

/-- Lemma 19.2 (b) on the dual lattice, and `r 2^f' ≤ 2^(f' + ⌈lg n'⌉)`. -/
theorem rdx_gap : Rdx Γ (fun i => GapSVPAll (r i) (2 ^ (f i + Nat.clog 2 (n i)))) (fun i => SIVP (n i) (2 ^ f i)) f
    fun i => gapBelow (n i) := by
  have factor_le i : (r i * 2 ^ f i : ℝ) ≤ 2 ^ (f i + Nat.clog 2 (n i)) := by logs [(mem i).2]
  have dual := (rdx_lower hn hf mem).post (A' := fun i => GapSVPAll (r i) (r i * 2 ^ f i))
    (f := fun _ x => dualOf x.1) (h := fun _ x w => some (gapAnswer x.2 w)) (by poly)
    (by poly [gapAnswer]) (fun _ _ hx => hx.1.isBasis_dualOf)
    fun i _ _ hx sol => ⟨_, rfl, gapAnswer_sol (mem i).1 (by positivity) hx sol⟩
  have whole := dual.mono (fun i => sub_GapSVPAll (factor_le i)) fun _ => .refl _
  refine ⟨(Feas.step _ (by poly)).bind (((rdx_lower hn hf mem).call
    Ctx.Le.refl.ext.ext .var fun p => out_step.1 p.2.2 ▸ p.1.2.2.1.isBasis_dualOf).bind (.step _ ?_)),
    fun i x hx ans => .step_bind (((rdx_lower hn hf mem).asks i _ hx.1.isBasis_dualOf ans).bind fun _ _ => .step),
    fun i x hx ω hω step h m => (le_of_eq ?_).trans (whole.wins i x hx ω hω step h m), whole.valid⟩
  swap
  · simp only [gapBelow, Option.map_eq_bind]
    rfl
  poly [gapAnswer]

/-- Theorem 4.7 in the rank `r`. -/
private theorem rdx_svp_large (large : ∀ i, 1000 ≤ r i) :
    Rdx Γ (fun i => SVP (r i) (2 ^ (2 * f i + 30 * Nat.clog 2 (n i)))) (fun i => SIVP (n i) (2 ^ f i)) f
      fun i B => (svpSivp (2 ^ f i) B).via (solBd (ceilLog (2 ^ f i : ℚ))) (lower query) := by
  have hγ : Poly Γ fun i => (2 ^ f i : ℚ) := by poly
  have same_rank := (rdx_svpSivp hr hγ (fun _ => one_le_pow₀ one_le_two) large).mono
    (fun i => sub_SVP (hatG_two_pow_le (large i) (mem i).2)) (B' := fun i => SIVP (r i) (2 ^ f i))
    fun _ => sub_SIVP (by simp)
  exact same_rank.comp (rdx_lower hn hf mem) (polyU_solBd (polyU_ceilLog hγ).weaken .var)

/-- «The solver yields an algorithm for SVP within `2^(2 f' + O(lg n'))` in the ranks up to `n'`, by Theorem 4.7 and
because SVP can be solved exactly in polynomial time in ranks below a constant; and the LLL algorithm solves SVP within
`2^(n'/2)`.» -/
theorem rdx_svp : Rdx Γ (fun i => SVP (r i) (2 ^ svpExp (n i) (f i))) (fun i => SIVP (n i) (2 ^ f i)) f
    fun i => svpBelow (n i) (f i) (mem i).1 := by
  refine .ite (by poly) (rdx_alone ?lll (fun _ _ _ => .bind .none fun _ _ => .step_bind .pure) fun p B hB =>
      (sure_lllText hB.posDef).bind fun _ e => e ▸ .step_bind (.pure ⟨_, rfl, ?lll_sol⟩))
    (.ite (by poly) (rdx_alone ((Feas.step _ ?exact).bind (.pure (.some .var))) (fun _ _ _ => .step_bind .pure)
      fun p B hB => .step_bind (.pure ⟨_, rfl, ?exact_sol⟩)) ?large)
  case lll =>
    refine .bind (brisk_lllText .var (·.2.2)) (.bind (.step _ ?_) (.pure (.some .var)))
    exact Poly.matrix_app (Poly.transpose_sq (by poly)) ((Poly.const (0 : ℕ)).of_enc fun _ => rfl)
  case lll_sol =>
    have exp_le : (r p.1 + 1) / 2 ≤ svpExp (n p.1) (f p.1) := by
      have := (mem p.1).2
      rw [svpExp, min_eq_right p.2]
      omega
    exact (sub_SVP (pow_le_pow_right₀ one_le_two exp_le) B hB).2 _ (lllOf_sol_SVP hB _)
  case exact =>
    exact Mic08.poly_exactSVP hr.weakenSub.weakenSub.weaken hr.weakenSub.weakenSub.weaken
      (pbd_two_pow 1000 fun z => z.1.2.le) .var fun z => z.2.2
  case exact_sol => exact (sub_SVP (one_le_pow₀ one_le_two) B hB).2 _ (Mic08.exactSVP_sol hB (mem _).1)
  case large =>
    refine (rdx_svp_large hn.weakenSub.weakenSub hr.weakenSub.weakenSub hf.weakenSub.weakenSub (fun _ => mem _)
      fun p => not_lt.1 p.2).mono (fun p => sub_SVP ?_) fun _ => .refl _
    rw [svpExp, min_eq_left (not_le.1 p.1.2).le]

end

variable (G) in
/-- The three solvers for all ranks up to `n`, from a solver for `SIVP` within `2^f` in rank `n`. -/
structure YieldsRanks (Γ : Ctx) (n f b : Γ.ι → ℕ) : Prop where
  sivp : Yields G Γ (fun i => upTo (SIVP · (2 ^ f i)) (n i)) b (fun i => SIVP (n i) (2 ^ f i))
    fun i _ => sivpRanks G (n i, f i) (b i)
  gap : Yields G Γ (fun i => upTo (GapSVPAll · (2 ^ (f i + Nat.clog 2 (n i)))) (n i)) b (fun i => SIVP (n i) (2 ^ f i))
    fun i _ => gapRanks G (n i, f i) (b i)
  svp : Yields G Γ (fun i => upTo (SVP · (2 ^ svpExp (n i) (f i))) (n i)) b (fun i => SIVP (n i) (2 ^ f i))
    fun i _ => svpRanks G (n i, f i) (b i)

private theorem yields_ranks_of {ι : Type} [Enc ι] {n f b : ι → ℕ} (hn : PolyU (.of ι) n)
    (hf : PolyU (.of ι) f) (hb : PolyU (.of ι) b) : YieldsRanks G (.of ι) n f b := by
  have fits i : (SIVP (n i) (2 ^ f i)).Fits (solBd (f i)) := fits_SIVP le_rfl
  have total i : (SIVP (n i) (2 ^ f i)).Total := total_SIVP (one_le_pow₀ one_le_two)
  have dec : PolyDec (.of ι) fun i => Family (n i) := polyDec_vecs (.fin hn) (.fin hn)
  have sivp := yields_upTo (G := G) (A := fun i r => SIVP r (2 ^ f i))
    (rdx_lower (Γ := Ranked (.of ι) n) hn.weaken hf.weaken fun p => p.2.2) polyU_rank_basis hf dec hb fits total
  have gap := yields_upTo (G := G) (A := fun i r => GapSVPAll r (2 ^ (f i + Nat.clog 2 (n i))))
    (rdx_gap (Γ := Ranked (.of ι) n) hn.weaken .var hf.weaken fun p => p.2.2) polyU_rank_gap hf dec hb fits total
  have svp := yields_upTo (G := G) (A := fun i r => SVP r (2 ^ svpExp (n i) (f i)))
    (rdx_svp (Γ := Ranked (.of ι) n) hn.weaken .var hf.weaken fun p => p.2.2) polyU_rank_basis hf dec hb fits total
  exact ⟨sivp.rel fun _ s _ _ h => ⟨s, h⟩, gap.rel fun _ s _ _ h => ⟨s, h⟩, svp.rel fun _ s _ _ h => ⟨s, h⟩⟩

theorem yields_ranks {Γ : Ctx} {n f b : Γ.ι → ℕ} (hn : PolyU Γ n) (hf : PolyU Γ f) (hb : PolyU Γ b) :
    YieldsRanks G Γ n f b where
  sivp := .of_known (hn.mk (hf.mk hb)) fun known => (yields_ranks_of known.fst known.snd.fst known.snd.snd).sivp
  gap := .of_known (hn.mk (hf.mk hb)) fun known => (yields_ranks_of known.fst known.snd.fst known.snd.snd).gap
  svp := .of_known (hn.mk (hf.mk hb)) fun known => (yields_ranks_of known.fst known.snd.fst known.snd.snd).svp

end QL.P03
