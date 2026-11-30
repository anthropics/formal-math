/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Words.Untold
public import QL.P03.Invert.ThreeRuns
import QL.Run.Texts.Compose
import QL.Num.Logs.Basic
import QL.Data.Read.Spells

/-! # Paper 3, Theorem C and Section 19: the programs of the trusted machine -/

public section

open scoped ENNReal

namespace QL.P03

open QL.Common Matrix Alg Real

section
variable {N k q p : ℕ} {α γ ε : ℝ} (H : InvertRange (2 ^ 8) N k q p α γ ε)
include H

theorem InvertRange.pos : 0 < N ∧ 0 < k := ⟨mod_cast (by linarith [H.le_rank] : (0 : ℝ) < N), H.dim.1⟩

/-- The number of digits bounds the size of solutions. -/
theorem InvertRange.le_two_pow : γ ≤ 2 ^ p := by
  have one_le_log : 1 ≤ log (N / ε) := by logs [H.le_rank, H.error_mem]
  logs [H.noise, H.two_pow_le, H.le_rank, H.modulus.1]

end

/-! ## Theorem C, Lemma 19.3 and Corollary 19.4 -/

section
variable {Γ : Ctx} {N k d q p : Γ.ι → ℕ} {x : ∀ i, Samples (ZMod (q i)) (ZMod (2 ^ p i)) (N i) (k i)}

variable (Γ N k q p) in
/-- The parameters of the samples are known. -/
private structure Known : Prop where
  rank : PolyU Γ N
  dim : PolyEnum Γ fun i => Fin (k i)
  modulus : Poly Γ q
  scale : Poly Γ fun i => 2 ^ p i
  digits : PolyU Γ p

variable (hx : Poly Γ x) (hN : ∀ i, 0 < N i) (hk : ∀ i, 0 < k i)
include hx hN hk

/-- A nonempty family of samples shows its parameters. -/
private theorem known_of_samples : Known Γ N k q p := by
  have first_row : Poly Γ fun i => (⟨0, hN i⟩ : Fin (N i)) := by poly
  have first_col : Poly Γ fun i => (⟨0, hk i⟩ : Fin (k i)) := by poly
  have row : Poly Γ fun i => (x i).1 ⟨0, hN i⟩ := hx.fst.matrix_app first_row
  have scale : Poly Γ fun i => 2 ^ p i := (hx.snd.app first_row).zmod_modulus
  have digits : PolyU Γ p :=
    ((Poly.const 2).un_log scale).congr fun _ => congrArg UnaryNumber.mk (Nat.log_pow one_lt_two _)
  exact ⟨hx.snd.enum_of_fun.un, row.enum_of_fun, (row.app first_col).zmod_modulus, scale, digits⟩

private theorem readable_solutions :
    Readable Γ (fun i (_ : RatMatrix (N i) (N i)) => Family (N i)) (fun i => solBd (p i)) ⊤ :=
  have known := known_of_samples hx hN hk
  ⟨polyU_solBd known.digits.weaken .var, polyDec_vecs (.fin known.rank.weaken) (.fin known.rank.weaken)⟩

/-- The secrets are vectors modulo `q`. -/
theorem small_secret [∀ i, NeZero (q i)] : Small Γ (fun i => Fin (k i) → ZMod (q i)) fun _ _ => True :=
  have known := known_of_samples hx hN hk
  (Small.pi known.dim (.zmod known.modulus)).mono fun _ _ _ _ => trivial

theorem fast_solvePadded (hd : PolyU Γ d) : Fast Γ (fun i => solBd (p i)) fun i => solvePadded (d i) query (x i) :=
  have known := known_of_samples hx hN hk
  .of_brisk (brisk_solvePadded known.dim hd known.modulus known.digits hx) (readable_solutions hx hN hk)

end

/-- What Lemma 19.3 says of the text `solve`, for the constant `C` of Theorem C, with room for the errors of gates. -/
structure ThreeRunsBy (C : ℝ) : Prop where
  time {Γ : Ctx} {N k q p : Γ.ι → ℕ} {x : ∀ i, Samples (ZMod (q i)) (ZMod (2 ^ p i)) (N i) (k i)} :
    Poly Γ x → (∀ i, 0 < N i) → (∀ i, 0 < k i) → Fast Γ (fun i => solBd (p i)) fun i => solve query (x i)
  asks {N k q p : ℕ} [NeZero q] (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) (ans) :
    (solve query x).Asks ans (Sum.elim ⊤ (IsPerpBasis x.1ᵀ))
  calls {N k q p : ℕ} (x : Samples (ZMod q) (ZMod (2 ^ p)) N k) (ans) :
    (solve query x).wp ((Laws.on ans).fn queryPrice) 0 0 ≤ 3
  finds {N k q p : ℕ} [NeZero q] {α γ : ℝ} {𝒪 : RandomFunction (RatMatrix N N) fun _ => Family N}
    {L : Laws (SivpAsk N)} :
    InvertRange C N k q p α γ (1 / 4) → 𝒪.Solves (SIVP N γ) (2 / 3) → (∀ B, IsQary q B → (query B).Dist L (𝒪 B)) →
      ∃ W : RandomFunction (Samples (ZMod q) (ZMod (2 ^ p)) N k) fun _ => Fin k → ZMod q,
        (∀ x, (solve query x).Dist L (W x)) ∧ 0.51 ≤ W.finds (uniformLaw _) (lweTorusAt N q p α)

/-- P03 Lemma 19.3. -/
theorem threeRunsBy : ThreeRunsBy (2 ^ 8) where
  time hx hN hk :=
    have known := known_of_samples hx hN hk
    .of_brisk (brisk_solver known.dim known.modulus known.digits hx.fst (poly_fracVec hx.snd))
      (readable_solutions hx hN hk)
  asks x _ := asks_solver (.ask (isPerpBasis x.1ᵀ))
  calls _ _ := (wp_solver count_query).trans_eq (by simp)
  finds H solves law := ⟨solveLaw _, fun _ => dist_solver (law _ (isQary _)), H.finds_solve solves⟩

/-- The parameters `N`, `k`, `q`, `p`. -/
private structure Shape : Type where
  (N k q p : ℕ)
  rank_pos : 0 < N
  dim_pos : 0 < k

/-- The instances for given parameters. -/
private abbrev Shape.Inst (n : Shape) : Type := Samples (ZMod n.q) (ZMod (2 ^ n.p)) n.N n.k

/-- The program of Theorem C. -/
theorem exists_inverts : ∃ᵈ s : Made, Inverts (2 ^ 8) s.oalg := by
  let Γ := told (ι := Σ n : Shape, n.Inst × Family n.N) (fun _ => 0) fun i => i.2
  have given : Poly Γ fun i => (UnaryNumber.mk 0, i.2) := Poly.given
  have input : Poly Γ fun i => i.2 := given.snd
  obtain ⟨-, dim, modulus, scale, -⟩ := known_of_samples input.fst (·.1.rank_pos) (·.1.dim_pos)
  have time := inversion.time (ans := fun _ => askAns (I := Empty) (O := fun _ => Unit) fun _ => 0) dim modulus
    input.fst.fst (poly_fracVec input.fst.snd) input.snd
  have fast : Fast Γ (fun _ _ => 0) fun i => some <$> invert i.2.1.1 (fracVec i.2.1.2) i.2.2 :=
    ⟨time.bind (.pure (.some .var)), .const _, .unit⟩
  obtain ⟨s, carries⟩ := fast.exists_oalg
  refine ⟨s, fun x => inverted x.1.1 (fracVec x.1.2) x.2, fun N k q p _ =>
    ⟨fun hN hk x => ?_, fun _ _ _ => inversion.finds⟩⟩
  have run := carries ⟨⟨N, k, q, p, hN, hk⟩, x⟩
  exact ⟨⟨run.noCoin (.bind asks_invert fun _ _ => .pure), run.returns (L := nofun) fun _ hμ =>
    (hμ.eq_of_dist (dist_invert.map some)).trans (PMF.pure_map ..)⟩, run.executes⟩

/-- The program of Lemma 19.3. -/
theorem exists_threeRuns : ∃ᵈ s : Made, ThreeRuns (2 ^ 8) s.oalg := by
  let Γ := told (ι := Σ n : Shape, n.Inst) (fun _ => 0) fun i => i.2
  have given : Poly Γ fun i => (UnaryNumber.mk 0, i.2) := Poly.given
  obtain ⟨s, carries⟩ := (threeRunsBy.time given.snd (·.1.rank_pos) (·.1.dim_pos)).exists_oalg
  refine ⟨s, fun N k q p _ _ H _ => ⟨(total_SIVP H.one_le_factor).exists_orc, fun 𝒪 solves => ?_⟩⟩
  obtain ⟨W, law, finds⟩ := threeRunsBy.finds H ((fits_SIVP H.le_two_pow).solves_clip.2 solves) fun B _ => dist_query B
  have run x := carries ⟨⟨N, k, q, p, H.pos.1, H.pos.2⟩, x⟩
  exact ⟨W, fun x => ⟨(run x).runs _ _ _ _ (threeRunsBy.asks x _) ((threeRunsBy.calls x _).trans_eq (by simp))
    fun _ hμ => hμ.eq_of_dist (law x), (run x).executes⟩, le_trans (by norm_num) finds⟩

/-- The law of the output and the queries of this program, for every oracle; long answers are not read. -/
theorem exists_threeRuns_law : ∃ P : PolyOracleProgram, ∀ N k q p : ℕ, 0 < N → 0 < k →
    ∀ (𝒪 : RandomFunction (RatMatrix N N) fun _ => Family N) (x : Samples (ZMod q) (ZMod (2 ^ p)) N k),
      P.Runs 0 x 𝒪.spec (· = (perpTask k N q).run x.1ᵀ) 3 (· = usedAlgebra.threeRuns (𝒪.clip (solBd p)) x) := by
  let Γ := told (ι := Σ n : Shape, n.Inst) (fun _ => 0) fun i => i.2
  have given : Poly Γ fun i => (UnaryNumber.mk 0, i.2) := Poly.given
  obtain ⟨s, carries⟩ := (threeRunsBy.time given.snd (·.1.rank_pos) (·.1.dim_pos)).exists_oalg
  exact ⟨s.oalg, fun N k q p hN hk 𝒪 x => (carries ⟨⟨N, k, q, p, hN, hk⟩, x⟩).runs _ _ _ _ (asks_solver (.ask rfl))
    ((threeRunsBy.calls x _).trans_eq (by simp))
    fun _ hμ => (hμ.eq_of_dist (dist_solver (dist_query _))).trans threeRuns_used.symm⟩

/-! ## Smaller ranks -/

/-- The rank `n` of the solver, its factor `γ ≤ 2^g`, and a basis of rank `r`. -/
private structure Lowered : Type where
  (n g r : ℕ)
  γ : ℝ
  B : RatMatrix r r
  mem : 1 ≤ r ∧ r ≤ n
  le : γ ≤ 2 ^ g
  basis : HasIndependentColumns B

/-- The number `n + g` is known in unary; given are `n`, `g` and a basis. -/
private abbrev lowered : Ctx := told (ι := Lowered) (fun i => i.n + i.g) fun i => (i.n, i.g, i.B)

private theorem input : Poly lowered fun i => (UnaryNumber.mk (i.n + i.g), i.n, i.g, i.B) := Poly.given

private theorem polyU_rank : PolyU lowered (·.n) :=
  .of_bd input.snd.fst (input.fst.un_n.bd.of_le fun _ => Nat.le_add_right ..)

private theorem polyU_bound : PolyU lowered (·.g) :=
  .of_bd input.snd.snd.fst (input.fst.un_n.bd.of_le fun _ => Nat.le_add_left ..)

private theorem readable_lowered :
    Readable lowered (fun i (_ : RatMatrix i.n i.n) => Family i.n) (fun i => solBd i.g) ⊤ :=
  ⟨polyU_solBd polyU_bound.weaken .var, polyDec_vecs (.fin polyU_rank.weaken) (.fin polyU_rank.weaken)⟩

/-- The program of Lemma 19.2 (b). -/
theorem exists_smallerRank : ∃ᵈ s : MadeAfter, SmallerRank s.oalg := by
  obtain ⟨lowers, once⟩ := lower_spec polyU_rank polyU_bound (·.mem) (·.le)
  obtain ⟨s, carries⟩ := (Fast.of_brisk (lowers.call .refl input.snd.snd.snd (·.basis))
    readable_lowered).exists_untold (of_input fun h => h.fst.nat_add h.snd.fst)
  refine ⟨s, rfl, fun n r g γ r_pos le one_le hγ => ⟨(total_SIVP one_le).exists_orc, fun 𝒪 solves B hB => ?_⟩⟩
  let i : Lowered := ⟨n, g, r, γ, B, ⟨r_pos, le⟩, hγ, hB⟩
  exact ⟨(carries i).runs_of_rarely (by norm_num) (lowers.wins i B hB) solves (lowers.asks i B hB)
    fun ans => (once i B ans).trans_eq (by simp), (carries i).executes⟩

/-- The program of the remark after Definition 20.2. -/
theorem exists_allRanks : ∃ᵈ s : MadeAfter, AllRanks s.oalg := by
  have time := brisk_allRanks polyU_rank polyU_bound input.snd.snd.snd (·.basis)
  obtain ⟨s, carries⟩ :=
    (Fast.of_brisk time readable_lowered).exists_untold (of_input fun h => h.fst.nat_add h.snd.fst)
  refine ⟨s, rfl, fun n r g γ r_pos le one_le hγ => ⟨(total_SIVP one_le).exists_orc, fun 𝒪 solves B hB => ?_⟩⟩
  let i : Lowered := ⟨n, g, r, γ, B, ⟨r_pos, le⟩, hγ, hB⟩
  obtain ⟨μ, law, wins⟩ := le_wins_allRanks polyU_rank polyU_bound (·.mem) (·.le) i one_le solves hB
  exact ⟨(carries i).runs _ _ _ _ (asks_allRanks le hB _) ((count_allRanks B _).trans_eq (by simp [i]))
    fun _ hμ => hμ.eq_of_dist law ▸ wins, (carries i).executes⟩

end QL.P03
