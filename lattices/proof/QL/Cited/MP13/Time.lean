/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MP13.Feas
public import QL.Cited.GPV08.SampleD
import QL.Run.Texts.Compose
import QL.Close.Words.Shapes
import QL.Poly.Tactic.Reuse.Keep
import QL.Algo.Draw.Klein.Rules
import QL.Text.Alg.Law.Logged

/-! # [MP13] Theorem 3.8, the algorithm with random bits and its running time -/

public section

namespace QL.MP13

open P02 Alg Draw Common

variable {P : Par} {B : QMat P.n}

theorem Par.leafCount_le {z} (hz : z ∈ P.S P.m) : leafCount z ≤ P.bd :=
  leafCount_ints_le fun j => (hz.2 j).trans (mod_cast (Nat.lt_size_self _).le)

/-! ## The draws -/

section
variable {n p : ℕ}

/-- The laws of the draws with random bits. -/
@[expose] noncomputable def drawLaw (p : ℕ) : ∀ x : (drawSig n).Query, PMF ((drawSig n).Answer x)
  | .inl a => unifApx a p
  | .inr x =>
    let k := x.1.length
    Cryptography.GPV08.sampleD (integerLaw · · (hOf k p) (repsOf k p) (placesOf k p)) x.1 x.2.1 x.2.2

private theorem dist_draw : ∀ x : (drawSig n).Query, (draw p x).Dist .fair (drawLaw p x)
  | .inl a => dist_unif a p
  | .inr _ => .step_bind (.step_bind (.step_bind ((Klein.dist_pass (D := Klein.drawAt _ (Klein.ortho _ _) _)
      fun _ _ => by exact dist_integer _ _ _ _ _).map_step _)))

private theorem sure_draw {ans} : ∀ x : (drawSig n).Query, (draw p x).Sure ans (drawAns x)
  | .inl _ => fun x o h => sure_unif h x o
  | .inr (S, _, c) => by
    rintro _ ⟨_, -, _, -, _, -, z, -, _, -, rfl⟩ -
    exact add_sub_cancel_left c _ ▸ vecMul_mem_spanZ S z

private theorem event_draw (x : (drawSig n).Query) : (draw p x).Event := by
  cases x <;> trivial

/-- The error of a draw: the bits, and the smoothing error of [GPV08, Theorem 4.1] for `ω_n = √n / 2`. -/
@[expose] noncomputable def drawError (n p : ℕ) : ℝ := 2⁻¹ ^ p + n * (4.02 * Real.exp (-Real.pi * (n / 4)))

private theorem tv_sampleD {S : List (QVec n)} {s : ℚ} {c : QVec n} (large : 4 ≤ n) (hp : n + 8 ≤ p)
    (ok : KleinOk S s c) (wide : gsMaxSq S * omegaSq n ≤ s) :
    (drawLaw p (.inr (S, s, c))).totalVariation (exact S √s c) ≤ drawError n p := by
  have quarter : (1 : ℝ) ≤ n / 4 := by rw [le_div_iff₀ four_pos, one_mul]; exact_mod_cast large
  have width : maxGramSchmidtNorm (fam S) * √(n / 4) ≤ √s := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, Real.sq_sqrt (by linarith), ← ok.indep.gsMaxSq_eq]
    simpa [omegaSq] using Rat.cast_le (K := ℝ).2 wide
  have sampleZ (i c') : (integerLaw (Klein.sqAt (gramL S) s i) c' (hOf S.length p) (repsOf S.length p)
      (placesOf S.length p)).totalVariation (integerGaussianAt √(Klein.sqAt (gramL S) s i : ℚ) c') ≤
        10 * 2⁻¹ ^ (3 * p) := by
    refine (tv_integerLaw i.pos (ok.le_sqAt i) (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have gpv := Cryptography.GPV08.theorem_4_1
    (D := (integerLaw · · (hOf S.length p) (repsOf S.length p) (placesOf S.length p)))
    ok.indep ok.mem ok.pos (Real.one_le_sqrt.2 quarter) width sampleZ
  have bits : n * (10 * (2⁻¹ : ℝ) ^ (3 * p)) ≤ 2⁻¹ ^ p := by
    have count : 10 * n ≤ 2 ^ (2 * p) := le_trans (by omega) (sixteen_mul_le (L := 2 * p) (by omega))
    calc _ = (10 * n : ℕ) * (2⁻¹ : ℝ) ^ (2 * p) * 2⁻¹ ^ p := by push_cast; ring
      _ ≤ (2 ^ (2 * p) : ℕ) * (2⁻¹ : ℝ) ^ (2 * p) * 2⁻¹ ^ p := by gcongr
      _ = _ := by simp
  rw [Real.sq_sqrt (by linarith)] at gpv
  refine gpv.trans ?_
  grw [ok.indep.length_le, mul_add, bits, drawError]

private theorem tv_drawLaw (large : 4 ≤ n) (hp : n + 8 ≤ p) :
    ∀ x : (drawSig n).Query, Accurate x → (drawLaw p x).totalVariation (exactLaw x) ≤ drawError n p
  | .inl _, h => (tv_unifApx h p).trans (le_add_of_nonneg_right (by positivity))
  | .inr _, h => tv_sampleD large hp h.1 h.2

end

variable (𝒪 : RandomFunction (P.Mat P.m) fun _ => Fin P.m → ℤ)

/-- The draws with random bits, and the oracle `𝒪`. -/
private noncomputable def coined : ∀ x, PMF (P.Sg.Answer x)
  | .inl x => drawLaw P.prec x
  | .inr A => 𝒪 A

open Classical in
/-- Exact draws where the samplers are accurate, and the oracle `𝒪`. -/
@[expose] noncomputable def ideal : ∀ x, PMF (P.Sg.Answer x)
  | .inl x => if Accurate x then exactLaw x else drawLaw P.prec x
  | .inr A => 𝒪 A

private theorem sound_coined : Sound (Laws.one (coined 𝒪)).ans := by
  rintro x a ⟨_, rfl, ha⟩
  exact sure_draw x a ((dist_draw x).out ha)

theorem ideal_of_accurate {x} (h : Accurate x) : ideal 𝒪 (.inl x) = exactLaw x := ite_eq_left h

private theorem ideal_of_not_accurate {x} (h : ¬Accurate x) : ideal 𝒪 (.inl x) = coined 𝒪 (.inl x) := ite_eq_right h

theorem sound_ideal : Sound (Laws.one (ideal 𝒪)).ans := by
  rintro x y ⟨_, rfl, hy⟩
  by_cases ok : Accurate x
  · rw [ideal_of_accurate 𝒪 ok] at hy
    rcases x with a | x
    · intro (ha : 1 ≤ a)
      by_contra lt
      exact hy (((ENNReal.toReal_eq_zero_iff _).1 ((real_uniformBelow ha y).trans (ite_eq_right lt))).resolve_right
        (PMF.apply_ne_top _ _))
    · exact fun indep => (mem_support_exact indep (Real.sqrt_pos.2 (mod_cast ok.1.pos))).1 hy
  · exact sound_coined 𝒪 x y ⟨_, rfl, ideal_of_not_accurate 𝒪 ok ▸ hy⟩

/-- The law of the output differs from that with exact draws by at most `drawError` for each draw. -/
private theorem exists_dist_withBits {α : Type} [Inhabited α] {t : Alg P.Sg α} {e R}
    (meets : ∀ {ans}, Sound ans → Meets ans (Sum.elim Drawable ⊤) t (P.u ^ 57) e R) :
    ∃ μ, (t.subst (withBits P)).Dist (Laws.fair.add (.one (S := askSig _ _) 𝒪)) μ ∧
      (4 ≤ P.n → μ.totalVariation (t.law (.one (ideal 𝒪))) ≤ P.draws * drawError P.n P.prec) := by
  have fine := meets (sound_coined 𝒪)
  have halts := fine.halts (O := coined 𝒪)
  have error_nonneg : 0 ≤ drawError P.n P.prec := by unfold drawError; positivity
  refine ⟨_, halts.subst fun | .inl x, _ => (dist_draw x).inl | .inr _, _ => .ask rfl, fun large =>
    Law.tv_le_of_coupling halts (meets (sound_ideal 𝒪)).halts (by positivity) ?_⟩
  refine (fine.wp_le (x := .ofReal (drawError P.n P.prec)) ?_ 0).trans_eq ?_
  · rintro (x | A) - <;> refine ENNReal.ofReal_le_ofReal ?_
    · by_cases ok : Accurate x
      · exact ideal_of_accurate 𝒪 ok ▸ tv_drawLaw large (by unfold Par.prec; omega) x ok
      · exact ideal_of_not_accurate 𝒪 ok ▸ (PMF.tv_self _).trans_le error_nonneg
    · exact (PMF.tv_self _).trans_le error_nonneg
  · rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_zero, add_zero, Par.draws]

theorem exists_dist_guesses (h : P.Valid) (hB : Indep (cols B)) :
    ∃ μ, ((guesses P (reduced B)).subst (withBits P)).Dist (Laws.fair.add (.one (S := askSig _ _) 𝒪)) μ ∧
      (4 ≤ P.n → μ.totalVariation ((guesses P (reduced B)).law (.one (ideal 𝒪))) ≤ P.draws * drawError P.n P.prec) :=
  exists_dist_withBits 𝒪 (fine_reduced h hB)

theorem exists_dist_divisors [NeZero P.q] :
    ∃ μ, ((divisors P).subst (withBits P)).Dist (Laws.fair.add (.one (S := askSig _ _) 𝒪)) μ ∧
      (4 ≤ P.n → μ.totalVariation ((divisors P).law (.one (ideal 𝒪))) ≤ P.draws * drawError P.n P.prec) :=
  exists_dist_withBits 𝒪 fun _ => fine_divisors.le_exp (b := 57)

/-! ## The running time -/

/-- The sampler runs in polynomial time also on a basis that is too long for the parameter. -/
private theorem swift_gauss {Γ : Ctx} {n p : Γ.ι → ℕ} {S : ∀ i, List (QVec (n i))} {s : Γ.ι → ℚ} {c : ∀ i, QVec (n i)}
    (hn : PolyU Γ n) (hS : Poly Γ S) (hs : Poly Γ s) (hc : Poly Γ c) (hp : PolyU Γ p)
    (h : ∀ i, Indep (S i)) : Brisk Γ (fun _ => ⊤) fun i => sampleD (S i) (s i) (c i) (p i) := by
  have rank : PolyU Γ fun i => (S i).length := .of_le hS.list_length hn fun i => (h i).length_le
  exact .step_share (poly_gramL hS) fun gram =>
    .step_share (poly_coords hS.weaken hc.weaken) fun center =>
      .step_share (Klein.poly_ortho gram.weaken (fun _ => gsSq_ne_zero (h _).posDef) hs.weaken⁺) fun numbers =>
        (swift_pass rank.weaken⁺ gram.weaken⁺ center.weaken (fun _ => (h _).posDef) hp.weaken⁺ numbers).bind
          (.step _ (by poly))

private theorem swift_draw {Γ : Ctx} {n p : Γ.ι → ℕ} (hn : PolyU Γ n) (hp : PolyU Γ p)
    {ok : ∀ i, (drawSig (n i)).Query → Prop} (h : ∀ i x, ok i x → Drawable x) :
    Brisk (Γ.query (fun i => drawSig (n i)) ok) (fun _ => ⊤) fun x => draw (p x.1) x.2.1 :=
  @Feas.query_add Γ (fun _ => ⟨ℕ, fun _ => ℕ⟩) (fun i => ⟨List (QVec (n i)) × ℚ × QVec (n i), fun _ => QVec (n i)⟩)
    (fun _ => coinSig) (fun _ => ⟨enc, fun _ => inferInstanceAs (Enc ℕ)⟩)
    (fun i => ⟨enc, fun _ => inferInstanceAs (Enc (QVec (n i)))⟩) _ (fun _ => ⊤) _ _ ok (fun i x => draw (p i) x)
    (swift_unif .var hp.weaken)
    (swift_gauss hn.weaken Poly.var.fst Poly.var.snd.fst Poly.var.snd.snd hp.weaken fun x =>
      (h _ (.inr x.2.1) x.2.2).1)

/-- The answers of the calls when the draws use random bits. -/
private abbrev bitAns (P : Par) : AllowedAnswers P.Sg := fun x => (withBits P x).Out (askAns fun _ => P.bd)

private theorem sound_bitAns : Sound (bitAns P) := fun x a o => sure_draw x a (out_inl.1 o)

theorem sure_guesses (h : P.Valid) (hB : Indep (cols B)) (ans) :
    ((guesses P (reduced B)).subst (withBits P)).Sure ans fun o => ∀ v ∈ o, ∃ U, Full B U ∧ v = toFn U :=
  .subst (ans := fun x => (withBits P x).Out ans) (fun _ _ => id)
    (fine_reduced h hB fun x a o => sure_draw x a (out_inl.1 o)).sure

theorem sure_divisors_withBits (ans) : ((divisors P).subst (withBits P)).Sure ans fun D => ∀ d ∈ D, d ∣ P.q :=
  .subst (ans := fun x => (withBits P x).Out ans) (fun _ _ => id) sure_divisors

variable {Γ : Ctx} {P : Γ.ι → Par} {B : ∀ i, QMat (P i).n}

private theorem feas_uniform {a : Γ.ι → ℕ} (ha : Poly Γ a) (p : PolyU Γ fun i => (P i).prec) :
    Feas Γ (fun i => bitAns (P i)) fun i => uniform (P i) (a i) :=
  .ask (by poly) ((swift_unif ha p).feas.small.mono fun _ _ o => (out_inl.1 o).mono fun _ _ _ => trivial)

private theorem brisk_served {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg (P i).Sg (α i)}
    (n : PolyU Γ fun i => (P i).n) (p : PolyU Γ fun i => (P i).prec) (bd : PolyU Γ fun i => (P i).bd)
    (ht : Brisk Γ (fun i => bitAns (P i)) t) (asks : ∀ i, (t i).Asks (bitAns (P i)) (Sum.elim Drawable ⊤)) :
    Brisk Γ (fun i => askAns fun _ => (P i).bd) fun i => (t i).subst (withBits (P i)) := by
  have draws := swift_draw n p (ok := fun i x => (t i).Asked (bitAns (P i)) (.inl x)) fun i x o => asks i _ o
  refine .subst ht (.query_add (h := fun i => withBits (P i)) (ans := fun i => askAns fun _ => (P i).bd)
    (brisk_coined_ask draws) (feas_query .var bd.bd.weaken)) (fun _ _ _ _ => id) fun i => ?_
  rintro (x | x)
  exacts [(event_draw x).inl, trivial]

/-- A text keeps its pace when its draws are made with random bits; the precision and the bound for the answers are
computed once. -/
private theorem brisk_withBits {α : Γ.ι → Type} [∀ i, Enc (α i)] {t : ∀ i, Alg (P i).Sg (α i)}
    (n : PolyU Γ fun i => (P i).n) (p : PolyU Γ fun i => (P i).prec) (bd : PolyU Γ fun i => (P i).bd)
    (ht : Brisk Γ (fun i => bitAns (P i)) t) (asks : ∀ i, (t i).Asks (bitAns (P i)) (Sum.elim Drawable ⊤)) :
    Brisk Γ (fun i => askAns fun _ => (P i).bd) fun i => (t i).subst (withBits (P i)) :=
  .share (p.mk bd) fun kept => brisk_served n.weaken kept.fst kept.snd ht.weaken fun q => asks q.1

variable (h : ∀ i, (P i).Valid) (hB : ∀ i, Indep (cols (B i))) (n : PolyU Γ fun i => (P i).n)
  (m : PolyU Γ fun i => (P i).m) (q : Poly Γ fun i => (P i).q) (b2 : Poly Γ fun i => (P i).b2)
  (bi : Poly Γ fun i => (P i).bi) (d : Poly Γ fun i => (P i).d) (c : PolyU Γ fun i => (P i).c)
  (T : PolyU Γ fun i => (P i).T) (u : PBd Γ fun i => (P i).u) (pB : Poly Γ B)

include n in
private theorem poly_best {r : ∀ i, List (Option (Fin (P i).n → QVec (P i).n))} (hr : Poly Γ r) :
    Poly Γ fun i => ((r i).filterMap id).argmin longest := by poly [longest]

include m bi in
private theorem polyU_bd : PolyU Γ fun i => (P i).bd := by unfold Par.bd; poly

include n m c T u in
private theorem polyU_prec : PolyU Γ fun i => (P i).prec := by
  have digits : PolyU Γ fun i => (P i).draws.size := .of_bd (by poly [Par.draws, Par.u]) (u.pow 57).lg
  unfold Par.prec
  poly

include h n m q b2 bi d c T u in
private theorem ctl_bitAns : Ctl Γ P fun i => bitAns (P i) := by
  have p := polyU_prec n m c T u
  have hq : Feas (Γ.ext (fun i => (P i).Mat (P i).m) fun _ _ => True) (fun p => askAns fun _ => (P p.1).bd)
      fun p => query (O := fun _ => Fin (P p.1).m → ℤ) p.2.1 := feas_query .var (polyU_bd m bi).bd.weaken
  exact ⟨h, fun _ => sound_bitAns, n, m, q, b2, bi, d, c, T,
    .of_bd (by poly) ((u.pow 2).of_le fun i => (P i).start_le_sq), feas_uniform d p,
    .ask (by poly)
      ((swift_gauss (Γ := Γ.ext (fun i => List (QVec (P i).n) × ℚ) fun _ x => Indep x.1 ∧ 0 < x.2) (c := fun _ => 0)
        n.weaken (Poly.fst .var) (Poly.snd .var) (poly_zero n.weaken) p.weaken fun p => p.2.2.1).feas.small.mono
          fun _ _ o => (out_inl.1 o).mono fun _ _ _ => trivial),
    .ask ((PolyT.const _).cons Poly.var) hq.small⟩

include h hB n m q b2 bi d c T u pB

private theorem brisk_guesses : Brisk Γ (fun i => askAns fun _ => (P i).bd) fun i =>
    (guesses (P i) (B i)).subst (withBits (P i)) :=
  have fine i := fine_guesses (h i) (hB i) sound_bitAns
  brisk_withBits n (polyU_prec n m c T u) (polyU_bd m bi) ((feas_guesses (ctl_bitAns h n m q b2 bi d c T u) pB hB).brisk
    ⟨_, (u.pow 57).add (u.pow 57), fun i => (fine i).events⟩) fun i => (fine i).asks

theorem fast_everyDivisor : Fast Γ (fun i _ => (P i).bd) fun i => everyDivisor (P i) (B i) := by
  have reduces : Brisk Γ (fun i => askAns (O := fun _ : (P i).Mat (P i).m => Fin (P i).m → ℤ) fun _ => (P i).bd)
      fun i => reduce (B i) := (feas_reduce n pB hB).brisk ⟨_, lllRounds.bd (poly_gramL (poly_cols_sq pB)),
    fun i => by simpa using (meets_reduce (ok := ⊤) (hB i)).events⟩
  have : ∀ i, NeZero (P i).q := fun i => ⟨(h i).q_ne⟩
  have p := polyU_prec n m c T u
  have fine i : Fin' (bitAns (P i)) (divisors (P i)) 8 ⊤ := fine_divisors
  have lists : Brisk Γ (fun i => bitAns (P i)) fun i => divisors (P i) :=
    (feas_divisors (ctl_bitAns h n m q b2 bi d c T u) (feas_uniform q p)).brisk
      ⟨_, (u.pow 8).add (u.pow 8), fun i => (fine i).events⟩
  have candidates := brisk_withBits n p (polyU_bd m bi) lists fun i => (fine i).asks
  let Δ := (((Γ.ext _ fun i => (reduce (B i)).Out
    (askAns (O := fun _ : (P i).Mat (P i).m => Fin (P i).m → ℤ) fun _ => (P i).bd)).ext _ fun x =>
      ((divisors (P x.1)).subst (withBits (P x.1))).Out (askAns fun _ => (P x.1).bd))).ext
      (fun _ => ℕ) fun x d => d ∈ x.2.1
  have each := brisk_guesses (Γ := Δ) (P := fun x => { P x.1.1.1 with d := x.2.1 }) (B := fun x => x.1.1.2.1)
    (fun x => { h x.1.1.1 with dvd := sure_divisors_withBits _ _ x.1.2.2 _ x.2.2 })
    (fun x => (meets_reduce (ok := ⊤) (hB _)).sure _ x.1.1.2.2 ▸ (basis_reduced (hB _)).indep) n.weaken⁺ m.weaken⁺
    q.weaken⁺ b2.weaken⁺ bi.weaken⁺ .var c.weaken⁺ T.weaken⁺ u.weaken⁺ Poly.var.weaken.weaken
  exact ⟨.bind reduces (.bind candidates.weaken (.bind (.mapA .var (by exact each))
    (.step _ (poly_best n.weaken⁺ .var)))), (polyU_bd m bi).weaken, PolyDec.pi (PolyEnum.fin m.weaken) .int⟩

end QL.MP13
