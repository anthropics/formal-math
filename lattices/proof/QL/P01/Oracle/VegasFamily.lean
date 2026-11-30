/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Vegas.Solves
public import QL.P01.Oracle.Coins
import QL.Close.Vegas.Exists
import QL.Run.Texts.Records
public import QL.Text.Alg.Course.Plain
public import QL.Data.Index.Choices
public import QL.Text.Alg.Compare.Loops
public import QL.Text.Alg.Loops.Counter

/-! # One program for a family of Las Vegas algorithms

`Vegas Γ 𝒪 u P t`: one program carries out the algorithms `u i`, which solve `P i` in an expected number of steps that
is `t i` times a polynomial, in polynomial space; outputs and queries have polynomial size. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg

section
variable {S : Interface} [InterfaceCode S] {α : Type} [Enc α]

/-- The program `R` carries out `u` on `x` and solves `P` in an expected number of at most `t Y` steps; the queries have
at most `Q` bits, the output has at most `O` bits, and the space is at most `Z`. -/
structure RunsIn (𝒪 : Oracles S) (R x : BinaryTree) (u : Alg S α) (P : α → Prop) (t : ℝ≥0∞) (Y Q O Z : ℕ) : Prop where
  solves : Solves 𝒪 R x u P (t * Y)
  asks : u.Asks 𝒪.ans fun q => (InterfaceCode.q q).size ≤ Q
  out : u.Sure 𝒪.ans (leafCount · ≤ O)
  space : Thrifty 𝒪.ans R x u Z

variable {𝒪 : Oracles S} {R x : BinaryTree} {u : Alg S α} {P : α → Prop} {t t' : ℝ≥0∞} {Y Y' Q Q' O O' Z Z' s : ℕ}

theorem RunsIn.mono (h : RunsIn 𝒪 R x u P t Y Q O Z) (steps : t * Y ≤ t' * Y') (asks : Q ≤ Q') (out : O ≤ O')
    (space : Z ≤ Z') : RunsIn 𝒪 R x u P t' Y' Q' O' Z' :=
  ⟨h.solves.mono steps, h.asks.mono fun _ a => a.trans asks, h.out.mono fun _ a => a.trans out, h.space.mono space⟩

theorem RunsIn.anti {𝒪' : Oracles S} (h : RunsIn 𝒪 R x u P t Y Q O Z) (ans : ∀ q a, 𝒪'.ans q a → 𝒪.ans q a)
    (laws : 𝒪'.laws = 𝒪.laws) (price : 𝒪'.price = 𝒪.price) : RunsIn 𝒪' R x u P t Y Q O Z := by
  refine ⟨⟨fun a o => h.solves.sure a (o.mono ans), ?_, fun ε hε => ?_⟩, fun q o => h.asks q (o.mono ans),
    fun a o => h.out a (o.mono ans), h.space.anti ans⟩
  · simpa only [Oracles.cost, laws, price] using h.solves.cost
  · obtain ⟨v, delays, counts, rounds⟩ := h.solves.takes ε hε
    exact ⟨v, delays, fun W κ E good => counts W κ E (good.mono ans), laws ▸ rounds⟩

private theorem add_mul_le (ht : 1 ≤ t) : s + t * Y ≤ t * (s + Y : ℕ) := by
  rw [Nat.cast_add, mul_add]
  exact add_le_add_left (le_mul_of_one_le_left' ht) _

end

variable {Γ Δ : Ctx} {S S' : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] [∀ i, InterfaceCode (S' i)] {α β : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- One program carries out `u i` for all `i`, in an expected number of steps that is `t i` times a polynomial, and in
polynomial space. -/
structure Vegas (Γ : Ctx) {S : Γ.ι → Interface} [∀ i, InterfaceCode (S i)] {α : Γ.ι → Type} [∀ i, Enc (α i)]
    (𝒪 : ∀ i, Oracles (S i))
    (u : ∀ i, Alg (S i) (α i)) (P : ∀ i, α i → Prop) (t : Γ.ι → ℝ≥0∞) : Prop where
  one_le : ∀ i, 1 ≤ t i
  runs : ∃ᵈ R, ∃ Y Q O Z, PBd Γ Y ∧ PBd Γ Q ∧ PBd Γ O ∧ PBd Γ Z ∧
    ∀ i, RunsIn (𝒪 i) R (Γ.inp i) (u i) (P i) (t i) (Y i) (Q i) (O i) (Z i)

variable {𝒪 : ∀ i, Oracles (S i)} {u : ∀ i, Alg (S i) (α i)} {P : ∀ i, α i → Prop} {t : Γ.ι → ℝ≥0∞}

/-- Polynomially many events, with polynomially many steps for each. -/
theorem Feas.vegas (h : Feas Γ (fun i => (𝒪 i).ans) u) (sure : ∀ i, (u i).Sure (𝒪 i).ans (P i))
    (events : ∃ E, PBd Γ E ∧ ∀ i, (u i).events (𝒪 i).laws ≤ E i) : Vegas Γ 𝒪 u P 1 := by
  obtain ⟨c, K, Z, hK, hZ, sim⟩ := h.simZ
  obtain ⟨Q, hQ, asks⟩ := h.asks
  obtain ⟨O, hO, out⟩ := h.small
  obtain ⟨E, hE, events⟩ := events
  refine ⟨fun _ => le_rfl, c, _, Q, O, _,
    (((hK.add ((PBd.const 16).mul hZ)).max hQ).add (.const 1)).mul ((PBd.const 1).add hE), hQ, hO, hK.max hZ,
    fun i => ⟨?_, asks i, out i, (sim i).mono (le_max_left ..) (le_max_right ..)⟩⟩
  exact (((sim i).sim.mono (le_max_left ..)).solves (sure i)
    ((asks i).mono fun q e => ((𝒪 i).price_le q).trans (le_max_of_le_right e)) (events i)).mono (by simp)

namespace Vegas

/-- The polynomials are powers of the size. -/
theorem exists_pow (h : Vegas Γ 𝒪 u P t) {s : ℕ} (hs : 0 < s) (large : ∀ i, 2 ^ s ≤ Γ.sz i) :
    ∃ᵈ (R : BinaryTree) (e : Expo ℕ), ∀ i n, Γ.sz i ≤ n →
      RunsIn (𝒪 i) R (Γ.inp i) (u i) (P i) (t i) (n ^ e.steps) (n ^ e.calls) (n ^ e.out) (n ^ e.space) := by
  obtain ⟨R, Y, Q, O, Z, hY, hQ, hO, hZ, run⟩ := h.runs
  obtain ⟨C, steps⟩ := hY.exists_le_pow_of_large hs large
  obtain ⟨b, asks⟩ := hQ.exists_le_pow_of_large hs large
  obtain ⟨o, out⟩ := hO.exists_le_pow_of_large hs large
  obtain ⟨z, space⟩ := hZ.exists_le_pow_of_large hs large
  exact ⟨R, ⟨C, b, o, z, b⟩, fun i _ e => (run i).mono
    (mul_le_mul_right (Nat.cast_le.2 ((steps i).trans (Nat.pow_le_pow_left e C))) _)
    ((asks i).trans (Nat.pow_le_pow_left e b)) ((out i).trans (Nat.pow_le_pow_left e o))
    ((space i).trans (Nat.pow_le_pow_left e z))⟩

/-- The bound for the space bounds the number of steps between two events, and the records. -/
theorem feas (h : Vegas Γ 𝒪 u P t) {R : Γ.ι → ℕ} (spaced : ∀ i, Spaced (𝒪 i).ans ⊤ (R i) (u i)) :
    Feas Γ (fun i => (𝒪 i).ans) u :=
  have ⟨_, _, _, O, _, _, hQ, hO, hZ, run⟩ := h.runs
  .of_spaced hZ hZ hZ (fun i => (run i).space) ⟨O, hO, fun i => (run i).out⟩ hQ
    (fun i => (run i).asks) spaced

theorem congr {u' : ∀ i, Alg (S i) (α i)} (h : Vegas Γ 𝒪 u P t) (e : ∀ i, u i = u' i) : Vegas Γ 𝒪 u' P t :=
  funext e ▸ h

/-- The input of the program `R` is computed first. -/
theorem of_program {R : BinaryTree} {x : Γ.ι → BinaryTree} {Y Q O Z : Γ.ι → ℕ} (hx : Computes Γ x) (hY : PBd Γ Y)
    (hQ : PBd Γ Q) (hO : PBd Γ O) (hZ : PBd Γ Z) (ht : ∀ i, 1 ≤ t i)
    (run : ∀ i, RunsIn (𝒪 i) R (x i) (u i) (P i) (t i) (Y i) (Q i) (O i) (Z i)) : Vegas Γ 𝒪 u P t :=
  have ⟨z, _, hs, ev⟩ := hx
  ⟨ht, z.before R, _, Q, O, _, (hs.add (.const 8)).add hY, hQ, hO, (hs.add (.const 8)).add hZ, fun i =>
    { run i with
      solves := ((run i).solves.via (ev i)).mono (add_mul_le (ht i))
      space := (run i).space.via (ev i) }⟩

theorem le (h : Vegas Γ 𝒪 u P t) {φ : Δ.ι → Γ.ι} (hφ : Δ.Le Γ φ) :
    Vegas Δ (fun j => 𝒪 (φ j)) (fun j => u (φ j)) (fun j => P (φ j)) (fun j => t (φ j)) :=
  have ⟨_, _, _, _, _, hY, hQ, hO, hZ, run⟩ := h.runs
  of_program hφ.inp (hY.le hφ) (hQ.le hφ) (hO.le hφ) (hZ.le hφ) (fun _ => h.one_le _) fun _ => run _

/-- An object that is used several times is computed once. -/
theorem share {b : ∀ i, β i} (hb : Poly Γ b) (h : Poly (Γ.ext β fun i x => x = b i) (fun p => b p.1) →
    Vegas (Γ.ext β fun i x => x = b i) (fun p => 𝒪 p.1) (fun p => u p.1) (fun p => P p.1) (fun p => t p.1)) :
    Vegas Γ 𝒪 u P t :=
  ((h (Poly.var.congr fun p => p.2.2)).le (Ctx.Le.refl.cut (P := fun i x => x = b i) hb fun _ => rfl) :)

theorem imp {Q : ∀ i, α i → Prop} (h : Vegas Γ 𝒪 u P t) (e : ∀ i, (u i).Sure (𝒪 i).ans (Q i)) :
    Vegas Γ 𝒪 u Q t :=
  have ⟨R, _, _, _, _, hY, hQ, hO, hZ, run⟩ := h.runs
  ⟨h.one_le, R, _, _, _, _, hY, hQ, hO, hZ, fun i => { run i with solves := { (run i).solves with sure := e i } }⟩

/-- Fewer answers are admitted. -/
theorem anti {𝒪' : ∀ i, Oracles (S i)} (h : Vegas Γ 𝒪 u P t) (ans : ∀ i q a, (𝒪' i).ans q a → (𝒪 i).ans q a)
    (laws : ∀ i, (𝒪' i).laws = (𝒪 i).laws) (price : ∀ i, (𝒪' i).price = (𝒪 i).price) : Vegas Γ 𝒪' u P t :=
  have ⟨R, _, _, _, _, hY, hQ, hO, hZ, run⟩ := h.runs
  ⟨h.one_le, R, _, _, _, _, hY, hQ, hO, hZ, fun i => (run i).anti (ans i) (laws i) (price i)⟩

/-- A polynomial-time computation on the output follows. -/
theorem map {f : ∀ i, α i → β i} {Q : ∀ i, β i → Prop} (h : Vegas Γ 𝒪 u P t)
    (hf : Poly (Γ.all α) fun p => f p.1 p.2.1) (hQ : ∀ i a, (u i).Out (𝒪 i).ans a → Q i (f i a)) :
    Vegas Γ 𝒪 (fun i => (u i).bind fun a => .pure (f i a)) Q t := by
  obtain ⟨R, Y, A, O, Z, hY, hA, hO, hZ, run⟩ := h.runs
  have small : Small Γ α fun i a => leafCount a ≤ O i := .of_le hO fun _ _ => id
  obtain ⟨w, s, hs, ev⟩ := hf.1
  have restrict : (Γ.ext α fun i a => leafCount a ≤ O i).Le (Γ.all α) fun p => ⟨p.1, p.2.1, trivial⟩ := Ctx.Le.refl.all
  obtain ⟨m, hm, time⟩ := (hs.le restrict).of_ext small
  obtain ⟨m', hm', size⟩ := (hf.leafCount.le restrict).of_ext small
  refine ⟨h.one_le, R.andThen w, _, A, m', _, (hm.add (.const 20)).add hY, hA, hm',
    (((PBd.const 2).mul (hm.max hO)).add (.const 20)).add hZ, fun i =>
      ⟨?_, (run i).asks.bind fun _ _ => .pure, (run i).out.bind fun a ha => .pure (size i a ha), ?_⟩⟩
  · exact (((run i).solves.and (run i).out).map (fun a ha => (ev ⟨i, a, trivial⟩).mono (time i a ha.2)) (hQ i)).mono
      (add_mul_le (h.one_le i))
  · exact (run i).space.map fun a o => ⟨(ev ⟨i, a, trivial⟩).mono (le_max_of_le_left (time i a ((run i).out a o))),
      le_max_of_le_right ((run i).out a o)⟩

/-- One algorithm after the other. -/
theorem bind {k : ∀ i, α i → Alg (S i) (β i)} {Q : ∀ i, β i → Prop} (h : Vegas Γ 𝒪 u P t)
    (h' : Vegas (Γ.ext α fun i => (u i).Out (𝒪 i).ans) (fun p => 𝒪 p.1) (fun p => k p.1 p.2.1) (fun p => Q p.1)
      fun p => t p.1) : Vegas Γ 𝒪 (fun i => (u i).bind (k i)) Q t := by
  obtain ⟨R, Y, A, O, Z, hY, hA, hO, hZ, run⟩ := h.runs
  obtain ⟨R', _, _, _, _, hY', hA', hO', hZ', run'⟩ := h'.runs
  have small : Small Γ α fun i => (u i).Out (𝒪 i).ans := .of_le hO fun i => (run i).out
  obtain ⟨Y', hY', steps⟩ := hY'.of_ext small
  obtain ⟨A', hA', asks⟩ := hA'.of_ext small
  obtain ⟨O', hO', out⟩ := hO'.of_ext small
  obtain ⟨Z', hZ', space⟩ := hZ'.of_ext small
  refine ⟨h.one_le, R.seq R', _, _, O', _, ((PBd.const 19).add hY).add hY', hA.max hA', hO',
    (hZ.add hZ').add (hO.add (.const 19)), fun i => ?_⟩
  have next a o := (run' ⟨i, a, o⟩).mono (mul_le_mul_right (Nat.cast_le.2 (steps i a o)) _) (asks i a o) (out i a o)
    (space i a o)
  refine ⟨((run i).solves.bind (T' := t i * Y' i) fun a o => (next a o).solves).mono ?_,
    ((run i).asks.mono fun _ => le_max_of_le_left).bind fun a o => (next a o).asks.mono fun _ => le_max_of_le_right,
    fun b ⟨a, o, o'⟩ => (next a o).out b o',
    (run i).space.bind (run i).out fun a o => (next a o).space⟩
  grw [add_mul_le (h.one_le i)]
  exact le_of_eq (by push_cast; ring)

/-- A text without calls and loops comes first; what follows reads its value. -/
theorem plain_bind {k : ∀ i, α i → Alg (S i) (β i)} {Q : ∀ i, β i → Prop} {a : ∀ i, α i}
    (h : Feas Γ (fun i => (𝒪 i).ans) u) (plain : ∀ i, (u i).Plain (a i)) (ht : ∀ i, 1 ≤ t i)
    (rest : ∀ {P}, Poly (Γ.ext α P) (fun p => a p.1) → Vegas (Γ.ext α P) (fun p => 𝒪 p.1) (fun p => k p.1 (a p.1))
      (fun p => Q p.1) (fun p => t p.1)) : Vegas Γ 𝒪 (fun i => (u i).bind (k i)) Q t := by
  obtain ⟨R, _, _, _, _, hY, hA, hO, hZ, run⟩ :=
    (h.vegas (P := ⊤) (fun _ _ _ => trivial) ⟨_, .const 0, fun i => ((plain i).wp ..).trans_le zero_le⟩).runs
  have first : Vegas Γ 𝒪 u ⊤ t := ⟨ht, R, _, _, _, _, hY, hA, hO, hZ,
    fun i => (run i).mono (mul_le_mul_left (ht i) _) le_rfl le_rfl le_rfl⟩
  have value (p : (Γ.ext α fun i => (u i).Out (𝒪 i).ans).ι) : p.2.1 = a p.1 := ((plain _).out ..).1 p.2.2
  exact first.bind ((rest (Poly.var.congr value)).congr fun p => by rw [value])

end Vegas

/-- `q ↦ d (κ ⫶ q)` -/
@[expose] def BinaryTree.feed (κ d : BinaryTree) : BinaryTree := comp (.pair (quote κ) .id) d

theorem BinaryTree.steps_feed (κ d q k : BinaryTree) : Steps 6 q (feed κ d ⫶ k) (κ ⫶ q) (d ⫶ k) :=
  (Eval.quote.pair .id).andThen d k

/-- Lemma 23.3 for families: the calls to `S'` are answered by a family of Las Vegas algorithms. -/
theorem Vegas.answer {u : ∀ i, Alg (S i ⊞ S' i) (α i)} {h : ∀ i, ∀ q : (S' i).Query, Alg (S i) ((S' i).Answer q)}
    {cor : ∀ i, AllowedAnswers (S' i)} (outer : Vegas Γ (fun i => (𝒪 i).add (cor i)) u P 1)
    (inner : Vegas (Γ.query S' fun i q => (u i).Asked ((𝒪 i).add (cor i)).ans (.inr q)) (fun p => 𝒪 p.1)
      (fun p => h p.1 p.2.1) (fun p => cor p.1 p.2.1) fun p => t p.1) (ht : ∀ i, 1 ≤ t i) :
    Vegas Γ 𝒪 (fun i => (u i).answer (h i)) P t := by
  let _ (i) : Enc (S' i).Query := ⟨InterfaceCode.q⟩
  obtain ⟨c, Y, Q, O, V, hY, hQ, hO, hV, run⟩ := outer.runs
  obtain ⟨d, _, _, _, _, hZ, hA, -, hW, run'⟩ := inner.runs
  have short : Small Γ (fun i => (S' i).Query) fun i q => (u i).Asked ((𝒪 i).add (cor i)).ans (.inr q) :=
    ⟨Q, hQ, fun i q o => (Nat.le_add_left ..).trans ((run i).asks _ o)⟩
  obtain ⟨Z, hZ, steps⟩ := hZ.of_ext short
  obtain ⟨A, hA, asks⟩ := hA.of_ext short
  obtain ⟨W, hW, space⟩ := hW.of_ext short
  obtain ⟨b, s, hs, build⟩ : ConstTime fun v =>
    BinaryTree.cond v.hd (feed v.hd (comp (.pair fst (.pair (quote v.tl) snd)) d)) ⫶ v.tl := by build
  refine ⟨ht, comp b c, fun i => (s + 1 + 8 * Y i) * (1 + (10 + Z i)), _, O, fun i => W i + V i + (2 * s + 25),
    (((hs _).add (.const 1)).add ((PBd.const 8).mul hY)).mul ((PBd.const 1).add ((PBd.const 10).add hZ)), hQ.max hA, hO,
    (hW.add hV).add (((PBd.const 2).mul (hs _)).add (.const 25)), fun i => ?_⟩
  have call q (o : (u i).Asked ((𝒪 i).add (cor i)).ans (.inr q)) :=
    (run' ⟨i, q, o⟩).mono (mul_le_mul_right (Nat.cast_le.2 (steps i q o)) _) (asks i q o) le_rfl (space i q o)
  have sure q o := (call q o).solves.sure
  have enter q κ k : Steps 10 (κ ⫶ InterfaceCode.q q) (comp (.pair fst (.pair (quote (Γ.inp i)) snd)) d ⫶ k)
      (κ ⫶ Γ.inp i ⫶ InterfaceCode.q (S := S' i) q) (d ⫶ k) :=
    ((Eval.fst.pair (Eval.quote.pair .snd)).andThen d k).mono (by omega)
  refine ⟨?_, .answer_asked sure (fun q o => le_max_of_le_left ((Nat.le_add_left ..).trans ((run i).asks _ o)))
    fun q o => (call q o).asks.mono fun _ => le_max_of_le_right, .answer_asked (run i).out sure, ?space⟩
  case space =>
    have outside := (run i).space.outside
      (D := fun κ => feed κ (comp (.pair fst (.pair (quote (Γ.inp i)) snd)) d)) (fun κ => (build (κ ⫶ _)).andThen c)
      fun q κ => steps_feed κ _ q
    exact (outside _ _ fun q o => ⟨sure q o, (call q o).space.pre (enter q)⟩).mono (le_of_eq (by ring))
  have outside := (run i).solves.outside (D := fun κ => feed κ (comp (.pair fst (.pair (quote (Γ.inp i)) snd)) d))
    (fun κ => (build (κ ⫶ _)).andThen c) fun q κ => steps_feed κ _ q
  refine (outside.cut (T := (10 : ℕ) + t i * Z i) (by simp) (by rintro (q | q) o; exacts [trivial, o]) fun q o =>
    (call q o).solves.pre (enter q)).mono ?_
  calc _ = (s + 1 + 8 * Y i : ℕ) * ((1 : ℕ) + ((10 : ℕ) + t i * Z i)) := by simp; norm_num
    _ ≤ (s + 1 + 8 * Y i : ℕ) * (t i * (1 + (10 + Z i) : ℕ)) := by
        gcongr
        exact (add_le_add_right (add_mul_le (ht i)) _).trans (add_mul_le (ht i))
    _ = _ := by rw [mul_left_comm, ← Nat.cast_mul]

/-- One program for all levels of a tower, which executes itself for the calls to the level below. -/
theorem Vegas.exists_self {S : Interface} [InterfaceCode S] {𝒪 : Oracles S} {T : ℕ → Interface}
    [∀ k, InterfaceCode (T k)] {cor : ∀ k, AllowedAnswers (T k)} {m : ∀ k, (T k).Query → ℕ}
    {base : ∀ q : (T 0).Query, Alg S ((T 0).Answer q)}
    {body : ∀ k, ∀ q : (T (k + 1)).Query, Alg (S ⊞ T k) ((T (k + 1)).Answer q)}
    {w : (Σ k, (T (k + 1)).Query) → ℕ}
    (zero : Poly ⟨Σ k, (T k).Query, fun p => InterfaceCode.q p.2, fun p => m p.1 p.2⟩ fun p => p.1 = 0)
    (h₀ : Vegas ⟨(T 0).Query, InterfaceCode.q, m 0⟩ (fun _ => 𝒪) base (cor 0) 1)
    (h₁ : Vegas (.two _ (fun p => InterfaceCode.q p.2) w fun p => m _ p.2) (fun p => 𝒪.add (cor p.1))
      (fun p => body p.1 p.2) (fun p => cor _ p.2) 1) :
    ∃ᵈ R : BinaryTree,
      (∃ Y Z, PBd ⟨(T 0).Query, InterfaceCode.q, m 0⟩ Y ∧ PBd ⟨(T 0).Query, InterfaceCode.q, m 0⟩ Z ∧ ∀ q,
        Solves 𝒪 R (InterfaceCode.q q) (base q) (cor 0 q) (Y q) ∧ Thrifty 𝒪.ans R (InterfaceCode.q q) (base q) (Z q)) ∧
      ∃ Y Z, PBd (.two _ (fun p => InterfaceCode.q p.2) w fun p => m _ p.2) Y ∧
        PBd (.two _ (fun p => InterfaceCode.q p.2) w fun p => m _ p.2) Z ∧
        ∀ k q, SolvesOutside 𝒪 (cor k) R R (InterfaceCode.q q) (body k q) (cor _ q) (Y ⟨k, q⟩) ∧
          ThriftyOutside 𝒪.ans (cor k) R R (InterfaceCode.q q) (body k q) (Z ⟨k, q⟩) := by
  obtain ⟨z, s, hs, level⟩ := zero.1
  obtain ⟨c₀, Y₀, _, _, Z₀, hY₀, -, -, hZ₀, run₀⟩ := h₀.runs
  obtain ⟨c₁, Y₁, _, _, Z₁, hY₁, -, -, hZ₁, run₁⟩ := h₁.runs
  obtain ⟨b, s', hs', build⟩ : ConstTime fun v =>
    BinaryTree.cond v.tl.hd (feed v.tl.hd (feed v.hd v.hd)) ⫶ v.tl.tl := by build
  let C := cond (comp b c₁) (comp snd c₀)
  let G := comp (.pair (comp snd (comp snd z)) .id) C
  have test {j} (q : (T j).Query) κ k : Steps (s ⟨j, q⟩ + 15) (κ ⫶ InterfaceCode.q q) (feed G G ⫶ k)
      (enc (decide (j = 0)) ⫶ G ⫶ κ ⫶ InterfaceCode.q q) (C ⫶ k) :=
    enc_prop (j = 0) ▸ ((steps_feed G G _ k).trans
      (((Eval.snd.comp (Eval.snd.comp (level ⟨j, q⟩))).pair .id).andThen C k)).mono (by omega)
  have low := (hs.via (Γ := ⟨(T 0).Query, InterfaceCode.q, m 0⟩) (fun q => ⟨0, q⟩) .sz).add (.const 20)
  have high := ((hs.via (Γ := .two _ (fun p : Σ k, (T (k + 1)).Query => InterfaceCode.q p.2) w fun p => m _ p.2)
    (fun p => ⟨_, p.2⟩) .two_of_two).add (hs' _)).add (.const 20)
  refine ⟨feed G G, ⟨_, _, low.add hY₀, low.add hZ₀, fun q => ?_⟩, _, _, high.add ((PBd.const 8).mul hY₁),
    hZ₁.add (((PBd.const 2).mul (high.add (.const 6))).add (.const 1)), fun k q => ?_⟩
  · have enter κ k : Steps (s ⟨0, q⟩ + 20) (κ ⫶ InterfaceCode.q q) (feed G G ⫶ k) (κ ⫶ InterfaceCode.q q) (c₀ ⫶ k) :=
      ((test q κ k).trans (.tag (Eval.snd.andThen c₀ k))).mono (by omega)
    exact ⟨((run₀ q).solves.pre enter).mono (by simp), (run₀ q).space.pre enter⟩
  · have enter κ l : Steps (s ⟨_, q⟩ + s' + 20) (κ ⫶ InterfaceCode.q q) (feed G G ⫶ l)
        (cond κ (feed κ (feed G G)) ⫶ InterfaceCode.q q) (c₁ ⫶ l) :=
      ((test q κ l).trans (.tag ((build (G ⫶ κ ⫶ _)).andThen c₁ l))).mono (by omega)
    exact ⟨((run₁ ⟨k, q⟩).solves.outside enter fun q κ => steps_feed κ _ q).mono (le_of_eq (by simp; norm_num)),
      (run₁ ⟨k, q⟩).space.outside enter fun q κ => steps_feed κ _ q⟩

/-! ## The bounds as printed, for algorithms with a sampling oracle -/

section Printed
variable {α : Type} [Enc α] {cs : ℕ} {R x : BinaryTree} {u : Alg SamplingAndCoins α} {P : α → Prop}

/-- `RunsIn` with bounds `m^i β^j`, where `(i, j)` is the pair in `e` for the bound, and with calls on sampling
instances of dimension at most `m`. In the paper `t` is `2^(C log² 2N)` and the exponents are the same constant `C`. On
the machine of the paper the number of steps bounds the length of the output; the tree machine shares subtrees, so that
this is a separate assertion. The space is bounded in every execution, as in Proposition D.4 (a). -/
structure SamplesIn (cs : ℕ) (R x : BinaryTree) (u : Alg SamplingAndCoins α) (P : α → Prop) (t : ℝ≥0∞) (m β : ℕ)
    (e : Expo (ℕ × ℕ)) :
    Prop extends RunsIn (gaussian cs) R x u P t (powers m β e.steps) (powers m β e.calls) (powers m β e.out)
      (powers m β e.space) where
  calls : u.Asks (baseAns cs) (SampleFits m (powers m β e.calls) (powers m β e.bits))

variable {m m' β : ℕ} {e e' : Expo (ℕ × ℕ)} {t t' : ℝ≥0∞}

theorem SamplesIn.mono (h : SamplesIn cs R x u P t m β e) (pos : 0 < m') (hβ : 0 < β) (ht : t ≤ t') (hm : m ≤ m')
    (le : e ≤ e') : SamplesIn cs R x u P t' m' β e' :=
  have up {p p'} := powers_mono (p := p) (p' := p') pos hβ hm le_rfl
  ⟨h.toRunsIn.mono (mul_le_mul' ht (Nat.cast_le.2 (up le.1))) (up le.2.1) (up le.2.2.1) (up le.2.2.2.1),
    h.calls.mono (SampleFits.mono hm (up le.2.1) (up le.2.2.2.2))⟩

theorem SamplesIn.imp {P' : α → Prop} (h : SamplesIn cs R x u P t m β e) (imp : ∀ a, P a → P' a) :
    SamplesIn cs R x u P' t m β e := { h with solves := h.solves.imp imp }

/-- A power of `m` in the factor `t` is counted among the steps. -/
theorem SamplesIn.absorb {j : ℕ} (h : SamplesIn cs R x u P (t * m ^ j) m β e) :
    SamplesIn cs R x u P t m β { e with steps := (j + e.steps.1, e.steps.2) } :=
  ⟨h.toRunsIn.mono (le_of_eq (by push_cast [powers]; ring)) le_rfl le_rfl le_rfl, h.calls⟩

/-- Proof of Corollary 24.8, second paragraph: for `c_s ≥ 4` there is a Gaussian sampling oracle, with which the
algorithm terminates with probability one; hence some execution returns an output. -/
theorem SamplesIn.exists_out {a N : ℕ} (h : SamplesIn cs R x u P (quasiR a N) m β e) (hcs : 4 ≤ cs) : ∃ a, u.Out ⊤ a :=
  (Alg.exists_out (nonempty_gaussBits hcs) (ne_top_of_le_ne_top (by unfold quasiR; finiteness) h.solves.events)).imp
    fun _ o => o.mono fun _ _ _ => trivial

/-- The printed bounds for one program, on inputs that are computed. -/
theorem SamplesIn.vegas {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {x : Γ.ι → BinaryTree} {u : ∀ i, Alg SamplingAndCoins (γ i)}
    {Q : ∀ i, γ i → Prop} {a : ℕ} {N m b : Γ.ι → ℕ} (hx : Computes Γ x) (hm : PBd Γ m) (hb : PBd Γ b)
    (cost : ∀ i, SamplesIn cs R (x i) (u i) (Q i) (quasiR a (N i)) (m i) (b i) e) :
    Vegas Γ (fun _ => gaussian cs) u Q fun i => quasiR a (N i) :=
  .of_program hx (hm.powers hb e.steps) (hm.powers hb e.calls) (hm.powers hb e.out) (hm.powers hb e.space)
    (fun _ => one_le_quasiR) fun i => (cost i).toRunsIn

end Printed

/-- The bounds in terms of `m`, which is at least `2 ^ s` and bounds the dimensions, and of the bit length `β`. -/
theorem Vegas.samples {ι : Type} {inp : ι → BinaryTree} {m b : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {cs s : ℕ}
    {u : ∀ i, Alg SamplingAndCoins (α i)} {P : ∀ i, α i → Prop} {t : ι → ℝ≥0∞}
    (h : Vegas (.two ι inp m b) (fun _ => gaussian cs) u P t) (dim : ∀ i, (u i).Asks (baseAns cs) (OnInstance (m i)))
    (hs : 0 < s) (large : ∀ i, 2 ^ s ≤ m i) (pos : ∀ i, 0 < b i) :
    ∃ᵈ (R : BinaryTree) (e : Expo (ℕ × ℕ)), ∀ i β, b i ≤ β → SamplesIn cs R (inp i) (u i) (P i) (t i) (m i) β e := by
  obtain ⟨R, Y, Q, O, Z, hY, hQ, hO, hZ, run⟩ := h.runs
  obtain ⟨y, y', steps⟩ := hY.exists_pow_mul_pow hs large pos
  obtain ⟨c, c', asks⟩ := hQ.exists_pow_mul_pow hs large pos
  obtain ⟨o, o', out⟩ := hO.exists_pow_mul_pow hs large pos
  obtain ⟨z, z', space⟩ := hZ.exists_pow_mul_pow hs large pos
  obtain ⟨f, fits⟩ := exists_fits
  refine ⟨R, ⟨(y, y'), (c + 1, c'), (o, o'), (z, z'), ((c + 1) * f, c' * f)⟩, fun i β hβ => ?_⟩
  have two : 2 ≤ m i := (Nat.le_self_pow hs.ne' 2).trans (large i)
  have β_pos : 0 < β := (pos i).trans_le hβ
  have up {p p'} (h : p ≤ p') : powers (m i) (b i) p ≤ powers (m i) β p' := powers_mono (by omega) β_pos le_rfl hβ h
  have short : Q i ≤ powers (m i) β (c + 1, c') := (asks i).trans (up (p := (c, c')) ⟨c.le_succ, le_rfl⟩)
  have two' : 2 ≤ powers (m i) β (c + 1, c') :=
    (two.trans (Nat.le_self_pow c.succ_ne_zero _)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos β_pos))
  have bits : powers (m i) β (c + 1, c') ^ f = powers (m i) β ((c + 1) * f, c' * f) := by
    simp only [powers, mul_pow, pow_mul]
  refine ⟨(run i).mono (mul_le_mul_right (Nat.cast_le.2 ((steps i).trans (up (p := (y, y')) le_rfl))) _)
    short ((out i).trans (up (p := (o, o')) le_rfl))
    ((space i).trans (up (p := (z, z')) le_rfl)), ((dim i).and (run i).asks).mono fun q call => ?_⟩
  exact (fits two' q call.1 (call.2.trans short)).mono le_rfl le_rfl bits.le q

end QL
