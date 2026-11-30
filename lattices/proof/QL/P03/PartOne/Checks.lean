/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Crypto.Lwe.Gadget
import QL.Quantum.Built.Party.Around
import QL.P03.Finite.Mean
import QL.P03.Decoding.Reversed
public import QL.P03.PartOne.Fixed
public import QL.P03.PartOne.CvpMath
import QL.P03.PartOne.Bridge
public import QL.Quantum.Texts.Close.Written
import QL.Close.Party.Bridge
import QL.Comb.List.Blocks
import QL.Data.ZModule.Hermite

/-! # Circuits that prepare an input and run a given circuit once (Section 12) -/

public section

namespace QL.P03

open Alg Matrix

private theorem padTo_append {n : ℕ} (x : Fin n → Bool) (l : List Bool) : padTo n (.ofFn x ++ l) = x :=
  funext fun k => by simp [padTo, List.getElem?_append_left]

theorem ofFn_padTo_of_length {n : ℕ} {l : List Bool} (h : l.length = n) : List.ofFn (padTo n l) = l :=
  List.ext_getElem (by simp [h]) fun i _ hi => by simp [padTo, hi]

/-- The law of the first output bit of a run on `l`. -/
@[expose] noncomputable def hbit {a o : ℕ} (β : HBox a o) (l : List Bool) : PMF Bool :=
  (β.law (padTo a l)).map fun y => (List.ofFn y).headD false

theorem hbit_ofFn {a : ℕ} (β : HBox a 1) (x : Fin a → Bool) : hbit β (.ofFn x) = (β.law x).map (· 0) := by
  simp [hbit, padTo_ofFn]

section
variable {G α : Type} [Gates G] [Gates.Matrices G] [Gates.Lawful G] {D : Common.QuantumCircuit G} {a : ℕ}
  {bits : α → List Bool} {acc : α → PMF Bool}

/-- The answer of a test has a law. -/
theorem IsTest.tests (hD : IsTest D a) (bits : α → List Bool) :
    Tests D bits fun x => hbit (D.box hD.wf D.blank) (bits x) := by
  obtain ⟨a, o, w, l⟩ := D
  obtain ⟨wf, rfl, ⟨⟩⟩ := hD
  refine fun x => Eq.trans ?_ (Common.QuantumCircuit.law_real wf ..)
  change PMF.real (hbit ..) _ = _
  rw [hbit, Common.QuantumCircuit.law_box, ← PMF.pr_singleton, ← PMF.pr_singleton, PMF.pr_map]
  congr 1
  ext y
  simp [funext_iff]

theorem Tests.eq (h : Tests D bits acc) (hD : IsTest D a) (E : HEnv := .trivial) :
    acc = fun x => hbit (D.box hD.wf D.blank E) (bits x) := by
  refine funext fun x => PMF.ext_bool ?_
  rw [PMF.pr_singleton, PMF.pr_singleton]
  exact (h x).trans (hD.tests bits x).symm

end

/-! ## Circuits that follow a text with one run of the given test -/

section
variable [HMode] [Phase] [Among]

/-- A uniform template of polynomial size follows the texts `t j`; `c` bounds the number of runs of the given test. -/
private abbrev Traced (Q : QCtx) (a o c : Q.par.ι → ℕ) (t : Q.all.ι → Alg bitSig Bool) : Prop :=
  HReversed Q a o (fun _ => 0) c (S := fun _ => bitSig) (fun _ _ _ 𝓢 => firstBit 𝓢) t

private theorem traced_ask {Q : QCtx} {a o : Q.par.ι → ℕ} (hQ : Q.Ok) (ha : PolyU Q.par a) (ho : PolyU Q.par o)
    {x : Q.all.ι → List Bool} (hx : Poly Q.all x) : Traced Q a o (fun _ => 1) fun j => .ask (S := bitSig) (x j) :=
  have run := HCalls.runHeld hQ ha ho (x := fun j k => (x j).getD k false) (.pad_bits (hQ.poly ha) hx)
  have first := run.map (f := fun _ z => (List.ofFn z).headD false) (P' := ⊤)
    (Poly.var.ofFn_fun.list_headD (.const false)) (.of_small .bool) fun _ _ _ => trivial
  (HReversed.ask first fun _ => le_rfl).polynomial (.const _)

/-- The units `T i` are circuits that follow the texts `t i`. A unit contains at most one copy of the given test, and
the rest of it has polynomial size. -/
structure Wraps (Γ : Ctx) (a o : Γ.ι → ℕ) {a' len : Γ.ι → ℕ} (T : ∀ i, HUnit (a' i) 1)
    (t : ∀ i, (Fin (a' i) → Bool) → (Fin (len i) → Bool) → Alg bitSig Bool) : Prop where
  poly : Poly Γ T
  cost : PBd Γ fun i => (T i).cost
  wf : ∀ i, (T i).WF (a i) (o i)
  calls : ∀ i, (T i).calls ≤ 1
  register : ∀ i, (T i).r ≤ 1
  law i (β : HBox (a i) (o i)) x κ (dist : ∀ ω, (t i x ω).Dist (.one (hbit β)) (κ ω))
    (env : Among.ok β.env := by trivial) : (((T i).box (wf i) β).law x).map (· 0) = (PMF.uniformOfFintype _).bind κ
  builds : ∀ i, Builds (a i) (o i) (following (t i)) (T i)

variable {Γ : Ctx} {a o a' len : Γ.ι → ℕ}
  {u : ∀ i, (Fin (a' i) → Bool) → (Fin (len i) → Bool) → Alg bitSig Bool}

private theorem exists_wraps (hΓ : (QCtx.of Γ).Ok) (ha' : PolyU Γ a') (hl : PolyU Γ len)
    (hu : (QCtx.drawn Γ a' len).Ok → Traced (.drawn Γ a' len) a o (fun _ => 1) fun j => u j.1.1 j.1.2.1 j.2.1) :
    ∃ T, Wraps Γ a o T u := by
  obtain ⟨T, hT, ⟨_, bound, cost⟩, spec⟩ := HReversed.exists_unit hΓ ha' hl (P := ⊤) (code := fun _ z (_ : Fin 1) => z)
    (.un_const 1) (hu (hΓ.drawn ha' hl)) .bool (fun _ _ _ _ _ => trivial) (.fun_const (.fin (.const _)) .var)
  choose wf calls builds law using spec
  refine ⟨T, hT, bound.of_le fun i => (cost i).trans_eq (one_mul _), wf, fun i => (calls i).1, fun i => (calls i).2,
    fun i β x κ dist env => ?_, fun i => ?_⟩
  · rw [law i β _ (fun _ => ((Caller.HasLaw.run β _).shown _).map _) env x κ dist, PMF.map_comp]
    exact PMF.map_id _
  · obtain ⟨r, C, follows, builds⟩ := builds i
    exact builds.mono fun _ _ built => ⟨r, C, follows _ _ _, built⟩

/-- The circuit is written down once, in the printed line `line`, and the algorithm is applied to what was written. -/
theorem Wraps.write [Alphabet] [Alphabet.Built] {N c : Γ.ι → ℕ} {T : ∀ i, HUnit (a' i) 1} (h : Wraps Γ a o T u)
    (line : List ℕ) {γ : Γ.ι → Type} [∀ i, Enc (γ i)] {t : ∀ i, Alg holeSig (γ i)}
    (ht : HFast Γ a' (fun _ => 1) N c t) : ∃ t', HFast Γ a o N c t' ∧
      (∀ i (β : HBox (a i) (o i)), β.Plain → (env : Among.ok β.env := by trivial) →
        ∃ β' : HBox (a' i) 1, (β'.Plain ∧ Among.ok β'.env ∧ β'.Single) ∧
        (∀ x κ, (∀ ω, (u i x ω).Dist (.one (hbit β)) (κ ω)) → hbit β' (.ofFn x) = (PMF.uniformOfFintype _).bind κ) ∧
        ∀ s P, (t' i).risk β s P ≤ (t i).risk β' s P) ∧
      ∀ i A, Follows (a' i) 1 A (t i) → Follows (a i) (o i) (A.afterWriting line (following (u i))) (t' i) := by
  have units : HUnits Γ a o (fun _ => 1) (fun i _ => following (u i)) (fun i β β' => ∀ x κ,
      (∀ ω, (u i x ω).Dist (.one (hbit β)) (κ ω)) → hbit β' (.ofFn x) = (PMF.uniformOfFintype _).bind κ) T :=
    ⟨h.poly, h.cost, h.wf, h.calls, h.builds, fun i β env x κ dist => (hbit_ofFn ..).trans (h.law i β x κ dist env)⟩
  obtain ⟨v, T', record, read⟩ := units.exists_written fun i β β' β'' e law emb x κ dist => by
    rw [← law x κ dist, hbit_ofFn, hbit_ofFn, emb.law]
  have calls_le (i) : c i * (T' i).calls ≤ c i := (Nat.mul_le_mul_left _ (read.calls ⟨i, _, rfl⟩)).trans_eq (mul_one _)
  have filled := (ht.weaken.fill read.poly read.cost read.wf).le
    (Δ := Γ.ext _ fun i => (Alg.step line (v i)).Out holeAns) (Ctx.Le.refl.ext.cut .var fun x => out_step.1 x.2.2)
  have noted := (HFast.step line record).bind (a := a) (o := o) (N' := N) (c' := fun i => c i * (T' i).calls)
    (k := fun i _ => (t i).subst (Hole.fill (T' i))) filled
  refine ⟨_, noted.mono (.const 1) (by simp) fun i => (zero_add _).trans_le (calls_le i),
    fun i β hβ env => ⟨(T' i).box (read.wf ⟨i, _, rfl⟩) β, ⟨HUnit.plain_box _ hβ, env, fun _ => rfl⟩,
      read.post ⟨i, _, rfl⟩ β env, fun _ _ => risk_fill _⟩, fun i A follows 𝓑 ready => ?_⟩
  obtain ⟨s, V, printed, serves⟩ := (follows.after (read.wf ⟨i, _, rfl⟩) (read.builds ⟨i, _, rfl⟩) 𝓑 ready).within
    (f := fun t => (Alg.step line (v i)).bind fun _ => t) fun serves => .bind (.step ..) fun _ _ => serves
  exact ⟨s, V, ⟨v i, printed⟩, serves⟩

end

variable {n m q g N w : ℕ}

/-! ## The three circuits -/

private theorem length_rows (A : Matrix (Fin n) (Fin m) (ZMod q)) :
    (List.ofFn fun i => modBits (A i)).flatten.length = n * (m * Nat.clog 2 q) := by
  simp [List.length_flatten, List.map_ofFn, List.sum_ofFn, modBits]

variable (acc : List Bool → PMF Bool)

theorem dist_feedText (B : RatMatrix m m) (A : Matrix (Fin m) (Fin n) ℤ) (p j : ℕ) (y : Grid p m) (ω) :
    (feedText q g B A p j (vecBits p y) ω).Dist (.one acc) (acc (modBits (feedAt q g B A y (vecOfBits n j q ω)))) := by
  unfold feedText
  rw [vecOfBits_vecBits le_rfl]
  exact .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind <| .step_bind (.ask rfl)

theorem dist_fixText (A : Matrix (Fin n) (Fin m) (ZMod q)) (b : Fin m → ZMod (g * q)) :
    (fixText A (vecBits (Nat.clog 2 (g * q)) b)).Dist (.one acc) (acc (keyBits (A, b))) := .step_bind (.ask rfl)

theorem length_keyBits (k : Keys n m q g) : (keyBits k).length = keyLen n m q g := by
  rw [keyBits, List.length_append, length_rows, modBits, List.length_ofFn, keyLen]

theorem unKey_keyBits [NeZero q] [NeZero g] (k : Keys n m q g) : unKey n m q g (keyBits k) = k := by
  refine Prod.ext (funext fun i => ?_) ?_
  · obtain ⟨rest, row⟩ :=
      List.exists_drop_flatMap_ofFn (f := id) (fun i => modBits (k.1 i)) (fun _ => List.length_ofFn) (modBits k.2) i
    change vecOfBits m _ q (padTo _ ((keyBits k).drop _)) = _
    rw [keyBits, List.flatten_eq_flatMap, row, id, modBits, padTo_append,
      vecOfBits_vecBits (Nat.le_pow_clog one_lt_two q)]
  · change vecOfBits m _ (g * q) (padTo _ ((keyBits k).drop _)) = _
    rw [keyBits, List.drop_left' (length_rows _), modBits, padTo_ofFn, vecOfBits_vecBits (Nat.le_pow_clog one_lt_two _)]

private theorem dist_guessText [NeZero q] (k : Keys n m q 1) (ω) :
    (guessText n m q (padTo _ (keyBits k)) ω).Dist (.one acc)
      ((acc (viewBits (viewOf (ω 0) (Fin.tail ω) k))).map (· == ω 0)) := by
  unfold guessText
  rw [ofFn_padTo_of_length (length_keyBits k), unKey_keyBits]
  exact .step_bind <| .step_bind <| .step_bind <| .step_bind ((Law.ask rfl).map_step _)

private theorem guessing_eq (k : Keys n m q 1) : Cryptography.guessing encrypt (fun v => acc (viewBits v)) k =
    (PMF.uniformOfFintype (Fin (m + 1) → Bool)).bind fun ω =>
      (acc (viewBits (viewOf (ω 0) (Fin.tail ω) k))).map (· == ω 0) := by
  same_draws [← PMF.map_uniform_of_bijective (Fin.consEquiv fun _ => Bool).bijective, PMF.uniform_prod,
    Cryptography.guessing, encrypt]

variable (n m q g) in
/-- The box distinguishes `(𝐀, 𝐛)` from `(𝐀, u)` with advantage `δ`. -/
@[expose] def TellsKeys [NeZero q] [NeZero g] (α2 δ : ℚ) {a o : ℕ} (β : HBox a o) : Prop :=
  (δ : ℝ) ≤ Cryptography.testAdvantage (fun k => hbit β (keyBits k)) (keyLaw n m q g √α2) (uniformLaw _)

variable (n m q) in
/-- The box distinguishes encryptions of `0` and `1`. -/
@[expose] def TellsViews [NeZero q] (α2 δ : ℚ) {a o : ℕ} (β : HBox a o) : Prop :=
  2 * δ + 2 * hashErr n m q ≤ Cryptography.testAdvantage (fun v => hbit β (viewBits v))
    ((keyLaw n m q 1 √α2).bind (encrypt false))
    ((keyLaw n m q 1 √α2).bind (encrypt true))

/-! ## Time -/

derive_poly modBits qary scaleUp liftT reduceMod

@[poly] theorem poly_qBasis {Γ : Ctx} {m n q : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} (hn : PolyU Γ n)
    (hq : Poly Γ q) (hA : Poly Γ A) (pos : ∀ i, 1 ≤ q i) : Poly Γ fun i => qBasis (q i) (A i) := by
  simp only [fun i => qBasis_eq (A := A i) (pos i)]
  poly [rowForm]

derive_poly unary fixJ keyLen
derive_poly keyBits viewBits viewOf
derive_poly unKey given unary n, unary m
derive_poly betaSq given fixed c

section
variable {Γ : Ctx} {n m q : Γ.ι → ℕ}

private theorem poly_image {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} {s : ∀ i, Fin (n i) → ZMod (q i)}
    (hA : Poly Γ A) (hs : Poly Γ s) : Poly Γ fun i => A i *ᵥ fun k => ((s i k).val : ℤ) := by poly

private theorem poly_sum {v : ∀ i, Fin (m i) → ℚ} {u : ∀ i, Fin (m i) → ℤ} (hv : Poly Γ v) (hu : Poly Γ u) :
    Poly Γ fun i => v i + fun k => (u i k : ℚ) := by poly

private derive_poly bracket given (K := ℚ)

end

section
variable {Γ : Ctx} {n m q g a o : Γ.ι → ℕ} (hΓ : (QCtx.of Γ).Ok) (ha : PolyU Γ a) (ho : PolyU Γ o) (hn : PolyU Γ n)
  (hm : PolyU Γ m) (hq : Poly Γ q)
include hΓ ha ho hn hm hq

private theorem exists_feedUnit [HMode] [Phase] [Among] {p j : Γ.ι → ℕ} {B : ∀ i, RatMatrix (m i) (m i)}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} (hg : Poly Γ g) (hp : PolyU Γ p) (hj : PolyU Γ j) (hB : Poly Γ B)
    (hA : Poly Γ A) : ∃ T, Wraps Γ a o T fun i => feedText (q i) (g i) (B i) (A i) (p i) (j i) := by
  have grid : Poly Γ fun i => 2 ^ p i := by poly
  have modulus : Poly Γ fun i => g i * q i := by poly
  refine exists_wraps hΓ (hm.un_mul hp) (hn.un_mul hj) fun ok => ?_
  refine .step_bind ok (poly_fracVec (poly_vecOfBits (ok.poly hm) (ok.poly hp) (ok.poly grid) Poly.var.weaken))
    fun _ _ _ ok le y => ?_
  refine .step_bind ok (poly_vecOfBits (ok.poly hn) (ok.poly hj) (ok.poly hq) (Poly.var.le le))
    fun _ _ _ ok le s => ?_
  refine .step_bind ok (.mulVec (.const 1) (ok.poly hB) (y.le le)) fun _ _ _ ok le By => ?_
  refine .step_bind ok (poly_image (ok.poly hA) (s.le le)) fun _ _ _ ok le As => ?_
  refine .step_bind ok (poly_sum (By.le le) As) fun _ _ _ ok _ sum => ?_
  refine .step_bind ok (bracket.poly (ok.poly hg) (ok.poly hq) sum) fun _ _ _ ok _ b => ?_
  exact traced_ask ok ha ho (modBits.poly b (ok.poly modulus))

omit hm in
/-- The circuit with `𝐀` fixed. -/
theorem exists_fixing [HMode] [Phase] [Among] {a' : Γ.ι → ℕ} {A : ∀ i, Matrix (Fin (n i)) (Fin (m i)) (ZMod (q i))}
    (ha' : PolyU Γ a') (hA : Poly Γ A) :
    ∃ T, Wraps Γ a o (a' := a') (len := fun _ => 0) T fun i x _ => fixText (A i) x := by
  have rows : Poly Γ fun i => (List.ofFn fun l => modBits (A i l)).flatten :=
    (hn.list_ofFn (modBits.poly (hA.weaken.app .var) hq.weaken)).list_flatten
  exact exists_wraps hΓ ha' (.const _) fun ok => .step_bind ok (ok.poly rows) fun _ _ _ ok le held =>
    traced_ask ok ha ho (held.list_append (Poly.var.weaken.ofFn_fun.le le))

private theorem exists_guessUnit [HMode] [Phase] [Among] : ∃ T, Wraps Γ a o T fun i => guessText (n i) (m i) (q i) := by
  refine exists_wraps hΓ (by poly) hm.un_succ fun ok => ?_
  refine .step_bind ok (unKey.poly (ok.poly hq) (.const 1) Poly.var.weaken.ofFn_fun (ok.poly hn) (ok.poly hm))
    fun _ _ _ ok le₁ k => ?_
  have ω := Poly.var.le le₁
  refine .step_bind ok (ω.app .fin_zero) fun _ _ _ ok le₂ μ => ?_
  refine .step_bind ok (ω.le le₂).fin_tail fun _ _ _ ok le₃ r => ?_
  refine .step_bind ok (viewOf.poly (μ.le le₃) r ((k.le le₂).le le₃) (ok.poly hq)) fun _ _ _ ok le₄ v => ?_
  have run := traced_ask ok ha ho (viewBits.poly v (ok.poly hq))
  exact .bind (c := fun _ => 1) (c' := fun _ => 0) run (.step run.next _ (Poly.var.beq ((μ.le le₃).le le₄).weaken))

/-- Proof of Corollary 12.1 (b): an algorithm is applied to the circuit that guesses. -/
theorem exists_guessing (H : Type) [Gates H] [Gates.Matrices H] [Enc H] [HMode] [Phase] [Among]
    [@Alphabet.Built _ _ _ (.of H)] {N c : Γ.ι → ℕ} [∀ i, NeZero (q i)] {γ : Γ.ι → Type} [∀ i, Enc (γ i)]
    {t : ∀ i, Alg holeSig (γ i)} (ht : HFast Γ (fun i => keyLen (n i) (m i) (q i) 1) (fun _ => 1) N c t) :
    ∃ t', HFast Γ a o N c t' ∧ (∀ i (β : HBox (a i) (o i)), β.Plain → Among.ok β.env →
        ∃ β' : HBox (keyLen (n i) (m i) (q i) 1) 1, (β'.Plain ∧ Among.ok β'.env) ∧
        (∀ α2 δ, TellsViews (n i) (m i) (q i) α2 δ β → TellsKeys (n i) (m i) (q i) 1 α2 δ β') ∧
        ∀ s P, (t' i).risk β s P ≤ (t i).risk β' s P) ∧
      ∀ i A, Follows (keyLen (n i) (m i) (q i) 1) 1 A (t i) →
        Follows (a i) (o i) (afterGuessing H (n i) (m i) (q i) A) (t' i) := by
  let _ := Alphabet.of H
  obtain ⟨T, unit⟩ := exists_guessUnit hΓ ha ho hn hm hq
  obtain ⟨_, fast, acts, follows⟩ := unit.write [12, 1, 4] ht
  refine ⟨_, fast, fun i β hβ env => (acts i β hβ env).imp fun β' ⟨plain, law, le⟩ => ⟨plain.imp_right (·.1),
    fun _ _ adv => (le_adv_guessing adv).trans_eq (congrArg (Cryptography.testAdvantage · _ _) (funext fun k => ?_)),
    le⟩, follows⟩
  rw [guessing_eq, ← law _ _ (dist_guessText _ k), ofFn_padTo_of_length (length_keyBits k)]

end

/-! ## The size of `𝒟` -/

/-- The entries of `B` and `A` are integers between `0` and `q`, and `g ≤ 2^p`. -/
structure Reduced (q g p : ℕ) (B : RatMatrix m m) (A : Matrix (Fin m) (Fin n) ℤ) : Prop where
  g_le : g ≤ 2 ^ p
  basis : ∀ i l, (B i l).den = 1 ∧ 0 ≤ B i l ∧ B i l ≤ q
  matrix : ∀ i l, 0 ≤ A i l ∧ A i l ≤ q

section
variable {ι : Type} (m n q p j : ι → ℕ)

/-- Bounds in this context are polynomials in `m`, `n`, `log q`, `p` and `j`. -/
abbrev feedCtx : Ctx := ⟨ι, fun _ => .nil, fun i => m i + n i + (q i).size + p i + j i⟩

variable {m n q p j} {g : ι → ℕ} {B : ∀ i, RatMatrix (m i) (m i)} {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}

private theorem pbd_parts (h : ∀ i, Reduced (q i) (g i) (p i) (B i) (A i)) : PBd (feedCtx m n q p j) fun i =>
    leafCount ((UnaryNumber.mk (m i), UnaryNumber.mk (n i), UnaryNumber.mk (p i), UnaryNumber.mk (j i)),
      (q i, g i), B i, A i) := by
  have part {f : ι → ℕ} (le : ∀ i, f i ≤ m i + n i + (q i).size + p i + j i) : PBd (feedCtx m n q p j) f :=
    PBd.sz.of_le le
  have hm := part (f := m) fun _ => by omega
  have hn := part (f := n) fun _ => by omega
  have hq := part (f := fun i => (q i).size) fun _ => by omega
  have hp := part (f := p) fun _ => by omega
  have hj := part (f := j) fun _ => by omega
  have numbers := (Small.un hm).prod ((Small.un hn).prod ((Small.un hp).prod (Small.un hj)))
  have moduli := (Small.nat_size hq).prod (Small.nat_le_two_pow hp)
  have basis := Small.finPi hm (Small.finPi hm (.rat (.const 0) hq))
  have matrix := Small.finPi hm (Small.finPi hn (.int_abs_le_two_pow hq))
  refine (numbers.prod (moduli.prod (basis.prod matrix))).leafCount_le fun i =>
    ⟨⟨le_rfl, le_rfl, le_rfl, le_rfl⟩, ⟨le_rfl, (h i).g_le⟩, fun k l => ?_, fun k l => ?_⟩
  · obtain ⟨integer, nonneg, le⟩ := (h i).basis k l
    exact ⟨integer.le, (abs_of_nonneg nonneg).trans_le (le.trans (mod_cast (q i).lt_size_self.le))⟩
  · obtain ⟨nonneg, le⟩ := (h i).matrix k l
    exact (abs_of_nonneg nonneg).trans_le (le.trans (mod_cast (q i).lt_size_self.le))

end

/-- P03 Corollary 5.2, last sentence of the proof, for units: `𝒟` consists of one copy of `𝒟₀` and of a part whose size
is polynomial in `m`, `n`, `log q`, `p` and `j`. -/
theorem exists_feeding [HMode] [Phase] [Among] {Γ : Ctx} {m n q g p j : Γ.ι → ℕ} {B : ∀ i, RatMatrix (m i) (m i)}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ} (hm : PolyU Γ m) (hn : PolyU Γ n) (hq : Poly Γ q) (hg : Poly Γ g)
    (hp : PolyU Γ p) (hj : PolyU Γ j) (hB : Poly Γ B) (hA : Poly Γ A)
    (h : ∀ i, Reduced (q i) (g i) (p i) (B i) (A i)) :
    ∃ T, Wraps Γ (fun i => m i * Nat.clog 2 (g i * q i)) (fun _ => 1) T
      (fun i => feedText (q i) (g i) (B i) (A i) (p i) (j i)) ∧ PBd (feedCtx m n q p j) fun i => (T i).cost := by
  let parts i := ((UnaryNumber.mk (m i), UnaryNumber.mk (n i), UnaryNumber.mk (p i), UnaryNumber.mk (j i)), (q i, g i),
    B i, A i)
  have given : Poly (Ctx.given parts) parts := .given
  have rows : PolyU (Ctx.given parts) m := given.fst.fst
  have modulus : Poly (Ctx.given parts) q := given.snd.fst.fst
  have grid : Poly (Ctx.given parts) g := given.snd.fst.snd
  obtain ⟨T, unit⟩ := exists_feedUnit (Γ := .given parts) (a := fun i => m i * Nat.clog 2 (g i * q i))
    (o := fun _ => 1) (.of given.un_leafCount .sz) (by poly) (.const _) given.fst.snd.fst rows modulus grid
    given.fst.snd.snd.fst given.fst.snd.snd.snd given.snd.snd.fst given.snd.snd.snd
  have size : PBd (feedCtx m n q p j) fun i => (T i).cost := unit.cost.via (Γ := feedCtx m n q p j) id (pbd_parts h)
  have computed : Poly Γ parts := (hm.mk (hn.mk (hp.mk hj))).mk ((hq.mk hg).mk (hB.mk hA))
  have measure : PBd Γ fun i => m i + n i + (q i).size + p i + j i := by poly
  exact ⟨T, { unit with poly := unit.poly.le (Poly.le_given computed), cost := size.via (Γ := Γ) id measure }, size⟩

/-- The test for `p` needs no square root. -/
private theorem le_two_pow_iff {m q g p : ℕ} {α2 δ : ℚ} (hm : 1 ≤ m) (hg : 1 ≤ g) (hα : 0 < α2) (hδ : 0 < δ) :
    4 * g * m ^ 2 * (2 * q + 1 / √(α2 : ℝ)) / δ ≤ 2 ^ p ↔
      2 * q ≤ 2 ^ p * δ / (4 * g * m ^ 2) ∧ 1 ≤ (2 ^ p * δ / (4 * g * m ^ 2) - 2 * q) ^ 2 * α2 := by
  have α_pos : (0 : ℝ) < α2 := by positivity
  have root_pos := Real.sqrt_pos.2 α_pos
  have no_root (x : ℝ) : 0 ≤ x ∧ 1 ≤ x ^ 2 * α2 ↔ 1 ≤ x * √α2 := by
    nth_rw 1 [← Real.sq_sqrt α_pos.le]
    rw [← mul_pow]
    exact ⟨fun h => (one_le_sq_iff₀ (mul_nonneg h.1 root_pos.le)).1 h.2,
      fun h => ⟨((mul_pos_iff_of_pos_right root_pos).1 (one_pos.trans_le h)).le, one_le_pow₀ h⟩⟩
  simp only [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [← sub_nonneg (b := 2 * (q : ℝ)), no_root, div_le_iff₀ (by positivity), ← le_div_iff₀' (by positivity),
    ← le_sub_iff_add_le', div_le_iff₀ root_pos]

@[poly] theorem polyU_fixP {Γ : Ctx} {m q g : Γ.ι → ℕ} {α2 δ : Γ.ι → ℚ} (hm : PolyU Γ m) (hq : Poly Γ q) (hg : Poly Γ g)
    (hα : Poly Γ α2) (hδ : Poly Γ δ) (pos : ∀ i, 1 ≤ m i ∧ 1 ≤ g i ∧ 0 < α2 i ∧ 0 < δ i) :
    PolyU Γ fun i => fixP (m i) (q i) (g i) (α2 i) (δ i) := by
  let test i (p : ℕ) :=
    2 * q i ≤ 2 ^ p * δ i / (4 * g i * m i ^ 2) ∧ 1 ≤ (2 ^ p * δ i / (4 * g i * m i ^ 2) - 2 * q i) ^ 2 * α2 i
  have bound : PolyU Γ fun i => ceilLog (4 * g i * m i ^ 2 * (2 * q i + (1 + 1 / α2 i)) / δ i) := by poly
  have enough i {p : ℕ} (hp : 4 * g i * m i ^ 2 * (2 * q i + (1 + 1 / α2 i)) / δ i ≤ 2 ^ p) : test i p := by
    obtain ⟨m_pos, g_pos, α_pos, δ_pos⟩ := pos i
    rw [div_le_iff₀ δ_pos, ← le_div_iff₀' (by positivity)] at hp
    have inv_pos : 0 < 1 / α2 i := by positivity
    exact ⟨by linarith, (div_le_iff₀ α_pos).1 (by nlinarith)⟩
  have top i := enough i (le_two_pow_ceilLog _)
  have least i : Nat.find ⟨_, top i⟩ = fixP (m i) (q i) (g i) (α2 i) (δ i) := by
    obtain ⟨m_pos, g_pos, α_pos, δ_pos⟩ := pos i
    obtain ⟨mem, min⟩ := fixP_spec (m i) (q i) (g i) (α2 i) (δ i)
    exact le_antisymm (Nat.find_min' _ ((le_two_pow_iff m_pos g_pos α_pos δ_pos).1 mem))
      (min ((le_two_pow_iff m_pos g_pos α_pos δ_pos).2 (Nat.find_spec (p := test i) _)))
  refine (Poly.un_natFind (bound.bd.of_le fun i => Nat.find_min' _ (top i)) ?_).congr fun i =>
    congrArg UnaryNumber.mk (least i)
  poly [test]

end QL.P03
