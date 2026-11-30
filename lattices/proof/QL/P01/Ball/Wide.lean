/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Circuits.Lists
public import QLStatement.P01.Lemmas.Circuits.Wide
import QL.P01.Part1.Written.Qubits
import QL.P01.Ball.Long
public import QL.P01.Part1.Written.RegevCalls
import QL.P01.LongCircuits.Draws
import QL.P01.LongCircuits.Bridge
import QL.Poly.Tactic.Reuse.Unpack
import QL.Quantum.Stages.Rules.Forms

/-! # Lemma 28.2 and Proposition 28.4 in the trusted words; the circuit of 28.4, with copies of the given circuit -/

public section

namespace QL

open Crypto Crypto.Quantum Matrix Real Common Regev Ket Staged Ball Sampler

namespace IntLat

/-- PAPER. Lemma 28.2: (a), (b), (c). The columns of `P` are a basis of `L`; `ρ S` is the sum of `ρ_(1/(2s))(z)` over
the `z ∈ L` in `S`, and `δ = ρ_(1/s)(Λ ∖ 0)`. -/
theorem lem_masses {m : ℕ} {G : Matrix (Fin m) (Fin m) ℤ} {H P : Matrix (Fin m) (Fin m) ℝ} {s ϱ x : ℝ}
    (form : Matrix.PosDef G)
    (posDef : H.PosDef) (det : P.det ≠ 0) (hs : 0 < s) (h₀ : 1 / 2 ≤ ϱ) (h₁ : ϱ ≤ 1) (hx : 18 ≤ x) :
    let A : Matrix _ _ ℝ := H⁻¹ * G.map Int.cast
    √A.trace + √(2 * x * sSup (spectrum ℝ A)) ≤ ϱ * √(8 * π) * s →
    let ρ (S : Set (Fin m → ℝ)) : ℝ :=
      gaussianSum fun k : {k : Fin m → ℤ | (P *ᵥ fun i => k i) ∈ S} => (2 * s) ^ 2 * quad H (P *ᵥ fun i => k.1 i)
    let δ : ℝ := gaussianSum fun y : {y : Fin m → ℤ // y ≠ 0} => s ^ 2 * quad H fun i => y.1 i
    δ ≤ exp (-x / 4) ∧ ρ {z | ϱ ^ 2 ≤ quad (G.map Int.cast) z} ≤ exp (-x) * ρ .univ ∧
      ρ {z | ∃ y : Fin m → ℤ, y ≠ 0 ∧ quad H (z - fun i => (y i : ℝ)) ≤ quad H z} ≤ δ * ρ .univ := by
  intro _ (width : WidthFor (realM G) H ϱ s x) ρ δ
  have scaled : ((2 * s) ^ 2 • (Pᵀ * H * P)).PosDef :=
    (posDef.conjTranspose_mul_mul_same (mulVec_injective_of_det_ne_zero det)).smul (by positivity)
  have mass : δ = formMass (s ^ 2 • H) 0 - 1 := by
    simp only [δ, formMass_zero_sub_one (posDef.smul (pow_pos hs 2)), map_smul, Pi.smul_apply, smul_eq_mul]
  have total : ρ .univ = formMass ((2 * s) ^ 2 • (Pᵀ * H * P)) 0 := by
    simp only [formMass, map_smul, Pi.smul_apply, smul_eq_mul, quad_conj, Pi.zero_apply, sub_zero]
    exact gaussianSum_equiv (Equiv.Set.univ _) fun k : Fin m → ℤ => (2 * s) ^ 2 * quad H (P *ᵥ fun i => k i)
  have part (S : Set (Fin m → ℝ)) : ρ S =
      (formLaw ((2 * s) ^ 2 • (Pᵀ * H * P)) 0).prob {k | (P *ᵥ fun i => k i) ∈ S} * ρ .univ := by
    rw [total, formLaw, pr_gaussianLaw (gaussSummable_form scaled 0), ← formMass,
      div_mul_cancel₀ _ (formMass_pos scaled 0).ne']
    simp [ρ, map_smul, quad_conj]
  have nonneg : 0 ≤ ρ .univ := gaussianSum_nonneg _
  rw [part {z | _ ≤ _}, part {z | ∃ _, _}, mass]
  exact ⟨width.mass form posDef hs h₁ hx, mul_le_mul_of_nonneg_right (width.ball form posDef hs h₀ hx det) nonneg,
    mul_le_mul_of_nonneg_right (pr_nearer_le posDef hs det) nonneg⟩

end IntLat

namespace Ball.ListInput

variable {s : Size} {β : ℕ}

private instance : Enc.Injective (ListInput s β) := ⟨fun ⟨x, H, _⟩ ⟨x', H', _⟩ e => by
  cases Enc.Injective.inj (a₁ := (x, H)) (a₂ := (x', H')) e
  rfl⟩

private theorem map_cell (κ : ℕ) (L : List (List Bool)) :
    (List.range L.length).map (fun k => ((inCells κ L).drop (k * κ)).take κ) = L.map (List.takeD κ · false) := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    have rest k : (inCells κ (e :: L)).drop ((k + 1) * κ) = (inCells κ L).drop (k * κ) := by
      simp [inCells, Nat.succ_mul, add_comm (k * κ), ← List.drop_drop]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def, rest, ih]
    simp [inCells]

/-- PAPER. Construction 28.3, Corollary 27.2: `WideCircuit` reads the output register of `ListCircuit` and `BallCircuit`
as the list that it holds. (The target is formed from the coset in `narrowDecoding`.) -/
theorem points_inCells {s : Size} {n κ : ℕ} {l : List (Fin s.m → ℚ)} (sorted : IntLat.SortedIn n κ l)
    {y : Fin (n * κ) → Bool} (cells : List.ofFn y = inCells κ (IntLat.slots n l)) : points s κ y = l := by
  have fits z (hz : z ∈ l) : (true :: bitsOf z).length ≤ κ :=
    sorted.width _ (List.mem_append_right _ (List.mem_map_of_mem hz))
  obtain rfl | pos := κ.eq_zero_or_pos
  · exact (List.eq_nil_iff_forall_not_mem.2 fun z hz => by simpa using fits z hz).symm ▸ by simp [points]
  have empty : (reading (List.takeD κ [] false) : Option (Fin s.m → ℚ)) = none :=
    Option.eq_none_iff_forall_ne_some.2 fun z read => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      simpa [List.replicate_succ] using reading_eq_some.1 read
  have member z (hz : z ∈ l) : reading (List.takeD κ (true :: bitsOf z) false) = some z := by
    rw [reading_eq_some, List.takeD_of_length_le (fits z hz)]
    exact List.prefix_append ..
  have places := congrArg (List.filterMap (reading (γ := Fin s.m → ℚ))) (map_cell κ (IntLat.slots n l))
  rw [List.filterMap_map, List.filterMap_map, sorted.count, ← cells] at places
  rw [points, Nat.mul_div_cancel _ pos]
  refine places.trans ?_
  rw [IntLat.slots, List.filterMap_append, List.filterMap_replicate_of_none (by exact empty), List.nil_append,
    List.filterMap_map]
  exact (List.filterMap_congr member).trans List.filterMap_some

/-- The content of the output register of `𝒞`. -/
private abbrev content (r : Answer s) : Option (Words s.m s.errWidth) := if r.1 = 0 then none else some r.2

private theorem content_answer (x : ListInput s β) (b : ℕ) {o : ℕ} (y : Fin o → Bool) :
    content (x.answer b y) = (nearest x.H (points s b y)).map s.scale := by
  unfold answer
  cases nearest x.H (points s b y) <;> simp [content]

/-- `𝒞°` is `𝒞₀°` followed by the addition of the answer. -/
private theorem mat_choosing {a o : ℕ} {𝓢 : Socket a o} [Fintype 𝓢.W] [DecidableEq 𝓢.W] (b : ℕ) (x : ListInput s β)
    (t) : (x.choosing b 𝓢 t).mat = funMatrix (fun p => ((p.1.1 + x.answer b p.1.2, p.1.2), p.2)) *
      Hole.ctl fun _ => (𝓢.call (StepInput.word t)).mat := by
  have added (p q : Answer s × (Fin o → Bool)) := mat_computing (v := (x.answer b ·.2)) (v' := (x.answer b ·.2))
    (D := fun r => writes (fun p : Answer s × _ => (p.1 + r, p.2)) (·.1)) (a := q)
    (fun p ne => by simp_all [mat_writes, funMatrix_apply]) p
  rw [choosing, mat_seq, mat_guided, mat_beside]
  congr 1
  ext ⟨p, g⟩ ⟨q, g'⟩
  by_cases same : g = g' <;> simp [added, mat_writes, funMatrix_apply, one_apply, same]

/-- `𝒞°` calls `𝒞₀°` once. -/
private theorem choosing_counter {a o : ℕ} {E : HEnv} (b : ℕ) (x : ListInput s β) (t p q)
    (ne : (x.choosing b ((Plug.single (.counter a o E)).socket a o) t).mat p q ≠ 0) : p.2 0 = q.2 0 + 1 := by
  classical
  let : Fintype ((Plug.single (.counter a o E)).socket a o).W := inferInstanceAs (Fintype (ZMod 4))
  rw [mat_choosing] at ne
  obtain ⟨r, -, term⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨written, called⟩ := mul_ne_zero_iff.1 term
  have kept : p.2 = r.2 := by_contra fun differ => written (by simp [funMatrix_apply, Prod.ext_iff, differ])
  rw [kept]
  refine StepInput.call_counter (StepInput.word t) (r.1.2, r.2) (q.1.2, q.2) fun zero => called ?_
  simpa [Hole.ctl, Ket.ctl] using fun _ => zero

/-- Construction 28.3: `𝒞°` returns the element of least norm in the output of `𝒞₀`. -/
private theorem dilates {a o : ℕ} {𝓢 : Socket a o} [Fintype 𝓢.W] [DecidableEq 𝓢.W] [Nonempty 𝓢.W]
    {K : Words s.m s.log → PMF (Fin o → Bool)} {z : Fin 1 → 𝓢.W}
    (call : Dilates K (fun t => (𝓢.call (StepInput.word t)).mat) (ket (fun _ => false, z)) fun _ w => w.1)
    (b : ℕ) (x : ListInput s β) :
    Dilates (fun t => (((K t).map (points s b)).map (nearest x.H)).map (Option.map s.scale))
      (fun t => (x.choosing b 𝓢 t).mat) (ket ((0, fun _ => false), z)) fun _ w => content w.1.1 := by
  let write (p : (Answer s × (Fin o → Bool)) × (Fin 1 → 𝓢.W)) := ((p.1.1 + x.answer b p.1.2, p.1.2), p.2)
  let fresh (p : (Fin o → Bool) × (Fin 1 → 𝓢.W)) := (((0 : Answer s), p.1), p.2)
  have inj : write.Injective := fun _ _ e => by grind
  let U (t : Words s.m s.log) := (𝓢.call (StepInput.word t)).mat
  have op t : (x.choosing b 𝓢 t).mat = funMatrix write * Hole.ctl fun _ => U t := mat_choosing b x t
  have unitary t : IsUnitary (Hole.ctl fun _ : Answer s => U t) := (isUnitary_ctl fun _ => call.unitary t).submatrix _
  have called t : (Hole.ctl fun _ : Answer s => U t) *ᵥ ket ((0, fun _ => false), z) =
      funMatrix fresh *ᵥ U t *ᵥ ket (fun _ => false, z) := by
    ext ⟨⟨r, y⟩, g⟩
    obtain rfl | used := eq_or_ne r 0
    · rw [funMatrix_mulVec_apply (f := fresh) (fun _ _ e => by grind) _ (y, g)]
      simp [Hole.ctl, Ket.ctl]
    · rw [funMatrix_mulVec_of_ne fun _ e => used (congrArg (·.1.1) e)]
      simp [Hole.ctl, Ket.ctl, used]
  refine ⟨nsq_ket _, fun t => op t ▸ .mul (funMatrix_isometry inj) (unitary t), fun t => ?_⟩
  have unit := (nsq_mulVec_of_isometry _ (call.unitary t) _).trans call.unit
  rw [op, ← mulVec_mulVec, called, mulVec_mulVec _ (funMatrix write), funMatrix_mul,
    born_funMatrix (f := fun p => write (fresh p)) (fun _ _ e => by grind) unit, call.law]
  simp only [PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun w => by simp [write, fresh, content_answer])

section
variable {Γ : Ctx} {s : Γ.ι → Size} {β b o : Γ.ι → ℕ} {y : ∀ i, Fin (o i) → Bool} (sizes : Size.Polys Γ s)
  (hb : PolyU Γ b) (ho : PolyU Γ o) (hy : Poly Γ y)
include sizes hb ho hy

private theorem poly_points : Poly Γ fun i => points (s i) (b i) (y i) :=
  (Poly.list_range (ho.un_div hb.toPoly)).list_filterMap (.reading (.pi (.fin sizes.m.weaken) .rat)
    (.list_take hb.toPoly.weaken (.list_drop (Poly.var.nat_mul hb.toPoly.weaken) hy.ofFn_fun.weaken)))

/-- The rational numbers `‖z‖²` are compared in polynomial time. -/
private theorem poly_answer {x : ∀ i, ListInput (s i) (β i)} (hH : Poly Γ fun i => (x i).H) :
    Poly Γ fun i => (x i).answer (b i) (y i) :=
  (hH.nearest (poly_points sizes hb ho hy)).option_elim
    ((Poly.const 0).mk (.words_zero sizes.m sizes.errWidth)).weakenSub
    ((Poly.const 1).mk ((sizes.le Ctx.Le.refl.ext).scale .var))

end

/-- The answer `r` is added to the output register of `𝒞`. -/
private theorem qStg_add [Extra] [Phase] {Q : QCtx} (ok : Q.Ok) {s : Q.all.ι → Size} {o : Q.all.ι → ℕ}
    {P : ∀ j, (Fin (o j) → Bool) → Prop} (registers : Q.Reg fun j => Answer (s j) × (Fin (o j) → Bool))
    {r : ∀ j, Answer (s j)} (hr : Poly Q.all r) :
    QStg Q True (fun j p => P j p.2) (fun j p => P j p.2) fun j =>
      writes (fun p : Answer (s j) × (Fin (o j) → Bool) => (p.1 + r j, p.2)) (·.1) :=
  have occurs := (QCtx.Occ.of_small registers).mono (P₁ := fun j p => P j p.2) fun _ _ _ => trivial
  have added := QStg.equiv ok occurs (f := fun j p => (p.1 + r j, p.2)) (fun j p => (p.1 - r j, p.2)) occurs
    (((Poly.var.fst.fst.zmod_add hr.weaken.fst).mk (Poly.var.fst.snd.words_add hr.weaken.snd)).mk Poly.var.snd)
    (((Poly.var.fst.fst.zmod_sub hr.weaken.fst).mk (Poly.var.fst.snd.words_sub hr.weaken.snd)).mk Poly.var.snd)
    (fun _ _ => by simp) fun _ _ => by simp
  added.writes [false] fun _ _ _ => rfl

/-- `𝒞°` consists of `𝒞₀°` and polynomially many further operations. -/
private theorem hStg_choosing [HMode] [Among] {Q : QCtx} (ok : Q.Ok) {s : Q.par.ι → Size} {β b a o : Q.par.ι → ℕ}
    (sizes : Size.Polys Q.par s) (hb : PolyU Q.par b) (ha : PolyU Q.par a) (ho : PolyU Q.par o)
    {x : ∀ j, ListInput (s (Q.π j)) (β (Q.π j))} {t : ∀ j, Words (s (Q.π j)).m (s (Q.π j)).log}
    (hH : Poly Q.all fun j => (x j).H) (ht : Poly Q.all t) :
    HStg Q True a o (fun _ => 3) (fun _ => 1) (fun _ => 1) (.when ⊤) (.when ⊤)
      (fun 𝓑 j => (x j).choosing (b (Q.π j)) (𝓑.socket (a (Q.π j)) (o (Q.π j))) (t j)) (.only false) := by
  have answer : Q.Reg fun j => Answer (s (Q.π j)) :=
    (QCtx.Reg.zmod (.const 2)).prod (.words (ok.pbd sizes.m.bd) (ok.poly sizes.errWidth))
  have output := answer.prod (.pi (.fin (ok.poly ho)) .bool)
  have idle := ok.ext answer
  have call := HStg.guided (r := fun _ => 1) (tight := .only false) (rev := True) (P := fun _ _ => ⊤)
    (P' := fun _ _ => ⊤) ok (.of_small answer)
    (C := fun 𝓑 j _ => (𝓑.socket (a (Q.π j)) (o (Q.π j))).call (StepInput.word (t j)))
    (.once idle ha ho (StepInput.poly_word (idle.poly sizes.log) (idle.poly ha) ht.weaken) rfl)
  have held := ok.ext output
  have chosen : Poly (Q.on fun j => Answer (s (Q.π j)) × (Fin (o (Q.π j)) → Bool))
      fun p => (x p.1).answer (b (Q.π p.1)) p.2.1.2 :=
    poly_answer (sizes.le held.up) (held.poly hb) (held.poly ho) Poly.var.snd hH.weaken
  let found j (p : Answer (s (Q.π j)) × (Fin (o (Q.π j)) → Bool)) := (x j).answer (b (Q.π j)) p.2
  have write : QStg Q True ⊤ ⊤ fun j =>
      computing (found j) (found j) fun r => writes (fun p => (p.1 + r, p.2)) (·.1) := by
    refine .computing (R := ⊤) ok (.of_small output) (.of_small output) (.of_small answer) chosen chosen
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) ?_
    exact qStg_add (s := fun p => s (Q.π p.1)) (o := fun p => o (Q.π p.1))
      (P := fun p y => True ∧ (x p.1).answer (b (Q.π p.1)) y = p.2.1) idle output.weaken .var
  have written := (HStg.small (a := a) (o := o) (r := fun _ => 1) write).free (tight := .only false)
  exact (call.codes (fun _ _ _ => by simp [Codes.when]) fun _ _ _ => by simp [Codes.when]).seq written

end Ball.ListInput

/-- The parameters of Proposition 28.4, the width `b` of a place and the number `o` of output qubits of `𝒞₀`. -/
private structure WidePar : Type where
  (m β β₁ b o : ℕ)
  ε : ℚ
  pos : 1 ≤ m
  le : m ≤ β₁
  bits : leafCount ε ≤ β₁
  eps : SmallEps ε
  place : b ≤ o

namespace WidePar

/-- The numbers on which the registers depend. -/
private abbrev s (i : WidePar) : Size := ⟨i.m, i.ε, i.β₁, Step.errBits i.β₁ (i.m * i.β + 2)⟩

/-- What the program is given. -/
private abbrev told (i : WidePar) :=
  (UnaryNumber.mk i.m, UnaryNumber.mk i.β, UnaryNumber.mk i.β₁, i.ε, UnaryNumber.mk i.b, UnaryNumber.mk i.o)

/-- The number of qubits for a coset. -/
private abbrev a (i : WidePar) : ℕ := i.m * i.s.log

/-- The size. -/
private abbrev sz (i : WidePar) : ℕ := i.β + i.β₁ + i.o

private theorem short {Γ : WidePar → BinaryTree} : PBd ⟨WidePar, Γ, sz⟩ fun i => leafCount i.told :=
  (((PBd.const 6).mul .sz).add (.const 5)).of_le fun i => by
    have := i.le
    have := i.bits
    have := i.place
    simp only [leafCount_pair, leafCount_un_mk, sz] at *
    omega

/-- The circuit, for any circuit in the place of `𝒞₀°`. -/
private noncomputable abbrev calling (𝓑 : Plug) (i : WidePar) (x : ListInput i.s i.β) :=
  x.step.calling (x.choosing i.b (𝓑.socket i.a i.o)) fun _ w => ListInput.content w.1

private theorem sizes : Size.Polys (Tape.shown told sz) s := by
  have given : Poly (Tape.shown told sz) told := ⟨.inp, short⟩
  unpack given with hm hβ hβ₁ hε _rest
  refine ⟨hm, hε, hβ₁, ?_⟩
  simp only [Step.errBits]
  exact (polyU_logMod hβ₁).un_add ((hm.un_mul hβ).un_add (.const (UnaryNumber.mk _)))

private theorem spelt : Spelt (Tape.shown told sz)
    (fun i (_ : ListInput i.s i.β) (u : i.s.Regs × ListInput.Answer i.s × (Fin i.o → Bool)) =>
      qubits u.1.2 u.2.2 (u.1.1, u.2.1)) fun i => i.m * i.s.outWidth + i.o :=
  have given : Poly (Tape.shown told sz) told := ⟨.inp, short⟩
  spelt_qubits sizes.m sizes.outWidth given.snd.snd.snd.snd.snd
    (sizes.zero.fst.mk ((Poly.const 0).mk (.words_zero sizes.m sizes.errWidth)))
    (fun i _ (u : i.s.Regs × ListInput.Answer i.s × (Fin i.o → Bool)) => ((u.1.2, u.2.2), u.1.1, u.2.1))
    (fun _ _ _ _ same => by grind)
    (fun _ _ _ => Nat.add_le_add (Nat.le_add_right ..) (Nat.le_add_right ..))
    (fun h => h.share fun h => (h.fst.snd.mk h.snd.snd).mk (h.fst.fst.mk h.snd.fst))
    fun h => h.share fun h => (h.snd.fst.mk h.fst.fst).mk (h.snd.snd.mk h.fst.snd)

private theorem staged [HMode] [Among] [Extra] [Extra.Had] [Extra.Hosted] :
    let Γ := Tape.shown told sz
    (QCtx.of Γ).Ok ∧ HStg ((QCtx.of Γ).reg fun i => ListInput i.s i.β) False a o (fun _ => 23) (fun _ => 2)
      (fun _ => 1) (.when ⊤) (.when ⊤) (fun 𝓑 j => calling 𝓑 j.1 j.2.1) (.only false) := by
  intro Γ
  let Q := (QCtx.of Γ).reg fun i => ListInput i.s i.β
  have given : Poly Γ told := ⟨.inp, short⟩
  unpack given with hm hβ hβ₁ hε hb ho
  have ha : PolyU Γ a := sizes.m.un_mul sizes.log
  have fine := QCtx.Fine.of ((hβ.un_add hβ₁).un_add ho) short
  have ok : Q.Ok := fine.ok.ext (.of_le (hβ₁.bd.add hβ.bd) fun i x _ => by
    have data : leafCount x.gram + (leafCount x.c + leafCount i.ε) ≤ i.β₁ := x.bits
    have := x.short
    change leafCount x.gram + leafCount x.c + leafCount x.H ≤ i.β₁ + i.β
    omega)
  have input : Poly Q.all fun j => ((j.2.1.gram, j.2.1.c), j.2.1.H) := Poly.var.of_enc fun _ => rfl
  let F : Family Q := ⟨s, fun j => j.2.1.gram, fun j => j.2.1.c⟩
  have data : F.Polys := ⟨sizes, input.fst.fst, input.fst.snd⟩
  have answer : Q.Reg fun j => ListInput.Answer j.1.s :=
    (QCtx.Reg.zmod (.const 2)).prod (.words (ok.pbd sizes.m.bd) (ok.poly sizes.errWidth))
  have output := answer.prod (.pi (.fin (ok.poly ho)) .bool)
  have ok' := ok.ext (Small.words (ok.pbd sizes.m.bd) (ok.poly sizes.log))
  exact ⟨fine.ok, data.hStg_calling ok (fun j => j.2.1.valid j.1.pos j.1.eps.1 j.1.eps.2) (n := 3) output
    (V := fun 𝓑 j => j.2.1.choosing j.1.b (𝓑.socket j.1.a j.1.o)) (out := fun _ _ w => ListInput.content w.1)
    (ListInput.hStg_choosing ok' sizes hb ha ho input.snd.weaken .var)
    ((Poly.var.fst.fst.eq (.const 0)).ite' .none Poly.var.fst.snd.some)⟩

end WidePar

/-- Proposition 28.4, whole: the circuit is written out. -/
theorem wide_circuit {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), WideCircuit 𝒢 s.det C := by
  let _ := WithHad.mode
  let _ := Among.only WithHad.env
  let _ := WithHad.extra
  have := WithHad.had
  obtain ⟨T, poly, size, laid⟩ := HStg.exists_template words (.const 23) (C := WidePar.calling)
    WidePar.staged.1 WidePar.spelt WidePar.staged.2
  obtain ⟨c, small⟩ := size.exists_le
  obtain ⟨P, k, built⟩ := poly.exists_dtime WidePar.short
  refine ⟨P, max k c, fun G _ _ _ 𝒞₀ m β β₁ b ε => ?_⟩
  intro s pos eps wf coset
  refine ⟨fun place ⟨x⟩ => ?_, fun x further A σ ϱ short draw gram finds => ?_⟩
  · have sum : leafCount x.gram + (leafCount x.c + leafCount ε) ≤ β₁ := x.bits
    have rank : m ≤ _ := rows_le_leafCount x.gram
    obtain ⟨a, o, w, steps⟩ := 𝒞₀
    obtain rfl : a = _ := coset
    set 𝒞₀ : Common.QuantumCircuit G := ⟨_, o, w, steps⟩
    let i : WidePar := ⟨m, β, β₁, b, 𝒞₀.outputQubits, ε, pos, by omega, by omega, eps, place⟩
    have more {C} (le : C ≤ max k c) : (i.sz + 2) ^ C ≤ (i.sz + 2) ^ max k c := Nat.pow_le_pow_right (by omega) le
    have time := Nat.cast_le (α := ℝ).2 (more (le_max_left ..))
    refine (built i).mono time time ?_
    rintro _ rfl
    obtain ⟨calls, once, applies⟩ := laid i
    have balanced := once (by decide) ⟨x, (0, 0, fun _ => false), fun q =>
      Step.calling_counter (count := fun h : Fin 1 → ZMod 4 => h 0) (x.choosing_counter b)⟩
    refine ⟨(small i).trans (more (le_max_right ..)), calls, balanced,
      .along (fun _ => Equiv.prodAssoc ..) (applies G 𝒞₀ wf rfl rfl) fun x => ?_⟩
    have plugged := congr_arg_heq (fun 𝓢 : Socket 𝒞₀.inputQubits 𝒞₀.outputQubits => x.step.calling (x.choosing b 𝓢)
      fun _ w => ListInput.content w.1) (Plug.socket_single wf 𝒞₀.blank WithHad.env)
    exact (congrArg (Staged.Along _ _ · _) (eq_of_heq plugged)).mpr (x.step.along_calling ..)
  · let : Zero ((ListInput.Answer s × (Fin 𝒞₀.outputQubits → Bool)) × (Fin 1 → BitVec 𝒞₀.otherQubits)) :=
      ⟨((0, fun _ => false), fun _ => further)⟩
    have room : m * leafCount A + 2 ≤ m * β + 2 := by gcongr; exact le_of_add_le_left short
    obtain ⟨⟨_, c, posDef, bits⟩, H, small⟩ := x
    obtain rfl : _ = σ • H := gram
    let : Fintype 𝒞₀.socket.W := inferInstanceAs (Fintype (BitVec 𝒞₀.otherQubits))
    let : DecidableEq 𝒞₀.socket.W := inferInstanceAs (DecidableEq (BitVec 𝒞₀.otherQubits))
    have : Nonempty 𝒞₀.socket.W := ⟨𝒞₀.socket.zero⟩
    have call := StepInput.dilates (s := s) further wf id
    simp only [PMF.map_id] at call
    let q : Wide := ⟨m, A, H, c, σ, ϱ, ε, β₁, m * β + 2⟩
    let μ : q.Lister := fun t =>
      (𝒞₀.lawFrom (StepInput.holding 𝒞₀ further) (StepInput.word (s := s) t)).map (ListInput.points s b)
    have lists : q.Finds μ := fun t => by
      rw [PMF.pr_map]
      exact finds t
    have chooses := ListInput.dilates call b ⟨⟨_, c, posDef, bits⟩, H, small⟩
    let Qubits := (ListInput.Answer s × (Fin 𝒞₀.outputQubits → Bool)) × (Fin 1 → BitVec 𝒞₀.otherQubits)
    refine samples_staged q μ draw room lists Qubits _ _ chooses.unitary fun t => ?_
    exact Eq.mp (congrArg _ (chooses.law t).symm) (hasLaw_born (T := Qubits) (chooses.unitary t) _)

end QL
