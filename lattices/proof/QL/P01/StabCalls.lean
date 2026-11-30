/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.StabGiven
import QL.P01.Written.SlotLayout
import QL.P01.Ball.Written
import QL.Quantum.Stages.Rules.Forms
import QL.Poly.Tactic.Reuse.Unpack
import QL.Given.Interp.Coin
import QL.Comb.List.Blocks

/-! # Proposition 32.15 for circuits that are given: the template of Algorithm 32.14, with its measurements -/

namespace QL

open Crypto Crypto.Quantum Matrix Ket Staged Sieve F2 Common Stab Slotted

namespace Stab

variable {𝔤 : Type} [Gates 𝔤] [Gates.Matrices 𝔤]

section
variable {p : FindPar} {T j : ℕ} {𝒰 : Several p.a p.n 𝔤}

theorem FindPar.nsq_prep [Gates.Lawful 𝔤] (wf : (𝒰.circuit j).WellFormed) (x : Fin p.a → Bool) :
    nsq (fun y : _ × BitVec 𝒰.w => (p.prep 𝒰 x j).circuit.mat y ()) = 1 := by
  have read := funMatrix_isometry (f := (Prod.map Bits.ofBools id : _ × BitVec 𝒰.w → V p.n × _))
    ((Function.LeftInverse.injective (Bits.equivBools _).right_inv).prodMap Function.injective_id)
  let U : Matrix ((Fin p.n → Bool) × BitVec 𝒰.w) ((Fin p.n → Bool) × BitVec 𝒰.w) ℂ :=
    ((𝒰.circuit j).socket.circuit x).mat
  have state : (fun y : _ × BitVec 𝒰.w => (p.prep 𝒰 x j).circuit.mat y ()) =
      funMatrix (Prod.map Bits.ofBools id) *ᵥ (U *ᵥ ket (fun _ => false, 0)) := by
    change ((map _ ⨾ step U ⨾ map _).mat · ()) = _
    rw [mat_map_seq, mat_seq, mat_map, mulVec_mulVec, mulVec_single_one]
    rfl
  rw [state, nsq_mulVec_of_isometry _ read, nsq_mulVec_of_isometry U (wf.isUnitary x), nsq_ket]

theorem FindData.output [Gates.Lawful 𝔤] (wf : ∀ j, (𝒰.circuit j).WellFormed) (x : FindData 𝒰 T) :
    ∃ K, x.trial.HasLaw K ∧
    FindsGenerators (Elt.code _) K x.H (muBelow p.μ p.ℓ) (1 / 16 + ∑ j ∈ Finset.range p.ℓ, p.times j * x.δ j) := by
  have same g : x.Δ.act g = ((Stab.regular (Elt.code x.Γ.law)).beside _).act g :=
    (x.regular g).trans ((Action.Is.regular _).beside g)
  have near j (hj : j < p.ℓ) :
      (p.prep 𝒰 x.x j).Near (Stab.regular (Elt.code x.Γ.law)) (x.H ⊔ x.Γ.S (j + 1)) (x.δ j) := by
    obtain ⟨Ψ, hides, near⟩ := x.near j hj
    have lives : (p.prep 𝒰 x.x j).Lives (Z := BitVec 𝒰.w) id fun y => (p.prep 𝒰 x.x j).circuit.mat y () :=
      ⟨Function.injective_id, fun _ => rfl, fun _ z off => (off ⟨z, rfl⟩).elim⟩
    exact ⟨_, _, _, _, _, lives, FindPar.nsq_prep (wf j) _, Ψ,
      ⟨fun g hg => same g ▸ hides.one g hg, fun g hg => same g ▸ hides.zero g hg⟩, near⟩
  obtain ⟨K, law, found⟩ := find_output _ x.Γ.series near
  exact ⟨K, law, by simpa [FindPar.times, Finset.mul_sum, mul_assoc] using found⟩

/-- The code of a string is short. -/
theorem length_string_lt {m : ℕ} (le : m ≤ T + 1) (v : V m) : (bitsOf v).length < 8 * ((T + 2) * (T + 2)) := by
  have bit : ∀ b : ZMod 2, leafCount b ≤ 10 := by decide
  have short := leafCount_vector_le (f := v) fun _ => bit _
  have := length_bitsOf v
  nlinarith

end

/-- Parameters, a bound `T`, and a series for each member of a set of further objects. -/
structure FindTold : Type where
  p : FindPar
  T : ℕ
  ok : (Fin p.a → Bool) → Prop
  Γ : ∀ x : Subtype ok, p.Series T x.1
  some : Subtype ok
  bits : p.a ≤ T

namespace FindTold

open Rows SlotLayout QL.BinaryTree

variable (i : FindTold)

/-- `μ̄` -/
abbrev c : ℕ := muBar i.p.ℓ i.p.μ
/-- `μ_(<l+1)` -/
abbrev M (l : ℕ) : ℕ := muBelow i.p.μ l
/-- The number of slots of a round. -/
abbrev B : ℕ := i.p.times i.p.ℓ
/-- The bits of an entry of the output. -/
abbrev κ : ℕ := 8 * ((i.T + 2) * (i.T + 2))
/-- The bits that are read off a row. -/
abbrev b : ℕ := i.M i.p.ℓ * i.κ + i.κ

/-- The group and the maps of the series. -/
noncomputable def strings (x : Subtype i.ok) : Strings i.p.n := Strings.of (Elt.code (i.Γ x).law)
@[inherit_doc strings] noncomputable def maps (x : Subtype i.ok) (l : ℕ) (z : V (i.p.μ l)) : V i.p.n :=
  Elt.code _ ((i.Γ x).φ l z)

/-- The list in `μ_Σ` entries. -/
abbrev output (l : List (V i.p.n)) : List Bool := inCells i.κ (IntLat.slots (i.M i.p.ℓ) l)

/-- What is read of the list before the round `l`. -/
def listBits (l : ℕ) (𝓛 : List (V i.p.n)) : List Bool :=
  (List.range (min l 1)).flatMap fun _ => (enc 𝓛 ⫶ nil).pad i.b

/-- The outcomes of a round, in turn. -/
def outcome {m M : ℕ} (o₁ : Fin i.c → V m) (o : Fin M → Fin i.c → V m) (k : ℕ) : V m :=
  if h : k < i.c then o₁ ⟨k, h⟩
  else if h : (k - i.c) / i.c < M ∧ (k - i.c) % i.c < i.c then o ⟨_, h.1⟩ ⟨_, h.2⟩ else 0

variable {i} {l : ℕ}

theorem outcome_add {m M : ℕ} (o₁ : Fin i.c → V m) (o : Fin M → Fin i.c → V m) (u : Fin M) (k : Fin i.c) :
    i.outcome o₁ o (i.c + (u * i.c + k)) = o u k := by
  simp [outcome, Nat.add_comm (u * i.c), Nat.add_mul_div_right _ _ k.pos, Nat.div_eq_of_lt k.2, Nat.mod_eq_of_lt k.2]

theorem size_le {m : ℕ} (le : m ≤ i.T + 1) (v : V m) : 2 * (enc v).size ≤ i.κ :=
  (length_bitsOf v).ge.trans (length_string_lt le v)

theorem gens_le (hl : l < i.p.ℓ) : i.p.μ l + 1 ≤ i.T + 1 :=
  Nat.succ_le_succ ((le_muBelow hl).trans ((Nat.le_add_left ..).trans (i.Γ i.some).le.2))

theorem group_le : i.p.n ≤ i.b := by
  have := (i.Γ i.some).le.1
  dsimp only [b, κ]
  nlinarith

theorem parse_listBits (hl : l ≤ i.p.ℓ) {𝓛 : List (V i.p.n)} (short : 𝓛.length ≤ i.M l) :
    (parse (i.listBits l 𝓛)).hd = enc 𝓛 := by
  obtain rfl | pos := l.eq_zero_or_pos
  · obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 short)
    rfl
  have entries : leafCount 𝓛 ≤ 𝓛.length * (i.κ / 2) + 1 := leafCount_le_mul fun v _ => by
    have := size_le ((i.Γ i.some).le.1.trans i.T.le_succ) v
    change (enc v).size ≤ _
    omega
  have fewer : 𝓛.length * (i.κ / 2) ≤ i.M i.p.ℓ * (i.κ / 2) := Nat.mul_le_mul_right _ (short.trans (muBelow_mono hl))
  have half : i.M i.p.ℓ * (i.κ / 2) * 2 ≤ i.M i.p.ℓ * i.κ :=
    (mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  have wide : 4 ≤ i.κ := by dsimp only [κ]; nlinarith
  rw [listBits, min_eq_right pos, List.range_one, List.flatMap_singleton, parse_pad]
  · rfl
  · change 2 * (leafCount 𝓛 + 1) ≤ i.M i.p.ℓ * i.κ + i.κ + 1
    omega

theorem length_listBits (𝓛) : (i.listBits l 𝓛).length ≤ i.b := by
  simpa only [listBits, pad, one_mul] using! (List.length_flatMap_le_mul fun _ _ => by simp).trans
    (Nat.mul_le_mul_right i.b (List.length_range.trans_le (min_le_right l 1)))

/-- A round has a slot for each application of the given circuit and one for the new list. -/
theorem times_lt (hl : l < i.p.ℓ) : i.p.times l < i.B ∧ l * i.B + i.B ≤ i.p.ℓ * i.B :=
  have more : i.M l < i.M i.p.ℓ := (Nat.lt_add_of_pos_right ((i.Γ i.some).series.mu_pos l hl)).trans_le
    ((Finset.sum_range_succ ..).ge.trans (muBelow_mono hl))
  ⟨Nat.mul_lt_mul_of_pos_left (Nat.add_lt_add_left more _) (muBar_pos (i.Γ i.some).series.pos),
    (Nat.succ_mul ..).ge.trans (Nat.mul_le_mul_right _ hl)⟩

theorem succ_lt {M : ℕ} (u : Fin M) : u + 1 < 1 + M := by omega

theorem draw_lt {u k : ℕ} (hu : u < 1 + i.M l) (hk : k < i.c) : u * i.c + k < i.p.times l :=
  (Nat.add_lt_add_left hk _).trans_le ((Nat.succ_mul ..).ge.trans ((Nat.mul_le_mul_right _ hu).trans_eq (mul_comm ..)))

end FindTold

/-- Proof of 32.15: the list `𝓛_i` has at most `μ_(<i+1)` members. -/
theorem length_next_le {n m : ℕ} (S : Strings n) (φ : V m → V n) (𝓛 : List (V n)) (o : List (V (m + 1)))
    (B : List (List (V (m + 1)))) : (S.next φ 𝓛 (perpBasis _ o) B).length ≤ B.length + m := by
  rw [Strings.next, List.length_append]
  exact Nat.add_le_add ((List.length_filterMap_le ..).trans (List.length_zip.trans_le (min_le_right ..)))
    (length_bottom_le _)

abbrev findTold : Ctx := Tape.shown (fun i : FindTold => (UnaryNumber.mk i.T, i.p)) (·.T)

theorem findShort : PBd (Tape.bare FindTold.T) fun i => leafCount (UnaryNumber.mk i.T, i.p) := by
  refine ((pbd_series fun i : FindTold => i.Γ i.some).add (((PBd.const 2).mul .sz).add (.const 2))).of_le fun i => ?_
  change leafCount (UnaryNumber.mk i.T) + (leafCount i.p.toSeriesPar + leafCount (UnaryNumber.mk i.p.a)) ≤
    leafCount i.p.toSeriesPar + (2 * i.T + 2)
  size [i.bits]

/-- The further objects, the number of the round, and the list so far. -/
noncomputable abbrev soFar : QCtx :=
  (((QCtx.of findTold).ext (fun i => Fin i.p.a → Bool) FindTold.ok).round (·.p.ℓ)).ext (fun q => List (V q.1.1.p.n))
    fun q 𝓛 => 𝓛.length ≤ q.1.1.M q.2.1.n

/-- The parameters, the further objects, the number of the round and the list. -/
noncomputable abbrev toldOf (j : soFar.all.ι) : FindTold := j.1.1.1
@[inherit_doc toldOf] noncomputable abbrev objectsOf (j : soFar.all.ι) : Subtype (toldOf j).ok := j.1.1.2
@[inherit_doc toldOf] noncomputable abbrev roundOf (j : soFar.all.ι) : ℕ := j.1.2.1.n
@[inherit_doc toldOf] noncomputable abbrev listOf (j : soFar.all.ι) : List (V (toldOf j).p.n) := j.2.1

/-- The data so far and the number of a member of the list. -/
noncomputable abbrev draws : QCtx := soFar.round fun q => 1 + q.1.M q.2.1.n
/-- The data so far and the outcomes of the round. -/
noncomputable abbrev reads : QCtx :=
  (soFar.reg fun j => Fin (toldOf j).c → V ((toldOf j).p.μ (roundOf j) + 1)).reg
    fun j => Fin ((toldOf j.1).M (roundOf j.1)) → Fin (toldOf j.1).c → V ((toldOf j.1).p.μ (roundOf j.1) + 1)

/-- The further objects and the list so far. -/
noncomputable abbrev drawBits (j : draws.all.ι) : List Bool :=
  .ofFn (objectsOf j.1).1 ++ (toldOf j.1).listBits (roundOf j.1) (listOf j.1)

/-- Fourier sampling for a member of the list. -/
abbrev Draws (draw : draws.par.ι → Short) : Prop :=
  ∀ q, (draw q).Does (draws.π · = q) drawBits
    (fun j => let S := (toldOf j.1).strings (objectsOf j.1); map (0, ·) ⨾ estimate S.regular
      (S.lift ((toldOf j.1).maps (objectsOf j.1) (roundOf j.1)) ((S.one :: listOf j.1).getD j.2.1.n S.one)))
    (fun _ => enc) fun _ => enc

/-- The further objects, the outcomes and the list so far. -/
noncomputable def readBits (j : reads.all.ι) : List Bool := let i := toldOf j.1.1; .ofFn (objectsOf j.1.1).1 ++
  (((List.range (i.p.times (roundOf j.1.1))).flatMap fun k => (enc (i.outcome j.1.2.1 j.2.1 k)).pad i.b) ++
    i.listBits (roundOf j.1.1) (listOf j.1.1))

/-- The new list is computed from the outcomes. -/
noncomputable abbrev newList (j : reads.all.ι) := ((toldOf j.1.1).strings (objectsOf j.1.1)).reading
  ((toldOf j.1.1).maps (objectsOf j.1.1) _) (listOf j.1.1) j.1.2.1 j.2.1
@[inherit_doc newList] abbrev ReadOff (read : reads.par.ι → Short) : Prop :=
  ∀ q, (read q).Does (A := fun _ => Unit) (B := fun _ => Unit) (reads.π · = q) readBits (fun j => (newList j).circuit)
    (fun _ _ => .nil) fun j _ => enc ((newList j).out ()) ⫶ .nil

/-- The short circuits, the width of the rows, and the programs of the gates that move strings. -/
structure FindParts : Type where
  draw : draws.par.ι → Short
  read : reads.par.ι → Short
  n : FindTold → ℕ
  (pack clear copy out : FindTold → BinaryTree × ℕ)
  draw_le : ∀ q, (draw q).n ≤ n q.1.1
  read_le : ∀ q, (read q).n ≤ n q.1
  le : ∀ i, i.b ≤ n i
  drawn : Draws draw
  readOff : ReadOff read
  packs : ∀ i (y : Fin i.p.n → Bool),
    answer (pack i).1 (pack i).2 (.ofFn (padTo (n i) (.ofFn y))) = (enc (Bits.ofBools y)).prefixCode
  clears : ∀ i (y : Fin i.p.n → Bool),
    answer (clear i).1 (clear i).2 (.ofFn (padTo (n i) (enc (Bits.ofBools y)).prefixCode)) = .ofFn y
  copies : ∀ i (v : BinaryTree), 2 * v.size ≤ n i + 1 →
    answer (copy i).1 (copy i).2 (.ofFn (padTo (n i) v.prefixCode)) = v.hd.prefixCode
  puts : ∀ i 𝓛, 𝓛.length ≤ i.M i.p.ℓ → answer (out i).1 (out i).2 (i.listBits i.p.ℓ 𝓛) = i.output 𝓛

attribute [local irreducible] SlotLayout.Runs

namespace FindParts

open Rows SlotLayout FindTold

/-- The program of a gate and its number of steps are computed from the parameters. -/
structure Programmed (c : FindTold → BinaryTree × ℕ) : Prop where
  code : Poly findTold fun i => (c i).1
  fuel : PolyU findTold fun i => (c i).2

/-- All parts are computed from the parameters. -/
structure Polys (π : FindParts) : Prop where
  draw : Short.Polys _ π.draw
  read : Short.Polys _ π.read
  n : PolyU findTold π.n
  pack : Programmed π.pack
  clear : Programmed π.clear
  copy : Programmed π.copy
  out : Programmed π.out

/-- What is computed from the parameters alone. -/
structure Told : Prop where
  ok : (QCtx.of findTold).Ok
  objects : PolyU findTold (·.p.a)
  entry : PolyU findTold κ
  series : Computable ((QCtx.of findTold).ext (fun i => Fin i.p.a → Bool) FindTold.ok) (n := (·.p.n)) (μ := (·.p.μ))
    (fun j => Elt.code (j.1.Γ j.2).law) (·.p.ℓ) fun j => (j.1.Γ j.2).φ

theorem told : Told := by
  have all : Poly findTold fun i => (UnaryNumber.mk i.T, i.p) := ⟨.inp, findShort.via id .sz⟩
  unpack all with hT hp ha
  have ok := (QCtx.Fine.of hT all.2).ok
  have inputs : Small findTold (fun i => Fin i.p.a → Bool) FindTold.ok :=
    (QCtx.Reg.pi (Q := .of findTold) (.fin ha) .bool).mono fun _ _ _ => trivial
  have wide : PolyU findTold fun i => i.T + 2 := hT.un_add (.const (UnaryNumber.mk 2))
  exact ⟨ok, ha, (Poly.const (UnaryNumber.mk 8)).un_mul (wide.un_mul wide),
    computable (p := fun i : FindTold => i.p.toSeriesPar) (ok.ext inputs) hp hT .var (fun i => (i.Γ i.some).le)
      fun j => j.1.Γ j.2⟩

/-- The numbers of the layout are computed. -/
structure Numbers : Prop where
  entries : PolyU findTold fun i => i.M i.p.ℓ
  outcomes : PolyU findTold c
  block : PolyU findTold B
  front : PolyU findTold b
  slots : PolyU findTold fun i => i.p.ℓ * i.B

theorem numbers : Numbers := by
  obtain ⟨-, -, hκ, series⟩ := told
  have entries : PolyU findTold fun i => i.M i.p.ℓ := .muBelow series.mu series.len fun _ => le_rfl
  have hB : PolyU findTold B := series.muBar.un_mul ((Poly.const (UnaryNumber.mk 1)).un_add entries)
  exact ⟨entries, series.muBar, hB, (entries.un_mul hκ).un_add hκ, series.len.un_mul hB⟩

theorem listed_fast : Strings.FastOn soFar (n := (·.1.p.n)) (m := fun q => q.1.p.μ q.2.1.n)
    (fun j => (toldOf j).strings (objectsOf j)) fun j => (toldOf j).maps (objectsOf j) _ :=
  have level := told.series.level
  level.weaken ((level.reg.list (level.ok.pbd told.series.muBelow.bd)).mono fun _ _ h => ⟨h, fun _ _ => trivial⟩)

theorem poly_input {Δ : Ctx} {φ} {v : Δ.ι → List Bool} (le : Δ.Le findTold φ) (hv : Poly Δ v) :
    Poly Δ fun k => findTold.inp (φ k) ⫶ enc (padTo (φ k).p.a (v k)) :=
  have ⟨ok, ha, _, _⟩ := told
  PolyT.cons (PolyT.le ⟨.inp, ok.inp⟩ le) (Poly.of_ofFn' (ha.le le) (.list_pad (ha.le le) hv (.const false)))

theorem padTo_append {a} (x : Fin a → Bool) (l) : padTo a (.ofFn x ++ l) = x :=
  funext fun k => by simp [padTo, List.getElem?_append_left]

theorem exists_draw : ∃ S, Short.Polys _ S ∧ Draws S := by
  obtain ⟨ok, ha, -, -⟩ := told
  have hb := numbers.front
  have listed := listed_fast
  exact QCoded.exists_short (Q := draws) (c₀ := fun _ => enc) (c := fun _ => enc)
    (listed.weakenPar.lift (listed.member (listed.one.cons .var))).sampling
    ((ok.inp.weaken.add Poly.var.2).weaken.add Poly.var.2) (ha.bd.add hb.bd).weaken.weaken
    (bits := drawBits)
    (fun j => by simpa using length_listBits _)
    (read := fun q v => (((findTold.inp q.1.1 ⫶ enc (padTo q.1.1.p.a v)) ⫶ enc q.1.2.1) ⫶
      (BinaryTree.parse (v.drop q.1.1.p.a)).hd) ⫶ enc q.2.1)
    (fun le hv => PolyT.cons (PolyT.cons (PolyT.cons (poly_input (le.trans Ctx.Le.refl.ext.ext) hv)
      (Poly.var.weaken.le le))
      (Poly.list_drop_un (ha.weaken.weaken.le le) hv).val_parse.val_hd) (Poly.var.le le))
    fun j => by rw [padTo_append, List.drop_left' List.length_ofFn, parse_listBits j.1.1.2.2.le j.1.2.2]

/-- The tree in the block `k` after the further objects. -/
def value (i : FindTold) (v : List Bool) (k : ℕ) : BinaryTree := BinaryTree.parse ((v.drop i.p.a).drop (k * i.b))

/-- The input of the circuit for the new list. -/
noncomputable def readTree (q : reads.par.ι) (v : List Bool) : BinaryTree :=
  ((((findTold.inp q.1 ⫶ enc (padTo q.1.p.a v)) ⫶ enc q.2.1) ⫶ (value q.1 v (q.1.p.times q.2.1.n)).hd) ⫶
    enc fun k : Fin q.1.c => value q.1 v k) ⫶
      enc fun (u : Fin (q.1.M q.2.1.n)) (k : Fin q.1.c) => value q.1 v (q.1.c + (u * q.1.c + k))

theorem poly_readTree {Δ : Ctx} {φ} {v : Δ.ι → List Bool} (le : Δ.Le reads.par φ) (hv : Poly Δ v) :
    Poly Δ fun k => readTree (φ k) (v k) := by
  have valued {Δ : Ctx} {φ} {v : Δ.ι → List Bool} {k} (le : Δ.Le findTold φ) (hv : Poly Δ v) (hk : PolyU Δ k) :
      Poly Δ fun j => value (φ j) (v j) (k j) :=
    (Poly.list_drop_un (hk.un_mul (numbers.front.le le)) (.list_drop_un (told.objects.le le) hv)).val_parse
  have index {Δ : Ctx} {n} (hn : PolyU Δ n) : PolyU (Δ.ext (fun i => Fin (n i)) fun _ _ => True) fun p => p.2.1 :=
    .of_bd Poly.var.fin_val hn.bd.weaken.fin_val
  have base : Δ.Le findTold fun k => (φ k).1 := le.trans Ctx.Le.refl.ext
  have c : PolyU Δ fun k => (φ k).1.c := numbers.outcomes.le base
  have M : PolyU Δ fun k => (φ k).1.M (φ k).2.1.n := told.series.muBelow.le le
  have first : Poly Δ fun j (k : Fin (φ j).1.c) => value (φ j).1 (v j) k :=
    .lam (.fin c) (valued base.ext hv.weaken (index c))
  have others : Poly Δ fun j (u : Fin ((φ j).1.M (φ j).2.1.n)) (k : Fin (φ j).1.c) =>
      value (φ j).1 (v j) ((φ j).1.c + (u * (φ j).1.c + k)) :=
    .lam (.fin M) (.lam (.fin c.weaken) (valued base.ext.ext hv.weaken.weaken
      (c.weaken.weaken.un_add (((index M).weaken.un_mul c.weaken.weaken).un_add (index c.weaken)))))
  exact PolyT.cons (PolyT.cons (PolyT.cons (PolyT.cons (poly_input base hv) (Poly.var.le le))
    (valued base hv (c.un_mul ((Poly.const (UnaryNumber.mk 1)).un_add M))).val_hd) first) others

theorem readTree_bits (j : reads.all.ι) : readTree (reads.π j) (readBits j) = reads.all.inp j := by
  obtain ⟨⟨⟨⟨⟨i, x⟩, l⟩, 𝓛⟩, o₁⟩, o⟩ := j
  have tabled {n} {α β : Type} [Enc α] [Enc β] {f : Fin n → α} {g : Fin n → β} (same : ∀ k, enc (f k) = enc (g k)) :
      enc f = enc g := (enc_eq_list _).trans (.trans (congrArg _ (by
        simp only [List.map_map]; exact List.map_congr_left fun k _ => congrArg (_ ⫶ ·) (same k))) (enc_eq_list _).symm)
  have found {k} (lt : k < i.p.times l.1.n) :=
    BinaryTree.parse_drop (v := fun k => enc (i.outcome o₁.1 o.1 k)) (b := i.b) lt
    ((size_le (gens_le l.2) _).trans (Nat.le_succ_of_le (Nat.le_add_left ..))) (i.listBits l.1.n 𝓛.1)
  let bits := readBits ⟨⟨⟨⟨⟨i, x⟩, l⟩, 𝓛⟩, o₁⟩, o⟩
  have block k : value i bits k = _ :=
    congrArg (BinaryTree.parse <| List.drop (k * i.b) ·) (List.drop_left' List.length_ofFn)
  have list : (value i bits (i.p.times l.1.n)).hd = enc 𝓛.1 := (congrArg BinaryTree.hd ((block _).trans (congrArg _
    (List.drop_left' (by simp [List.length_flatMap, BinaryTree.pad]))))).trans (parse_listBits l.2.le 𝓛.2)
  have first (k : Fin i.c) : value i bits k = enc (o₁.1 k) := (block _).trans
    ((found (by simpa using draw_lt (u := 0) (by omega) k.2)).trans (congrArg enc (dite_eq_left k.2)))
  have others (u : Fin (i.M l.1.n)) (k : Fin i.c) : value i bits (i.c + (u * i.c + k)) = enc (o.1 u k) :=
    (block _).trans ((found (by
      simpa [add_mul, add_assoc] using draw_lt (u := 1 + u) (Nat.add_lt_add_left u.2 _) k.2)).trans
      (congrArg enc (outcome_add ..)))
  exact congrArg₂ BinaryTree.cons
    (congrArg₂ BinaryTree.cons (congrArg₂ BinaryTree.cons (congrArg (fun y => (_ ⫶ enc y) ⫶ _)
    (padTo_append x.1 _)) list) (tabled first)) (tabled fun u => tabled (others u))

theorem exists_read : ∃ S, Short.Polys _ S ∧ ReadOff S := by
  obtain ⟨ok, ha, -, series⟩ := told
  have hb := numbers.front.bd
  have listed := listed_fast
  have below := series.muBelow
  have outcomes : PolyU soFar.par fun q => q.1.c := series.muBar.weaken
  have values : soFar.Reg fun j => Fin (toldOf j).c → V ((toldOf j).p.μ (roundOf j) + 1) :=
    .pi (.fin (listed.ok.poly outcomes)) (.bits (listed.ok.pbd listed.gens.un_succ.bd))
  have held := (listed.weaken values).weaken
    (QCtx.Reg.pi (Q := soFar.reg _) (.fin ((listed.weaken values).ok.poly below)) values.weaken)
  have times : PolyU soFar.par fun q => q.1.p.times q.2.1.n :=
    outcomes.un_mul ((Poly.const (UnaryNumber.mk 1)).un_add below)
  have coded := qCoded_reading (Q := reads) (t := fun j => listOf j.1.1) (o₁ := fun j => j.1.2.1) (o := fun j => j.2.1)
    held outcomes below Poly.var.weaken.weaken Poly.var.weaken .var
  exact coded.exists_short (ok.inp.weaken.add Poly.var.2) (ha.bd.weaken.add ((times.bd.mul hb.weaken).add hb.weaken))
    (fun j => by simpa [readBits, List.length_flatMap, BinaryTree.pad] using length_listBits _) poly_readTree
      readTree_bits

/-- The rows are as wide as all short circuits; then the four gates that move strings are programmed. -/
theorem exists_polys : ∃ π : FindParts, π.Polys := by
  obtain ⟨ok, ha, hκ, series⟩ := told
  obtain ⟨entries, -, -, hb, -⟩ := numbers
  obtain ⟨draw, drawPolys, drawn⟩ := exists_draw
  obtain ⟨read, readPolys, readOff⟩ := exists_read
  have below := series.muBelow
  have rounds : Small findTold (fun _ => UnaryNumber) fun i l => l.n < i.p.ℓ :=
    (Small.un series.len.bd).mono fun _ _ => le_of_lt
  obtain ⟨_, h₀, le₀⟩ := drawPolys.n.bd.of_ext
    ((Small.un ((PBd.const 1).add below.bd)).mono fun _ _ => le_of_lt)
  obtain ⟨_, h₁, le₁⟩ := (h₀.add readPolys.n.bd).of_ext rounds
  obtain ⟨n, hn, le⟩ := ok.unary _ (h₁.add hb.bd)
  have wide i : i.b ≤ n i := (Nat.le_add_left ..).trans (le i)
  have group i (v : V i.p.n) : 2 * (enc v).size ≤ n i + 1 := (size_le ((i.Γ i.some).le.1.trans i.T.le_succ) v).trans
    (((Nat.le_add_left ..).trans (wide i)).trans (Nat.le_succ _))
  have narrow i : i.p.n ≤ n i := group_le.trans (wide i)
  have strings : PolyU findTold (·.p.n) := series.coded.len
  obtain ⟨c₁, f₁, hc₁, hf₁, packs⟩ := exists_code ok.unary ok.inp (T := fun i => Fin i.p.n → Bool)
    (x := fun i y => .ofFn (padTo (n i) (.ofFn y))) (y := fun _ y => (enc (Bits.ofBools y)).prefixCode) hn.bd (by simp)
    fun le hx => by
      have bits : Poly _ fun k : Σ i : FindTold, Fin i.p.n → Bool => k.2 := (Poly.of_ofFn' (strings.le le)
        (.list_pad (strings.le le) hx (.const false))).congr fun k =>
          funext fun p => by simp [padTo, p.2.trans_le (narrow _)]
      exact Poly.val_prefixCode (Poly.enc (.lam (.fin (strings.le le)) (by poly [Bits.ofBools])))
  obtain ⟨c₂, f₂, hc₂, hf₂, clears⟩ := exists_code ok.unary ok.inp (T := fun i => Fin i.p.n → Bool)
    (x := fun i y => .ofFn (padTo (n i) (enc (Bits.ofBools y)).prefixCode)) (y := fun _ y => .ofFn y) hn.bd (by simp)
    fun le hx => by
      have word : Poly _ fun k : Σ i : FindTold, Fin i.p.n → Bool => Bits.ofBools k.2 :=
        hx.val_parse.of_enc fun k => parse_ofFn (group ..)
      have wide := strings.le le
      have bools : Poly _ fun k : Σ i : FindTold, Fin i.p.n → Bool => (Bits.ofBools k.2).toBools :=
        .lam (.fin wide) ((word.weaken.app .var).eq (.const 1)).decide
      exact bools.ofFn_fun.congr fun k => congrArg _ ((Bits.equivBools _).right_inv _)
  obtain ⟨c₃, f₃, hc₃, hf₃, copies⟩ :=
    exists_code ok.unary ok.inp (T := fun i => {v : BinaryTree // 2 * v.size ≤ n i + 1})
    (x := fun i v => .ofFn (padTo (n i) v.1.prefixCode)) (y := fun _ v => v.1.hd.prefixCode) hn.bd (by simp)
    fun _ hx => (hx.val_parse.congr fun k => parse_ofFn k.2.2).val_hd.val_prefixCode
  obtain ⟨c₄, f₄, hc₄, hf₄, puts⟩ := exists_code ok.unary ok.inp
    (T := fun i => {𝓛 : List (V i.p.n) // 𝓛.length ≤ i.M i.p.ℓ}) (x := fun i 𝓛 => i.listBits i.p.ℓ 𝓛)
    (y := fun i 𝓛 => i.output 𝓛) hb.bd (fun _ _ => length_listBits _) fun le hx => IntLat.poly_inCells_slots
      (entries.le le) (hκ.le le) (hx.val_parse.val_hd.of_enc fun k => parse_listBits le_rfl k.2.2)
  exact ⟨⟨draw, read, n, fun i => (c₁ i, f₁ i), fun i => (c₂ i, f₂ i), fun i => (c₃ i, f₃ i), fun i => (c₄ i, f₄ i),
    fun q => (le₀ _ _ q.2.2).trans (le_of_add_le_left ((le₁ _ _ q.1.2.2).trans (le_of_add_le_left (le _)))),
    fun q => le_of_add_le_right ((le₁ _ _ q.2.2).trans (le_of_add_le_left (le _))), wide, drawn, readOff, packs, clears,
    fun i v h => copies i ⟨v, h⟩, fun i 𝓛 h => puts i ⟨𝓛, h⟩⟩, drawPolys, readPolys, hn,
    ⟨hc₁, hf₁⟩, ⟨hc₂, hf₂⟩, ⟨hc₃, hf₃⟩, ⟨hc₄, hf₄⟩⟩

variable (π : FindParts) (i : FindTold)

/-- The input and the output, and a slot for each application of a given circuit and for each new list. -/
abbrev rows : Rows := ⟨i.p.a + i.M i.p.ℓ * i.κ, i.p.ℓ * i.B, π.n i⟩

/-- The wires of the further objects, and those of the list before the round `l`. -/
def objects : List (π.rows i).Wire := .ofFn (.inl ∘ Fin.castLE (Nat.le_add_right ..))
@[inherit_doc objects] def listed (l : ℕ) : List (π.rows i).Wire :=
  rowPrefixes (π.le i) (l * i.B - 1) (min l 1) true

/-- The `μ̄` applications for the member `u` of the list that begins with the neutral element. -/
noncomputable def drawing {l u : ℕ} (hl : l < i.p.ℓ) (hu : u < 1 + i.M l) :
    List (Option (Fin (π.rows i).r) × Circ (π.rows i).Wire) :=
  (List.finRange i.c).map fun k : Fin i.c =>
    let slot : Fin (π.rows i).r := ⟨l * i.B + (u * i.c + k),
      (Nat.add_lt_add_left ((draw_lt hu k.2).trans (times_lt hl).1) _).trans_le (times_lt hl).2⟩
    (some slot, afterCall (π.draw ⟨⟨i, ⟨l⟩, hl⟩, ⟨u⟩, hu⟩) (π.draw_le _) slot (π.objects i ++ π.listed i l) (π.pack i)
      (π.clear i) (π.copy i))

/-- The new list is computed in the last slot of the round. -/
noncomputable def reading {l : ℕ} (hl : l < i.p.ℓ) : Circ (π.rows i).Wire :=
  onSlot (π.read ⟨i, ⟨l⟩, hl⟩) (π.read_le _)
    ⟨(l + 1) * i.B - 1, by have := times_lt hl; rw [add_mul]; dsimp only; omega⟩
    (π.objects i ++ (rowPrefixes (π.le i) (l * i.B) (i.p.times l) false ++ π.listed i l))

/-- All rounds. -/
noncomputable def items : List (Option (Fin (π.rows i).r) × Circ (π.rows i).Wire) :=
  (List.finRange i.p.ℓ).flatMap fun l : Fin i.p.ℓ => π.drawing i l.2 (Nat.add_pos_left one_pos _) ++
    (((List.finRange (i.M l)).flatMap fun u : Fin (i.M l) => π.drawing i l.2 (succ_lt u)) ++
      [(none, π.reading i l.2)])

/-- The gate that writes the output. -/
abbrev last : Gate (π.rows i).Wire := outputGate (π.out i) (π.listed i i.p.ℓ) le_rfl

/-- Enough ancillas for all gates. -/
noncomputable def spare : ℕ := Circ.anc (π.last i :: (π.items i).flatMap (·.2))

theorem le_spare {γ} (h : γ ∈ π.last i :: (π.items i).flatMap (·.2)) : Circ.anc [γ] ≤ π.spare i := Circ.anc_le_of_mem h

attribute [local irreducible] spare

/-- The qubits of the template. -/
noncomputable abbrev layout : SlotLayout := ⟨π.rows i, π.spare i⟩

variable {𝒢 : GateSet} (W : 𝒢.Wording)

/-- The operations for a list of items. -/
noncomputable abbrev ops (l : List (Option (Fin (π.rows i).r) × Circ (π.rows i).Wire)) :=
  l.flatMap (item (D := π.layout i) W (Nat.le_add_right ..) (group_le.trans (π.le i)))

/-- The circuit with its measurements. -/
noncomputable abbrev circuit := π.ops i W (π.items i) ++ (gates (D := π.layout i) W [π.last i]).map .inl

variable {π i W} {l : ℕ}

theorem early_listed (hl : l ≤ i.p.ℓ) : ∀ w ∈ π.listed i l, ¬Early 0 w ∧ Early (l * i.B) w := by
  obtain rfl | pos := l.eq_zero_or_pos
  · simp [listed, rowPrefixes]
  have := (times_lt (i := i) (pos.trans_le hl)).1
  have sum : l * i.B - 1 + min l 1 = l * i.B := by rw [min_eq_right pos]; exact Nat.sub_add_cancel (by nlinarith)
  exact fun w hw => (mem_rowPrefixes (sum.trans_le (Nat.mul_le_mul_right _ hl)) w hw).imp_right (·.mono sum.le)

theorem early_objects {s} : ∀ w ∈ π.objects i, Early s w := List.forall_mem_ofFn_iff.2 fun _ => trivial

theorem early_reading (hl : l < i.p.ℓ) :
    ∀ w ∈ π.objects i ++ (rowPrefixes (π.le i) (l * i.B) (i.p.times l) false ++ π.listed i l),
      Early (l * i.B + i.p.times l) w := by
  have := times_lt hl
  simp only [List.forall_mem_append]
  exact ⟨early_objects, fun w hw => (mem_rowPrefixes (by dsimp only; omega) w hw).2,
    fun w hw => (early_listed hl.le w hw).2.mono (Nat.le_add_right ..)⟩

theorem wf_last : (π.last i).WF := wf_outputGate fun w hw => (early_listed le_rfl w hw).1

theorem wf_items : ∀ x ∈ π.items i, x.2.WF := by
  have drawn {l u} (hl : l < i.p.ℓ) (hu) : ∀ x ∈ π.drawing i (u := u) hl hu, x.2.WF :=
    List.forall_mem_map.2 fun k _ => by
      simpa [afterCall, wf_addRow] using wf_onSlot (List.forall_mem_append.2 ⟨early_objects, fun w hw =>
        (early_listed hl.le w hw).2.mono (Nat.le_add_right ..)⟩) (π.drawn _).wf
  simp only [items, List.forall_mem_flatMap, List.forall_mem_append, List.forall_mem_singleton]
  refine fun l _ => ⟨drawn _ _, fun _ _ => drawn _ _, wf_onSlot (fun w hw => (early_reading l.2 w hw).mono ?_)
    (π.readOff _).wf⟩
  have := times_lt l.2
  simp only [add_mul]
  omega

theorem poly_objects : Poly findTold π.objects := .ofFn_fun (.lam (.fin told.objects) Poly.var.fin_castLE.inl)

section
variable {Δ : Ctx} {φ : Δ.ι → FindTold} {l u : Δ.ι → ℕ} (le : Δ.Le findTold φ) (hl : PolyU Δ l)
include le hl

theorem poly_listed : Poly Δ fun k => π.listed (φ k) (l k) := by
  obtain ⟨-, -, hB, hb, hr⟩ := numbers
  have block : PolyU Δ fun k => (φ k).B := hB.le le
  exact poly_rowPrefixes (hb.le le) (hr.le le) (by poly) (by poly) true

variable (objects : Poly Δ fun k => π.objects (φ k)) (listed : Poly Δ fun k => π.listed (φ k) (l k))
include objects listed

theorem Polys.drawing (h : π.Polys) (hu : PolyU Δ u) {lt : ∀ k, l k < (φ k).p.ℓ}
    {lt' : ∀ k, u k < 1 + (φ k).M (l k)} : Poly Δ fun k => π.drawing (φ k) (lt k) (lt' k) := by
  obtain ⟨-, hc, hB, -, -⟩ := numbers
  have drawn := h.draw.le ((le.cut hl lt).cut hu lt')
  refine drawn.gates.share fun gates => ?_
  let Δ₁ := Δ.ext _ fun k C => C = (π.draw ⟨⟨φ k, ⟨l k⟩, lt k⟩, ⟨u k⟩, lt' k⟩).gates
  let Δ' := Δ₁.ext (fun k => Fin (φ k.1).c) fun k x => x ∈ List.finRange (φ k.1).c
  let slot (q : Δ'.ι) : Fin (π.rows (φ q.1.1)).r := ⟨l q.1.1 * (φ q.1.1).B + (u q.1.1 * (φ q.1.1).c + q.2.1),
    (Nat.add_lt_add_left ((draw_lt (lt' _) q.2.1.2).trans (times_lt (lt _)).1) _).trans_le (times_lt (lt _)).2⟩
  have number : Poly Δ' slot := ((hl.un_mul (hB.le le)).toPoly.weaken.weaken.nat_add
    ((hu.un_mul (hc.le le)).toPoly.weaken.weaken.nat_add Poly.var.fin_val)).fin_mk
  have more : Δ'.Le findTold fun q => φ q.1.1 := le.ext.ext
  have addRow {c} (hc : Programmed c) := poly_addRow (R := fun q : Δ'.ι => π.rows (φ q.1.1)) number
    (h.n.le more) (hc.code.le more) (hc.fuel.le more)
  have short := poly_onSlot (R := fun q : Δ'.ι => π.rows (φ q.1.1)) number (le := fun _ => π.draw_le _)
    ⟨drawn.n.weaken.weaken, gates.weaken, drawn.code.weaken.weaken, drawn.fuel.weaken.weaken⟩
    (objects.weaken.weaken.list_append listed.weaken.weaken)
  exact (Poly.list_finRange (hc.le le.ext)).list_map (number.some.mk ((((addRow h.pack true).cons
    ((addRow h.clear false).cons .nil)).list_append short).list_append
      ((addRow h.copy false).cons .nil)))

theorem Polys.reading (h : π.Polys) {lt : ∀ k, l k < (φ k).p.ℓ} : Poly Δ fun k => π.reading (φ k) (lt k) := by
  obtain ⟨-, hc, hB, hb, hr⟩ := numbers
  have block : PolyU Δ fun k => (φ k).B := hB.le le
  have below : PolyU Δ fun k => (φ k).M (l k) := (told.series.muBelow.le (le.cut hl lt) :)
  exact poly_onSlot (R := fun k => π.rows (φ k)) (Poly.fin_mk (PolyU.toPoly (by poly))) (h.read.le (le.cut hl lt))
    (objects.list_append (.list_append (poly_rowPrefixes (hb.le le) (hr.le le) (hl.un_mul block)
      ((hc.le le).un_mul ((Poly.const (UnaryNumber.mk 1)).un_add below)) false) listed))

theorem Polys.round (h : π.Polys) {lt : ∀ k, l k < (φ k).p.ℓ} :
    Poly Δ fun k => π.drawing (φ k) (lt k) (Nat.add_pos_left one_pos _) ++
      (((List.finRange ((φ k).M (l k))).flatMap fun u : Fin ((φ k).M (l k)) => π.drawing (φ k) (lt k) (succ_lt u)) ++
        [(none, π.reading (φ k) (lt k))]) :=
  have below : PolyU Δ fun k => (φ k).M (l k) := (told.series.muBelow.le (le.cut hl lt) :)
  (h.drawing le hl objects listed (.const _)).list_append (.list_append
    ((Poly.list_finRange below).list_flatMap (h.drawing le.ext hl.weaken objects.weaken listed.weaken
      (PolyU.of_bd Poly.var.fin_val below.bd.weaken.fin_val).un_succ))
    ((Poly.none.mk (h.reading le hl objects listed)).cons .nil))

end

theorem Polys.items (h : π.Polys) : Poly findTold π.items := by
  have series := told.series
  refine (poly_objects (π := π)).share fun objects => ?_
  let Δ := (findTold.ext _ fun i x => x = π.objects i).ext (fun p => Fin p.1.p.ℓ) fun p l => l ∈ List.finRange p.1.p.ℓ
  have le : Δ.Le findTold fun q => q.1.1 := Ctx.Le.refl.ext.ext
  have round : PolyU Δ fun q => q.2.1 := .of_bd Poly.var.fin_val series.len.bd.weaken.weaken.fin_val
  refine (Poly.list_finRange series.len.weaken).list_flatMap ((poly_listed (π := π) le round).share fun listed => ?_)
  exact h.round le.ext round.weaken objects.weaken⁺ listed

theorem Polys.last (h : π.Polys) : Poly findTold π.last := by
  obtain ⟨-, ha, hκ, series⟩ := told
  have outs : Poly findTold fun i => List.ofFn
      (.inl ∘ Fin.castLE le_rfl ∘ Fin.natAdd i.p.a : Fin (i.M i.p.ℓ * i.κ) → (π.rows i).Wire) :=
    .ofFn_fun (.lam (.fin (numbers.entries.un_mul hκ)) (Poly.inl (.of_enc (ha.toPoly.weaken.nat_add Poly.var.fin_val)
      fun _ => rfl)))
  exact .gate_xor h.out.code h.out.fuel (poly_listed .refl series.len) outs

/-- The steps are written from the items and the number of ancillas. -/
theorem Polys.steps {table} (known : W.table = table) (h : π.Polys) {Δ : Ctx} {φ : Δ.ι → FindTold}
    (le : Δ.Le findTold φ) (items : Poly Δ fun k => π.items (φ k)) (hA : PolyU Δ fun k => π.spare (φ k)) :
    Poly Δ fun k => (template (π.circuit (φ k) W), π.circuit (φ k) W) := by
  obtain ⟨-, ha, hκ, series⟩ := told
  have hh : PolyU Δ fun k => (φ k).p.a + (φ k).M (φ k).p.ℓ * (φ k).κ := (ha.un_add (numbers.entries.un_mul hκ)).le le
  have hr : PolyU Δ fun k => (φ k).p.ℓ * (φ k).B := numbers.slots.le le
  have hn : PolyU Δ fun k => π.n (φ k) := h.n.le le
  have rounds := poly_items known (Γ := Δ) (D := fun k => π.layout (φ k)) hh hr hn hA (ha.le le)
    (series.coded.len.le le)
    (le := fun _ => Nat.le_add_right ..) (le' := fun k => group_le.trans (π.le (φ k))) items fun _ => wf_items
  have single k : Circ.WF [π.last (φ k)] := List.forall_mem_singleton.2 wf_last
  have output := poly_gates known (Γ := Δ) (D := fun k => π.layout (φ k)) hh hr hn hA (C := fun k => [π.last (φ k)])
    ((h.last.le le).cons .nil) single
  have all : Poly Δ fun k => π.circuit (φ k) W := rounds.list_append output
  refine all.share fun all => .mk ?_ all
  exact poly_template (Γ := Δ.ext _ fun k L => L = π.circuit (φ k) W) (D := fun p => π.layout (φ p.1))
    (l := fun p => π.circuit (φ p.1) W) hh.weaken hr.weaken hn.weaken hA.weaken all

/-- Proposition 32.15, the further operations and qubits: the template is computed in polynomial time, the gates and
the number of ancillas once, and its size is polynomial. -/
theorem Polys.circuit {table} (known : W.table = table) (h : π.Polys) :
    (Poly findTold fun i => template (π.circuit i W)) ∧
    PBd findTold fun i => 2 * ((π.layout i).u + 1) + i.p.ℓ * i.B + (π.circuit i W).length := by
  have ancillas {Δ : Ctx} {φ : Δ.ι → FindTold} (le : Δ.Le findTold φ) (items : Poly Δ fun k => π.items (φ k)) :
      PolyU Δ fun k => π.spare (φ k) := by
    have gates : Poly Δ fun k => π.last (φ k) :: (π.items (φ k)).flatMap (·.2) :=
      (h.last.le le).cons (items.list_flatMap (f := fun _ x => x.2) Poly.var.snd)
    unfold spare
    exact gates.circ_anc
  have both : Poly findTold fun i => (template (π.circuit i W), π.circuit i W) := h.items.share fun items =>
    (ancillas Ctx.Le.refl.ext items).share fun hA => h.steps known Ctx.Le.refl.ext.ext items.weaken hA
  have qubits : PolyU findTold fun i => (π.layout i).u := polyU_u (Γ := findTold) (D := π.layout)
    (told.objects.un_add (numbers.entries.un_mul told.entry)) numbers.slots h.n (ancillas .refl h.items)
  have count : PBd findTold fun i => (π.circuit i W).length := .length both.snd
  exact ⟨both.fst, (((PBd.const 2).mul (qubits.bd.add (.const 1))).add numbers.slots.bd).add count⟩

/-! ### The circuit carries out Algorithm 32.14 -/

attribute [local irreducible] strings maps

variable {G : Type} [Gates G] [Gates.Matrices G] {𝒰 : Several i.p.a i.p.n G}

/-- The wires hold the further objects and the list `𝓛_l`, which is not uncomputed (proof of 32.15). -/
def Holds (π : FindParts) (x : Subtype i.ok) (l : ℕ) (𝓛 : List (V i.p.n)) (z : (π.rows i).Wire → Bool) : Prop :=
  𝓛.length ≤ i.M l ∧ (π.objects i).map z = .ofFn x.1 ∧ (π.listed i l).map z = i.listBits l 𝓛

theorem below_holds (hl : l ≤ i.p.ℓ) {x : Subtype i.ok} {𝓛} : Below (l * i.B) (π.Holds x l 𝓛) := fun _ _ same =>
  And.imp_right (And.imp (List.map_congr_left fun w hw => same w (early_objects w hw)).symm.trans
    (List.map_congr_left fun w hw => same w (early_listed hl w hw).2).symm.trans)

/-- In the round `l` the first `μ̄ (1 + μ_(<l+1))` registers are used. -/
abbrev Runs (π : FindParts) (W : 𝒢.Wording) (𝒰 : Several i.p.a i.p.n G)
    (l : List (Option (Fin (π.rows i).r) × Circ (π.rows i).Wire)) (s s' : ℕ) {X Y : Type} (R : X → Trial Y)
    (P : X → ((π.rows i).Wire → Bool) → Prop) (P' : X → Y → ((π.rows i).Wire → Bool) → Prop) : Prop :=
  SlotLayout.Runs (D := π.layout i) 𝒰 (· / i.B) (fun k => k % i.B < i.p.times (k / i.B)) (π.ops i W l) s s' R P P'

theorem room {x} (hx : x ∈ π.items i) : ∀ γ ∈ x.2, Circ.anc [γ] ≤ (π.layout i).A := fun _ hγ =>
  π.le_spare i (.tail _ (List.mem_flatMap.2 ⟨x, hx, hγ⟩))

/-- Algorithm 32.14, item 1, for one `g`: `μ̄` applications, each followed by Fourier sampling; an empty entry of the
list counts as `g = 1`. -/
theorem runs_drawing {u : ℕ} (hl : l < i.p.ℓ) (hu : u < 1 + i.M l) (among : π.drawing i hl hu ⊆ π.items i)
    {s s' : ℕ} (start : l * i.B + u * i.c = s) (stop : s + i.c * 1 = s') : π.Runs W 𝒰 (π.drawing i hl hu) s s'
      (fun y : Subtype i.ok × List (V i.p.n) => (i.strings y.1).outcomes i.c (i.p.prep 𝒰 y.1.1 l) (i.maps y.1 l)
        (((i.strings y.1).one :: y.2).getD u (i.strings y.1).one)) (fun y => π.Holds y.1 l y.2)
      fun y o z => π.Holds y.1 l y.2 z ∧ ∀ k : Fin i.c, Rows.Spells (s + k.1) false (enc (o k)) z := by
  subst start stop
  have group := (i.Γ i.some).le.1.trans i.T.le_succ
  have wide : i.κ + i.κ ≤ π.n i := le_trans (Nat.add_le_add_right (Nat.le_mul_of_pos_left _
    (((i.Γ i.some).series.mu_pos l hl).trans (le_muBelow hl))) _) (π.le i)
  have both (t : V (i.p.μ l + 1) × V i.p.n) : 2 * leafCount t ≤ π.n i + 1 := by
    have := size_le (gens_le hl) t.1
    have := size_le group t.2
    change 2 * ((enc t.1).size + (enc t.2).size) ≤ _
    omega
  rw [Runs, ops, drawing, List.flatMap_map]
  refine SlotLayout.Runs.each (D := π.layout i) (d := 1) (s := l * i.B + u * i.c)
    (P := fun y : Subtype i.ok × _ => π.Holds y.1 l y.2)
    (R := fun y _ => (i.strings y.1).sample (i.p.prep 𝒰 y.1.1 l)
      ((i.strings y.1).lift (i.maps y.1 l) (((i.strings y.1).one :: y.2).getD u (i.strings y.1).one)))
    (P' := fun _ k (y : V (i.p.μ l + 1)) => Rows.Spells (l * i.B + u * i.c + k) false (enc y)) (fun k => ?_)
    (fun y => (below_holds (π := π) (x := y.1) (𝓛 := y.2) hl.le).mono (Nat.le_add_right ..))
    fun _ _ _ => below_spells (by omega)
  have inside := (draw_lt hu k.2).trans (times_lt hl).1
  have block : (l * i.B + (u * i.c + k)) / i.B = l := by
    rw [add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt inside), Nat.div_eq_of_lt inside, zero_add]
  let Z := {y : Subtype i.ok × List (V i.p.n) // y.2.length ≤ i.M l}
  have one := SlotLayout.Runs.sample (D := π.layout i) (W := W) (𝒰 := 𝒰) (which := (· / i.B))
    (used := fun k => k % i.B < i.p.times (k / i.B)) (s := l * i.B + u * i.c + k * 1)
    (s' := l * i.B + u * i.c + (k + 1) * 1) (k := ⟨l * i.B + (u * i.c + k),
      (Nat.add_lt_add_left inside _).trans_le (times_lt hl).2⟩) (by dsimp only; omega) (by dsimp only; omega)
    (List.forall_mem_append.2 ⟨early_objects, fun w hw => (early_listed hl.le w hw).2.mono (by omega)⟩)
    (φ := fun y : Z => y) (A := V i.p.n) (B := V (i.p.μ l + 1) × V i.p.n) ((π.drawn ⟨⟨i, ⟨l⟩, hl⟩, ⟨u⟩, hu⟩).comp
      fun y : Z => ⟨⟨⟨⟨i, y.1.1⟩, ⟨l⟩, hl⟩, y.1.2, y.2⟩, ⟨u⟩, hu⟩)
    (fun _ => by simp [estimate, given, onFst, onSnd, Staged.map, clean, adj, Strings.regular, writes, tidy])
    (by rw [block, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt inside]; exact draw_lt hu k.2) block
    (ha := Nat.le_add_right ..) (ho := group_le.trans (π.le i))
    (room (among (List.mem_map_of_mem (List.mem_finRange k)))) (f := Prod.fst) (input := fun y => y.1.1.1) (code := enc)
    (P := fun y => π.Holds y.1.1 l y.1.2) (fun y z held => ⟨rfl, List.map_append.trans (congrArg₂ _ held.2.1 held.2.2),
      List.ofFn_injective (List.map_ofFn.symm.trans held.2.1)⟩) (π.packs i) (π.clears i)
    (fun t => π.copies i _ (both t)) (fun v => (size_le group v).trans (by dsimp only; omega)) both
    fun t => (length_string_lt (gens_le hl) t.1).le.trans (le_of_add_le_left wide)
  refine .of_sub (Q := fun y => y.2.length ≤ i.M l) (one.comp id (fun _ _ => id) fun _ _ _ held _ => ?_)
    fun _ _ => And.left
  simpa only [add_assoc] using held

theorem getD_append_false (l : List Bool) (p : ℕ) : (l ++ [false]).getD p false = l.getD p false := by
  grind

section
variable (l : Fin i.p.ℓ)

/-- The further objects, the list, and the outcomes for the neutral element. -/
abbrev Begun : Type := (Subtype i.ok × List (V i.p.n)) × (Fin i.c → V (i.p.μ l + 1))

variable (π) in
/-- The wires hold the further objects, the list and the outcomes for the neutral element. -/
def HoldsBegun (y : Begun l) (z : (π.rows i).Wire → Bool) : Prop :=
  π.Holds y.1.1 l y.1.2 z ∧ ∀ k : Fin i.c, Rows.Spells (l * i.B + k) false (enc (y.2 k)) z
variable (π) in
/-- The wires also hold the outcomes for the members of the list. -/
def HoldsAll (y : Begun l × (Fin (i.M l) → Fin i.c → V (i.p.μ l + 1)))
    (z : (π.rows i).Wire → Bool) : Prop := π.HoldsBegun l y.1 z ∧
  ∀ (u : Fin (i.M l)) (k : Fin i.c), Rows.Spells (l * i.B + i.c + u * i.c + k) false (enc (y.2 u k)) z

theorem below_begun (y : Begun l) : Below (l * i.B + i.c) (π.HoldsBegun l y) := fun z z' same => .imp
  ((below_holds l.2.le).mono (Nat.le_add_right ..) z z' same) fun held k =>
    below_spells (Nat.add_lt_add_left k.2 _) z z' same (held k)

theorem mem_items {x} (hx : x ∈ π.drawing i l.2 (Nat.add_pos_left one_pos _) ++
    (((List.finRange (i.M l)).flatMap fun u : Fin (i.M l) => π.drawing i l.2 (succ_lt u)) ++
      [(none, π.reading i l.2)])) : x ∈ π.items i := List.mem_flatMap.2 ⟨l, List.mem_finRange l, hx⟩

theorem runs_others : π.Runs W 𝒰
    ((List.finRange (i.M l)).flatMap fun u : Fin (i.M l) => π.drawing i l.2 (succ_lt u))
    (l * i.B + i.c) (l * i.B + i.c + i.M l * i.c) (fun y : Begun l => .each (i.M l) fun u =>
      (i.strings y.1.1).outcomes i.c (i.p.prep 𝒰 y.1.1.1 l) (i.maps y.1.1 l) (y.1.2.getD u (i.strings y.1.1).one))
    (π.HoldsBegun l) fun y o => π.HoldsAll l (y, o) := by
  rw [Runs, ops, List.flatMap_assoc]
  refine SlotLayout.Runs.each (D := π.layout i) (R := fun (y : Begun l) u =>
    (i.strings y.1.1).outcomes i.c (i.p.prep 𝒰 y.1.1.1 l) (i.maps y.1.1 l) (y.1.2.getD u (i.strings y.1.1).one))
    (P' := fun _ u o z => ∀ k : Fin i.c, Rows.Spells (l * i.B + i.c + u * i.c + k) false (enc (o k)) z)
    (fun u => ?_) (below_begun l)
    fun _ u _ z z' same held k => below_spells (by have := k.2; rw [add_mul]; omega) z z' same (held k)
  exact SlotLayout.Runs.comp (runs_drawing (W := W) (𝒰 := 𝒰) l.2 (succ_lt u) (fun _ hx => mem_items l
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨u, List.mem_finRange u, hx⟩))))
    (by ring) (by ring)) (Prod.fst : Begun l → _) (fun _ _ => And.left) fun _ _ _ => And.right

/-- Algorithm 32.14, the bases of item 1 and item 2. -/
theorem runs_reading : π.Runs W 𝒰 [(none, π.reading i l.2)] (l * i.B + i.c + i.M l * i.c) ((l + 1) * i.B)
    (fun y : Begun l × _ => (i.strings y.1.1.1).reading (i.maps y.1.1.1 l) y.1.1.2 y.1.2 y.2) (π.HoldsAll l)
    fun y => π.Holds y.1.1.1 (l + 1) := by
  have bounds := times_lt (i := i) l.2
  have total : i.p.times l = i.c + i.M l * i.c := by rw [FindPar.times]; ring
  let Z := {y : Begun l × (Fin (i.M l) → Fin i.c → V (i.p.μ l + 1)) // y.1.1.2.length ≤ i.M l}
  let φ (y : Z) : reads.all.ι :=
    ⟨⟨⟨⟨⟨i, y.1.1.1.1⟩, ⟨l⟩, l.2⟩, y.1.1.1.2, y.2⟩, y.1.1.2, trivial⟩, y.1.2, trivial⟩
  have read (y : Z) z (held : π.HoldsAll l y.1 z) :
      (π.objects i ++ (rowPrefixes (π.le i) (l * i.B) (i.p.times l) false ++ π.listed i l)).map z = readBits (φ y) := by
    refine List.map_append.trans (congrArg₂ _ held.1.1.2.1 (List.map_append.trans (congrArg₂ _
      (map_rowPrefixes (by dsimp only; omega) fun k (hk : k < i.p.times l) => ?_) held.1.1.2.2)))
    dsimp only [φ, outcome]
    split_ifs with low high
    · exact held.1.2 ⟨k, low⟩
    · simpa only [add_assoc, Nat.div_add_mod', Nat.add_sub_cancel' (not_lt.1 low)] using held.2 ⟨_, high.1⟩ ⟨_, high.2⟩
    · have inside : k - i.c < i.c * i.M l := by
        have : ¬k < i.c := low
        rw [mul_comm]
        omega
      exact (high ⟨Nat.div_lt_of_lt_mul inside, Nat.mod_lt _ (muBar_pos (i.Γ i.some).series.pos)⟩).elim
  have last := SlotLayout.Runs.short (D := π.layout i) (W := W) (𝒰 := 𝒰) (which := (· / i.B))
    (used := fun k => k % i.B < i.p.times (k / i.B)) (s := l * i.B + i.c + i.M l * i.c) (s' := (l + 1) * i.B)
    (k := ⟨(l + 1) * i.B - 1, by rw [add_mul]; dsimp only; omega⟩) (by dsimp only; rw [add_mul]; omega)
    (by dsimp only; rw [add_mul]; omega) (fun w hw => (early_reading l.2 w hw).mono (by omega)) (φ := φ)
    (E := fun j => (newList j).circuit) (c := fun j => enc ((newList j).out ()) ⫶ .nil) (π.readOff ⟨i, ⟨l⟩, l.2⟩)
    (fun _ => by simp [newList, Strings.reading, Trial.knowing, Trial.returning, Trial.shown, Trial.pure,
      Staged.map, adj, heldBy])
    (room (x := (none, _)) (mem_items l (List.mem_append_right _ (List.mem_append_right _ (.head _)))))
    (Y := List (V i.p.n)) (y := fun y => (newList (φ y)).out ()) (kept := fun y => (newList (φ y)).kept)
    (P := fun y => π.HoldsAll l y.1)
    (fun y z held => ⟨rfl, read y z held⟩) fun p => by
      obtain _ | p := p
      exacts [⟨.inr true, fun _ => rfl⟩, ⟨.inl ([false], p), fun _ => getD_append_false ..⟩]
  have stays (y : Z) : Below (l * i.B + i.c + i.M l * i.c) (π.HoldsAll l y.1) := fun z z' same => .imp
    ((below_begun l _).mono (Nat.le_add_right ..) z z' same) fun held u k => below_spells (by
      have := draw_lt (u := 1 + u) (Nat.add_lt_add_left u.2 _) k.2
      rw [add_mul] at this
      omega) z z' same (held u k)
  rw [Runs, ops, List.flatMap_singleton]
  refine .of_sub (Q := fun y => y.1.1.2.length ≤ i.M l) ((last.frame stays).comp id (fun _ _ => id) ?_)
    fun _ _ held => held.1.1.1
  rintro y _ z ⟨held, rfl, spelt⟩
  refine ⟨(length_next_le ..).trans_eq ((congrArg (· + _) List.length_ofFn).trans (Finset.sum_range_succ ..).symm),
    held.1.1.2.1, map_rowPrefixes (by rw [add_mul]; dsimp only; omega) fun k hk _ => ?_⟩
  obtain rfl : k = 0 := by omega
  exact spelt

theorem runs_round : π.Runs W 𝒰 (π.drawing i l.2 (Nat.add_pos_left one_pos _) ++
      (((List.finRange (i.M l)).flatMap fun u : Fin (i.M l) => π.drawing i l.2 (succ_lt u)) ++
        [(none, π.reading i l.2)])) (l * i.B) ((l + 1) * i.B)
    (fun y : Subtype i.ok × List (V i.p.n) =>
      (i.strings y.1).round i.c (i.p.prep 𝒰 y.1.1 l) (i.maps y.1 l) (i.M l) y.2) (fun y => π.Holds y.1 l y.2)
    fun y => π.Holds y.1 (l + 1) := by
  have bounds := times_lt (i := i) l.2
  have total : i.p.times l = i.c + i.M l * i.c := by rw [FindPar.times]; ring
  have first := runs_drawing (π := π) (W := W) (𝒰 := 𝒰) l.2 (Nat.add_pos_left one_pos _)
    (fun _ hx => mem_items l (List.mem_append_left _ hx)) (s := l * i.B) (s' := l * i.B + i.c) (by ring) (by ring)
  have others := runs_others (π := π) (W := W) (𝒰 := 𝒰) l
  have last := runs_reading (π := π) (W := W) (𝒰 := 𝒰) l
  have rest := SlotLayout.Runs.bind (D := π.layout i) others
    (L := fun (y : Begun l) (o : Fin (i.M l) → _) => (i.strings y.1.1).reading (i.maps y.1.1 l) y.1.2 y.2 o) last
    (Nat.le_add_right ..) (by rw [add_mul]; omega)
  have whole := SlotLayout.Runs.bind (D := π.layout i) first
    (L := fun (y : Subtype i.ok × List (V i.p.n)) (o₁ : Fin i.c → V (i.p.μ l + 1)) =>
      (Trial.each (i.M l) fun u => (i.strings y.1).outcomes i.c
    (i.p.prep 𝒰 y.1.1 l) (i.maps y.1 l) (y.2.getD u (i.strings y.1).one)).bind
      ((i.strings y.1).reading (i.maps y.1 l) y.2 o₁)) rest (Nat.le_add_right ..) (by rw [add_mul]; omega)
  rw [Runs, ops, List.flatMap_append, List.flatMap_append]
  exact whole.comp id (fun _ _ => id) fun _ _ _ ⟨_, _, h⟩ => h

end

theorem runs : π.Runs W 𝒰 (π.items i) 0 (i.p.ℓ * i.B)
    (fun x : Subtype i.ok => (i.strings x).find i.p.ℓ (i.maps x) (i.p.prep 𝒰 x.1)) (π.Holds · 0 [])
    (π.Holds · i.p.ℓ) := by
  rw [Runs, ops, items, List.flatMap_assoc]
  have all := SlotLayout.Runs.iter (D := π.layout i) (𝒢 := 𝒢) (𝒰 := 𝒰) (which := (· / i.B))
    (used := fun k => k % i.B < i.p.times (k / i.B)) (b := (· * i.B)) (S := fun _ => List (V i.p.n)) (I := π.Holds)
    (P := (π.Holds · 0 [])) (n := i.p.ℓ)
    (L := fun x l => (i.strings x).round i.c (i.p.prep 𝒰 x.1 l) (i.maps x l) (i.M l))
    (fun _ _ => Nat.mul_le_mul_right _)
    ((SlotLayout.Runs.pure (P := (π.Holds · 0 [])) fun _ => []).keeping.comp id (fun _ _ => id)
      (by rintro _ _ _ ⟨rfl, h⟩; exact h)) fun l => runs_round (π := π) (W := W) (𝒰 := 𝒰) l
  rwa [zero_mul] at all

/-- The template and the list with the measurements carry out the algorithm. -/
theorem carries {X : Type} {code : X → Subtype i.ok} (inj : code.Injective) {R : X → Trial (List (V i.p.n))}
    (text : (fun y => (i.strings (code y)).find i.p.ℓ (i.maps (code y)) (i.p.prep 𝒰 (code y).1)) = R) :
    (template (π.circuit i W)).CarriesOut 𝒰 (· / i.B) (code · |>.1) R i.output ∧
    Template.Measures 𝒰 (template (π.circuit i W)) (· / i.B) (code · |>.1) R i.output (π.circuit i W) ∧
    ∀ k ∈ (template (π.circuit i W)).registers, k % i.B < i.p.times (k / i.B) := by
  subst text
  have start y (z : (π.rows i).Wire → Bool) (held : z ∘ .inl = padTo _ (.ofFn (code y).1)) : π.Holds (code y) 0 [] z :=
    ⟨le_rfl, List.map_ofFn.trans (congrArg _ (funext fun k =>
      (congrFun held (k.castLE (Nat.le_add_right ..))).trans (by simp [padTo]))),
      by simp [listed, rowPrefixes, listBits]⟩
  have stop y 𝓛 z (held : π.Holds (code y) i.p.ℓ 𝓛 z) : (i.output 𝓛).length = i.M i.p.ℓ * i.κ ∧
      answer (π.out i).1 (π.out i).2 ((π.listed i i.p.ℓ).map z) = i.output 𝓛 :=
    ⟨IntLat.length_inCells_slots held.1, by rw [held.2.2, π.puts i 𝓛 held.1]⟩
  exact SlotLayout.Runs.measures (D := π.layout i) (SlotLayout.Runs.comp runs code (fun _ _ => id) fun _ _ _ => id)
    (Subtype.val_injective.comp inj) start (fun w hw => (early_listed le_rfl w hw).1) (π.le_spare i (.head _)) stop

end FindParts

/-- Different registers that are used: at most `times j` lie in the block `j`. -/
theorem countP_block_le {B r : ℕ} {times : ℕ → ℕ} {l : List (Fin r)} (nodup : l.Nodup)
    (used : ∀ k ∈ l, k.1 % B < times (k.1 / B)) (j : ℕ) : (l.countP fun k => k.1 / B = j) ≤ times j := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (nodup.filter _), ← Finset.card_range (times j)]
  refine Finset.card_le_card_of_injOn (fun k => k.1 % B) (fun k hk => ?_) fun k hk k' hk' same => Fin.ext ?_
  · obtain ⟨mem, rfl⟩ : k ∈ l ∧ k.1 / B = j := by simpa using hk
    exact Finset.mem_range.2 (used k mem)
  · obtain ⟨-, block⟩ : k ∈ l ∧ k.1 / B = j := by simpa using hk
    obtain ⟨-, block'⟩ : k' ∈ l ∧ k'.1 / B = j := by simpa using hk'
    rw [← Nat.div_add_mod k B, ← Nat.div_add_mod k' B, block, block', show k.1 % B = k'.1 % B from same]

attribute [local irreducible] FindParts.spare

/-- Proposition 32.15: one program writes the templates; the measurements stand among their steps. -/
public theorem find_written {𝒢 : GateSet} {table : BinaryTree} (words : 𝒢.Worded table) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), FindCircuit 𝒢 s.det C := by
  obtain ⟨W, known⟩ := words
  obtain ⟨π, polys⟩ := FindParts.exists_polys
  obtain ⟨written, size⟩ := polys.circuit known
  obtain ⟨s, c, run⟩ := written.exists_dtime findShort
  obtain ⟨d, small⟩ := size.exists_le
  refine ⟨s, max c d, fun G _ _ _ p T 𝒰 bits wf => ⟨fun X inj ⟨x, hx⟩ =>
    ⟨_, length_string_lt (x.Γ.le.1.trans T.le_succ), ?_⟩, FindData.output wf⟩⟩
  intro output serves _
  let ok (x : Fin p.a → Bool) : Prop := ∃ y ∈ X, y.x = x
  let code (y : X) : Subtype ok := ⟨y.1.x, y.1, y.2, rfl⟩
  obtain ⟨Γ, series⟩ : ∃ Γ : ∀ x : Subtype ok, p.Series T x.1, ∀ y : X, Γ (code y) = y.1.Γ := by
    have moved {y y' : FindData 𝒰 T} (same : y' = y) (e : y'.x = y.x) : e ▸ y'.Γ = y.Γ := by
      subst same
      rfl
    exact ⟨fun x => x.2.choose_spec.2 ▸ x.2.choose.Γ, fun y =>
      moved (inj (code y).2.choose_spec.1 y.2 (code y).2.choose_spec.2) _⟩
  let i : FindTold := ⟨p, T, ok, Γ, code ⟨x, hx⟩, bits⟩
  have more {k} (le : k ≤ max c d) : (T + 2) ^ k ≤ (T + 2) ^ max c d := Nat.pow_le_pow_right (Nat.succ_pos _) le
  have total : 1 ≤ ∑ j ∈ Finset.range p.ℓ, p.times j := Finset.sum_pos
    (fun l _ => Nat.mul_pos (muBar_pos x.Γ.series.pos) (Nat.add_pos_left one_pos _))
    (Finset.nonempty_range_iff.2 (Nat.ne_of_gt x.Γ.series.pos))
  have text : (fun y : X => (i.strings (code y)).find p.ℓ (i.maps (code y)) (p.prep 𝒰 y.1.x)) = (·.1.trial) :=
    funext fun y => congrArg (fun Γ : p.Series T y.1.x =>
      (Strings.of (Elt.code Γ.law)).find p.ℓ (fun l z => Elt.code _ (Γ.φ l z)) (p.prep 𝒰 y.1.x)) (series y)
  obtain ⟨deferred, measured, used⟩ := π.carries (i := i) (W := W) (code := code)
    (fun y y' same => Subtype.ext (inj y.2 y'.2 (congrArg Subtype.val same))) text
  have bound := (small i).trans (more (le_max_right ..))
  refine (run i).mono (Nat.cast_le.2 (more (le_max_left ..))) (Nat.cast_le.2 (more (le_max_left ..))) ?_
  rintro _ rfl
  have within := bound.trans (Nat.le_mul_of_pos_left _ total)
  suffices serves (SlotLayout.template (π.circuit i W)) from
    ⟨this, _, _, _, le_rfl, SlotLayout.inserted_template _, le_of_add_le_right within, this, measured⟩
  refine ⟨fun j => ?_, (SlotLayout.size_template_le _).trans within,
    (Nat.le_mul_of_pos_left _ two_pos).trans (le_of_add_le_left (le_of_add_le_left bound)), deferred⟩
  split
  · exact countP_block_le deferred.once used j
  · refine (List.countP_eq_zero.2 fun k _ same => ‹¬_› ?_).le
    exact of_decide_eq_true same ▸ Nat.div_lt_of_lt_mul (mul_comm p.ℓ _ ▸ k.2)

end Stab

end QL
