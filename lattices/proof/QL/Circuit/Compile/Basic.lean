/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Time.Wiring
public import QL.Circuit.Compile.Lines
public import QL.Data.Sizes.Unary
import QL.Comb.List.Basic

/-! # Polynomial-time algorithms on strings of a fixed length are converted into circuits in polynomial time -/

public section

namespace QL

open QL.BinaryTree Compile

/-- The NAND circuit that runs the tree program `c` for `T` steps on `n` bits and returns `m` bits of the result. -/
@[expose] def compile (c : BinaryTree) (T n m : ℕ) : BoolCircuit :=
  Compile.grid n (lines (rounds c T n m)) (outLines c T n m)

theorem compile_has (c : BinaryTree) (T n m : ℕ) : (compile c T n m).Has n m := by
  simpa [outLines, compile] using grid_has (n := n) (L := lines (rounds c T n m)) (o := outLines c T n m)

theorem compile_isNand (c : BinaryTree) (T n m : ℕ) : (compile c T n m).IsNand := grid_isNand

theorem eval_compile (c : BinaryTree) (T : ℕ) {n : ℕ} (m : ℕ) {x : List Bool} (hx : x.length = n) :
    (compile c T n m).eval x = (List.range m).map ((answer c T x).getD · false) := hx ▸ eval_rounds c T m x

theorem card_compile (c : BinaryTree) (T n m : ℕ) :
    (compile c T n m).card = ((2 * c.size + 1 + n + T + m) * 79) ^ 3 * 3 := by
  simp [compile, card_grid, lines, length_rounds]

theorem card_compile_le (c : BinaryTree) (T n m : ℕ) :
    (compile c T n m).card ≤ 2 ^ 24 * (c.size + T + n + m + 2) ^ 3 := by
  grw [card_compile, show 2 * c.size + 1 + n + T + m ≤ 2 * (c.size + T + n + m + 2) by omega]
  generalize c.size + T + n + m + 2 = X
  simp only [mul_pow]; omega

/-- The circuit of a program that halts in time computes what the program computes. -/
theorem Eval.eval_compile {c : BinaryTree} {x y : List Bool} {t T n m : ℕ} (h : Eval c (enc x) (enc y) t) (hT : t ≤ T)
    (hx : x.length = n) (hy : y.length = m) : (compile c T n m).eval x = y := by
  have e (l : List Bool) : enc l = BinaryTree.bits l := by induction l <;> simp [*]; rfl
  rw [e, e] at h
  rw [QL.eval_compile c T m hx, (h.mono hT).answer_eq, unbits_bits, ← hy]
  exact List.ext_getElem (by simp) (by simp +contextual)

variable {Γ : Ctx}

namespace Compile

derive_enc Line

derive_poly Line.halves Line.shift line cell init term

/-- The gates are numbered in binary, the number of lines is given. -/
private theorem poly_grid {n : Γ.ι → ℕ} {L : Γ.ι → List Line} {o : Γ.ι → List ℕ} (hn : PolyU Γ n) (hL : Poly Γ L)
    (ho : Poly Γ o) (hK : PolyU Γ fun i => (L i).length) : Poly Γ fun i => grid (n i) (L i) (o i) := by
  have count : PolyU Γ fun i => (L i).length * (L i).length * (L i).length * 3 := by poly
  have lines : Poly Γ fun i => (L i).length := hK.toPoly
  have inputs : Poly Γ n := hn.toPoly
  have outs : Poly Γ fun i => (o i).map fun k => cell (L i).length (L i).length k 0 true := by poly
  refine Circuit.poly_of hn (.list_map_small (.list_range count) (count.bd.of_le (by simp)) (.mem_range count.bd) ?_)
    outs
  have operands : Poly (Γ.ext (fun _ => ℕ) fun i j => j ∈ List.range ((L i).length * (L i).length * (L i).length * 3))
      fun p => let K := (L p.1).length; let q := p.2.1 / 3 / K; let s := p.2.1 / 3 % K
        term (n p.1) K (q / K) (q % K) s (line (L p.1) s) (line (L p.1) (q / K)) := by poly
  refine .mk (.const _) (.ite ?_ (operands.weakenSub.fst.cons (operands.weakenSub.snd.cons .nil)) ?_) <;> poly

attribute [local irreducible] table

derive_poly roundLine

private theorem poly_lines {c : Γ.ι → BinaryTree} {T n m : Γ.ι → ℕ} (hc : Poly Γ c) (hT : PolyU Γ T) (hn : PolyU Γ n)
    (hm : PolyU Γ m) (hK : PolyU Γ fun i => (rounds (c i) (T i) (n i) (m i)).length * 79) :
    Poly Γ fun i => lines (rounds (c i) (T i) (n i) (m i)) := by
  have all : Poly Γ fun i => rounds (c i) (T i) (n i) (m i) := by poly [rounds]
  have members := (Small.nat_le (Poly.const 78)).prod (Small.nat_le hn.toPoly)
  have round : Poly (Γ.ext (fun _ => ℕ) fun i k => k ∈ List.range ((rounds (c i) (T i) (n i) (m i)).length * 79))
      fun p => (rounds (c p.1) (T p.1) (n p.1) (m p.1)).getD (p.2.1 / 79) (0, 0) :=
    .resize_small (by poly) members.weaken fun _ =>
      List.getD_of_forall (fun _ h => (lt_of_mem_rounds h).imp_left le_of_lt) (by simp) _
  exact .list_map_small (.list_range hK) (hK.bd.of_le (by simp)) (.mem_range hK.bd) (by poly)

end Compile

@[poly] theorem PBd.size_compile {c : Γ.ι → BinaryTree} {T n m : Γ.ι → ℕ} (hc : PBd Γ fun i => (c i).size)
    (hT : PBd Γ T) (hn : PBd Γ n) (hm : PBd Γ m) : PBd Γ fun i => (compile (c i) (T i) (n i) (m i)).size :=
  .of_le (n := fun i => n i + 2 ^ 24 * ((c i).size + T i + n i + m i + 2) ^ 3 + m i) (by poly) fun _ => by
    grw [(compile_has ..).size, card_compile_le]

@[poly] theorem Poly.compile {c : Γ.ι → BinaryTree} {T n m : Γ.ι → ℕ} (hc : Poly Γ c) (hT : PolyU Γ T) (hn : PolyU Γ n)
    (hm : PolyU Γ m) : Poly Γ fun i => compile (c i) (T i) (n i) (m i) := by
  have code : PolyU Γ fun i => (c i).size := hc.un_leafCount
  have count : PolyU Γ fun i => (rounds (c i) (T i) (n i) (m i)).length * 79 := by
    simp only [length_rounds]
    poly
  have size := PBd.size_compile code.bd hT.bd hn.bd hm.bd
  refine (poly_grid hn (poly_lines hc hT hn hm count) (by poly [outLines]) (count.congr (by simp [lines]))).resize
    (((((PBd.const 10).mul size).add (.const 1)).mul (((PBd.const 2).mul size.lg).add (.const 7))).of_le fun i => ?_)
  refine (compile_has ..).leafCount_le.trans ?_
  gcongr
  exact Nat.clog_le_of_le_pow (Nat.lt_size_self _).le

/-- The circuit of the program `c` with the first part `v` of its input built in. -/
private def compileAt (c v : BinaryTree) (T : ℕ) : ℕ → ℕ → BoolCircuit :=
  compile (.comp (.pair (.quote v) .id) c) (T + 6)

private theorem Eval.eval_compileAt {c v : BinaryTree} {x y : List Bool} {t T n m : ℕ}
    (h : Eval c (v ⫶ enc x) (enc y) t) (le : t ≤ T) (hx : x.length = n) (hy : y.length = m) :
    (compileAt c v T n m).eval x = y := ((Eval.quote.pair .id).comp h).eval_compile (by omega) hx hy

variable {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} {n m : Γ.ι → ℕ}

/-- The compiler for inputs with a promise `P`, encoded as the strings `s i a`. -/
theorem Poly.exists_circuit_on {s f : ∀ i, α i → List Bool} (inp : Poly Γ Γ.inp) (sz : Γ.Unary) (hn : PolyU Γ n)
    (hm : PolyU Γ m) (hs : ∀ i a, enc a = enc (s i a)) (hf : Poly (Γ.ext α P) fun p => f p.1 p.2.1)
    (len : ∀ i a, P i a → (s i a).length = n i ∧ (f i a).length = m i) :
    ∃ C : Γ.ι → BoolCircuit, Poly Γ C ∧ ∀ i, (C i).Has (n i) (m i) ∧ (C i).IsNand ∧
      ∀ a, P i a → (C i).eval (s i a) = f i a := by
  obtain ⟨c, t, ht, e⟩ := hf.1
  obtain ⟨T₀, hT₀, time⟩ := ht.of_ext (.of_le (((PBd.const 2).mul hn.bd).add (.const 1)) fun i a ha => by
    rw [QL.leafCount, hs, ← (len i a ha).1]
    exact leafCount_bits_le _)
  obtain ⟨T, hT, le⟩ := sz _ hT₀
  refine ⟨fun i => compileAt c (Γ.inp i) (T i) (n i) (m i), Poly.compile ?_ (by poly) hn hm,
    fun i => ⟨compile_has .., compile_isNand _ _ _ _, fun a ha => ?_⟩⟩
  · exact (PolyT.const _).cons (((PolyT.const _).cons (((PolyT.const _).cons inp).cons (.const _))).cons (.const c))
  · exact Eval.eval_compileAt (hs i a ▸ e ⟨i, a, ha⟩) ((time i a ha).trans (le i)) (len i a ha).1 (len i a ha).2

end QL
