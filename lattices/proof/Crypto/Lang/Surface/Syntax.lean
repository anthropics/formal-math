/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Lean.Parser.Command
meta import Lean.Parser.Do

/-! # The syntax of procedures

`proc` defines a statement and `circuit` a circuit; `stmt%` is either as a term. -/

namespace Crypto.Lang

open Lean
open Lean.Parser.Term (termBeforeDo namedArgument)
open Lean.Parser.Tactic (tacticSeq)

public section

/-- Statements. -/
declare_syntax_cat procStmt (behavior := both)

/-- Statements in order, one on each line or separated by `;`. -/
syntax procBlock := sepBy1IndentSemicolon(procStmt)

/-- A variable of a `for` loop: `i in range n`, `x in p`, or either downward, `x in rev p`. -/
syntax loopVar := term:max " in " termBeforeDo

/-- A name for a place. -/
syntax placeVar := term:max " := " termBeforeDo

/-- A name under which the body is defined, so that it can have a law of its own. -/
syntax procLabel := atomic((docComment)? ident " : ")

scoped syntax (name := sCall) (priority := low) term:max (ppSpace colGt (namedArgument <|> term:arg))* : procStmt
scoped syntax (name := sSet) term:max " := " term : procStmt
scoped syntax (name := sMeasure) term:max " ← " &"measure " term : procStmt
scoped syntax (name := sLet) "let " term:max (" : " term)? " := " term : procStmt
scoped syntax (name := sVar) &"var " ident (" : " term)? (" := " term)? : procStmt
scoped syntax (name := sIf) withPosition("if " atomic(ident " : ")? term " then " procBlock
  (ppDedent(ppLine) colGe "else " procBlock)?) : procStmt
scoped syntax (name := sIfLet) withPosition("if " "let " ident " : " term " := " term " then " procBlock
  (ppDedent(ppLine) colGe "else " procBlock)?) : procStmt
scoped syntax (name := sWhile) withPosition((procLabel)? "while " termBeforeDo " do " procBlock
  ppDedent(ppLine) colGe &"ending " term:max " by " tacticSeq) : procStmt
scoped syntax (name := sWithin) withPosition(&"within " procBlock ppDedent(ppLine) colGe &"apply " procBlock) : procStmt
scoped syntax (name := sFor) (procLabel)? "for " loopVar,+ (" until " termBeforeDo)? " do " procBlock : procStmt
scoped syntax (name := sWith) (procLabel)? "with " placeVar,+ " do " procBlock : procStmt
scoped syntax (name := sDo) procLabel "do " procBlock : procStmt
scoped syntax (name := sUnroll) &"unroll " ident " in " &"range " term:max " do " procBlock : procStmt
scoped syntax (name := sFresh) &"fresh " ident " : " termBeforeDo " do " procBlock : procStmt

/-- Run-time sizes, read-only and writable variables, wires; `(var .. Γ)`: those of `Γ`. -/
syntax procParam :=
  atomic("(" (&"size" <|> "in" <|> &"var" <|> &"wire")) (" ..")? (ppSpace term:max)+ (" : " term)? ")"

/-- `word`, `vec n`, `vec n s`, `s × t`, `bits m`, `idx m`, a `Shape` or a `Kind`. -/
scoped syntax (name := kindTerm) "kind% " term : term

/-- A shape: `word`, `qubit`, `vec n`, `vec n s`, `s × t`, or a term of type `Shape`. -/
scoped syntax (name := shapeTerm) "shape% " term : term

/-- A statement with named variables; what the expected type gives may be left out. -/
scoped syntax (name := stmtTerm) "stmt% " (ppSpace procParam)* (" using " term)? " => " procBlock : term

/-- A place (or a source) with named variables. -/
scoped syntax (name := placeTerm) "place% " (ppSpace procParam)* " => " term : term

/-- The variable of the given name in a `context`. -/
scoped syntax (name := varTerm) "var% " ident : term

/-- Defines a statement or a circuit, over the oracles after `using` or over any oracles `Θ`. -/
scoped syntax (name := procCmd) declModifiers ("proc " <|> "circuit ") declId (ppSpace (procParam <|> bracketedBinder))*
  (" using " term)? " := " procBlock : command

end

end Crypto.Lang
