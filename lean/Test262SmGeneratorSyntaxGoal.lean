import Test262AsyncFromSyncSyntax
import Test262SmGeneratorSyntaxChunks
import Test262SmEvalSyntaxCaught

/-!
The declaration uses the surrounding Yield parameter for its name. A named function expression uses its own grammar. Strict function code covers the binding identifier. Body shape is checked by the restricted reader.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmGeneratorSyntax
open Values (Text Number)
open JsProof.Test262.Runtime (Tokens Lexeme)
open AsyncFromSync (take tight finish numberToken textToken)
open GeneratorMeta (unpack repack)

def directive := Lexeme.word "#strict"

-- Classify only an exact source spelling. An ordinary StringLiteral whose
-- cooked value happens to be "use strict" never produces this marker.
def piece (line : Bool) (c : Char) (cs : List Char) :
    Option (Runtime.Lex.Part × List Char) :=
  match c,cs with
  | '\n',_ => some (.space true,cs)
  | ' ',_ => some (.space line,cs)
  | '?','?' :: _ | '?','.' :: _ => none
  | '?',_ => some (.symbol (.word "?"),cs)
  | q,'u'::'s'::'e'::' '::'s'::'t'::'r'::'i'::'c'::'t'::r::tail =>
    if (q == '\'' || q == '"') && r == q then some (.symbol directive,tail)
    else Runtime.Lex.read false line c cs
  | _,_ => Runtime.Lex.read false line c cs

def scan := Numeral.Scanner.Stream.scan piece

def scheme : SmScanner.Scheme := ⟨piece,fun _ _ => rfl⟩
def lex := SmScanner.lex scheme

def code (s : Text) := s.map Char.ofNat

def rescan (s : Text) : Option Tokens := do
  guard (s.all (fun n => n < 128))
  guard ((code s).map Char.toNat = s)
  scan (s.length+1) false (code s)

def Recovered (s : Text) (ts : Tokens) :=
  s.all (fun n => n < 128) = true ∧ (code s).map Char.toNat = s ∧
    Numeral.Scanner.Stream.Scanned piece false (code s) ts

theorem recovered {s ts} (ok : rescan s = some ts) : Recovered s ts := by
  obtain ⟨_,a,more⟩ := unpack ok
  obtain ⟨_,b,read⟩ := unpack more
  refine ⟨GeneratorMeta.guarded a,?_,Numeral.Scanner.Stream.sound read⟩
  by_cases e : (code s).map Char.toNat = s
  · exact e
  · rw [guard,ite_eq_right e] at b;cases b

inductive Position where
  | declaration | expression
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Fault where
  | name | formal | label | variable | assignment | additive | conditional | star
  deriving Lean.ToExpr, Repr, DecidableEq

inductive Use where
  | empty | yieldOK | label | variable | assignment | additive | conditional
  | delegate (line : Bool)
  | nested (position : Position) (generator : Bool)
  | resetParameter
  deriving Lean.ToExpr, Repr

structure Form where
  generator : Bool
  namedYield : Bool
  parameterYield : Bool
  strict : Bool
  use : Use
  deriving Lean.ToExpr, Repr

def reserved (strict outer gen : Bool) (pos : Position) :=
  strict || match pos with
  | .declaration => outer
  | .expression => gen

theorem declaration_name (strict outer gen : Bool) :
    reserved strict outer gen .declaration = (strict || outer) := rfl

theorem expression_name (strict outer gen : Bool) :
    reserved strict outer gen .expression = (strict || gen) := rfl

theorem independent (outer : Bool) : reserved false outer false .expression = false ∧
    reserved false outer true .expression = true := ⟨rfl,rfl⟩

theorem strict_name (outer gen pos) : reserved true outer gen pos = true := by cases pos <;> rfl

def useError (strict gen : Bool) : Use → Option Fault
  | .empty | .yieldOK => none
  | .label => if strict || gen then some .label else none
  | .variable => if strict || gen then some .variable else none
  | .assignment => if strict || gen then some .assignment else none
  | .additive => some .additive
  | .conditional => some .conditional
  | .delegate line => if line then some .star else none
  | .nested pos inner => if reserved strict gen inner pos then some .name else none
  | .resetParameter => if strict then some .formal else none

def diagnose (pos : Position) (f : Form) : Option Fault :=
  if f.namedYield && reserved f.strict false f.generator pos then some .name
  else if f.parameterYield && (f.strict || f.generator) then some .formal
  else useError f.strict f.generator f.use

theorem nested_declaration (strict gen inner) :
    useError strict gen (.nested .declaration inner) =
      if strict || gen then some .name else none := rfl

theorem nested_expression (strict gen inner) :
    useError strict gen (.nested .expression inner) =
      if strict || inner then some .name else none := rfl

theorem delegate_break (strict : Bool) :
    useError strict true (.delegate true) = some .star ∧
    useError strict true (.delegate false) = none := ⟨rfl,rfl⟩

end JsProof.Test262.SmGeneratorSyntax
