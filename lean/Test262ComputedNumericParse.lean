import Test262ComputedNumericRender
import Test262Lex
import Test262Source

/-!
Numeric definitions and independent string or number accesses. The closed Script has no shadowing bindings for Infinity or NaN. One-argument syntactic signs are distinct from signed exponent tokens.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ComputedNumeric
open Values (Number Text)
open Values.Binary64 (units infinity distance)
open Decimal (Nearest point point_lt error scale)

abbrev Tokens := Lex.Tokens

/-- M2 deliberately excludes bare assignment. Consume the single var
    binding here, then delegate the untouched suffix to the decimal lexer. -/
def lex (s : String) : Result Tokens := do
  let 'v'::'a'::'r'::sep::cs := (bytes s).dropWhile whitespace |
    reject "unsupported-input" "expected a var declaration"
  if !whitespace sep then reject "unsupported-input" "missing binding separator"
  let 'o'::'b'::'j'::'e'::'c'::'t'::cs := cs.dropWhile whitespace |
    reject "unsupported-input" "expected object binding"
  let '='::cs := cs.dropWhile whitespace |
    reject "unsupported-input" "expected initializer"
  let suffix := String.ofList cs
  if bytes suffix != cs then reject "unsupported-input" "non-ASCII suffix"
  Lex.lexAll suffix

inductive Numeric where
  | zero (negative : Bool)
  | finiteDecimal (negative : Bool) (coefficient : Nat) (exp10 : Int)
  | infinite (negative : Bool)
  | nan
  deriving Repr, DecidableEq, Lean.ToExpr

def Numeric.key : Numeric → Option Text
  | .zero neg => some (NumberText.spelling (.signed neg 0))
  | .infinite neg =>
    some (NumberText.spelling (if neg then .negInfinity else .posInfinity))
  | .nan => some (NumberText.spelling .nan)
  | .finiteDecimal neg s e => finite neg s e

theorem signed_zero : Numeric.key (.zero true) = Numeric.key (.zero false) := rfl

structure Entry where
  name : Numeric
  value : Text
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Access where
  | text (value : Text)
  | numeric (value : Numeric)
  deriving Repr, DecidableEq, Lean.ToExpr

def Access.key : Access → Option Text
  | .text s => some s
  | .numeric n => n.key

structure Probe where
  name : Access
  expected : Text
  deriving Repr, DecidableEq, Lean.ToExpr

structure Program where
  entries : List Entry
  probes : List Probe
  deriving Repr, DecidableEq, Lean.ToExpr

namespace Read

def unsigned (negative : Bool) : Tokens → Option (Numeric × Tokens)
  | ⟨.decimal 0,_,_⟩::t => some (.zero negative,t)
  | ⟨.decimal n,_,_⟩::t => some (.finiteDecimal negative n 0,t)
  | ⟨.fraction n exp10,_,_⟩::t => some (.finiteDecimal negative n exp10,t)
  | ⟨.word "Infinity",_,_⟩::t => some (.infinite negative,t)
  | ⟨.word "NaN",_,_⟩::t => some (.nan,t)
  | _ => none

def numeric : Tokens → Option (Numeric × Tokens)
  | ⟨.sign neg,_,_⟩::t => unsigned neg t
  | ts => unsigned false ts

def entries : Nat → Tokens → Option (List Entry × Tokens)
  | _,⟨.rc,_,_⟩::⟨.semi,_,_⟩::t => some ([],t)
  | n+1,⟨.lb,_,_⟩::t => do
    let (name,t) ← numeric t
    let ⟨.rb,_,_⟩::⟨.colon,_,_⟩::⟨.text s,_,_⟩::⟨.comma,_,_⟩::t := t | none
    let (tail,t) ← entries n t
    pure (⟨name,s⟩::tail,t)
  | _,_ => none

def access : Tokens → Option (Access × Tokens)
  | ⟨.text s,_,_⟩::t => some (.text s,t)
  | ts => do
    let (v,t) ← numeric ts
    pure (.numeric v,t)

def probe : Tokens → Option (Probe × Tokens)
  | ⟨.word "assert",_,_⟩::⟨.dot,_,_⟩::⟨.word "sameValue",_,_⟩::⟨.lp,_,_⟩::
    ⟨.word "object",_,_⟩::⟨.lb,_,_⟩::t => do
    let (k,t) ← access t
    let ⟨.rb,_,_⟩::⟨.comma,_,_⟩::⟨.text expected,_,_⟩::⟨.comma,_,_⟩::
        ⟨.text _,_,_⟩::⟨.rp,_,_⟩::⟨.semi,_,_⟩::t := t | none
    pure (⟨k,expected⟩,t)
  | _ => none

def probes : Nat → Tokens → Option (List Probe)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (a,t) ← probe t
    pure (a::(← probes n t))

end Read

def parse : Tokens → Option Program
  | ⟨.lc,_,_⟩::t => do
    let (es,t) ← Read.entries t.length t
    let ps ← Read.probes t.length t
    guard (!es.isEmpty && !ps.isEmpty)
    pure ⟨es,ps⟩
  | _ => none

end JsProof.Test262.ComputedNumeric
