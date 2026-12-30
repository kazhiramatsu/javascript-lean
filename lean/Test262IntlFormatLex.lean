import Test262IntlLocaleCut
import Test262IntlNumeralLex

/-!
Whole tokens include the entire fractional or BigInt suffix. The
general lexer never processes the first digit here. The second field
of a tenths token is repurposed as decimal scale (zero for BigInt).
Numeric separators and leading-zero and exponent forms are excluded.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFormat
open Values


open PromiseMethod (take Reader)
open JsProof.Test262.Runtime (Lexeme)
abbrev Tokens := Runtime.Tokens
abbrev Words := List Lexeme

def eat (n k : Nat) : List Char → Nat × Nat × List Char
  | [] => (n,k,[])
  | d::ds => if digit d then eat (n*10+(d.toNat-48)) (k+1) ds else (n,k,d::ds)

def finish (v : Lexeme) (tail : List Char) : Option (Runtime.Lex.Part × List Char) := do
  guard (!tail.head?.any idPart && tail.head? != some '.' && tail.head? != some '\\')
  return (.symbol v,tail)

def magnitude (c : Char) (cs : List Char) : Option (Runtime.Lex.Part × List Char) := do
  let (n,k,t) := eat (c.toNat-48) 1 cs
  guard (k ≤ 50 ∧ (c ≠ '0' ∨ k = 1))
  match t with
  | 'n'::rest => finish (.tenths n 0) rest
  | '.'::rest =>
    let (v,places,tail) := eat n 0 rest
    guard (0 < places ∧ places ≤ 50)
    finish (.tenths v places) tail
  | _ => finish (.number n) t

def next : IntlLocaleCut.Step := fun line c cs =>
  if digit c then magnitude c cs
  else if c = '?' then some (.symbol (.word "?"),cs)
  else IntlNumeral.Read.sourceToken line c cs
def lexAll := IntlLocaleCut.lexAll next

inductive Mode where
  | big | map | bound
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Literal where
  | real (negative : Bool) (n scale : Nat)
  | infinity (negative : Bool)
  | nan
  | big (negative : Bool) (n : Nat)
  deriving Repr, Lean.ToExpr, DecidableEq

def unsigned (neg : Bool) : Reader Literal
  | ⟨.word "NaN",_⟩::t => if neg then none else some (.nan,t)
  | ⟨.word "Infinity",_⟩::t => some (.infinity neg,t)
  | ⟨.number n,_⟩::t => some (.real neg n 0,t)
  | ⟨.tenths n 0,_⟩::t => some (.big neg n,t)
  | ⟨.tenths n (k+1),_⟩::t => some (.real neg n (k+1),t)
  | _ => none

def literal : Reader Literal
  | ⟨.minus,_⟩::t => unsigned true t
  | t => unsigned false t
end JsProof.Test262.IntlFormat
