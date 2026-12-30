import Test262RegExpFoldMatrixSource

/-! Untrusted candidates only. The replay checks exact hexadecimal
renderings, line comments and code in the kernel, without a parser
or comparison over the complete generated file. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.RegExpFoldMatrix
open Objects
open Values (Text Number)
open RegExpSimple (Edition fold)
open RegExpRunPlus (Matches Scalars Scalar pattern subject restored allocation)
open RegExpUnicode (units)
open StringScripts (World)
open RegExpUnicodeExec (initial primitive invoke invoked Invoked)
open RegExpSteps (ops)

def digit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat-48)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat-55)
  else none

def digits : Nat → Nat → List Char → Option (Nat × List Char)
  | 0,n,cs => some (n,cs)
  | k+1,n,c :: cs =>
    match digit c with
    | none => some (n,c :: cs)
    | some d => digits k (16*n+d) cs
  | _,_,[] => none

def actuals : Nat → Text → List Char → Option (Text × List Char)
  | k+1,rev,'0' :: 'x' :: cs => do
    let (n,tail) ← digits 6 0 cs
    match tail with
    | ',' :: ' ' :: more => actuals k (n :: rev) more
    | ')' :: ';' :: ' ' :: '/' :: '/' :: ' ' :: note => return ((n :: rev).reverse,note)
    | _ => none
  | _,_,_ => none

def readRow : List Char → Option (Row × List Char)
  | 't' :: 'e' :: 's' :: 't' :: '(' :: cs => do
    let (c :: args,tail) ← actuals 16 [] cs | none
    let note := tail.takeWhile (· != '\n')
    let '\n' :: rest := tail.dropWhile (· != '\n') | none
    return (⟨c,args,String.ofList note⟩,rest)
  | _ => none

def entries : Nat → List Row → List Char → Option (List Row)
  | _,rev,[] => some rev.reverse
  | 0,_,_ => none
  | k+1,rev,xs => do
    let (r,tail) ← readRow xs
    entries k (r :: rev) tail

def propose (body : String) : Option (Bool × List Row) := do
  let cs := bytes body
  let heading := (bytes (beginning true)).isPrefixOf cs
  let pre := bytes (beginning heading)
  guard (pre.isPrefixOf cs)
  let rows ← entries 4096 [] (cs.drop pre.length)
  guard (!rows.isEmpty)
  return (heading,rows)

def candidate (body : String) : Option Bool := do
  let (gen,rows) ← propose body
  guard (rows.all Row.inert && source gen rows == body)
  return rows.all Row.check

end JsProof.Test262.RegExpFoldMatrix
