import Test262ArrayEffectsSyntax

/-!
An increment cannot cross a line break. Every conditional contains
one braced action. A computed write has the explicit reference
obj[idx + n] or obj[idx - n]. Return is terminal and optional.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayEffects
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
namespace Read

def increment : Tokens → Option Tokens
  | ⟨.word "++",_,false⟩::t => take [.semi] t
  | _ => none

theorem no_split_increment (i : Nat) (t : Tokens) :
    increment (⟨.word "++",i,true⟩::t) = none := rfl

def write : Reader Action := fun t => do
  let t ← take [.word "obj",.lb,.word "idx"] t
  let ⟨.sign sub,_,_⟩::t := t | none
  let (k,t) ← small t
  let (e,t) ← expr (← take [.rb,.eq] t)
  return (.write sub k e,← take [.semi] t)

def save : Reader Action := fun t => do
  let (x,t) ← word t
  guard (variableName x)
  if let some t := increment t then return (.count x,t)
  let (e,t) ← expr (← take [.eq] t)
  return (.save x e,← take [.semi] t)

def action (t : Tokens) := write t <|> save t

def command : Reader Command := fun t => do
  if let some u := take [.word "if",.lp] t then
    let (c,u) ← either u
    let (a,u) ← action (← take [.rp,.lc] u)
    return (⟨some c,a⟩,← take [.rc] u)
  let (a,t) ← action t
  return (⟨none,a⟩,t)

def body : Nat → Reader (List Command × Option Expr)
  | 0,_ => none
  | n+1,t => do
    if let some r := take [.rc] t then return (([],none),r)
    if let some u := returned t then
      let (v,u) ← expr u
      return (([],some v),← take [.semi,.rc] u)
    let (a,t) ← command t
    let ((xs,v),t) ← body n t
    return ((a::xs,v),t)

def parameters : Reader (List String) := fun t => do
  if let some t := take (header false) t then return (["val","idx","obj"],t)
  if let some t := take (header true) t then return (["prevVal","curVal","idx","obj"],t)
  let t ← take [.word "function",.word "callbackfn",.lp,.word "val",.comma,.word "idx",
    .comma,.word "o",.rp,.lc] t
  return (["val","idx","o"],t)

def callback : Reader Function := fun t => do
  let (names,t) ← parameters t
  let ((effects,answer),t) ← body 9 t
  return (⟨names,effects,answer⟩,t)

def variables : Nat → Reader Variables
  | 0,_ => none
  | n+1,t => do
    let next := take [.word "var"] t >>= word
    if let some (x,u) := next then
      if variableName x then
        let (v,u) ← value (← take [.eq] u)
        let (tail,u) ← variables n (← take [.semi] u)
        guard (!(tail.any fun pair => pair.1 == x))
        return ((x,v)::tail,u)
    return ([],t)

end Read
end JsProof.Test262.ArrayEffects
