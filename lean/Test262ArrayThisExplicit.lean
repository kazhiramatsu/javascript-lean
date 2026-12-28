import Test262ArrayThisSyntax

/-!
Explicit object receivers can own the property directly, inherit it,
or be a constructor function. Binding names are checked against the
actual argument in the method call.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayThis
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

namespace Read

def field (x : String) : Reader Bool := fun t => do
  let (v,t) ← bool (← take [.word x,.dot,.word "res",.eq] t)
  return (v,← take [.semi] t)

def resultDecl : Parts := [.word "var",.word "result",.semi]

def resultBody (prop : String) : Parts :=
  resultDecl ++ header false ++ [.word "result",.eq,.word "this",.dot,.word prop,.semi,.rc]

def resultValue : Reader Bool := fun t => do
  bEnd (← take (same ++ [.word "result",.comma]) t)

def each (arg : Option String) : Parts :=
  [.word "arr",.dot,.word "forEach",.lp,.word "callbackfn"] ++
    (match arg with | none => [] | some name => [.comma,.word name]) ++ [.rp]

def direct (x c : String) : Reader Bool := fun t => do
  let (b,t) ← field x (← take (binding x ++ [.word "new",.word c,.lp,.rp,.semi]) t)
  return (b,← take (resultBody "res") t)

def derived : Parts := binding "f" ++ [.word "new",.word "foo",.lp,.rp,.semi]

def custom : Reader (Site × String × Bool) := fun t => do
  let t ← take (resultBody "res" ++ [.word "function",.word "foo",.lp,.rp,.lc,.rc]) t
  if let some t := take [.word "foo",.dot,.word "prototype"] t then
    let (b,t) ← bool (← take [.dot,.word "res",.eq] t)
    return ((.inherited,"f",b),← take ([.semi] ++ derived) t)
  if let some t := take derived t then
    let (b,t) ← field "f" t
    return ((.own,"f",b),t)
  let (b,t) ← field "foo" t
  return ((.function,"foo",b),t)

def site : Reader (Site × String × Bool) := fun t => do
  if let some (b,t) := direct "o" "Object" t then return ((.object,"o",b),t)
  if let some (b,t) := direct "a" "Array" t then return ((.array,"a",b),t)
  custom t

def explicit (t : Tokens) : Option Program := do
  let (outer,t) ← initBool "res" t
  let ((place,name,b),t) ← site t
  let (v,t) ← sourceOf "arr" t
  let (want,[]) ← resultValue (← endLine (← take (each (some name)) t)) | none
  return ⟨.explicit place outer b want,.forEach,v⟩

end Read
end JsProof.Test262.ArrayThis
