import Test262ArrayHolderSyntax

/-!
The callback may be declared before the holder. Function declarations
are hoisted in this scope. No call occurs during initialization.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHolder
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
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayZero (arrayText joinId intrinsic)
open Compound.ArithmeticNumber (sum)
namespace Read

def declarations : Reader (Home × Handler × Bool) := fun t => do
  if let some ((cb,f),t) := handler t then
    let (a,t) ← home t
    return ((a,cb,f),t)
  let (a,t) ← home t
  let ((cb,f),t) ← handler t
  return ((a,cb,f),t)

def call (a : Home) : Reader Method := fun t => do
  let t ← take [.word a.name,.dot,.word a.property] t
  let (m,t) ← ArrayThis.Read.call t
  return (m,← take [.rp] t)

def output : Reader Goal := fun t => do
  let t ← take ([.semi] ++ same ++ [.word "resArr",.dot]) t
  if let some t := take [.word "length",.comma] t then
    let (n,t) ← small t
    return (.length n,← endAssertion t)
  let (s,t) ← text (← take [.word "toString",.lp,.rp,.comma] t)
  return (.text s,← endAssertion t)

def invoke (a : Home) : Reader (Method × Goal) := fun t => do
  if let some u := take [.word "assert",.lp] t then
    let (m,t) ← call a u
    return ((m,.truth),← endAssertion t)
  if let some u := take same t then
    let (m,t) ← call a u
    let (v,t) ← value (← take [.comma] t)
    return ((m,.value v),← endAssertion t)
  let (m,t) ← call a (← take (binding "resArr") t)
  guard (m == .filter || m == .map)
  let (g,t) ← output t
  return ((m,g),t)

def check (name : String) (t : Tokens) : Option Check := do
  let t ← take same t
  if let some t := take [.word "typeof",.word name] t then
    let (f,t) ← field t
    let (s,t) ← text (← take [.comma] t)
    let [] ← endAssertion t | none
    return .typeOf f s
  let (k,t) ← text (← take [.word name,.dot,.word "hasOwnProperty",.lp] t)
  let (yes,t) ← bool (← take [.rp,.comma] t)
  let [] ← endAssertion t | none
  return .own k yes

end Read

def parse (t : Tokens) : Option Program := do
  let ((a,cb,f),t) ← Read.declarations t
  guard (cb.target == "obj" || cb.target == a.name)
  let ((m,g),t) ← Read.invoke a t
  guard (m.folds == f)
  return ⟨a,cb,m,g,← Read.check a.name t⟩
end JsProof.Test262.ArrayHolder
