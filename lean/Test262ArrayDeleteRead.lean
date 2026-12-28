import Test262ArrayDeleteSyntax

/-!
Read callback effects, prototype cleanup and result captures. Neither the
condition nor its return expressions permit hidden calls or coercions.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayDelete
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
namespace Read

def equal : Tokens → Option Tokens
  | ⟨.equal false false,_,_⟩::t => some t
  | _ => none

def relation : Reader Relation
  | ⟨.word ">",_,_⟩::t => some (.greater,t)
  | ⟨.word "<",_,_⟩::t => some (.less,t)
  | t => equal t |>.map (Relation.equal, ·)

def response : Reader Datum := fun t => do
  let (d,t) ← value (← returned t)
  return (d,← take [.semi] t)

def choose : Reader Action := fun t => do
  let (op,t) ← relation (← take [.word "if",.lp,.word "val"] t)
  let (n,t) ← small t
  let (a,t) ← response (← take [.rp] t)
  let (b,t) ← response (← take [.word "else"] t)
  return (.choose op n a b,t)

def cbHeader (fold : Bool) (t : Tokens) : Option Tokens := do
  if let some u := take (header fold) t then return u
  guard (!fold)
  take [.word "function",.word "callbackfn",.lp,.word "val",.comma,.word "Idx",
    .comma,.word "obj",.rp,.lc] t

def conditional : Reader Handler := fun t => do
  let t ← equal (← take [.word "if",.lp,.word "callCnt"] t)
  let (n,t) ← small t
  let (i,t) ← oneDelete "arr" (← take [.rp] t)
  return (⟨[i],.count (some n)⟩,← take [.rc] (← plusOne t))

def body (src : String) (fold counter : Bool) : Reader Handler := fun t => do
  let t ← cbHeader fold t
  if counter && !fold then
    if let some ans := conditional t then return ans
  let (ks,t) ← deletes src 12 t
  if counter then
    let t ← plusOne t
    if fold then
      return (⟨ks,.current⟩,← take [.word "curVal",.semi,.rc] (← returned t))
    return (⟨ks,.count none⟩,← take [.rc] t)
  if fold then
    if let some t := take [.rc] t then return (⟨ks,.empty⟩,t)
    let t ← take [.word "prevVal",.plus,.word "curVal",.semi,.rc] (← returned t)
    return (⟨ks,.add⟩,t)
  let (a,t) ← choose t
  return (⟨ks,a⟩,← take [.rc] t)

def slots (name : String) : Nat → Tokens → Option (List Pair)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (i,t) ← location name (← take same t)
    let (v,t) ← value (← take [.comma] t)
    return (i,v)::(← slots name n (← endAssertion t))

def result (x : String) (t : Tokens) : Option Goal := do
  let t ← take (same ++ [.word x]) t
  if let some t := take [.dot,.word "length",.comma] t then
    let (n,t) ← small t
    return .slots n (← slots x 12 (← endAssertion t))
  let (v,t) ← value (← take [.comma] t)
  let [] ← endAssertion t | none
  return .same v

def saveCall (name : String) : Reader (Method × String) := fun t => do
  let (result,t) ← word (← take [.word "var"] t)
  guard (result == "res" || result == "resArr")
  let (m,t) ← ArrayThis.Read.call (← take [.eq,.word name] t)
  return ((m,result),← take [.rp,.semi] t)

def compare (name : String) (t : Tokens) : Option Program := do
  let fold := (take (header true) t).isSome
  let (cb,t) ← body name fold false t
  let (slot,t) ← parentWrite t
  let (xs,t) ← declaration name t
  let ((m,x),t) ← saveCall name t
  guard (m.folds == fold)
  let t ← clean slot.1 t
  return ⟨.items xs,some slot,[],none,cb,m,← result x t⟩

end Read
end JsProof.Test262.ArrayDelete
