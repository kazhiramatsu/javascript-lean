import Test262ArrayOffsetSyntax

/-!
Hoisted auxiliary constructors, inline receivers and direct searches
with an object-valued offset. The operand and bound retain different
object identities. Every parsed trailing assertion is mandatory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal)
open IteratorCells.Read (binding value elements)
open IteratorCells.Id (root source control expected arrayProto arrayCtor repeated global)
open Assign (lengthKey indexKey)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayThis.Read (bool returned)
open ArrayPrepare (functionProto callId)
open ArrayPrepare.Read (small functionBody assertTrue)
open IteratorMutate (setValue assigned)
open ArraySearch (Method Request)
open ArraySearch.Gap (Replayed Accounted)
open ArrayHost (methodName)
open ArrayZero (Width arrayText joinId intrinsic ownNumber ownText inheritedNumber)

namespace Read

def auxiliaries : Reader Aux := fun t => do
  let t ← take [.word "foo",.dot,.word "prototype",.eq,.word "new",.word "Array",.lp] t
  let (xs,t) ← ArrayHost.Read.actuals 12 t
  let t ← take ([.semi,.word "function",.word "foo",.lp,.rp,.lc,.rc] ++ binding "f" ++
    [.word "new",.word "foo",.lp,.rp,.semi]) t
  if let some t := take (binding "o") t then
    let (s,t) ← widthText t
    let t ← take ([.semi] ++ ArrayZero.Read.lengthAssignment "f" ++ [.word "o",.semi]) t
    return (⟨xs,.textObject s⟩,t)
  let (v,t) ← value (← take (ArrayZero.Read.lengthAssignment "f") t)
  return (⟨xs,.primitive v⟩,← take [.semi] t)

def saved (t : Tokens) : Option Program := do
  let aux := auxiliaries t
  let (m,t) ← ArrayHost.Read.call (← take (binding "i") ((aux.map Prod.snd).getD t))
  let (w,t) ← width (← take [.lc,.word "length",.colon] t)
  let (x,t) ← value (← take [.rc,.comma] t)
  let (want,t) ← value (← take ([.rp,.semi] ++ same ++ [.word "i",.comma]) t)
  let [] ← endAssertion t | none
  return ⟨.saved (aux.map Prod.fst),.ordinary w,[⟨[],m,.atom x,want⟩]⟩

def items : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,t => do
    if let some t := take [.rb] t then return ([],t)
    let (x,t) ← entry true t
    if let some t := take [.rb] t then return ([x],t)
    let (rest,t) ← items n (← take [.comma] t)
    return (x::rest,t)

def direct : Reader Trial := fun t => do
  let (xs,t) ← items 18 (← take (same ++ [.lb]) t)
  let (m,t) ← ArrayHost.Read.method (← take [.dot] t)
  let (v,t) ← entry true (← take [.lp] t)
  let (want,t) ← value (← take [.comma,.word "fromIndex",.rp,.comma] t)
  return (⟨xs,m,v,want⟩,← endAssertion t)

def directs : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← direct t
    if t.isEmpty then return [x]
    return x::(← directs n t)

def position (t : Tokens) : Option Program := do
  let (s,t) ← widthText (← take (binding "fromIndex") t)
  let t ← take ([.semi] ++ binding "targetObj" ++ [.word "new",.word "RegExp",.lp,.rp,.semi]) t
  return ⟨.position,.ordinary (.textObject s),← directs 12 t⟩

end Read

def parse (t : Tokens) := Read.record t <|> Read.saved t <|> Read.position t
end JsProof.Test262.ArrayOffset
