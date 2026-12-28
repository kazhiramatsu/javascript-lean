import Test262IteratorFindSyntax

/-!
Capture every arguments record and every asserted array index.
The this cases distinguish the outer Script global from an explicit
object. The maximum-index form preserves the actual length expression
and compares the first logged index with a separate literal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorFind
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)

open IteratorCells (State Memory Elements Observation)
open IteratorCells.Read (Atoms array declaration binding value)
open IteratorBuild.Read (small equal expected same)
open IteratorCopy.Read (endAssertion closeCall thrown)
open IteratorCells.Id (source control global mapFn)

namespace Read

def signature (t : Tokens) : Option (Bool × Tokens) := do
  let t ← take [.word "function",.lp] t
  if let some t := take [.rp,.lc] t then return (false,t)
  return (true,← take [.word "kValue",.comma,.word "k",.comma,.word "O",.rp,.lc] t)

def endMethod : Atoms := [.rc,.rp,.semi]

def resultAt (i : Nat) : Atoms := [.word "result",.lb,.decimal i,.rb]

def report (first : Bool) : Reader Report := fun t => do
  let head := if first then binding "result" else [.word "result",.eq]
  let (position,t) ← small (← take (head ++ [.word "results",.lb]) t)
  let (element,t) ← expected (resultAt 0) (← take [.rb,.semi] t)
  let (index,t) ← expected (resultAt 1) t
  let t ← equal (resultAt 2) [.word "arr"] t
  let (arity,t) ← expected [.word "result",.dot,.word "length"] t
  return (⟨position,element,index,arity⟩,t)

def results := binding "results" ++ [.lb,.rb,.semi]

def resultLength := expected [.word "results",.dot,.word "length"]

def arguments (ts : Tokens) : Option Program := do
  let (xs,t) ← declaration "arr" ts
  let (m,t) ← member (← take (results ++ [.word "arr"]) t)
  let (formals,t) ← signature t
  let (len,t) ← resultLength (← take ([.word "results",.dot,.word "push",.lp,.word "arguments",
    .rp,.semi] ++ endMethod) t)
  let (x,t) ← report true t
  let (y,t) ← report false t
  let (z,[]) ← report false t | none
  return ⟨[⟨m,.arguments formals xs len [x,y,z]⟩]⟩

def receiverCase (explicit : Bool) : Reader Case := fun t => do
  let (xs,t) ← array t
  guard (!xs.isEmpty)
  let (m,t) ← member t
  let (formal,t) ← signature t
  let t ← take [.word "result",.eq,.word "this",.semi,.rc] t
  let t ← if explicit then take [.comma,.word "o"] t else some t
  let (x,t) ← word (← take ([.rp,.semi] ++ same ++ [.word "result",.comma]) t)
  let name ← match x with
    | "this" => some This.global
    | "undefined" => some .undef
    | "o" => if explicit then some .explicit else none
    | _ => none
  return (⟨m,.receiver formal explicit xs name⟩,← endAssertion t)

def receivers (t : Tokens) : Option Program := do
  let (x,t) ← receiverCase false (← take [.word "var",.word "result",.semi] t)
  let (y,[]) ← receiverCase true (← take (binding "o" ++ [.lc,.rc,.semi]) t) | none
  return ⟨[x,y]⟩

def maximum (t : Tokens) : Option Program := do
  let (.number len,t) ← value (← take (binding "tooBigLength") t) | none
  let (.number n,t) ← value (← take ([.semi] ++ binding "maxExpectedIndex") t) | none
  let t ← take ([.semi] ++ binding "arrayLike" ++ [.lc,.word "length",.colon,
    .word "tooBigLength",.rc,.semi] ++ binding "calledWithIndex" ++ [.lb,.rb,.semi,
    .word "Array",.dot,.word "prototype",.dot]) t
  let (m,t) ← method t
  let t ← take [.dot,.word "call",.lp,.word "arrayLike",.comma,.word "function",.lp,
    .word "_value",.comma,.word "index",.rp,.lc,.word "calledWithIndex",.dot,.word "push",
    .lp,.word "index",.rp,.semi,.word "return",.word "true",.semi,.rc,.rp,.semi] t
  let (cnt,t) ← expected [.word "calledWithIndex",.dot,.word "length"] t
  let [] ← equal [.word "calledWithIndex",.lb,.decimal 0,.rb] [.word "maxExpectedIndex"] t | none
  return ⟨[⟨m,.maximum len (.number n) cnt⟩]⟩

end Read
end JsProof.Test262.IteratorFind
