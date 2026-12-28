import Test262IteratorFindRead

/-!
Two invocations separated by fresh array and result bindings.
The first edits elements through splice, the second through push
followed by an indexed assignment. The first result is logged only
after the edit. No reference to an old array escapes its block.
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

def observations : Nat → Reader (List Observation)
  | 0,_ => none
  | n+1,t => do
    let some t := take (same ++ [.word "results",.lb]) t | return ([],t)
    let (i,t) ← small t
    let (v,t) ← value (← take [.rb,.comma] t)
    let (xs,t) ← observations n (← endAssertion t)
    return ((i,v)::xs,t)

def alteration (first : Bool) : Reader Change := fun t => do
  if first then
    let t ← take [.word "arr",.dot,.word "splice",.lp,.decimal 1,.comma,.decimal 1,.rp,.semi] t
    return (.remove,t)
  let (append,t) ← value (← take [.word "arr",.dot,.word "push",.lp] t)
  let (i,t) ← small (← take [.rp,.semi,.word "arr",.lb] t)
  let (update,t) ← value (← take [.rb,.eq] t)
  return (.grow append i update,← take [.semi] t)

def edit (xs : Elements) (first : Bool) : Reader Case := fun t => do
  let (m,t) ← member (← take [.word "arr"] t)
  let ⟨.equal true false,_,_⟩ :: t ← take [.word "function",.lp,.word "kValue",.rp,.lc,
    .word "if",.lp,.word "results",.dot,.word "length"] t | none
  let (change,t) ← alteration first (← take [.decimal 0,.rp,.lc] t)
  let (len,t) ← resultLength (← take ([.rc,.word "results",.dot,.word "push",.lp,
    .word "kValue",.rp,.semi] ++ endMethod) t)
  let (checks,t) ← observations 11 t
  guard (!checks.isEmpty)
  return (⟨m,.edit xs change len checks⟩,t)

def altered (ts : Tokens) : Option Program := do
  let (xs,t) ← declaration "arr" ts
  let (a,t) ← edit xs true (← take results t)
  let (ys,t) ← array (← take [.word "results",.eq,.lb,.rb,.semi,.word "arr",.eq] t)
  let (b,[]) ← edit ys false (← take [.semi] t) | none
  return ⟨[a,b]⟩

end Read

def parse (t : Tokens) : Option Program :=
  Read.arguments t <|> Read.altered t <|> Read.receivers t <|> Read.maximum t <|>
  Read.empty t <|> Read.failed t <|> Read.symbol t <|> (Read.invalidCases 12 t).map Program.mk
end JsProof.Test262.IteratorFind
