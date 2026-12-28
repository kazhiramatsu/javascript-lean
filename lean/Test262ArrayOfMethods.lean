import Test262ArrayOfSyntax

/-!
Constructor and setter bodies. A postfix increment and the throw
operand must stay on the same logical line. Adjacent assertions after
a call require a terminator or an actual JS line break.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take word text datum number Reader)
open IteratorBuild.Read (small expected equal instanceOf)
open IteratorCopy.Read (endAssertion endObject define)
open Assign (lengthKey indexKey)
open ArrayOf (Site Ops End)
open Assignment.Closing (Hooks)

namespace Read

def nextAssertion (t : Tokens) : Option Tokens :=
  match t with
  | ⟨.word "assert",_,true⟩::_ => some t
  | _ => take [.semi] t

theorem no_same_line (i : Nat) (rest : Tokens) :
    nextAssertion (⟨.word "assert",i,false⟩::rest) = none := rfl

def hits := binding "hits" ++ [.decimal 0,.semi]

def increment (t : Tokens) : Option Tokens := do
  let ⟨.word "++",_,false⟩::t ← take [.word "hits"] t | none
  take [.semi] t

def counted : Nat → Tokens → Option (List Trial)
  | 0,_ => none
  | _+1,[] => some []
  | n+1,t => do
    let (xs,t) ← applied "C" t
    let (len,t) ← expected [.word "len"] (← nextAssertion t)
    let (count,t) ← expected [.word "hits"] t
    return ⟨.count,xs,.values [.argument len,.hits count],false⟩::(← counted n t)

def counting (t : Tokens) : Option (List Trial) := do
  let t ← take ([.word "var",.word "len",.semi] ++ hits ++ [.word "function",.word "C",
    .lp,.word "length",.rp,.lc,.word "len",.eq,.word "length",.semi]) t
  counted 8 (← take [.rc] (← increment t))

def setter : Parts := define ++ [.word "this",.comma,.str (Assignments.ascii "length"),.comma,
  .lc,.word "set",.colon,.word "function",.lp]

def record (t : Tokens) : Option Program := do
  let t ← take (hits ++ [.word "var",.word "value",.semi,.word "var",.word "_this_",.semi] ++
    start "Pack" ++ setter ++ [.word "len",.rp,.lc]) t
  let t ← take ([.word "value",.eq,.word "len",.semi,.word "_this_",.eq,.word "this",.semi,
    .rc,.rc,.rp,.semi,.rc] ++ binding "result") (← increment t)
  let (xs,t) ← applied "Pack" t
  let (count,t) ← expected [.word "hits"] (← take [.semi] t)
  let (value,t) ← expected [.word "value"] t
  let [] ← equal [.word "_this_"] [.word "result"] t | none
  return ⟨[⟨.record,xs,.values [.hits count,.argument value,.receiver],false⟩]⟩

def raise (t : Tokens) : Option Tokens := do
  let ⟨.word "new",_,false⟩::t ← take [.word "throw"] t | none
  let t ← take [.word "Test262Error",.lp] t
  let t := match text t with | some (_,rest) => rest | none => t
  take [.rp,.semi] t

def inherited (name : String) (t : Tokens) : Option Tokens := do
  let t ← take (define ++ [.word name,.dot,.word "prototype",.comma,.str [48],.comma,.lc,
    .word "set",.colon,.word "function",.lp,.word "v",.rp,.lc]) t
  take [.rc,.rc,.rp,.semi] (← raise t)

def inheritedBoth (t : Tokens) : Option Program := do
  let t ← take (binding "arr") (← inherited "Array" t)
  let (a,t) ← direct t
  let (x,t) ← index "arr" (← take [.semi] t)
  let t ← inherited "Custom" (← take (start "Custom" ++ [.rc]) t)
  let (b,t) ← applied "Custom" (← take (binding "custom") t)
  let (y,[]) ← index "custom" (← take [.semi] t) | none
  return ⟨[⟨.array,a,.values [x],true⟩,⟨.user,b,.values [y],true⟩]⟩

def replace (t : Tokens) : Option Program := do
  let t ← take (binding "A" ++ [.word "function",.lp,.word "_length",.rp,.lc] ++ define ++
    [.word "this",.comma,.str [48],.comma,.lc,.word "value",.colon]) t
  let (seed,t) ← small t
  let t ← take [.comma,.word "writable",.colon,.word "false",.comma,.word "enumerable",
    .colon,.word "false",.comma,.word "configurable",.colon,.word "true"] t
  let (xs,t) ← applied "A" (← take ([.rp,.semi,.rc,.semi] ++ binding "res") (← endObject t))
  let t ← take [.semi,.word "verifyProperty",.lp,.word "res",.comma,.str [48],.comma,.lc,
    .word "value",.colon] t
  let (v,t) ← small t
  let t ← take [.comma,.word "writable",.colon,.word "true",.comma,.word "enumerable",
    .colon,.word "true",.comma,.word "configurable",.colon,.word "true"] t
  let [] ← take [.rp,.semi] (← endObject t) | none
  return ⟨[⟨.replace seed,xs,.descriptor v,false⟩]⟩
end Read
end JsProof.Test262.ArrayOf
