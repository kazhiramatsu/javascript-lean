import Test262ArrayPrimitiveSyntax

/-!
Only two catch forms are accepted. A catch following a normal
observation is never used to rescue a failed assertion. A throw check
requires the operation itself to fail before the diagnostic is evaluated.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayPrimitive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take text datum word number Reader)
open IteratorCopy.Read (endAssertion)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open Arrays

namespace Read

def catchHead : Parts := [.rc,.word "catch",.lp,.word "e",.rp,.lc,.word "assert",.dot]
def same : Parts := [.word "assert",.dot,.word "sameValue",.lp]

def readKey : Reader Text
  | ⟨.decimal n,_,_⟩::t => do guard (n < 10); return ([48+n],t)
  | t => text t

def target : Reader Text := fun t => do
  if let some t := take length t then return (ascii "length",t)
  let (s,t) ← readKey (← take [.word "x",.lb] t)
  return (s,← take [.rb] t)

def observed (attempt : Bool) : Reader Claim := fun t => do
  let (k,t) ← target (← take same t)
  let (v,t) ← datum (← take [.comma] t)
  let t ← endAssertion t
  if !attempt then return (.observed k v none,t)
  let (x,t) ← text (← take (catchHead ++ [.word "notSameValue",.lp,.word "e",.comma]) t)
  return (.observed k v (some x),← take [.rc] (← endAssertion t))

def caught : Reader Claim := fun t => do
  let t ← take (catchHead ++ [.word "sameValue",.lp,.word "e"]) t
  if let some t := take [.comma] t then
    let (msg,t) ← text t
    return (.caught msg,← take [.rc] (← endAssertion t))
  let t ← take [.word "instanceof",.word "TypeError",.comma,.word "true"] t
  return (.typeError,← take [.rc] (← endAssertion t))

def abrupt (action : Operation) : Reader Claim := fun t => do
  let (ref,t) ← match action with
    | .assignLength => (take (length ++ [.semi]) t).map (length,·)
    | .readKey => some (index,t)
    | .assignKey .. => none
  let ⟨.word "new",_,false⟩::t ← take [.word "throw"] t | none
  let (_,t) ← text (← take [.word "Test262Error",.lp] t)
  caught (← take ([.plus,.lp] ++ ref ++ [.rp,.rp,.semi]) t)

def clause (first : Bool) : Reader Trial := fun t => do
  let attempt := take [.word "try",.lc] t
  let start := if first then [.word "var"] else ([] : Parts)
  let t ← take (start ++ [.word "x",.eq,.lb,.rb,.semi]) (attempt.getD t)
  let ((m,a),t) ← expression t
  if attempt.isSome then
    if let some (c,u) := abrupt a t then return (⟨m,a,c⟩,u)
  let (c,t) ← observed attempt.isSome t
  return (⟨m,a,c⟩,t)

def rest : Nat → Tokens → Option (List Trial)
  | _,[] => some []
  | 0,_ => none
  | n+1,t => do
    let (x,t) ← clause false t
    return x::(← rest n t)
end Read

def parse (t : Tokens) : Option Program := do
  let (x,t) ← Read.clause true t
  return ⟨x::(← Read.rest 15 t)⟩
end JsProof.Test262.ArrayPrimitive
