import Test262IteratorFlatDelegateLoop

/-! Restricted productions for both yields. The simple generator
parameter must supply the initial value and the left operand of
every addition in the delegated array. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorFlatDelegate
open BoundInvocation (Input Reader distinct)
open PrototypeGuards (consume bool)
open JsProof.Test262.Runtime (Tokens)

def lexAll := IteratorMapped.lexAll

def yieldLines : Tokens → Bool
  | ⟨.word "yield",_⟩ :: ⟨_,true⟩ :: _ => false
  | _::ts => yieldLines ts
  | [] => true

def additions (name : String) : Nat → Reader (List Nat)
  | _,.rb :: t => some ([],t)
  | n+1,.word x :: .plus :: .number c :: .comma :: t => do
    guard (x == name)
    let (xs,rest) ← additions name n t
    return (c::xs,rest)
  | _+1,.word x :: .plus :: .number c :: .rb :: t => do
    guard (x == name)
    return ([c],t)
  | _,_ => none

def generator (ts : Input) : Option (List Nat × Input) := do
  let .word name :: t ← consume [.dot,.word "flatMap",.lp,.word "function",.star,.lp] ts | none
  guard (BoundInvocation.identifier name && name != "yield")
  let t ← consume [.rp,.lc,.word "yield",.word name,.semi,.word "yield",.star,.lb] t
  let (offsets,t) ← additions name 8 t
  return (offsets,← consume [.semi,.rc,.rp,.semi] t)

def observation (iter : String) : Reader String := fun ts => do
  let (name,t) ← IteratorMapped.declaration ts
  guard (name != iter && name != "assert" && name != "undefined")
  let t ← consume [.word iter,.dot,.word "next",.lp,.rp,.semi] t
  return (name,← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word name,.dot,.word "value",.comma] t)

def doneFlag (name : String) : Reader Bool := fun ts => do
  let .word b :: t ← consume [.word "assert",.dot,.word "sameValue",.lp,
    .word name,.dot,.word "done",.comma] (← PrototypeGlobals.finish ts) | none
  return (← bool b,← PrototypeGlobals.finish t)

end JsProof.Test262.IteratorFlatDelegate
