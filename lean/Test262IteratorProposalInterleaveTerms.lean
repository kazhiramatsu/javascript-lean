import Test262IteratorProposalInterleaveSteps

/-! Validate every operation's receiver, every reused result binding
and both fields of each asserted result. Destructuring may occur once.
No parser restart discards a pending statement. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.IteratorProposalInterleave
open BoundInvocation (Input Reader distinct)
open PrototypeGlobals (finish)
open PrototypeGuards (consume bool)
open IteratorProposalGroups (listing)

structure Env where
  source : String
  helper : String
  result : Option String := none
  unpacked : Bool := false

def readNext (e : Env) : Reader Operation
  | .word name :: .dot :: .word "next" :: .lp :: .rp :: .semi :: t => do
    if name == e.source then return (.generator,t)
    guard (name == e.helper)
    return (.helper,t)
  | _ => none

def field (result : Option String) (name : String) : Input :=
  match result with
  | none => [.word name]
  | some x => [.word x,.dot,.word name]

def expect (result : Option String) : Reader Expected := fun ts => do
  let .word method :: .lp :: ts ← consume [.word "assert",.dot] ts | none
  let t ← consume (field result "value" ++ [.comma]) ts
  match method,t with
  | "sameValue",.word "undefined" :: t => return (.undef,← finish t)
  | "sameValue",.number n :: t => return (.number n,← finish t)
  | "compareArray",.lb :: t =>
    let (ns,t) ← listing 16 t
    return (.array ns,← finish t)
  | _,_ => none

def peek (e : Env) (result : Option String) : Reader Command := fun ts => do
  let (o,t) ← readNext e ts
  let (x,t) ← expect result t
  let t ← consume [.word "assert",.dot,.word "sameValue",.lp] t
  let .word b :: t ← consume (field result "done" ++ [.comma]) t | none
  return (.peek o x (← bool b),← finish t)

def statement (e : Env) : Reader (Command × Env)
  | .word "let" :: .lc :: .word "value" :: .comma :: .word "done" :: .rc :: .eq :: t => do
    guard (!e.unpacked)
    let (c,t) ← peek e none t
    return ((c,{e with unpacked := true}),t)
  | .word "let" :: .word x :: .eq :: t => do
    guard (e.result.isNone && distinct [e.source,e.helper,x,"value","done"])
    let (c,t) ← peek e (some x) t
    return ((c,{e with result := some x}),t)
  | .word x :: .eq :: t => do
    guard (decide (e.result = some x))
    let (c,t) ← peek e (some x) t
    return ((c,e),t)
  | .word x :: .dot :: .word "return" :: .lp :: .rp :: .semi :: t => do
    guard (x == e.source)
    return ((.close,e),t)
  | _ => none

def commands : Nat → Env → Input → Option (List Command)
  | _,_,[] => some []
  | 0,_,_ => none
  | n+1,e,t => do
    let ((c,next),t) ← statement e t
    return c::(← commands n next t)

end JsProof.Test262.IteratorProposalInterleave
