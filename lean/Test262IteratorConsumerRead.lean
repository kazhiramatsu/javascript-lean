import Test262IteratorConsumerRun

/-! The reader keeps a single derived class and a reassignable local
for reduce. The map factory captures its own parameter in next. An
abrupt evaluation outside assert.throws cannot satisfy the assertion. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorConsumer
open JsProof.Test262.Runtime (Tokens)
open BoundInvocation (Input Reader distinct)
open PrototypeGlobals (finish)
open IteratorPass (primitive)

abbrev lexAll := IteratorAdapt.lexAll
abbrev skip := PrototypeGuards.consume

def assertion (ts : Input) : Option (Bool × Input) := do
  let .word x :: ts ← skip [.word "assert",.dot,.word "throws",.lp] ts | none
  guard (x == "TypeError" || x == "RangeError")
  return (x == "TypeError", ← skip [.comma,.lp,.rp,.arrow] ts)

def tries (attempt : Reader Attempt) : Nat → Input → Option (List Attempt)
  | _,[] => some []
  | 0,_ => none
  | n+1,ts => do
    let (q,t) ← attempt ts
    return q :: (← tries attempt n t)

def eager (cls cb it : String) (ts : Input) : Option (Attempt × Input) := do
  let (v,t) ← primitive (← skip [.word it,.eq,.word "new",.word cls,.lp] ts)
  let (want,t) ← assertion (← skip [.rp,.semi] t)
  let tail ← skip [.word it,.dot,.word "reduce",.lp,.word cb,.rp] t
  return (⟨v,want⟩, ← finish tail)

def lazyAttempt (fn cb : String) (ts : Input) : Option (Attempt × Input) := do
  let (want,t) ← assertion ts
  let (v,t) ← primitive (← skip [.word fn,.lp] t)
  let tail ← skip [.rp,.dot,.word "map",.lp,.word cb,.rp,.dot,.word "next",.lp,.rp] t
  return (⟨v,want⟩, ← finish tail)

def derived (cls : String) (ts : Input) : Option Program := do
  let .word x :: t ← skip [.word "extends",.word "Iterator",.lc,.word "constructor",.lp] ts | none
  guard (BoundInvocation.identifier x)
  let .word cb :: .eq :: t ← skip [.rp,.lc,.word "super",.lp,.rp,.semi,.word "this",.dot,
    .word "value",.eq,.word x,.semi,.rc,.word "next",.lp,.rp,.lc,.word "return",.word "this",
    .dot,.word "value",.semi,.rc,.rc,.word "const"] t | none
  let .semi :: .word "let" :: .word it :: t ← IteratorInputs.closure t | none
  guard (distinct [cls,cb,it])
  let q :: qs ← tries (eager cls cb it) 16 (.word it :: t) | none
  return ⟨.reduced,q::qs⟩

def factory (fn : String) (ts : Input) : Option Program := do
  let .word x :: t := ts | none
  guard (BoundInvocation.identifier x)
  let .word cb :: .eq :: t ← skip [.arrow,.word "Object",.dot,.word "setPrototypeOf",.lp,.lc,
    .word "next",.colon,.lp,.rp,.arrow,.word x,.comma,.rc,.comma,.word "Iterator",.dot,
    .word "prototype",.rp,.semi,.word "const"] t | none
  guard (distinct [fn,cb])
  let .semi :: t ← IteratorInputs.closure t | none
  let q :: qs ← tries (lazyAttempt fn cb) 16 t | none
  return ⟨.mapped,q::qs⟩

def decode : Input → Option Program
  | .word "const" :: .word fn :: .eq :: t => factory fn t
  | .word "class" :: .word cls :: t => derived cls t
  | _ => none

def parse (ts : Tokens) : Option Program := do
  guard (PrototypeGuards.lines ts && IteratorInputs.arrows ts)
  decode (ts.map Runtime.Token.lexeme)

theorem parsed {ts : Tokens} {p : Program} (ok : parse ts = some p) :
    (PrototypeGuards.lines ts && IteratorInputs.arrows ts) = true ∧
      decode (ts.map Runtime.Token.lexeme) = some p :=
  DescriptorScripts.guard_then.mp ok

end JsProof.Test262.IteratorConsumer
