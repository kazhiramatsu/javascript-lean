import Test262IteratorClosureRun

/-! Class and callback declarations. A bare identifier assignment in
a class body is distinct from a write through this. Only the latter
is admitted for a return method by this grammar. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
namespace JsProof.Test262.IteratorClosure
open BoundInvocation (Reader Input distinct)
open PrototypeGuards (consume bool)
open IteratorPlan (Method)

def guardFrom (x base : String) (ts : Input) : Option Input := do
  guard (BoundInvocation.identifier x)
  consume [.word "extends",.word base,.lc] ts

def throwBody (err : String) := consume
  [.word "throw",.word "new",.word err,.lp,.rp,.semi,.rc]

def nextBody : Reader Next
  | .word "return" :: ts => do
    let tail ← consume [.lc,.word "done",.colon,.word "this",.dot,.word "closed"] ts
    let (extra,t) ← match tail with
      | .comma :: rest => do
        let u ← consume [.word "value",.colon,.word "undefined"] rest
        some (true,u)
      | _ => some (false,tail)
    return (.step extra,← consume [.rc,.semi,.rc] t)
  | ts => do return (.throws,← throwBody "Error" ts)

def fieldDecl : Reader (Option Field)
  | .rc :: tail => some (none,tail)
  | .word "closed" :: .eq :: .word initial :: ts => do
    let .word write :: tail ← consume [.semi,.word "return",.lp,.rp,.lc,
      .word "this",.dot,.word "closed",.eq] ts | none
    return (some ⟨← bool initial,← bool write⟩,← consume [.semi,.rc,.rc] tail)
  | _ => none

def parameters : Reader (List String)
  | .lp :: .rp :: .arrow :: ts => some ([],ts)
  | .lp :: .word x :: .rp :: .arrow :: ts
  | .word x :: .arrow :: ts => some ([x],ts)
  | .lp :: .word x :: .comma :: .word y :: .rp :: .arrow :: ts => some ([x,y],ts)
  | _ => none

def lambda (ts : Input) : Option (FunctionArg × Input) := do
  let (names,t) ← parameters ts
  guard (distinct names)
  match t with
  | .lc :: .rc :: .semi :: tail => some (.dormant,tail)
  | .lc :: tail =>
    let .semi :: rest ← throwBody "Error" tail | none
    return (.throws,rest)
  | _ =>
    let .semi :: tail ← IteratorInputs.closure ts | none
    return (.dormant,tail)

def declareIterator (cls : String) (names : List String) : Reader String
  | .word "const" :: .word it :: .eq :: ts => do
    guard (distinct (cls :: it :: names))
    return (it,← consume [.word "new",.word cls,.lp,.rp,.semi] ts)
  | _ => none

def observe (it : String) (ts : Input) : Option (Bool × Input) := do
  let .word v :: tail ← consume [.word "assert",.dot,.word "sameValue",.lp,.word it,
    .dot,.word "closed",.comma] ts | none
  return (← bool v,← PrototypeGlobals.finish tail)

def assertion (it : String) (ts : Input) : Option ((String × Method) × Input) := do
  let .word error :: tail ← consume [.word "assert",.dot,.word "throws",.lp] ts | none
  let .word x :: .lp :: rest ← consume [.comma,.lp,.rp,.arrow,.word it,.dot] tail | none
  let method ← Method.ofName x
  guard (!method.suspends)
  return ((error,method),rest)

end JsProof.Test262.IteratorClosure
