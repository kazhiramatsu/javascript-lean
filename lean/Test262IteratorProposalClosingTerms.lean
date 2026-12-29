import Test262IteratorProposalClosingSteps

/-! The same lexeme cannot denote an increment unless both plus
characters are adjacent. Only declared counters may be incremented. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalClosing
open BoundInvocation (Input Reader distinct)
open IteratorProposalSteps (throwing brace result assertion)
open PrototypeGuards (consume bool)
open PrototypeGlobals (finish)
open Objects.Iteration.Helper (Request)

def zero : Reader String
  | .word "let" :: .word x :: .eq :: .number 0 :: .semi :: t => some (x,t)
  | _ => none

def counters (ts : Input) : List String × Input :=
  match zero ts with
  | none => ([],ts)
  | some (x,t) =>
    match zero t with
    | some (y,u) => ([x,y],u)
    | none => ([x],t)

def step : Reader Next := fun ts => do
  if let some (e,t) := throwing ts then return (.fault (.onCall e),t)
  let t ← consume [.word "return"] ts
  if let some rest := consume [.word "null",.semi,.rc] t then return (.fault .nullResult,rest)
  let t ← consume [.lc] t
  if let some (s,u) := result t then return (.fault s,← consume [.semi,.rc] u)
  let .word done :: .comma :: .word "value" :: .colon :: item :: t ←
    consume [.word "done",.colon] t | none
  let v ← match item with
    | .word "undefined" => some none
    | .number n => some (some n)
    | _ => none
  return (.result (← bool done) v,← consume [.semi,.rc] (← brace t))

def stepMember : Reader (Option String × Next) := fun ts => do
  let t ← consume [.word "next",.lp,.rp,.lc] ts
  if let .word "++" :: .word x :: .semi :: rest := t then
    let (s,u) ← step rest
    return ((some x,s),u)
  let (s,u) ← step t
  return ((none,s),u)

def closeMemberRead : Reader (Option String × Return) := fun ts => do
  if let .word "get" :: t := ts then
    let (e,u) ← throwing (← consume [.word "return",.lp,.rp,.lc] t)
    return ((none,.getter e),u)
  let t ← consume [.word "return",.lp,.rp,.lc] ts
  if let some (e,u) := throwing t then return ((none,.method e),u)
  let .word "++" :: .word x :: .semi :: t := t | none
  return ((some x,.count),← consume [.word "return",.lc,.rc,.semi,.rc] t)

structure Env where
  cls : String
  it : String
  canAssign : Bool
  steps : Option String
  returns : Option String
  names : List String

def Env.slot (env : Env) (x : String) : Option Counter :=
  if env.steps = some x then some .advance else if env.returns = some x then some .close else none

def construct (cls : String) : Reader Invocation := fun ts => do
  let .word method :: .lp :: .number w :: .rp :: .semi :: t ←
    consume [.word "new",.word cls,.lp,.rp,.dot] ts | none
  let m ← IteratorProposal.ofName method
  guard (decide (m ≠ .includes))
  return (⟨m,w⟩,t)

def operation (it : String) : Reader Request := fun ts => do
  let .word op :: .lp :: .rp :: .semi :: t ← consume [.word it,.dot] ts | none
  match op with
  | "next" => return (.next,t)
  | "return" => return (.leave,t)
  | _ => none

def checkStep (resultName : String) : Reader Bool := fun ts => do
  let field := fun k => consume [.word "assert",.dot,.word "sameValue",.lp,
    .word resultName,.dot,.word k,.comma]
  let .word d :: t ← field "done" ts | none
  let .word "undefined" :: t ← field "value" (← finish t) | none
  return (← bool d,← finish t)

end JsProof.Test262.IteratorProposalClosing
