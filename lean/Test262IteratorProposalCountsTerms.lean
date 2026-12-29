import Test262IteratorProposalCountsSteps

/-! Distinguish prechecks and post-increment tests from their source
positions. Every threshold and return expression is independently
parsed. The counter and optional flag have distinct lexical bindings. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 22000
namespace JsProof.Test262.IteratorProposalCounts
open BoundInvocation (Input Reader)
open PrototypeGuards (consume)
open JsProof.Test262.Runtime (Tokens)

def piece (line : Bool) : Char → List Char → Option (Runtime.Lex.Part × List Char)
  | '<','='::t => some (.symbol (.word "<="),t)
  | c,t => IteratorProposalGroups.piece line c t

def scan : Nat → Bool → List Char → Option Tokens
  | 0,_,_ => none
  | _+1,_,[] => some []
  | n+1,line,c::cs => do
    let (p,t) ← piece line c cs
    return p.emit line (← scan n p.after t)

def lexAll (s : String) : JsProof.Result Tokens := do
  let cs := bytes s
  let some ts := scan (cs.length+1) true cs | JsProof.reject "syntax" "unsupported iterator counter token"
  return ts

def binding : Reader (String × Bool)
  | .word "let" :: .word x :: .eq :: .number 0 :: .semi :: t => some ((x,false),t)
  | .word "let" :: .word x :: .eq :: .word "false" :: .semi :: t => some ((x,true),t)
  | _ => none

def bindings : Reader (List (String × Bool)) := fun ts => do
  let (x,t) ← binding ts
  if let some (y,t) := binding t then return ([x,y],t)
  return ([x],t)

def live (x : String) : Reader (Option Nat) := fun ts => do
  let token :: t ← consume [.word "return",.lc,.word "done",.colon,.word "false",
    .comma,.word "value",.colon] ts | none
  let t ← consume [.rc,.semi] t
  match token with
  | .word y => do guard (x == y); return (none,t)
  | .number n => return (some n,t)
  | _ => none

def done := consume [.word "return",.lc,.word "done",.colon,.word "true",
  .comma,.word "value",.colon,.word "undefined",.rc,.semi]

def condition : Reader (String × Test)
  | .word "if" :: .lp :: .word x :: op :: .number n :: .rp :: .lc :: t => do
    match op with
    | .word "<" => return ((x,.lt n),t)
    | .word "<=" => return ((x,.le n),t)
    | .same => return ((x,.equal n),t)
    | _ => none
  | _ => none

structure Increment where
  name : String
  pre : Bool
  test : Test
  number : Option Nat

def body : Reader Increment := fun ts => do
  let t ← consume [.word "next",.lp,.rp,.lc] ts
  if let .word "++" :: .word x :: .semi :: t := t then
    if let some ((y,test),t) := condition t then
      guard (x == y)
      let (literal,t) ← live x t
      let t ← done (← consume [.rc] t)
      return (⟨x,false,test,literal⟩,← consume [.rc,.comma] t)
    let (literal,t) ← live x t
    return (⟨x,false,.always,literal⟩,← consume [.rc,.comma] t)
  let ((x,test),t) ← condition t
  let (literal,t) ← live x (← consume [.word "++",.word x,.semi] t)
  let t ← done (← consume [.rc,.word "else",.lc] t)
  return (⟨x,true,test,literal⟩,← consume [.rc,.rc,.comma] t)

def failBody (t : Input) : Option Input := do
  let t ← consume [.word "throw",.word "new",.word "Test262Error",.lp] t
  let t := match t with
    | .str _ :: rest => rest
    | _ => t
  consume [.rp,.semi,.rc] t

def leaveBody (extra : List (String × Bool)) : Reader Exit := fun ts => do
  let getter := consume [.word "get"] ts
  let t ← consume [.word "return",.lp,.rp,.lc] (getter.getD ts)
  if let some end_ := failBody t then
    guard (extra.all (fun x => !x.2))
    return (if getter.isSome then .throwGetter else .throwMethod,end_)
  guard (getter.isNone)
  let [(name,flag)] := extra | none
  let t ← if flag then consume [.word name,.eq,.word "true",.semi] t
    else consume [.word "++",.word name,.semi] t
  return (if flag then .close else .count,← consume [.word "return",.lc,.rc,.semi,.rc] t)

end JsProof.Test262.IteratorProposalCounts
