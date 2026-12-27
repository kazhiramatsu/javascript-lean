import Test262PrivateGeneratorRead

/-!
The next call is immediate and supplies no value. Its result can be
observed through value or done. A private call must occur, and the
property-helper include must agree with the parsed operations.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Classes.PrivateGenerator
open Values Objects

structure Request where
  receiver : String
  name : String
  items : List Datum
  projection : Projection
  expected : Datum
  deriving Repr, DecidableEq, Lean.ToExpr

inductive Check where
  | delegated (request : Request)
  | ordinary (check : Fields.Check)
  deriving Repr, DecidableEq, Lean.ToExpr

def Check.helper : Check → Bool
  | .ordinary check => check.descriptor
  | .delegated _ => false

def Check.invoked : Check → Bool
  | .delegated _ => true
  | .ordinary _ => false

structure Program where
  subject : Subject
  checks : List Check
  deriving Repr, DecidableEq, Lean.ToExpr

def Program.helpers (p : Program) := p.checks.any Check.helper

private def arrayItems : Nat → Fields.Tokens → Option (List Datum × Fields.Tokens)
  | _, ⟨.rb,_⟩ :: tail => some ([],tail)
  | 0, _ => none
  | n+1, ts => do
    let (item,rest) ← Fields.scalar ts
    let value ← item.datum
    if let some tail := Fields.eat .comma rest then
      let (others,more) ← arrayItems n tail
      return (value :: others,more)
    return ([value],← Fields.eat .rb rest)

private def call (ts : Fields.Tokens) :
    Option (String × String × List Datum × Fields.Tokens) := do
  let (receiver,ts) ← Fields.word ts
  guard (Fields.classBinding receiver)
  let (name,ts) ← Fields.identName (← Fields.eat .dot ts)
  let input ← Fields.eat .lb (← Fields.eat .lp ts)
  let (items,ts) ← arrayItems 16 input
  return (receiver,name,items,← Fields.eat .rp ts)

private def nextCall (ts : Fields.Tokens) : Option (Projection × Fields.Tokens) := do
  let ts ← Fields.eat (.word "next") (← Fields.eat .dot ts)
  let ts ← Fields.eat .rp (← Fields.eat .lp ts)
  let (what,rest) ← Fields.word (← Fields.eat .dot ts)
  if what = "value" then return (.value,rest)
  if what = "done" then return (.done,rest)
  none

private def endCall (ts : Fields.Tokens) : Option Fields.Tokens := do
  match ts with
  | ⟨.comma,_⟩ :: ⟨.text _,_⟩ :: rest => Fields.statementEnd (← Fields.eat .rp rest)
  | _ => Fields.statementEnd (← Fields.eat .rp ts)

def request (ts : Fields.Tokens) : Option (Request × Fields.Tokens) := do
  let ts ← Fields.eat .dot (← Fields.eat (.word "assert") ts)
  let ts ← Fields.eat .lp (← Fields.eat (.word "sameValue") ts)
  let (receiver,name,items,ts) ← call ts
  let (projection,ts) ← nextCall ts
  let (value,ts) ← Fields.scalar (← Fields.eat .comma ts)
  return (⟨receiver,name,items,projection,← value.datum⟩,← endCall ts)

def checks : Nat → Fields.Tokens → Option (List Check)
  | _, [] => some []
  | 0, _ => none
  | n+1, ts => do
    if let some (req,rest) := request ts then
      return .delegated req :: (← checks n rest)
    let (check,rest) ← Fields.check ts
    return .ordinary check :: (← checks n rest)

def parse (ts : Tokens) : Option Program := do
  let (s,rest) ← subject ts
  let body ← checks 64 rest
  guard (body.any Check.invoked)
  return ⟨s,body⟩

theorem parsed_call {ts p} (ok : parse ts = some p) :
    p.checks.any Check.invoked = true := by
  rw [parse] at ok
  obtain ⟨⟨s,rest⟩,_,ok⟩ := Fields.splitBind ok
  obtain ⟨body,_,ok⟩ := Fields.splitBind ok
  change (do guard (body.any Check.invoked)
             return Program.mk s body) = some p at ok
  cases hit : body.any Check.invoked with
  | false => rw [hit] at ok; cases ok
  | true => rw [hit] at ok; cases ok; exact hit
end JsProof.Test262.Classes.PrivateGenerator
