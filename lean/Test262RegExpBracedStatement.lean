import Test262RegExpBracedLex

/-! Physical lines keep the invoked expression apart from the expected
result. A comparison of arrays and a null assertion are different
harness operations. Mixing their continuations is rejected. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
namespace JsProof.Test262.RegExpBraced
open Objects
open Values (Text Number Datum)
open StringScripts (World State)
open StringFlags (Realm)
open RegExpCore (Pattern Class Member Code AnswerId)
open RegExpRawUnits (Rule code inspect Inspected inspected)
open RegExpSetSite (Literal Language Entered createRx entered)
open RegExpClassCapture (invoke Invoked invoked)
open RegExpMatch (Lookup)
open RegExpModifier (ctorName)
open RegExpLine (evalName)
open Objects.Compound.Power (Engine ExactAt)

open StringBraced (eat optional)

structure Start where
  compare : Bool
  src : Origin
  subject : Piece
  deriving Lean.ToExpr

inductive Item where
  | trivia
  | execute (cmd : Command)
  | start (s : Start)
  | finish (target : Option Piece)
  deriving Lean.ToExpr

abbrev Program := List Item

def strip : List Char → List Char
  | ' ' :: cs | '\t' :: cs => strip cs
  | cs => cs

def expectedTail : List Char → Option (Option Piece)
  | ['n','u','l','l',')',';'] => some none
  | '[' :: cs => do
    let (s,[']',')',';']) ← piece cs | none
    return some s
  | _ => none

def close (s : Start) (target : Option Piece) : Option Command := do
  guard (target.isSome = s.compare)
  return .exec ⟨s.src,s.subject,target⟩

def opening (cs : List Char) : Option (Start × List Char) := do
  let (compare,rest) := optional "assert.compareArray(" cs
  let next ← if compare then some rest else eat "assert.sameValue(" cs
  let (o,tail) ← origin next
  let (s,left) ← piece (← eat ".exec(" tail)
  return (⟨compare,o,s⟩,strip (← eat ")," left))

def statement (cs : List Char) : Option Item := do
  if cs.isEmpty || (eat "//" cs).isSome then return .trivia
  if let some x := malformed cs then return .execute (.syntaxError x)
  if let some x := expectedTail cs then return .finish x
  let (s,rest) ← opening cs
  if rest.isEmpty then return .start s
  return .execute (← close s (← expectedTail rest))

def line (s : String) : Option Item := do
  let cs := bytes s
  guard (cs.all (fun c => c == '\t' || (32 ≤ c.toNat && c.toNat < 127)))
  statement (strip cs)

def chunks (s : String) : Option (Array (String × Item)) := do
  let mut out := #[]
  for row in s.splitOn "\n" do
    out := out.push (row,← line row)
  return out

end JsProof.Test262.RegExpBraced
