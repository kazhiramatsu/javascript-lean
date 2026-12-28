import Test262IteratorInnerLevels

/-!
A sequence of actual requests, binding patterns and assertions,
retaining the order of done and value. All supported counter names
are unshadowed. Fresh declarations must stay fresh at execution.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorNested
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (Reader take word text datum number)
open IteratorPlan (Method staticRead hidden iterProto iterCtor)
open IteratorTrace (Memory Response Cell data root setLocal localValue stuck)
open Iteration (Record)
open Iteration.Helper (Request)
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey valueKey doneKey)
open IteratorStream (completed complete_ok Source iteratorKey)
open IteratorFrom (func cfg)
open IteratorBox.Driver (Actions)
open IteratorTrace (save sequence result)
open IteratorFrom (ObjectResult)
open IteratorInner (Mapper extend methodEffects)
open IteratorTrace (Action Member insert bump action)

abbrev Tokens := Lex.Tokens
def lexAll := IteratorStream.lexAll

inductive Setup where
  | finite (value : Datum) (reads start limit : Number) (stop more : ObjectResult)
  | getter (value : Datum) (reads start : Number) (done : Bool)
  | raises (outside inside : Number) (step : ObjectResult)
  | closed (code : Source)
  | nonObject (code : Source) (calls : Number) (input : Datum)
  | forwarded (code : Source) (calls : Number) (step : ObjectResult)
  deriving Repr, Lean.ToExpr

inductive Bind where
  | discard
  | named
  | unpack (valueFirst : Bool)
  deriving Repr, Lean.ToExpr

inductive Command where
  | request (q : Request) (binding : Bind)
  | error (name : String)
  | same (name : String) (property : Option String) (v : Datum)
  deriving Repr, Lean.ToExpr

structure Program where
  start : Setup
  body : List Command
  deriving Repr, Lean.ToExpr

def Command.assertion : Command → Bool
  | .request .. => false
  | _ => true

namespace Read
open IteratorStream.Read (checkStart)
open IteratorFrom.Read (close attempt)

def counter (name : String) : Reader Number := fun t => do
  let (n,t) ← number (← take [.word "let",.word name,.eq] t)
  return (n,← take [.semi] t)

def field (x : String) := x == "done" || x == "value"

def subject : Reader (String × Option String) := fun t => do
  let (x,t) ← word t
  if x == "result" then
    let (k,t) ← word (← take [.dot] t)
    guard (field k)
    return ((x,some k),t)
  guard (field x || ["mapperCalls","count","returnGets","nextGets","returnCount",
    "outerReturnCalls","innerReturnCalls"].contains x)
  return ((x,none),t)

def same : Reader Command := fun t => do
  let ((x,k),t) ← subject (← checkStart t)
  let (d,t) ← datum (← take [.comma] t)
  return (.same x k d,← close t)

def binding : Reader Bind := fun t => do
  if let some t := take [.word "let",.word "result",.eq] t then return (.named,t)
  if let some t := take [.word "let",.lc] t then
    let (a,t) ← word t
    let (b,t) ← word (← take [.comma] t)
    guard (field a && field b && a != b)
    return (.unpack (a == "value"),← take [.rc,.eq] t)
  return (.discard,t)

def call (x : String) (k : String) := take [.word x,.dot,.word k,.lp,.rp,.semi]

def request (x : String) : Reader Command := fun t => do
  let (b,t) ← binding t
  if let some t := call x "next" t then return (.request .next b,t)
  return (.request .leave b,← call x "return" t)

def error (x name : String) : Reader Command := fun t => do
  let t ← call x "next" (← attempt name t)
  return (.error name,← close (← take [.rc] t))

def command (x : String) : Reader Command := fun t =>
  request x t <|> same t <|> error x "TypeError" t <|> error x "Test262Error" t

def tail (x : String) (s : Setup) (t : Tokens) : Option Program := do
  let cmds ← IteratorFrom.Read.many (command x) 16 t
  guard (cmds.any Command.assertion)
  return ⟨s,cmds⟩

end Read
end JsProof.Test262.IteratorNested
