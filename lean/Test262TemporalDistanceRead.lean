import Test262TemporalDistanceInvoke

/-!
Read exact date declarations and duration assertions. The six time
fields must be spelled as zero. A separator between fragments is
always a line terminator and the next production starts with a word.
Only the final assertion in each fragment may omit its semicolon.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDistance
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Store State seek storedDate Scope)
open Options (Measure)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

open TemporalMove (Statement)
open TemporalLex (Tokens take string)
open TemporalMerge.Parser (number)
open TemporalMove.Parser (operand date)

inductive Action where
  | plain (item : Statement)
  | assertion (call : Call)
  deriving Lean.ToExpr

def expected (t : Tokens) : Option (Amount × Tokens) := do
  let (years,t) ← number (← take [.comma] t)
  let (months,t) ← number (← take [.comma] t)
  let (weeks,t) ← number (← take [.comma] t)
  let (days,t) ← number (← take [.comma] t)
  let t ← take [.comma,.number 0,.comma,.number 0,.comma,.number 0,
    .comma,.number 0,.comma,.number 0,.comma,.number 0] t
  return (⟨years,months,weeks,days⟩,t)

def read (c : Context) (s : String) : Option Action := do
  let .ok ts := TemporalLex.lexAll s | none
  if let some t := take [.word "TemporalHelpers",.dot,.word "assertDuration",.lp] ts then
    let (a,t) ← operand (date c.p.kind) t
    let t ← take [.dot,.word (method c.sub),.lp] t
    let (b,t) ← operand (date c.p.kind) t
    let (x,t) ← string (← take [.comma,.lc,.word "largestUnit",.colon] t)
    let (out,t) ← expected (← take [.rc,.rp] t)
    let (_,t) ← string (← take [.comma] t)
    let t ← take [.rp] t
    guard (t.isEmpty || (take [.semi] t).any List.isEmpty)
    return .assertion ⟨a,b,x,out⟩
  let (x,[]) ← TemporalMove.Parser.statement c ts | none
  match x with
  | .date .. | .calendar | .options => return .plain x
  | _ => none

def context (body : String) : Option Context := do
  let c ← TemporalMove.context body
  return {c with sub := body.contains ".since("}

def chunks (c : Context) (body : String) : Option (Array (String × Action)) := do
  let mut parts := #[]
  let mut pending := []
  for line in body.splitOn "\n" do
    pending := line :: pending
    if !line.contains ';' && !line.contains ')' then continue
    let text := String.intercalate "\n" pending.reverse
    let some item := read c text | continue
    parts := parts.push (text,item)
    pending := []
  if pending.isEmpty then return parts
  let some (prev,_) := parts.back? | none
  let last := prev ++ "\n" ++ String.intercalate "\n" pending.reverse
  return parts.pop.push (last, ← read c last)

def outer : List Action → List Statement
  | [] => []
  | .plain x :: xs => x :: outer xs
  | .assertion _ :: xs => outer xs

def update (c : Context) (st : Store) : Action → Option Store
  | .plain x => TemporalMove.update c st x
  | .assertion l => do
    let _ ← compute c st l
    return {st with tested := true}

def run (c : Context) (st : Store) : List Action → Option Store
  | [] => some st
  | h::t => do run c (← update c st h) t

def separated (xs : List Action) := TemporalMove.separated (outer xs)

def verify (c : Context) (xs : List Action) : Bool :=
  separated xs && match run c {} xs with | some s => s.tested | none => false

def candidate (body : String) : Bool := Id.run do
  let some c := context body | return false
  let some parts := chunks c body | return false
  let xs := parts.toList.map Prod.snd
  return xs.any (fun x => match x with | .assertion .. => true | _ => false) && verify c xs

end JsProof.Test262.TemporalDistance
