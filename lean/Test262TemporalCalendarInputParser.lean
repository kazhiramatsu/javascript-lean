import Test262TemporalCalendarInputSyntax

/-!
Bind the exact lexical argument in every call. A second assertion
must use the same receiver or the same constructor with identical
surrounding literals. Only the checked result getter and template may
consume the local bindings.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)
open TemporalLex (word string take family Reader)
open TemporalInfinity (mark)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll
namespace Read

def same : Literal → Literal → Bool
  | .integer m,.integer n | .big m,.big n => decide (m = n)
  | .text a,.text b => decide (a = b)
  | .missing,.missing => true
  | _,_ => false

def equal : Route → Route → Bool
  | .ctor f l r,.ctor g l' r' => decide (f = g) && l.isEqv l' same && r.isEqv r' same
  | .instanceCall a,.instanceCall b => decide (a.family = b.family) && a.args.isEqv b.args same
  | _,_ => false

def args (f : Family) (left : List Literal) : Nat → Reader Route
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.word "arg"] ts then
      if let some t := take [.rp] t then return (.ctor f left.reverse [],t)
      let (right,t) ← TemporalConstruct.argumentList 4 (← take [.comma] t)
      return (.ctor f left.reverse right,t)
    let (x,t) ← TemporalConstruct.literal ts
    args f (x::left) n (← take [.comma] t)

def site (b : Option Input) (ts : Tokens) : Option (Route × Tokens) := do
  if let some x := b then
    return (.instanceCall x,← take [.word "instance",.dot,.word "withCalendar",.lp,.word "arg",.rp] ts)
  let (f,t) ← family (← take [.word "new"] ts)
  args f [] 11 (← take [.lp] t)

def result (name : String) (interp : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.semi,.word "assert",.dot,.word "sameValue",.lp,.word name,.dot,
    .word "calendarId",.comma,.str ISO.isoId] ts
  if let some t := take [.rp,.semi] t then return t
  let t ← take [.comma] t
  if let some (_,t) := string t then return ← take [.rp,.semi] t
  guard interp
  take [.word (mark "Calendar created from string \"${arg}\""),.rp,.semi] t

def one (b : Option Input) (ts : Tokens) : Option (Route × Tokens) := do
  let (q,t) ← site b (← take [.word "const",.word "result",.eq] ts)
  return (q,← result "result" true t)

def failure (b : Option Input) (pairs : Bool) (ts : Tokens) : Option (Fault × Route × Tokens) := do
  let (f,t) ← TemporalTypes.Read.start ts
  let (q,t) ← site b t
  let t ← TemporalCalendar.Parser.description pairs (← take [.comma] t)
  return (f,q,← take [.rp,.semi] t)

def localArg (b : Option Input) (ts : Tokens) : Option Program := do
  if let some t := take [.word "const",.word "arg",.eq] ts then
    let (x,t) ← string t
    let (q,[]) ← one b (← take [.semi] t) | none
    return ⟨q,.once x⟩
  let (x,t) ← string (← take [.word "let",.word "arg",.eq] ts)
  let (q,t) ← one b (← take [.semi] t)
  let (y,t) ← string (← take [.word "arg",.eq] t)
  let (.range,q',[]) ← failure b false (← take [.semi] t) | none
  guard (equal q q')
  return ⟨q,.again x y⟩

end Read

end JsProof.Test262.TemporalCalendarInput
