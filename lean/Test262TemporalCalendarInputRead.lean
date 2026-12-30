import Test262TemporalCalendarInputParser

/-!
Check both result binding names and both occurrences of the spread
array. A provided instance must be used as the receiver throughout.
Nested arrays follow the pair-destructuring branch.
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

namespace Read

def pairs (b : Option Input) (ts : Tokens) : Option Program := do
  let (name,t) ← word (← take [.word "const"] ts)
  guard (name = "invalidStrings" ∨ name = "wrongTypeTests")
  let (xs,t) ← TemporalCalendar.Parser.rows 20 (← take [.eq,.lb] t)
  let t ← take [.word "for",.lp,.word "const",.lb,.word "arg",.comma,.word "description",.rb,
    .word "of",.word name,.rp,.lc] t
  let (f,q,t) ← failure b true t
  let [] ← take [.rc] t | none
  return ⟨q,.bad f xs⟩

def list (read : Reader α) : Nat → Reader (List α)
  | 0 => fun _ => none
  | n+1 => fun ts => do
    if let some t := take [.rb] ts then return ([],t)
    let (x,t) ← read ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← list read n (← take [.comma] t)
    return (x::xs,t)

def loop (b : Option Input) (ts : Tokens) : Option Program := do
  let t ← take [.word "for",.lp,.word "const",.word "arg",.word "of",.lb] ts
  let (xs,t) ← list string 50 t
  let (q,t) ← one b (← take [.rp,.lc] t)
  let [] ← take [.rc] t | none
  return ⟨q,.values xs⟩

def callSpread (id name : String) (isExplicit : Bool) (ts : Tokens) :
    Option (Family × Tokens) := do
  let (f,t) ← family (← take [.word "const",.word name,.eq,.word "new"] ts)
  let t ← take [.lp,.word "#spread",.word id] t
  let t ← if isExplicit then take [.comma,.word "undefined"] t else pure t
  return (f,← result name false (← take [.rp] t))

def spreads (ts : Tokens) : Option Program := do
  let (id,t) ← word (← take [.word "const"] ts)
  guard (id = "args" ∨ id = "dateTimeArgs")
  let (l,t) ← list TemporalConstruct.literal 11 (← take [.eq,.lb] t)
  let t ← take [.semi] t
  let (first,_) ← word (← take [.word "const"] t)
  let second ← match first with
    | "explicit" => some "implicit"
    | "dateExplicit" => some "dateImplicit"
    | "dateTimeExplicit" => some "dateTimeImplicit"
    | _ => none
  let (f,t) ← callSpread id first true t
  let (g,[]) ← callSpread id second false t | none
  guard (f = g)
  return ⟨.ctor f l [],.spread⟩

def rest (b : Option Input) (ts : Tokens) :=
  localArg b ts <|> pairs b ts <|> loop b ts

end Read

def parse (ts : Tokens) : Option Program := do
  if let some t := take [.word "const",.word "instance",.eq] ts then
    let (x,t) ← TemporalConstruct.construct t
    return ← Read.rest (some x) (← take [.semi] t)
  Read.rest none ts <|> Read.spreads ts

end JsProof.Test262.TemporalCalendarInput
