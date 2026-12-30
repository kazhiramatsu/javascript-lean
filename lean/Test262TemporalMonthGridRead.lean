import Test262TemporalMonthGridSyntax

/-!
Read the entire literal, loop pattern and assertion. Match the constructor argument order to the binding pattern. Retain which receiver supplies the message even when the getter follows a UTC conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthGrid
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalAccessor (Site Realm Source Live Converted Obtained)
open TemporalWeekGrid (Home Extra Receiver)
open TemporalLex (Reader take word)
open GeneratorMeta (key V ascii)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available)
open IntrinsicOwn (Reads)
open Assign (indexKey lengthKey)

namespace Read

open TemporalWeekGrid.Read (natural suffix)

def list : Nat → Reader (List Nat)
  | 0,_ => none
  | n+1,ts => do
    let (x,t) ← natural ts
    if let some t := take [.rb] t then return ([x],t)
    let (xs,t) ← list n (← take [.comma] t)
    return (x::xs,t)

def item : Reader Item := fun ts => do
  if let some u := take [.lb] ts then
    if let some (src,t) := TemporalAccessor.Parse.source u then
      let (n,t) ← natural (← take [.comma] t)
      return (.pair src n,← take [.rb] t)
    let (xs,t) ← list 7 u
    return (.numbers xs,t)
  let (src,t) ← TemporalAccessor.Parse.source ts
  return (.single src,t)

def table : Nat → Reader (List Item)
  | 0,_ => none
  | n+1,ts => do
    if let some u := take [.rb,.semi] ts then return ([],u)
    let (x,t) ← item ts
    if let some u := take [.rb,.semi] t then return ([x],u)
    let (xs,t) ← table n (← take [.comma] t)
    return (x::xs,t)

def endLoop (id : String) (ts : Tokens) : Option Unit := do
  let msg := TemporalInfinity.mark ("${expected} days in the month of ${" ++ id ++ "}")
  let [] ← take [.dot,.word "daysInMonth",.comma,.word "expected",.comma,
    .word msg,.rp,.semi,.rc] ts | none
  return ()

def week (ts : Tokens) : Option Pattern := do
  let (id,t) ← word ts
  guard (["plainDate","plainDateTime","zonedDateTime"].contains id)
  let t ← TemporalAccessor.Parse.same (← take [.word "of",.word "tests",.rp,.lc] t)
  let (n,t) ← natural (← take [.word id,.dot,.word "daysInWeek",.comma] t)
  let msg := TemporalInfinity.mark ("Seven days in the week of ${" ++ id ++ "}")
  let [] ← take [.comma,.word msg,.rp,.semi,.rc] t | none
  return .single id n

def parts (zone : Bool) : List Runtime.Lexeme :=
  if zone then [.word "y",.comma,.word "m",.comma,.word "d"]
  else [.word "year",.comma,.word "month",.comma,.word "day",.comma,
    .word "hour",.comma,.word "minute",.comma,.word "second"]

def month (ts : Tokens) : Option Pattern := do
  let ending : List Runtime.Lexeme := [.comma,.word "expected",.rb,.word "of",.word "tests",.rp,.lc]
  let (id,u) ← word ts
  if id = "plainDate" ∨ id = "plainYearMonth" then
    let t ← TemporalAccessor.Parse.same (← take ending u)
    endLoop id (← take [.word id] t)
    return .pair id
  let zone := decide (id = "y")
  let t ← take (parts zone ++ ending) ts
  let t ← take [.word "const",.word "plainDateTime",.eq,.word "new",.word "Temporal",
    .dot,.word "PlainDateTime",.lp] t
  let (args,t) ← suffix (← take (parts zone) t)
  let t ← TemporalAccessor.Parse.same (← take [.semi] t)
  let (utc,t) := TemporalWeekGrid.Read.zoned (← take [.word "plainDateTime"] t)
  guard (zone = utc)
  endLoop "plainDateTime" t
  return .fields zone args

end Read

def parse (ts : Tokens) : Option Program := do
  let (rows,t) ← Read.table 64 (← take [.word "const",.word "tests",.eq,.lb] ts)
  let t ← take [.word "for",.lp,.word "const"] t
  let pat ← match take [.lb] t with
    | some u => Read.month u
    | none => Read.week t
  let a::as ← rows.mapM (resolve pat) | none
  return ⟨a,as⟩

end JsProof.Test262.TemporalMonthGrid
