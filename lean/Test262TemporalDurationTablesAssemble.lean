import Test262TemporalDurationTablesRead

/-!
Join the two tables in source order. Both loops must call the
same method. The kernel checks each proposed fragment spelling
against the original source.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationTables
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (ascii key V)
open TemporalInvalid (Realm Site Fixture Live Ready Shared New Enters MemberLookup)
open TemporalDurationReject (Fields Argument Pristine Prepared Access AnyField)
open TemporalDurationLimit (Source Row Pair Pairs Loaded Unpack Destructure Use Active)
open TemporalDurationString (Ambient Stored)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Available Walk durationKeys)
open TemporalHelpers (Helper)
open TemporalLex (Reader Tokens take word string)
open Rounding (orient checkedClock Balanced)
open TemporalDurationString (Make Expect Observed agree observed)
open TemporalDurationLimit (label destructure)
open TemporalTypes (literal)
open TemporalInvalid (prepared)
open TemporalDurationReject (evaluate)

def chunks (body : String) : Option (Array (String × Piece)) := do
  let mut pieces := #[]
  let mut pending := []
  for line in body.splitOn "\n" do
    pending := line :: pending
    if !line.trimAsciiEnd.endsWith "[" && !line.trimAsciiEnd.endsWith "]," then continue
    let fragment := String.intercalate "\n" pending.reverse
    let some p := read fragment | continue
    pieces := pieces.push (fragment,p)
    pending := []
  let rest := String.intercalate "\n" pending.reverse
  return pieces.push (rest, ← read rest)

def lower (x : Input) (top : Table) (sub : Bool) (rev : List Row) : List Piece → Option Program
  | [.finish next answer] =>
    if sub = next then some ⟨x,sub,top,⟨rev.reverse,answer⟩⟩ else none
  | .row y :: ys => lower x top sub (y::rev) ys
  | _ => none

def upper (x : Input) (rev : List Row) : List Piece → Option Program
  | .middle sub answer :: ys => lower x ⟨rev.reverse,answer⟩ sub [] ys
  | .row y :: ys => upper x (y::rev) ys
  | _ => none

def assemble : List Piece → Option Program
  | .start x :: ys => upper x [] ys
  | _ => none

def parse (body : String) : Option Program := do
  let parts ← chunks body
  assemble (parts.toList.map Prod.snd)

end JsProof.Test262.TemporalDurationTables
