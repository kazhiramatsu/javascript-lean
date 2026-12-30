import Test262TemporalMonthReferenceSyntax

/-!
Complete row boundaries preserve the original newlines and all
unexecuted commented examples. A final row may omit its comma, but
every adjacent pair of elements requires its separator.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthReference
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthReference
open TemporalMonthBound (Mode site)
open TemporalLunarPair (Row Overflow)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take string)
open TemporalMerge.Parser (number unsigned monthCode)
open TemporalLunarPair (setup throwing rejecting excess)

inductive Item where
  | start (system : Civil.System) (perRow : Bool)
  | item (x : Row) (comma : Bool)
  | tail (e : EndTable)
  deriving Lean.ToExpr

def read (text : String) : Option Item := do
  let .ok ts := lexAll text | none
  if let some ((s,p),[]) := beginTable ts then return .start s p
  if let some ((x,c),[]) := element ts then return .item x c
  return .tail (← finish ts)

def collect : List Item → Option (List Row × EndTable)
  | [.tail e] => some ([],e)
  | .item x comma::items => do
    let (xs,e) ← collect items
    guard (comma || xs.isEmpty)
    return (x::xs,e)
  | _ => none

def assemble : List Item → Option Program
  | .start s p::items => do
    let (xs,e) ← collect items
    checked s p xs e
  | _ => none

def chunks (text : String) : Option (Array (String × Item)) := do
  let mut buffer := []
  let mut parts := #[]
  for line in text.splitOn "\n" do
    buffer := line :: buffer
    if !(line.contains '[' || line.contains '}') then continue
    let raw := String.intercalate "\n" buffer.reverse
    let some x := read raw | continue
    if let .tail _ := x then continue
    parts := parts.push (raw,x)
    buffer := []
  let tail := String.intercalate "\n" buffer.reverse
  return parts.push (tail,← read tail)

structure Snapshot (s : String) where
  tree : IteratorFragments.Chunk read true s
  program : Program
  parse : assemble tree.items = some program

end JsProof.Test262.TemporalMonthReference
