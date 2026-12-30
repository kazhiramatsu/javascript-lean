import Test262TemporalLunarPairTail
import Test262IteratorFragments

/-!
Use one production per complete table row. The opening bracket, each
comma after a complete row and the entire terminating loop are safe
boundaries. The tree checks all intervening newlines and comments.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take word arrow family)
open TemporalMerge.Parser (number unsigned monthCode helper)

def parse (ts : Tokens) : Option Program := do
  let (s,t) ← setup "leapMonthCases" ts
  let (xs,t) ← rows 48 t
  let (k,probes) ← finish t
  return ⟨⟨⟨s,k⟩,probes⟩,xs⟩

inductive Item where
  | start (system : Civil.System)
  | item (x : Row)
  | tail (kind : CalendarYear.Kind) (probes : Overflow)
  deriving Lean.ToExpr

def read (text : String) : Option Item := do
  let .ok ts := lexAll text | none
  if let some (s,[]) := setup "leapMonthCases" ts then return .start s
  if let some (x,[]) := row ts then return .item x
  let (k,probes) ← finish ts
  return .tail k probes

def collect : List Item → Option (List Row × CalendarYear.Kind × Overflow)
  | [.tail k probes] => some ([],k,probes)
  | .item x::items => do
    let (xs,k,o) ← collect items
    return (x::xs,k,o)
  | _ => none

def assemble : List Item → Option Program
  | .start s::items => do
    let (xs,k,o) ← collect items
    return ⟨⟨⟨s,k⟩,o⟩,xs⟩
  | _ => none

def chunks (text : String) : Option (Array (String × Item)) := do
  let mut buffer := []
  let mut parts := #[]
  for line in text.splitOn "\n" do
    buffer := line :: buffer
    if !(line.contains '[' || line.contains ',') then continue
    let raw := String.intercalate "\n" buffer.reverse
    let some x := read raw | continue
    parts := parts.push (raw,x)
    buffer := []
  let tail := String.intercalate "\n" buffer.reverse
  return parts.push (tail,← read tail)

structure Snapshot (s : String) where
  tree : IteratorFragments.Chunk read true s
  program : Program
  parse : assemble tree.items = some program

end JsProof.Test262.TemporalLunarPair
