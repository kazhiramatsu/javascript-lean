import Test262TemporalMonthCapCalendar

/-!
The replay first proposes complete fragments, then checks each
fragment against its own bytes and checks the resulting sequence.
A statement split in the middle cannot be a leaf of this tree.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthCap
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthCap
open MonthReference (Period Chosen Complete periods complete)
open TemporalMonthBound (Mode site)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl

def read (s : String) : Option Part := do
  let .ok ts := lexAll s | none
  let (a,[]) ← step ts | none
  return a

/-- Fragment boundaries occur only at completed declarations or loops.
Keep all the trailing bytes in the last statement. -/
def chunks (text : String) : Option (Array (String × Part)) := do
  let .ok ts := lexAll text | none
  let tokens ← series 5 ts
  let mut buffer := []
  let mut parts := #[]
  for line in text.splitOn "\n" do
    buffer := line :: buffer
    if parts.size + 1 >= tokens.length || !(line.contains ';' || line.contains '}') then continue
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

def size (b : Block) :=
  !b.list.isEmpty && decide (b.list.length ≤ Arrays.maxLength)

def checkWith (s : Civil.System) (xs : List Period) (b : Block) :=
  size b && b.list.all (checkRow s xs b.kind)

def check (p : Program) : Bool :=
  match periods p.system with
  | none => false
  | some xs => !p.blocks.isEmpty && p.blocks.all (checkWith p.system xs)

end JsProof.Test262.TemporalMonthCap
