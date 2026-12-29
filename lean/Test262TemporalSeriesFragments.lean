import Test262TemporalSeries
import Test262IteratorFragments

/-!
The first production ends after the two shared declarations. All later
productions consume one terminated statement or a complete for-of body. Newlines
between them are part of the original source. A line comment can never
swallow the next production. Only reduction is split. The receiver
bindings and heap are shared by the entire Script.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalSeries
open Objects.Temporal Objects.Temporal.Civil

namespace Fragments

inductive Item where
  | setup (s : Civil.System)
  | statement (x : Action)
  deriving Lean.ToExpr

def read (k : CalendarYear.Kind) (s : String) : Option Item := do
  let ts ← lexAll s
  if let some (system,[]) := TemporalDay.Parser.setup ts then return .setup system
  let (x,[]) ← Parser.action k ts | none
  return .statement x

def rest : List Item → Option (List Action)
  | [] => some []
  | .statement s :: xs => (rest xs).map (s :: ·)
  | _ => none

def assemble (k : CalendarYear.Kind) : List Item → Option Program
  | .setup s :: items => do
    let xs ← rest items
    guard (k ≠ .yearMonth)
    guard (xs.length ≤ 80 && xs.any fun a => match a with | .loop .. => true | _ => false)
    return ⟨⟨s,k⟩,xs⟩
  | _ => none

/-- Propose boundaries only. A proposal is replayed by the kernel with
the complete text of each production, including comments and spacing. -/
def chunks (k : CalendarYear.Kind) (body : String) : Option (Array (String × Item)) := do
  let mut parts := #[]
  let mut buffer := []
  for line in body.splitOn "\n" do
    buffer := line :: buffer
    if !line.contains ';' && !line.contains '}' then continue
    let text := String.intercalate "\n" buffer.reverse
    let some item := read k text | continue
    parts := parts.push (text,item)
    buffer := []
  if buffer.isEmpty then return parts
  let some (prev,_) := parts.back? | none
  let last := prev ++ "\n" ++ String.intercalate "\n" buffer.reverse
  return parts.pop.push (last, ← read k last)

def candidate (body : String) (k : CalendarYear.Kind) :
    Option (Array (String × Item) × Program) := do
  let parts ← chunks k body
  let program ← assemble k (parts.toList.map Prod.snd)
  return (parts,program)

def propose (body : String) :=
  candidate body .date <|> candidate body .dateTime <|> candidate body .zoned

structure Snapshot (s : String) where
  kind : CalendarYear.Kind
  tree : IteratorFragments.Chunk (read kind) true s
  program : Program
  parse : assemble kind tree.items = some program

def Pass (mode : Bool) (effective : String) :=
  ∃ header body k items p, effective = script mode (header ++ body) ∧ headerOK header = true ∧
    IteratorFragments.Spells (read k) true items body ∧ assemble k items = some p ∧ Verified mode p

theorem pass {src header body : String} (snap : Snapshot body)
    (bind : src = header ++ body) (comment : headerOK header = true)
    (ok : check snap.program = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨header,body,_,_,_,congrArg (script strict) bind,comment,snap.tree.source,snap.parse,
    verified ok strict⟩

end Fragments
end JsProof.Test262.TemporalSeries
