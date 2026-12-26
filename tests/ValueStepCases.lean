import ValueCostExact
import ValueProtocol

/- A fixed differential fixture for the executable tick function. -/
namespace JsProof.Values.StepCases
open Lean (Json toJson)

def inputs : List Datum :=
  [.undef, .null, .flag false, .flag true, .big 0, .big 1, .big (-1), .big (2^100),
   .number Number.posZero, .number Number.negZero, .number .nan,
   .number Number.posInfinity, .number Number.negInfinity,
   .number (Number.ofNat 1), .number (Number.ofNat 1).negate,
   .number (Number.ofBits 0x3ff8000000000000),
   .text [], .text [65], .text [0], .text [0xd83d], .text [0xde00], .text [0xd83d, 0xde00],
   .text [65,66,67], .text [65,66,67,68], .text [65,66,67,68,69],
   .text [65,66,67,68,69,70], .text [65,66,67,68,69,70,71],
   .text [65,66,67,68,69,70,71,72], .text [65,66,67,68,69,70,71,72,73],
   .text [65,66,67,68,69,70,71,0xd83d,0xde00]]

private def event : State Atom Datum → String
  | .visit (.leaf _) _ => "L"
  | .visit (.neg _) _ => "!"
  | .visit (.bin .andOp _ _) _ => "&"
  | .visit (.bin .orOp _ _) _ => "|"
  | .visit (.bin .coalesce _ _) _ => "~"
  | .visit (.cond _ _ _) _ => "?"
  | .resume _ _ => "."

private def trace (s : Interpreter Atom Datum) : Nat → State Atom Datum → String
  | 0, _ => ""
  | fuel+1, st => match tick s st with
    | none => ""
    | some next => event st ++ trace s fuel next

private def observed (e : Tree Atom) (x : Datum) : Json :=
  let s := concrete x
  let start := State.visit e []
  let (out, count) := s.measured e
  Json.mkObj [("cost", toJson count), ("symbolic", toJson ((symbolic x.shape).cost e)),
    ("trace", .str (trace s e.bound start)), ("output", completion out),
    ("exact", .bool (decide (drive s count start = some out))),
    ("short", .bool (drive s (count - 1) start).isNone)]

def exercise (d : Decl) : Json :=
  Json.mkObj [("name", .str d.name), ("bound", toJson d.body.bound),
    ("supported", .bool (d.body.all Atom.supported)), ("rows", toJson (inputs.map (observed d.body)))]

end JsProof.Values.StepCases

open JsProof.Values JsProof.Values.StepCases Lean in
def main : IO Unit := do
  let raw ← IO.FS.readFile "tests/steps.mjs"
  let .ok ds := JsProof.Values.Source.parseAll raw | throw (IO.userError "unrecognized fixture")
  let payload := Json.mkObj [("inputs", toJson (inputs.map Datum.json)),
    ("functions", toJson (ds.map exercise))]
  IO.println payload.compress
