import DescentCertificate
import Lean.Data.Json

/- Reporting is separate from the decision and its kernel proofs. BigInt
   inputs, coefficients, outputs and both equality sides retain all digits. -/
namespace JsProof.Descent

open Lean (Json toJson)

def readInputs : IO (String × String × String) := do
  return (← IO.FS.readFile "module.txt", ← IO.FS.readFile "source.mjs",
    ← IO.FS.readFile "contract.json")

def diagnostic (d : Diagnostic) : Json := Json.mkObj
  [("code", .str d.code), ("message", .str d.message), ("offset", toJson d.offset)]

private def big (n : Int) := Json.str (toString n ++ "n")

private def operator : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"

def declaration (offset : Nat) (d : Source.Declaration) : Json := Json.mkObj
  [("name", .str d.name), ("param", .str d.parameter), ("offset", toJson offset),
   ("exported", .bool d.exported), ("op", .str (operator d.scheme.op)),
   ("base", big d.scheme.base), ("stride", big d.scheme.stride), ("seed", big d.scheme.seed)]

def preJson (p : Program) : Json := Json.mkObj
  [("base", big p.base), ("stride", big p.scheme.stride)]

def postJson (q : Quadratic) : Json := Json.mkObj
  [("square", big q.square), ("linear", big q.linear), ("constant", big q.constant),
   ("scale", big q.scale)]

def ticketJson (p : Program) (t : Ticket) : Json :=
  let w := t.sample
  let shape := Json.mkObj [("perCall", toJson t.cost.perCall), ("constant", toJson t.cost.constant)]
  let verdict := match t.answer with
    | .proved => "proved"
    | .refuted _ => "refuted"
    | .unsupported => "unknown"
  Json.mkObj [("name", .str p.name), ("param", .str p.param), ("offset", toJson p.offset),
    ("exported", .bool p.exported), ("pre", preJson p), ("post", postJson p.post),
    ("verdict", .str verdict), ("sample", .arr #[big w.input]),
    ("depth", toJson w.depth), ("steps", toJson w.steps), ("cost", shape),
    ("actual", Json.mkObj [("return", big w.actual)]), ("lhs", big w.lhs), ("rhs", big w.rhs)]

def resultJson (p : Program) (t : Ticket) : Json := Json.mkObj
  [("declarations", .arr #[declaration p.offset p.declaration]),
   ("tickets", .arr #[ticketJson p t]),
   ("allProved", .bool t.proved), ("anyRefuted", .bool t.refuted)]

end JsProof.Descent
