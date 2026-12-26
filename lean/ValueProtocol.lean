import ValueCertificate
import Lean.Data.Json

/- Reporting only. Use raw units and bits to avoid losing an isolated
   surrogate, a negative zero or NaN during JSON conversion. -/
namespace JsProof.Values
open Lean (Json toJson)

def readInputs : IO (String × String × String) := do
  return (← IO.FS.readFile "module.txt", ← IO.FS.readFile "source.mjs",
    ← IO.FS.readFile "contract.json")

def diagnostic (d : Diagnostic) : Json := Json.mkObj
  [("code", .str d.code), ("message", .str d.message), ("offset", toJson d.offset)]

private def hexDigit (n : Nat) : Char := Char.ofNat (if n < 10 then 48 + n else 87 + n)
private def hexWord (n : Nat) :=
  String.ofList ((List.range 16).reverse.map fun i => hexDigit (n / (16^i) % 16))

-- Build a raw, ordered tree first. The standard JSON library uses a
-- balanced map. Its ordering and pretty-printer stay outside the proofs.
inductive Fields where
  | null
  | str (s : String)
  | nat (n : Nat)
  | bool (b : Bool)
  | arr (xs : List Fields)
  | obj (ps : List (String × Fields))

mutual
def Fields.render : Fields → Json
  | .null => .null
  | .str s => .str s
  | .nat n => toJson n
  | .bool b => .bool b
  | .arr xs => .arr (renderItems xs).toArray
  | .obj ps => Json.mkObj (renderPairs ps)
private def renderItems : List Fields → List Json
  | [] => []
  | x :: xs => x.render :: renderItems xs
private def renderPairs : List (String × Fields) → List (String × Json)
  | [] => []
  | (key, value) :: ps => (key, value.render) :: renderPairs ps
end

def Datum.fields : Datum → Fields
  | .undef => .str "undefined"
  | .null => .null
  | .flag b => .bool b
  | .big z => .str (toString z ++ "n")
  | .number n => .obj [("bits", .str (hexWord n.bits.toNat))]
  | .text s => .obj [("utf16", .arr (s.map Fields.nat))]

def completionFields : Output Datum → Fields
  | .ret d _ _ => .obj [("return", d.fields)]
  | .typeError => .obj [("throw", .str "TypeError")]
  | .prototype .length => .obj [("lookup", .str "length")]
  | .prototype (.index i) => .obj [("lookup", .str (toString i))]

def Ticket.fields (t : Ticket) : Fields :=
  let base := [("name", Fields.str t.name), ("param", .str t.param), ("offset", .nat t.offset),
    ("exported", .bool t.exported), ("bound", .nat t.bound), ("budget", .nat t.budget)]
  let withSample := fun (v : Datum) => ("sample", Fields.arr [v.fields])
  let unknown := fun (code : String) => [("verdict", Fields.str "unknown"), ("reason", .str code)]
  let status := match t.answer with
    | .proved x => [("verdict", Fields.str "proved"), withSample x]
    | .refuted x => [("verdict", Fields.str "refuted"), withSample x]
    | .blocked x => withSample x :: unknown "prototype-lookup"
    | .empty => unknown "empty-domain"
    | .unsupported => unknown "unsupported-expression"
    | .unresolved => unknown "unresolved"
  let observed := match t.observed with
    | none => []
    | some (a,b) => [("actual", completionFields a), ("expected", completionFields b)]
  .obj (base ++ status ++ observed)

def declFields (d : Decl) : Fields := .obj
  [("name", .str d.name), ("param", .str d.param), ("offset", .nat d.offset),
   ("exported", .bool d.exported), ("bound", .nat d.body.bound)]

def resultFields (p : Program) (ts : List Ticket) : Fields := .obj
  [("declarations", .arr (p.map fun f => declFields f.toDecl)),
   ("tickets", .arr (ts.map Ticket.fields)),
   ("allProved", .bool (ts.all Ticket.proved)), ("anyRefuted", .bool (ts.any Ticket.refuted))]

def Datum.json (d : Datum) : Json := d.fields.render
def completion (o : Output Datum) : Json := (completionFields o).render
def declaration (d : Decl) : Json := (declFields d).render
def resultJson (p : Program) (ts : List Ticket) : Json := (resultFields p ts).render

end JsProof.Values
