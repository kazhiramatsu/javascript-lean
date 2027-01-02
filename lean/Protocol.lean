import Certificate
import Lean.Data.Json

/- Data interchange only. Lean.Json never parses a user's contract.
   The checker prints its reified goal data for comparison by the driver. -/
namespace JsProof

open Lean (Json toJson fromJson?)

def Diagnostic.json (d : Diagnostic) := Json.mkObj
  ([("code", toJson d.code), ("message", toJson d.message), ("offset", toJson d.offset)] ++
    match d.file with | some file => [("module",toJson file)] | none => [])

def Value.json : Value → Json
  | .big x => .str (toString x ++ "n")
  | .boolean b => .bool b

def Completion.json : Completion → Json
  | .rangeError => Json.mkObj [("throw", .str "RangeError")]
  | .ret v => Json.mkObj [("return", v.json)]

def Formula.json (params : List String) : Formula → Json
  | .lit v => v.json
  | .arg i => .str ("$" ++ (atIndex params i).getD "")
  | .ne a b => toJson [Json.str "ne", a.json params, b.json params]
  | .add a b => toJson [Json.str "add", a.json params, b.json params]
  | .sub a b => toJson [Json.str "sub", a.json params, b.json params]
  | .mul a b => toJson [Json.str "mul", a.json params, b.json params]
  | .truncDiv a b => toJson [Json.str "truncDiv", a.json params, b.json params]
  | .ite c a b => toJson [Json.str "if", c.json params, a.json params, b.json params]

def Function.json (f : Function) := Json.mkObj
  [("name", .str f.name), ("offset", toJson f.offset), ("exported", .bool f.exported),
   ("params", toJson f.params), ("domain", toJson (f.domain.map fun
      | .bigint => "bigint" | .boolean => "boolean")),
   ("pre", f.pre.json f.params), ("post", match f.post with
      | .ret x => Json.mkObj [("return", x.json f.params)]
      | .rangeError => Completion.rangeError.json)]

def Ticket.json (t : Ticket) := Json.mkObj
  [("name", .str t.name), ("offset", toJson t.offset), ("exported", .bool t.exported),
   ("sample", toJson (t.sample.map Value.json)), ("bound", toJson t.bound),
   ("verdict", match t.answer with | .proved => .str "proved" | .refuted _ => .str "refuted"),
   ("actual", match t.answer with | .proved => .null | .refuted c => c.json)]

def readValue : Json → Except String Value
  | .str s => match signedBigInt (bytes s) with
    | some i => .ok (.big i)
    | none => .error "invalid BigInt"
  | .bool b => .ok (.boolean b)
  | _ => .error "invalid value"

private def readCompletion (j : Json) : Except String Completion := do
  if j == Completion.rangeError.json then return .rangeError
  return .ret (← readValue (← j.getObjVal? "return"))

def readTicket (j : Json) : Except String Ticket := do
  let answer ← match ← j.getObjValAs? String "verdict" with
    | "proved" => pure Answer.proved
    | "refuted" => do pure (Answer.refuted (← readCompletion (← j.getObjVal? "actual")))
    | _ => throw "unknown verdict"
  let sample ← (← j.getObjValAs? (List Json) "sample").mapM readValue
  let t : Ticket := ⟨← j.getObjValAs? String "name", ← j.getObjValAs? Nat "offset",
    ← j.getObjValAs? Bool "exported", sample, ← j.getObjValAs? Nat "bound", answer⟩
  if t.json != j then throw "unexpected ticket data"
  return t

def readTickets (text : String) : Except String (List Ticket) := do
  let items : List Json ← fromJson? (← Json.parse text)
  items.mapM readTicket

def readInputs : IO (String × String × String) := do
  return (← IO.FS.readFile "module.txt", ← IO.FS.readFile "source.mjs",
    ← IO.FS.readFile "contract.json")

-- Split by zero/nonzero for BigInt and both boolean values, then replay
-- the actual machine. Ground reductions are themselves kernel-checked.
macro "replayInputs " prog:ident ts:ident : tactic => `(tactic| (
  try unfold $prog:ident
  try unfold $ts:ident
  repeat' (intro x; first | (by_cases h : (x : Int) = 0 <;> try subst x) | cases x)
  all_goals simp (config := {ground := true}) only [
    ForInputs, CheckAt, condition, interpret, expected, atIndex, Value.eqv, decide_false,
    Bool.not_false, Bool.not_true, ↓reduceIte, Option.map_some, start,
    List.zip_cons_cons, run, tick, List.lookup, Value.truth, ne_eq,
    not_false_eq_true, decide_true, lookup, List.find?, enter, List.reverse_cons,
    List.reverse_nil, List.cons_append, List.nil_append, calculate, stop, AllAllowed, Allowed, Admits,
    Typed, List.map_cons, Value.kind, List.map_nil, and_self, true_and, and_true, ResultOK,
    Int.tdiv_one, Int.zero_tdiv, Int.neg_neg, Int.add_zero, Int.zero_add, Int.sub_zero,
    Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul, Int.sub_self, Int.neg_eq_zero, *]
))

macro "replayTicket " prog:ident ts:ident : tactic => `(tactic| (
  refine certify ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl⟩ ?_ ?_
  · replayInputs $prog $ts
  · first | exact True.intro | exact ⟨rfl, by decide +kernel⟩
))

end JsProof
