import LinkedLaws
import Inspect

/-!
Untrusted witness search reuses the ordinary M1 input sampler. A
sample can establish nonemptiness or suggest a counterexample. Each
ticket or violation is checked again against the linked program.
-/

set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 9000000

namespace JsProof.Linked

open Lean (Json toJson)

def inspectCall (p : Program) (f : Function) (bound : Nat) :
    List Args → Option Violation
  | [] => none
  | args::rest =>
    let bad := do
      guard (condition f args == some true)
      let .done _ tr := run p bound (start f args) | none
      let failed ← tr.reverse.find? fun c =>
        match lookup p c.name with
        | some target => condition target c.args == some false
        | none => false
      return (⟨f.name,args,bound,failed.name,failed.args⟩ : Violation)
    bad <|> inspectCall p f bound rest

def propose (g : Graph) (budget : Nat) : Result Evidence := do
  let bounds := Search.stepBounds g.program budget
  let mut tickets := []
  for f in g.program do
    let bound := (bounds.lookup f.name).getD budget
    match Search.propose g.program bound f with
    | .ok t => tickets := t::tickets
    | .error d =>
      if d.code == "call-precondition" || d.code == "undefined-post" then
        let inputs := Search.inputs (Search.constants f.pre) f.domain
        if let some v := inspectCall g.program f bound inputs then return .violation v
      throw (d.inFunction f.name)
  return .tickets tickets.reverse

def Link.json (i : Link) : Json := Json.mkObj [
  ("module", .str i.owner), ("local", .str i.aliasName), ("target", .str i.target),
  ("offset", toJson i.offset)]

def Evidence.json : Evidence → Json
  | .tickets ts => Json.mkObj [("tickets", toJson (ts.map Ticket.json))]
  | .violation v => Json.mkObj [("violation", Json.mkObj [
    ("function", .str v.caller), ("args", toJson (v.args.map Value.json)),
    ("bound", toJson v.bound), ("target", .str v.target), ("actual", toJson (v.actual.map Value.json))])]

def readEvidence (text : String) : Except String Evidence := do
  let j ← Json.parse text
  let evidence ← match j.getObjVal? "tickets" with
    | .ok xs => do
      let xs : List Json ← Lean.fromJson? xs
      pure (Evidence.tickets (← xs.mapM readTicket))
    | .error _ => do
      let v ← j.getObjVal? "violation"
      let args ← (← v.getObjValAs? (List Json) "args").mapM readValue
      let actual ← (← v.getObjValAs? (List Json) "actual").mapM readValue
      pure (Evidence.violation ⟨← v.getObjValAs? String "function",args,
        ← v.getObjValAs? Nat "bound",← v.getObjValAs? String "target",actual⟩)
  if evidence.json != j then throw "unexpected graph evidence"
  return evidence

def inspect (raw : String) (budget : Nat) : Json :=
  match link raw >>= (propose · budget) with
  | .error d => Json.mkObj [("error", d.json)]
  | .ok e => Json.mkObj [("evidence", e.json)]

def Alias.json (a : Alias) : Json := Json.mkObj [
  ("name",.str a.name), ("offset",toJson a.offset),
  ("init",.str a.init), ("valueOffset",toJson a.valueOffset)]

def Mapping.json (m : Mapping) : Json := Json.mkObj [
  ("name",.str m.name), ("parameter",.str m.param), ("target",.str m.target),
  ("importBinding",.str m.imported), ("aliases",toJson (m.aliases.map Alias.json)),
  ("callback",.str m.callback), ("receiverOffset",toJson m.receiver), ("callbackOffset",toJson m.argument),
  ("elementKind",.str (match m.kind with | .bigint => "bigint" | .boolean => "boolean")),
  ("elementPost",m.post.json ["element"])]

def echo (raw : String) (g : Graph) (e : Evidence) : Json := Json.mkObj [
  ("input", .str raw), ("allProved", .bool e.passed), ("evidence",e.json),
  ("declarations", toJson (g.program.map Function.json)), ("entryPoints",toJson g.entryPoints),
  ("mapping",toJson (g.mapping.map Mapping.json)), ("imports",toJson (g.imports.map Link.json))]

end JsProof.Linked
