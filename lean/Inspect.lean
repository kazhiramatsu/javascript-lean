import Protocol

/- Untrusted search. A finite run can suggest a witness or a nonempty
   domain. It can never authorize a "proved" or "refuted" report. -/
open JsProof
open Lean (Json toJson)

namespace Search

def constants : Formula → List Int
  | .lit (.big i) => [i]
  | .ne a b | .truncDiv a b | .add a b | .sub a b | .mul a b =>
    constants a ++ constants b
  | .ite p a b => constants p ++ constants a ++ constants b
  | .lit (.boolean _) | .arg _ => []

private def values (extra : List Int) : Kind → List Value
  | .bigint => (([0, 1, -1, 2, -2, 3, -3] ++ extra).eraseDups.take 16).map Value.big
  | .boolean => [.boolean false, .boolean true]

def inputs (extra : List Int) : List Kind → List Args
  | [] => [[]]
  | k :: ks =>
    let rest := inputs extra ks
    ((values extra k).flatMap fun v => rest.map (v :: ·)).take 512

-- An upper bound hint for kernel reduction. Overestimates short circuits
-- and the shorter arm of a conditional. The proof must check the bound.
private def cost (bounds : List (String × Nat)) (limit : Nat) : Nat → Expr → Nat
  | 0, _ => limit
  | _+1, .lit _ | _+1, .var .. => 1
  | n+1, .neg a => 2 + cost bounds limit n a
  | n+1, .bin _ a b => 3 + cost bounds limit n a + cost bounds limit n b
  | n+1, .cond c a b => 2 + cost bounds limit n c +
    max (cost bounds limit n a) (cost bounds limit n b)
  | n+1, .bind _ _ a b => 2 + cost bounds limit n a + cost bounds limit n b
  | n+1, .call name _ args =>
    1 + (args.map fun a => 1 + cost bounds limit n a).sum + (bounds.lookup name).getD limit

-- Propagate bounds along the DAG without expanding repeated callees.
def stepBounds (p : Program) (limit : Nat) : List (String × Nat) := Id.run do
  let mut bounds := []
  for _ in [:p.length] do
    let next := p.map fun f => (f.name, min limit (cost bounds limit 256 f.body))
    if next == bounds then break
    bounds := next
  return bounds

private def emptyPre : Formula → Bool
  | .lit (.boolean false) => true
  | .ne (.arg i) (.arg j) => i == j
  | .ne (.lit a) (.lit b) => a.eqv b
  | _ => false

private def callOK (p : Program) (c : Invocation) : Bool :=
  match lookup p c.name with
  | none => false
  | some f => c.args.map Value.kind == f.domain && condition f c.args == some true

def propose (p : Program) (bound : Nat) (f : JsProof.Function) : Result Ticket := do
  if f.domain.length > 4 then reject "proof-limit" "too many parameters" f.offset
  let mut sample := none
  let mut counter := none
  for args in inputs (constants f.pre) f.domain do
    let some pre := condition f args | reject "undefined-pre" f.name f.offset
    if !pre then continue
    if sample.isNone then sample := some args
    let some wanted := expected f args | reject "undefined-post" f.name f.offset
    match run p bound (start f args) with
    | .stuck => reject "internal-stuck" f.name f.offset
    | .exhausted => reject "budget-exhausted" f.name f.offset
    | .done actual calls =>
      if let some bad := calls.reverse.find? (fun c => !callOK p c) then
        reject "call-precondition" (f.name ++ " -> " ++ bad.name) f.offset
      if wanted != actual && counter.isNone then counter := some (args, actual)
  let some sat := sample | do
    if emptyPre f.pre then reject "empty-precondition" f.name f.offset
    reject "no-pre-witness" f.name f.offset
  let (ws, answer) := match counter with
    | none => (sat, Answer.proved)
    | some (vs, c) => (vs, Answer.refuted c)
  return ⟨f.name, f.offset, f.exported, ws, bound, answer⟩

def inspect (file src spec : String) (budget : Nat) : Json :=
  match Source.parseAll src with
  | .error d => Json.mkObj [("error", d.json), ("declarations", .null)]
  | .ok ds =>
    let names := toJson (ds.map fun d => Json.mkObj [("name", .str d.name), ("offset", toJson d.offset),
      ("exported", .bool d.exported)])
    match frontend file src spec with
    | .error d => Json.mkObj [("error", d.json), ("declarations", names)]
    | .ok p =>
      let bounds := stepBounds p budget
      let proposals := p.map fun f =>
        match propose p ((bounds.lookup f.name).getD budget) f with
        | .ok t => Json.mkObj [("ticket", t.json)]
        | .error d => Json.mkObj [("error", d.json)]
      Json.mkObj [("declarations", toJson (p.map JsProof.Function.json)), ("proposals", toJson proposals)]

end Search

def main (args : List String) : IO Unit := do
  let [n] := args | throw (IO.userError "expected budget")
  let some fuel := n.toNat? | throw (IO.userError "invalid budget")
  let (file, src, spec) ← readInputs
  IO.println (Search.inspect file src spec fuel).compress
