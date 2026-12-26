import Protocol

/- Finite diagnostics only. No declarations from this file are imported
   by the proof path. Record a rule only after a successful transition. -/
open JsProof
open Lean (Json toJson)

private def tags : State → List String
  | .eval _ e _ _ => match e with
    | .lit .. => ["lit"]
    | .var .. => ["var"]
    | .neg .. => ["neg"]
    | .bin .. => ["bin"]
    | .cond .. => ["cond"]
    | .bind .. => ["bind"]
    | .call _ _ [] => ["call"]
    | .call .. => ["firstArg"]
  | .resume _ [] _ => []
  | .resume .rangeError _ _ => ["abrupt"]
  | .resume (.ret v) (frame :: _) _ => match frame with
    | .neg => ["negative"]
    | .left .andOp .. => [if v.truth then "andNext" else "andSkip"]
    | .left .orOp .. => [if v.truth then "orSkip" else "orNext"]
    | .left .. => ["strict"]
    | .right op _ => ["apply", match op with
      | .add => "add" | .sub => "sub" | .mul => "mul" | .eq => "eq"
      | .div => if v.truth then "div" else "zero"
      | _ => "invalid"]
    | .branch .. => [if v.truth then "yes" else "no"]
    | .bind .. => ["localValue"]
    | .arg _ _ [] _ => ["enterBody"]
    | .arg .. => ["nextArg"]

private def trace (p : Program) : Nat → State → List String
  | 0, _ => []
  | n+1, s => match tick p s with
    | none => []
    | some t => tags s ++ trace p n t

private def observe (p : Program) (request : Json) : Except String Json := do
  let name ← request.getObjValAs? String "name"
  let some f := lookup p name | throw "unexpected function name"
  let args ← (← request.getObjValAs? (List String) "args").mapM fun s => do
    let some x := signedBigInt (bytes s) | throw "expected a BigInt"
    return Value.big x
  if args.map Value.kind != f.domain then throw "wrong observation domain"
  let initial := start f args
  let .done c calls := run p 128 initial | throw "observation did not finish"
  let history := calls.reverse.map fun call => Json.mkObj
    [("name", .str call.name), ("args", toJson (call.args.map Value.json))]
  return Json.mkObj [("name", .str name), ("args", toJson (args.map Value.json)),
    ("completion", c.json), ("calls", toJson history), ("pre", toJson (condition f args)),
    ("rules", toJson (trace p 128 initial))]

def main : IO Unit := do
  let (file, src, spec) ← readInputs
  let .ok p := frontend file src spec | throw (IO.userError "invalid observation module")
  let requests ← IO.ofExcept (Json.parse (← IO.FS.readFile "observations.json"))
  let inputs : List Json ← IO.ofExcept (Lean.fromJson? requests)
  let rows ← IO.ofExcept (inputs.mapM (observe p))
  IO.println (toJson rows).compress
