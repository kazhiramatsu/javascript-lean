import ValueProtocol

/- An inexpensive diagnostic path. The driver cannot issue any verdict
   from this executable without rechecking the full file in the kernel. -/
open JsProof.Values
open Lean (Json toJson)

def main : IO Unit := do
  let (file, src, spec) ← readInputs
  let result := match frontend file src spec with
    | .ok p => resultJson p (p.map ticket)
    | .error d =>
      let items := match Source.parseAll src with
        | .ok ds => ds.map declaration
        | .error _ => []
      Json.mkObj [("error", diagnostic d), ("declarations", toJson items)]
  IO.println result.compress
