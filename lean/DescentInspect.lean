import DescentProtocol

/- Preview data only. A certificate must replay the original source and
   contract in DescentReplay before the driver relies on either verdict. -/
open JsProof.Descent
open Lean (Json)

def main : IO Unit := do
  let (file, source, spec) ← readInputs
  let result := match frontend file source spec with
    | .ok p => resultJson p (ticket p)
    | .error d =>
      let items := match Source.parseOne source with
        | .ok decl => #[declaration (sourceOffset source) decl]
        | .error _ => #[]
      Json.mkObj [("error", diagnostic d), ("declarations", .arr items)]
  IO.println result.compress
