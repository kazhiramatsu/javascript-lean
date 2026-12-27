-- Each selector defines classify. Its output is only a proposal.
def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let .ok (.str source) := Lean.Json.parse line | throw (IO.userError "invalid source")
    let header :: body :: tail := source.splitOn "---*/" | throw (IO.userError "missing header")
    let prefixOK := JsProof.Test262.headerOK (header ++ "---*/")
    IO.println (if prefixOK then classify (String.intercalate "---*/" (body::tail)) else "prefix")
