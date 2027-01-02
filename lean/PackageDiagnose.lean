import PackageMismatch

/- Diagnostic text never participates in accepting the paired proof. -/
#eval show IO Unit from do
  let .ok image := JsProof.Package.link (← IO.FS.readFile "graph.json")
    | throw (IO.userError "package binding failed")
  let text ← IO.FS.readFile "emission.json"
  IO.println (JsProof.Package.diagnose image text).compress
