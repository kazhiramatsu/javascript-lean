import LinkedSearch

open JsProof.Linked

#eval show IO Unit from do
  let raw ← IO.FS.readFile "graph.json"
  let some budget := (← IO.FS.readFile "budget.txt").trimAscii.toString.toNat?
    | throw (IO.userError "invalid budget")
  IO.println (inspect raw budget).compress
