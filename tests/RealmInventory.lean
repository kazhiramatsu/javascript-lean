import Test262GlobalNames

def main : IO Unit := do
  for name in JsProof.Test262.Realm.scriptNames do
    IO.println name
