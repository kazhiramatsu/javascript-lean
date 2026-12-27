import Test262RealmNames

def main : IO Unit := do
  for name in JsProof.Test262.Realm.names do
    IO.println name
