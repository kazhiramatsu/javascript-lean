import NumberOrder

/- This program observes ground values only. No theorem depends on it. -/
set_option backward.match.sparseCases false

open JsProof.Values

private def word (s : String) : Option Number := do
  let n ← s.toNat?
  guard (n < 2^64)
  return Number.ofBits (UInt64.ofNat n)

private def decode (line : String) : Option (Number × Number) := do
  match line.splitOn " " with
  | ["bits", a, b] => return (← word a, ← word b)
  | ["int", a, b] => return (Number.ofInt (← a.toInt?), Number.ofInt (← b.toInt?))
  | ["nat", a, b] => return (Number.ofNat (← a.toNat?), Number.ofNat (← b.toNat?))
  | _ => none

private def observe (x y : Number) : String :=
  let primitive := match x.lessThan y with
    | none => "undefined"
    | some result => toString result
  String.intercalate " " [primitive, toString (x.lt y), toString (x.gt y),
    toString (x.le y), toString (x.ge y), toString (x.strictEqual y), toString (x.sameValue y)]

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some (x,y) := decode line.trimAscii.toString |
      throw (IO.userError "Malformed order comparison")
    output.putStrLn (observe x y)
