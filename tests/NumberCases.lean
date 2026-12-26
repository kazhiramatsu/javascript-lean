import NumberValue

/- Differential observations only. No proof depends on this program. -/
set_option backward.match.sparseCases false

open JsProof.Values

private def decode (raw : String) : Option Number := do
  let n ← raw.toNat?
  guard (n < 2^64)
  return Number.ofBits (UInt64.ofNat n)

private def observe (x : Number) : String :=
  String.intercalate " " [toString x.bits.toNat, toString x.isNaN, toString x.isFinite,
    toString x.isZero, toString x.truth, toString x.negate.bits.toNat]

private def request (line : String) : Option String := do
  match line.splitOn " " with
  | ["bits", raw] => return observe (← decode raw)
  | ["integer", z] => return observe (Number.ofInt (← z.toInt?))
  | ["pair", left, right] =>
    let x ← decode left
    let y ← decode right
    return String.intercalate " " [toString (x.strictEqual y),
      toString (x.sameValue y), toString (x.sameValueZero y)]
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := request line.trimAscii.toString |
      throw (IO.userError "Malformed Number comparison")
    output.putStrLn result
