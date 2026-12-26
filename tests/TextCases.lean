import TextValue

/- A finite comparison adapter. Input consists of decimal UTF-16 units
   (T), or the decimal source bytes of a single literal with suffix (L).
   Output is JSON per line. No user-supplied expression is executed. -/
set_option backward.match.sparseCases false

open JsProof.Values

private def array (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
private def numbers (ns : List Nat) := array (ns.map toString)

private def observation (s : Text) (suffix : List Char) : String :=
  let indices := List.range (s.length + 2)
  let own := indices.map fun i => ((Text.atUnit s i).map numbers).getD "null"
  let points := indices.map fun i => ((Text.codePointAt s i).map toString).getD "null"
  array [numbers s, toString s.length, toString (Text.truth s),
    toString (Text.equal s []), toString (Text.equal s [0xD83D, 0xDE00]),
    toString (Text.equal s [0xE9]), array own, array points,
    numbers (suffix.map Char.toNat)]

private def row (line : String) : Option String := do
  let kind :: digits := line.trimAscii.toString.splitOn " " | none
  let xs ← digits.mapM String.toNat?
  match kind with
  | "T" =>
    guard (xs.all (· < 65536))
    return observation xs []
  | "L" =>
    guard (xs.all (· < 256))
    let q :: tail := xs.map Char.ofNat | none
    match Text.quoted q tail with
    | none => return "null"
    | some (s, rest) => return observation s rest
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let some result := row line | throw (IO.userError "invalid text probe")
    IO.println result
