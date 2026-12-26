import ValueSource
import ValueModel

open JsProof.Values

private def inputs : List Datum := [
    .undef, .null, .flag false, .flag true, .big 0, .big 1, .big (-9),
    .number .posZero, .number .negZero, .number .nan, .number .posInfinity,
    .number .negInfinity, .number (.ofBits 0x3fe0000000000000),
    .text [], .text [97], .text [55296], .text [55357, 56832],
    .text [97,98,99,55357,56832,101,102,103], .text [97,98,99,55357,56832,101,102,103,33]
  ]

private def encode : Datum → String
  | .undef => "u"
  | .null => "n"
  | .flag b => if b then "1" else "0"
  | .big n => "b" ++ toString n
  | .number n => "d" ++ toString n.bits.toNat
  | .text us => "s" ++ String.intercalate ":" (us.map toString)

private def render : Output Datum → String
  | .typeError => "E"
  | .prototype .length => "PL"
  | .prototype (.index i) => "P" ++ toString i
  | .ret v _ _ => encode v

def main : IO Unit := do
  let raw ← (← IO.getStdin).readToEnd
  for s in raw.splitOn "\x00" do
    let .ok [d] := Source.parseAll s | throw (IO.userError s!"unsupported test: {s}")
    let values := inputs.map fun x => render ((concrete x).eval d.body)
    IO.println (String.intercalate "," values)
