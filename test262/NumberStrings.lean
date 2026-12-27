import Test262NumberText

/-! Differential controls. Every line is an unsigned binary64 encoding.
The checked conversion is independent of the host's floating-point library. -/
open JsProof.Test262 JsProof.Values

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some word := line.trimAscii.toString.toNat? | throw (IO.userError "bad word")
    unless word < 2^64 do throw (IO.userError "word overflow")
    let value := Number.ofBits (UInt64.ofNat word)
    let some text := NumberText.render value | throw (IO.userError s!"rejected {word}")
    IO.println (String.ofList (text.map Char.ofNat))
