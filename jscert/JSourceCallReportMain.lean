import JSourceCallReport

/-!
The file adapter is separate from the pure report and its proofs.
Read bytes intact so that a CRLF sequence, for example, keeps both
of its offsets. The input is parsed as one expression and never run
in a native JS engine.
-/

open JsProof.JSCert.Source

-- Read no more than the size needed to distinguish the limit from an
-- oversized input. Short reads alone do not indicate end of file.
private def readSource (file : System.FilePath) : IO ByteArray :=
  IO.FS.withFile file .read fun handle => do
    let mut data := ByteArray.empty
    while data.size ≤ CallReader.limit do
      let chunk ← handle.read (CallReader.limit + 1 - data.size).toUSize
      if chunk.isEmpty then break
      data := data ++ chunk
    return data

def main (args : List String) : IO UInt32 := do
  let [name,file] := args | do
    IO.eprintln "Usage  lean --run JSourceCallReportMain.lean POLICY FILE.js"
    IO.eprintln CallReport.choices
    return 2
  if (CallReport.policy name).isNone then
    IO.eprintln CallReport.unknown.message
    return 2
  try
    let data ← readSource file
    if data.size > CallReader.limit then
      IO.eprintln s!"The expression exceeds {CallReader.limit} bytes."
      return 2
    let some source := String.fromUTF8? data | do
      IO.eprintln "The input is not valid UTF-8."
      return 2
    let output := CallReport.runPolicy source name
    IO.println output.message
    return output.code.toUInt32
  catch _ =>
    IO.eprintln "Could not read the input file."
    return 2
